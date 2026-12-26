import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17426513 (.sub (.v 0) (.v 1))) (.mul 17889062 (.v 1))) (.mul (-16803934) (.v 2))) (.mul 4029264 (.v 3))) (.mul 9854608 (.sub (.v 4) (.v 5)))) (.mul (-13883273) (.v 6))) (.mul (-2899387) (.sub (.v 7) (.v 5)))) (.mul 465578 (.v 8))) (.mul 252588 (.v 9))) (.mul 1734431 (.v 10))) (.mul 521811 (.v 11))) (.mul 334016 (.v 12))) (.mul 241616 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr16:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr17:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr18:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr19:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr20:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 256)
private noncomputable def fr21:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr22:FQ.R:=.le (.neg (.k 256)) (.v 11)
private noncomputable def fr23:FQ.R:=.le (.mul (-2) (.k 256)) (.v 12)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr25:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr26:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr27:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fr30:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def fr31:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr32:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr33:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr34:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr36:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr38:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr39:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr43:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr45:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr46:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr47:FQ.R:=.le (.v 3) (.k 71)
private noncomputable def fr48:FQ.R:=.le (.v 9) (.k 999)
private noncomputable def fr49:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr51:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr52:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr53:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 256)
private noncomputable def fr54:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr55:FQ.R:=.le (.v 2) (.k 71)
private noncomputable def fr56:FQ.R:=.le (.v 6) (.k 999)
private noncomputable def fr57:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr58:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr59:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr60:FQ.R:=.le (.v 3) (.k 70)
private noncomputable def fr61:FQ.R:=.le (.add (.k 999) (.k 1)) (.v 9)
private noncomputable def fr62:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 3)
private noncomputable def fr63:FQ.R:=.le (.add (.k 71) (.k 1)) (.v 3)
private noncomputable def fr64:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr65:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr66:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr67:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 256))
private noncomputable def fr68:FQ.R:=.le (.mul (-8) (.k 256)) (.v 13)
private noncomputable def fr69:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr70:FQ.R:=.le (.mul (-12) (.k 256)) (.v 13)
private noncomputable def fr71:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr72:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr74:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def fr75:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr76:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17426513 (.sub (.v 0) (.v 1))) (.mul 17889062 (.v 1))) (.mul (-16803934) (.v 2))) (.mul 4029264 (.v 3))) (.mul 9854608 (.sub (.v 4) (.v 5)))) (.mul (-13883273) (.v 6))) (.mul (-2899387) (.sub (.v 7) (.v 5)))) (.mul 465578 (.v 8))) (.mul 10340632 (.v 6))) (.mul 252588 (.v 9))) (.mul 1734431 (.v 10))) (.mul (-5263781) (.v 11))) (.mul 521811 (.v 12))) (.mul 334016 (.v 13))) (.mul 241616 (.v 14))) (.k 0)
private noncomputable def fr77:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def fr78:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def fr79:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr80:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr81:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr82:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr83:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def fr84:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def fr85:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr86:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr87:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr88:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr89:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr90:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def fr91:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr92:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr93:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fr94:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr95:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 256))) (.v 14)
private noncomputable def fr96:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr97:FQ.R:=.le (.mul 5 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr98:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def fr99:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr100:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr101:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def fr102:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def fr103:FQ.R:=.le (.mul (-5) (.k 256)) (.v 14)
private noncomputable def fr104:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr105:FQ.R:=.le (.v 15) (.k 256)
private noncomputable def fr106:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr107:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def fr108:FQ.R:=.le (.mul 2 (.k 256)) (.v 12)
private noncomputable def fr109:FQ.R:=.le (.mul 2 (.k 256)) (.v 14)
private noncomputable def fr110:FQ.R:=.le (.v 15) (.mul 2 (.k 256))
private noncomputable def fr111:FQ.R:=.le (.v 16) (.mul 3 (.k 256))
private noncomputable def fr112:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def fr113:FQ.R:=.le (.mul 9 (.k 256)) (.v 14)
private noncomputable def fr114:FQ.R:=.le (.v 15) (.mul 3 (.k 256))
private noncomputable def fr115:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr116:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr117:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def fr118:FQ.R:=.le (.mul 4 (.k 256)) (.v 12)
private noncomputable def fr119:FQ.R:=.le (.mul 3 (.k 256)) (.v 13)
private noncomputable def fr120:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 12)
private noncomputable def fr121:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 13)
private noncomputable def fr122:FQ.R:=.le (.mul 2 (.k 256)) (.v 11)
private noncomputable def fr123:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 16))) (.v 14)
private noncomputable def fr124:FQ.R:=.le (.sub (.v 15) (.k 256)) (.v 12)
private noncomputable def fr125:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 256))) (.v 13)
private noncomputable def fr126:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 15))) (.v 14)
private noncomputable def fr127:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr128:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr129:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fr130:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr131:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr132:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 256))
private noncomputable def fr133:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 256))
private noncomputable def fr134:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr135:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr136:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 15)) (.v 4))
private noncomputable def fr137:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def fr138:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def fr139:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr140:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 256))
private noncomputable def fr141:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 114))
private noncomputable def fr142:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr143:FQ.R:=.le (.v 4) (.k 230)
private noncomputable def fr144:FQ.R:=.le (.mul 2 (.add (.k 114) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr145:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 256))
private noncomputable def fr146:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def fr147:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def fr148:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr149:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr150:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr151:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr152:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def fr153:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 1))
private noncomputable def fr154:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.k 256))
private noncomputable def fr155:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr156:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr157:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 115))
private noncomputable def fr158:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr159:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr160:FQ.R:=.le (.mul 2 (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr161:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 256))
private noncomputable def fr162:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def fr163:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 256))
private noncomputable def fr165:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 89))
private noncomputable def fr166:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 256))
private noncomputable def fr168:FQ.R:=.le (.v 4) (.k 178)
private noncomputable def fr169:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def fr170:FQ.R:=.le (.v 3) (.k 165)
private noncomputable def fr171:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def fr172:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def fr173:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr174:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def fr175:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr176:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr177:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr179:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr180:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr181:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr182:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr183:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def fr184:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr185:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 19))
private noncomputable def fr186:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def fr187:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr188:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr189:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def fr190:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def fr191:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr192:FQ.R:=.le (.mul 4 (.add (.k 19) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr193:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr194:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr195:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def fr196:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr197:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 4))
private noncomputable def fr198:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr199:FQ.R:=.le (.v 0) (.k 170)
private noncomputable def fr200:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr201:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr202:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fr203:FQ.R:=.le (.v 9) (.k 825)
private noncomputable def fr204:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr205:FQ.R:=.le (.add (.k 825) (.k 1)) (.v 9)
private noncomputable def fr206:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def fr207:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fr208:FQ.R:=.le (.v 9) (.k 834)
private noncomputable def fr209:FQ.R:=.le (.add (.k 834) (.k 1)) (.v 9)
private noncomputable def fr210:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr211:FQ.R:=.le (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6))))
private noncomputable def fr212:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr213:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def fr214:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 256))
private noncomputable def fr215:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr216:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr217:FQ.R:=.le (.v 2) (.k 213)
private noncomputable def fr218:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr219:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr220:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr221:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr222:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr223:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def fr224:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr225:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr226:FQ.R:=.eq (.v 11) (.mul 2 (.k 256))
private noncomputable def fr227:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr228:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 256))
private noncomputable def fr229:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 256))
private noncomputable def fr230:FQ.R:=.le (.mul 11 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr231:FQ.R:=.eq (.v 4) (.mul 2 (.k 256))
private noncomputable def fr232:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr233:FQ.R:=.le (.v 2) (.k 341)
private noncomputable def fr234:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 4)
private noncomputable def fr235:FQ.R:=.eq (.v 11) (.mul 3 (.k 256))
private noncomputable def fr236:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr237:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 256))
private noncomputable def fr238:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 256))
private noncomputable def fr239:FQ.R:=.le (.mul 17 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr240:FQ.R:=.le (.mul 4 (.k 256)) (.v 11)
private noncomputable def fr241:FQ.R:=.le (.mul 4 (.k 256)) (.v 8)
private noncomputable def fr242:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1786606743 (.sub (.v 0) (.v 1))) (.mul 1774196680 (.v 1))) (.mul (-2628563513) (.v 2))) (.mul 549253707 (.v 3))) (.mul 827654683 (.sub (.v 4) (.v 5)))) (.mul (-1376908285) (.v 6))) (.mul (-71724455) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 25050605 (.v 9))) (.mul 242496128 (.v 10))) (.mul 15000000000 (.v 11))) (.mul 48024493 (.v 12))) (.mul 36830806 (.v 13))) (.mul 5977038 (.v 14))) (.mul 26031813 (.v 15))) (.k 0)
private noncomputable def fr243:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr244:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr245:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)


private noncomputable def fr248:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))


private noncomputable def fr251:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr252:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 16)
private noncomputable def fr253:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr254:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def fr255:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr256:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul 2 (.v 7)))
private noncomputable def fr257:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr258:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr260:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr261:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.v 16) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr262:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr263:FQ.R:=.le (.sub (.v 16) (.v 17)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr264:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fr265:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 16))
private noncomputable def fr266:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr267:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 16)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr268:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 16))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr269:FQ.R:=.le (.v 16) (.k 2)
private noncomputable def fr270:FQ.R:=.le (.v 7) (.neg (.k 7))
private noncomputable def fr271:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 16)
private noncomputable def fr272:FQ.R:=.le (.add (.neg (.k 7)) (.k 1)) (.v 7)
private noncomputable def fr273:FQ.R:=.le (.v 16) (.k 3)
private noncomputable def fr274:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 16)
private noncomputable def fr275:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 16)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr276:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 256))
private noncomputable def fr277:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))

private noncomputable def fr279:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr280:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr281:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 256))
private noncomputable def fr282:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 31))
private noncomputable def fr283:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr284:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def fr285:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr286:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr287:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr288:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr289:FQ.R:=.le (.add (.sub (.v 16) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr290:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr291:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr292:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr293:FQ.R:=.le (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.neg (.k 256))
private noncomputable def fr294:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr295:FQ.R:=.eq (.v 3) (.k 0)
private noncomputable def fr296:FQ.R:=.le (.v 0) (.add (.v 1) (.v 4))
private noncomputable def fr297:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 32))
private noncomputable def fr298:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr299:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr300:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def fr301:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr302:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1786606743 (.sub (.v 0) (.v 1))) (.mul 1774196680 (.v 1))) (.mul (-2628563513) (.v 2))) (.mul 549253707 (.v 3))) (.mul 827654683 (.sub (.v 4) (.v 5)))) (.mul (-1376908285) (.v 6))) (.mul (-71724455) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 2007585497 (.v 6))) (.mul 25050605 (.v 9))) (.mul 242496128 (.v 10))) (.mul (-746860921) (.v 11))) (.mul 15000000000 (.v 12))) (.mul 48024493 (.v 13))) (.mul 36830806 (.v 14))) (.mul 5977038 (.v 15))) (.mul 26031813 (.v 16))) (.k 0)
private noncomputable def fr303:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def fr304:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fr305:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 17)
private noncomputable def fr306:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr307:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fr308:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr309:FQ.R:=.le (.mul (-6) (.k 256)) (.v 16)

private noncomputable def fr311:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fr312:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def fr313:FQ.R:=.le (.mul 2 (.k 256)) (.v 0)
private noncomputable def fr314:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def fr315:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def fr316:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 256))) (.v 15)


private noncomputable def fr319:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr320:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def fr321:FQ.R:=.le (.mul (-5) (.k 256)) (.v 15)
private noncomputable def fr322:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr323:FQ.R:=.le (.v 18) (.k 256)
private noncomputable def fr324:FQ.R:=.le (.mul (-2) (.k 256)) (.v 16)
private noncomputable def fr325:FQ.R:=.le (.mul 2 (.k 256)) (.v 13)
private noncomputable def fr326:FQ.R:=.le (.mul 0 (.k 256)) (.v 16)
private noncomputable def fr327:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def fr328:FQ.R:=.le (.mul 3 (.k 256)) (.v 16)
private noncomputable def fr329:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr330:FQ.R:=.le (.mul 4 (.k 256)) (.v 13)
private noncomputable def fr331:FQ.R:=.le (.mul 3 (.k 256)) (.v 14)
private noncomputable def fr332:FQ.R:=.le (.mul 15 (.k 256)) (.v 16)
private noncomputable def fr333:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fr334:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr335:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def fr336:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr337:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def fr338:FQ.R:=.le (.v 1) (.mul 2 (.k 256))
private noncomputable def fr339:FQ.R:=.le (.v 1) (.mul 3 (.k 256))
private noncomputable def fr340:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr341:FQ.R:=.le (.mul 2 (.k 256)) (.v 15)
private noncomputable def fr342:FQ.R:=.le (.v 18) (.mul 2 (.k 256))
private noncomputable def fr343:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def fr344:FQ.R:=.le (.mul 9 (.k 256)) (.v 15)
private noncomputable def fr345:FQ.R:=.le (.v 18) (.mul 3 (.k 256))
private noncomputable def fr346:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def fr347:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def fr348:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def fr349:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 63))
private noncomputable def fr350:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr351:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def fr352:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 3)
private noncomputable def fr353:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr354:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def fr355:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 10)
private noncomputable def fr356:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr357:FQ.R:=.eq (.v 2) (.sub (.v 3) (.v 5))
private noncomputable def fr358:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr359:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 2)) (.v 5))
private noncomputable def fr360:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr361:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fr362:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 13)
private noncomputable def fr363:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 256))) (.v 14)
private noncomputable def fr364:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 18))) (.v 16)
private noncomputable def fr365:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 19))) (.v 15)
private noncomputable def fr366:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fr367:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fr368:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 19))) (.v 16)
private noncomputable def fr369:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 18))) (.v 15)
private noncomputable def fr370:FQ.R:=.le (.v 19) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def fr371:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def fr372:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 256))) (.v 14)
private noncomputable def fr373:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 17))) (.v 16)
private noncomputable def fr374:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr375:FQ.R:=.le (.mul 4 (.v 11)) (.v 19)
private noncomputable def fr376:FQ.R:=.le (.mul 4 (.v 11)) (.v 17)


private noncomputable def fr379:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 17)) (.v 4))
private noncomputable def fr380:FQ.R:=.le (.mul (-9) (.k 256)) (.v 15)
private noncomputable def fr381:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 256))


private noncomputable def fr384:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 6 (.k 256))
private noncomputable def fr385:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def fr386:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fr387:FQ.R:=.le (.mul 0 (.k 256)) (.v 15)
private noncomputable def fr388:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def fr389:FQ.R:=.le (.v 17) (.k 1)
private noncomputable def fr390:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def fr391:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr392:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fr393:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fr394:FQ.R:=.le (.add (.mul 3 (.sub (.v 17) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr395:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def fr396:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5))))
private noncomputable def fr397:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr398:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr399:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def fr400:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fr401:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul 2 (.v 9))
private noncomputable def fr402:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 85))
private noncomputable def fr403:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr404:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr405:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr406:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fr407:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul 2 (.v 9))
private noncomputable def fr408:FQ.R:=.le (.v 9) (.k 829)
private noncomputable def fr409:FQ.R:=.le (.add (.k 829) (.k 1)) (.v 9)
private noncomputable def fr410:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr411:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr412:FQ.R:=.eq (.v 7) (.k 256)
private noncomputable def fr413:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr414:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr415:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 2)
private noncomputable def fr416:FQ.R:=.le (.v 6) (.k 834)
private noncomputable def fr417:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fr418:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr419:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 17)
private noncomputable def fr420:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fr421:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr422:FQ.R:=.le (.mul (-8) (.k 256)) (.v 15)
private noncomputable def fr423:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))

private noncomputable def fr425:FQ.R:=.le (.mul (-4) (.k 256)) (.v 16)
private noncomputable def fr426:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1791803465 (.sub (.v 0) (.v 1))) (.mul 1772503458 (.v 1))) (.mul (-1664860536) (.v 2))) (.mul 354516375 (.v 3))) (.mul 1021057458 (.sub (.v 4) (.v 5)))) (.mul (-1375566813) (.v 6))) (.mul (-426599404) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 25026263 (.v 9))) (.mul 166320062 (.v 10))) (.mul 15000010000 (.v 11))) (.mul 1525607 (.v 12))) (.mul 45917918 (.v 13))) (.mul 27655400 (.v 14))) (.k 0)
private noncomputable def fr427:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr428:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr429:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr430:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr431:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr432:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr433:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr434:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr435:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr436:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr437:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr438:FQ.R:=.le (.v 9) (.k 1179)
private noncomputable def fr439:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def fr440:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def fr441:FQ.R:=.le (.add (.k 1179) (.k 1)) (.v 9)
private noncomputable def fr442:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr443:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1791803465 (.sub (.v 0) (.v 1))) (.mul 1772503458 (.v 1))) (.mul (-1664860536) (.v 2))) (.mul 354516375 (.v 3))) (.mul 1021057458 (.sub (.v 4) (.v 5)))) (.mul (-1375566813) (.v 6))) (.mul (-426599404) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 2751133676 (.v 6))) (.mul 25026263 (.v 9))) (.mul 166320062 (.v 10))) (.mul (-392746786) (.v 11))) (.mul 15000010000 (.v 12))) (.mul 1525607 (.v 13))) (.mul 45917918 (.v 14))) (.mul 27655400 (.v 15))) (.k 0)
private noncomputable def fr444:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr445:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr446:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr447:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr448:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr449:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr450:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 17))) (.v 15)
private noncomputable def fr451:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def fr452:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 14)
private noncomputable def fr453:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 16))) (.v 15)
private noncomputable def fr454:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr455:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr456:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 115))
private noncomputable def fr457:FQ.R:=.le (.v 3) (.k 141)
private noncomputable def fr458:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 3)
private noncomputable def fr459:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 4 (.k 256))
private noncomputable def fr460:FQ.R:=.le (.v 4) (.k 204)
private noncomputable def fr461:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 102))
private noncomputable def fr462:FQ.R:=.le (.add (.k 204) (.k 1)) (.v 4)
private noncomputable def fr463:FQ.R:=.le (.mul 2 (.add (.k 102) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr464:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr465:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr466:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr467:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr468:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr469:FQ.R:=.le (.v 10) (.k 191)
private noncomputable def fr470:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr471:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def fr472:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr473:FQ.R:=.eq (.v 9) (.k 256)
private noncomputable def fr474:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def fr475:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 18 (.v 8))) (.mul 10 (.v 4))) (.v 7)
private noncomputable def fr476:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 3) (.v 5))
private noncomputable def fr477:FQ.R:=.le (.v 7) (.k 816)
private noncomputable def fr478:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 47))
private noncomputable def fr479:FQ.R:=.le (.v 1) (.k 191)
private noncomputable def fr480:FQ.R:=.le (.mul 4 (.add (.k 47) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr481:FQ.R:=.le (.add (.k 816) (.k 1)) (.v 9)
private noncomputable def fr482:FQ.R:=.le (.v 3) (.k 277)
private noncomputable def fr483:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 256))
private noncomputable def fr484:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def fr485:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr486:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr487:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr488:FQ.R:=.le (.v 2) (.k 277)
private noncomputable def fr489:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr490:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr491:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr492:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr493:FQ.R:=.le (.v 2) (.k 172)
private noncomputable def fr494:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def fr495:FQ.R:=.le (.v 9) (.k 823)
private noncomputable def fr496:FQ.R:=.le (.add (.k 823) (.k 1)) (.v 9)
private noncomputable def fr497:FQ.R:=.le (.add (.k 191) (.k 1)) (.v 10)
private noncomputable def fr498:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr499:FQ.R:=.le (.add (.k 191) (.k 1)) (.v 0)
private noncomputable def fr500:FQ.R:=.le (.v 9) (.k 816)
private noncomputable def fr501:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr502:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr503:FQ.R:=.le (.v 10) (.k 192)
private noncomputable def fr504:FQ.R:=.le (.add (.k 192) (.k 1)) (.v 1)
private noncomputable def fr505:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 48))
private noncomputable def fr506:FQ.R:=.le (.mul 4 (.add (.k 48) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr507:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr508:FQ.R:=.le (.add (.k 191) (.k 1)) (.v 1)
private noncomputable def fr509:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 47))
private noncomputable def fr510:FQ.R:=.le (.mul 4 (.add (.k 47) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr511:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr512:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 7 (.k 256))
private noncomputable def fr513:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr514:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 0)
private noncomputable def fr515:FQ.R:=.le (.v 1) (.k 172)
private noncomputable def fr516:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr517:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr518:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr519:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr520:FQ.R:=.le (.v 9) (.k 2109)
private noncomputable def fr521:FQ.R:=.le (.add (.k 2109) (.k 1)) (.v 9)
private noncomputable def fr522:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr523:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr524:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr525:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr526:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1791803465 (.sub (.v 0) (.v 1))) (.mul 1772503458 (.v 1))) (.mul (-1664860536) (.v 2))) (.mul 354516375 (.v 3))) (.mul 1021057458 (.sub (.v 4) (.v 5)))) (.mul (-1375566813) (.v 6))) (.mul (-426599404) (.sub (.v 7) (.v 5)))) (.mul 131206233 (.v 8))) (.mul 25026263 (.v 9))) (.mul 166320062 (.v 10))) (.mul 10000 (.v 11))) (.mul 1525607 (.v 12))) (.mul 45917918 (.v 13))) (.mul 27655400 (.v 14))) (.k 0)
private noncomputable def fr527:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1791803465 (.sub (.v 0) (.v 1))) (.mul 1772503458 (.v 1))) (.mul (-1664860536) (.v 2))) (.mul 354516375 (.v 3))) (.mul 1021057458 (.sub (.v 4) (.v 5)))) (.mul (-1375566813) (.v 6))) (.mul (-426599404) (.sub (.v 7) (.v 5)))) (.mul 131206233 (.v 8))) (.mul 2751133676 (.v 6))) (.mul 25026263 (.v 9))) (.mul 166320062 (.v 10))) (.mul (-392746786) (.v 11))) (.mul 10000 (.v 12))) (.mul 1525607 (.v 13))) (.mul 45917918 (.v 14))) (.mul 27655400 (.v 15))) (.k 0)
private noncomputable def fr528:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1786530609 (.sub (.v 0) (.v 1))) (.mul 1774262010 (.v 1))) (.mul (-1666524191) (.v 2))) (.mul 549333572 (.v 3))) (.mul 827609269 (.sub (.v 4) (.v 5)))) (.mul (-1376935820) (.v 6))) (.mul (-71822755) (.sub (.v 7) (.v 5)))) (.mul 288792096 (.v 8))) (.mul 25051154 (.v 9))) (.mul 242329667 (.v 10))) (.mul 156095136 (.v 11))) (.mul 48030165 (.v 12))) (.mul 36859206 (.v 13))) (.mul 5985230 (.v 14))) (.mul 26014189 (.v 15))) (.k 0)
private noncomputable def fr529:FQ.R:=.le (.v 9) (.k 974)
private noncomputable def fr530:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr531:FQ.R:=.le (.v 6) (.k 974)
private noncomputable def fr532:FQ.R:=.le (.add (.k 974) (.k 1)) (.v 9)
private noncomputable def fr533:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr534:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1786530609 (.sub (.v 0) (.v 1))) (.mul 1774262010 (.v 1))) (.mul (-1666524191) (.v 2))) (.mul 549333572 (.v 3))) (.mul 827609269 (.sub (.v 4) (.v 5)))) (.mul (-1376935820) (.v 6))) (.mul (-71822755) (.sub (.v 7) (.v 5)))) (.mul 288792096 (.v 8))) (.mul 2007464843 (.v 6))) (.mul 25051154 (.v 9))) (.mul 242329667 (.v 10))) (.mul (-746770184) (.v 11))) (.mul 156095136 (.v 12))) (.mul 48030165 (.v 13))) (.mul 36859206 (.v 14))) (.mul 5985230 (.v 15))) (.mul 26014189 (.v 16))) (.k 0)
private noncomputable def fr535:FQ.R:=.le (.sub (.mul 4 (.v 4)) (.mul 2 (.add (.v 2) (.v 0)))) (.v 5)
private noncomputable def fr536:FQ.R:=.le (.v 5) (.sub (.mul 4 (.v 4)) (.k 256))
private noncomputable def fr537:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def fr538:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1756704275 (.sub (.v 0) (.v 1))) (.mul 1756704275 (.v 1))) (.mul (-1674803335) (.v 2))) (.mul 378572420 (.v 3))) (.mul 1005183256 (.sub (.v 4) (.v 5)))) (.mul (-1383748656) (.v 6))) (.mul (-285442838) (.sub (.v 7) (.v 5)))) (.mul 38095650 (.v 8))) (.mul 25175024 (.v 9))) (.mul 201142977 (.v 10))) (.mul 10000 (.v 11))) (.mul 51321637 (.v 12))) (.mul 11371886 (.v 13))) (.mul 37245053 (.v 14))) (.k 0)
private noncomputable def fr539:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 256))
private noncomputable def fr540:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr541:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr542:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1756704275 (.sub (.v 0) (.v 1))) (.mul 1756704275 (.v 1))) (.mul (-1674803335) (.v 2))) (.mul 378572420 (.v 3))) (.mul 1005183256 (.sub (.v 4) (.v 5)))) (.mul (-1383748656) (.v 6))) (.mul (-285442838) (.sub (.v 7) (.v 5)))) (.mul 38095650 (.v 8))) (.mul 1010823088 (.v 6))) (.mul 25175024 (.v 9))) (.mul 201142977 (.v 10))) (.mul (-531095833) (.v 11))) (.mul 10000 (.v 12))) (.mul 51321637 (.v 13))) (.mul 11371886 (.v 14))) (.mul 37245053 (.v 15))) (.k 0)
private noncomputable def fr543:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr544:FQ.R:=.le (.mul 6 (.k 256)) (.v 15)
private noncomputable def fr545:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def fr546:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr547:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr548:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr549:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr550:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr551:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr552:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def fr553:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr554:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def fr555:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr556:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1779856524 (.sub (.v 0) (.v 1))) (.mul 1852557918 (.v 1))) (.mul (-1740642407) (.v 2))) (.mul 390620949 (.v 3))) (.mul 1047309611 (.sub (.v 4) (.v 5)))) (.mul (-1437914560) (.v 6))) (.mul (-283658625) (.sub (.v 7) (.v 5)))) (.mul 37834961 (.v 8))) (.mul 26160209 (.v 9))) (.mul 38944877 (.v 10))) (.mul 100 (.v 11))) (.mul 55114770 (.v 12))) (.mul 8760194 (.v 13))) (.mul 44634074 (.v 14))) (.k 0)
private noncomputable def fr557:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr558:FQ.R:=.le (.add (.sub (.v 2) (.mul 2 (.v 1))) (.k 1)) (.v 0)
private noncomputable def fr559:FQ.R:=.le (.v 0) (.sub (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr560:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr561:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr562:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr563:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr564:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr565:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr566:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def fr567:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr568:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1779856524 (.sub (.v 0) (.v 1))) (.mul 1852557918 (.v 1))) (.mul (-1740642407) (.v 2))) (.mul 390620949 (.v 3))) (.mul 1047309611 (.sub (.v 4) (.v 5)))) (.mul (-1437914560) (.v 6))) (.mul (-283658625) (.sub (.v 7) (.v 5)))) (.mul 37834961 (.v 8))) (.mul 2875834119 (.v 6))) (.mul 26160209 (.v 9))) (.mul 38944877 (.v 10))) (.mul (-567099270) (.v 11))) (.mul 100 (.v 12))) (.mul 55114770 (.v 13))) (.mul 8760194 (.v 14))) (.mul 44634074 (.v 15))) (.k 0)
private noncomputable def fr569:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr570:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 0)
private noncomputable def fr571:FQ.R:=.le (.v 1) (.k 232)
private noncomputable def fr572:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr573:FQ.R:=.le (.add (.k 232) (.k 1)) (.v 4)
private noncomputable def fr574:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr575:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr576:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr577:FQ.R:=.le (.v 3) (.k 166)
private noncomputable def fr578:FQ.R:=.le (.add (.k 166) (.k 1)) (.v 3)
private noncomputable def fr579:FQ.R:=.le (.mul 4 (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr580:FQ.R:=.le (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9))))
private noncomputable def fr581:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 256))
private noncomputable def fr582:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 7)
private noncomputable def fr583:FQ.R:=.le (.v 7) (.k 304)
private noncomputable def fr584:FQ.R:=.le (.v 8) (.k 340)
private noncomputable def fr585:FQ.R:=.le (.v 9) (.k 304)
private noncomputable def fr586:FQ.R:=.le (.v 10) (.k 340)
private noncomputable def fr587:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 9)
private noncomputable def fr588:FQ.R:=.le (.v 10) (.k 347)
private noncomputable def fr589:FQ.R:=.le (.add (.k 347) (.k 1)) (.v 10)
private noncomputable def fr590:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 0)
private noncomputable def fr591:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 86))
private noncomputable def fr592:FQ.R:=.le (.mul 2 (.add (.k 86) (.k 1))) (.sub (.v 4) (.v 6))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr194,fr166],[1,1]⟩,⟨[fr166,fr194],[1,1]⟩,⟨[fr313,fr314],[1,1]⟩,⟨[fr499,fr166],[1,1]⟩,⟨[fr194,fr294],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr335,fr336,fr337],[4,1,1]⟩,⟨[fr335,fr336,fr338],[4,1,1]⟩,⟨[fr335,fr336,fr339],[4,1,1]⟩,⟨[fr404,fr194,fr405],[1,1,1]⟩,⟨[fr2,fr479,fr480],[2,1,1]⟩,⟨[fr166,fr504,fr505],[2,1,1]⟩,⟨[fr507,fr508,fr509],[2,1,1]⟩,⟨[fr166,fr574,fr575],[2,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr248,fr315],[1,1]⟩,⟨[fr276,fr277],[1,1]⟩,⟨[fr277,fr276],[1,1]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr558,fr559],[1,1]⟩]
private theorem frk4:FQ.allOk 3 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr24,fr195,fr196,fr197,fr198,fr199],[2,2,(-1),1,1,4]⟩,⟨[fr293,fr294,fr295,fr296,fr297],[1,(-4),4,4,4]⟩,⟨[fr195,fr511,fr512,fr513,fr514,fr515],[8,(-4),1,4,4,8]⟩,⟨[fr195,fr511,fr381,fr513,fr570,fr571],[8,(-4),1,4,4,8]⟩,⟨[fr195,fr511,fr384,fr513,fr590,fr515],[8,(-4),1,4,4,8]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr151,fr152,fr153,fr154,fr155,fr156,fr157],[10,12,(-6),1,(-6),2,10]⟩,⟨[fr15,fr16,fr3,fr128,fr167,fr169,fr170],[28,12,4,4,(-1),4,12]⟩,⟨[fr188,fr3,fr52,fr7,fr152,fr189,fr190],[5,3,3,3,4,1,6]⟩,⟨[fr188,fr2,fr219,fr220,fr57,fr155],[2,1,1,1,(-3),1]⟩,⟨[fr188,fr7,fr189,fr231,fr232,fr216,fr233],[7,6,2,(-8),3,3,12]⟩,⟨[fr3,fr279,fr280,fr281,fr282],[4,4,4,1,4]⟩,⟨[fr2,fr356,fr357,fr358,fr57,fr359,fr360],[1,1,(-1),1,(-1),1,3]⟩,⟨[fr151,fr152,fr153,fr154,fr157,fr155,fr156],[10,12,(-6),1,10,(-6),2]⟩,⟨[fr3,fr52,fr7,fr152,fr467,fr189,fr399],[3,2,3,4,1,1,6]⟩,⟨[fr188,fr3,fr52,fr152,fr189,fr402,fr498],[5,3,3,4,1,6,3]⟩,⟨[fr188,fr52,fr535,fr536,fr57,fr537],[2,2,1,1,(-2),2]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr3,fr52,fr37,fr395,fr396,fr397,fr398,fr399],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr188,fr52,fr395,fr397,fr219,fr402,fr57,fr403],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[fr3,fr490,fr152,fr467,fr189,fr491,fr492,fr493],[3,3,4,3,1,2,3,8]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr7,fr15,fr16,fr3,fr17,fr18,fr19,fr20,fr21],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr24,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr59],[5,42,(-25),1,60,2,(-42),80,140]⟩,⟨[fr15,fr16,fr127,fr3,fr128,fr129,fr130,fr131,fr132],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr15,fr16,fr127,fr3,fr128,fr129,fr130,fr131,fr133],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr15,fr16,fr127,fr3,fr128,fr129,fr131,fr167,fr168],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr210,fr211,fr212,fr213,fr214,fr215,fr216,fr217],[14,4,12,8,(-3),6,6,12]⟩,⟨[fr15,fr16,fr127,fr3,fr128,fr129,fr131,fr167,fr170],[56,24,4,8,8,8,(-4),(-1),20]⟩,⟨[fr15,fr16,fr127,fr3,fr128,fr129,fr131,fr459,fr460],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr210,fr211,fr212,fr213,fr486,fr215,fr216,fr488],[14,4,12,8,3,6,6,12]⟩,⟨[fr24,fr52,fr53,fr54,fr530,fr531,fr57,fr58,fr59],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[fr7,fr15,fr16,fr3,fr17,fr18,fr19,fr539,fr21],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr7,fr15,fr16,fr3,fr17,fr18,fr19,fr540,fr21],[1,51,43,2,2,1,4,1,1]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr65,fr15,fr16,fr1,fr3,fr17,fr138,fr139,fr140,fr141],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr15,fr1,fr3,fr17,fr138,fr142,fr139,fr140,fr143,fr144],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr65,fr15,fr1,fr3,fr138,fr163,fr139,fr164,fr165,fr166],[8,8,4,4,12,2,(-6),1,10,8]⟩,⟨[fr65,fr15,fr16,fr3,fr17,fr138,fr139,fr164,fr165,fr177],[10,14,6,2,2,12,(-6),1,10,6]⟩,⟨[fr210,fr411,fr412,fr214,fr413,fr414,fr216,fr415,fr416,fr417],[336,76,152,23,8,8,168,412,16,164]⟩,⟨[fr3,fr485,fr356,fr211,fr212,fr213,fr486,fr487,fr488,fr489],[3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr15,fr3,fr17,fr138,fr142,fr139,fr140,fr177,fr457,fr148],[56,8,8,8,24,(-4),(-1),4,20,24]⟩,⟨[fr3,fr485,fr356,fr211,fr212,fr213,fr214,fr487,fr217,fr489],[3,1,3,1,4,4,(-1),2,4,1]⟩]
private theorem frk9:FQ.allOk 9 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr65,fr15,fr16,fr3,fr17,fr175,fr138,fr139,fr164,fr165,fr176],[10,14,6,2,2,6,12,(-6),1,10,6]⟩]
private theorem frk10:FQ.allOk 10 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr3,fr52,fr470,fr471,fr472,fr473,fr474,fr475,fr476,fr50,fr477,fr478],[55,27,28,5,11,54,10,1,1,26,1,18]⟩,⟨[fr3,fr24,fr470,fr580,fr471,fr472,fr473,fr581,fr582,fr583,fr584,fr217],[292,80,292,92,316,80,584,(-139),8,8,32,236]⟩]
private theorem frk11:FQ.allOk 11 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[2,931156,10031914,925697,599,505176,3468862,2947830,10963810,2947231,13855505,(-8057330),1043622,668032,483232]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr6,fr7,fr27,fr9,fr29,fr30,fr61,fr62],[4,1862312,2087244,1336064,16138240,81280020,1850196,6937724,27820884,11573968,27820884,2899387,966464,1010352,27714604]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr5,fr38,fr71,fr27,fr72,fr73,fr74,fr75],[1,465578,521811,334016,3963923,13461991,462549,252588,1734431,3486359,9919350,3442292,6955221,1738804,241616]⟩]
private theorem frk12:FQ.allOk 14 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr0,fr1,fr22,fr23,fr15,fr24,fr3,fr25,fr26,fr27,fr9,fr10,fr28,fr29,fr30,fr31],[18,8380404,9392598,6012288,149815785,42558374,8325882,2812153,11484308,36026923,36698372,165689311,96838103,(-41100304),4349088,1734431]⟩,⟨[fr0,fr1,fr22,fr23,fr15,fr3,fr7,fr27,fr9,fr10,fr32,fr28,fr29,fr30,fr33,fr31],[54,25141212,28177794,18036864,336254147,24977646,154819824,175572441,239184414,294862657,68198760,423813737,(-134549524),13047264,2812153,5203293]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr33,fr36],[4,1862312,2087244,1336064,4350800,27296264,1850196,42869884,6937724,7613844,31781008,17717364,(-19377515),966464,336784,47921644]⟩,⟨[fr0,fr1,fr22,fr23,fr37,fr2,fr15,fr24,fr3,fr35,fr38,fr10,fr29,fr30,fr39,fr40],[2,931156,1043622,668032,2508976,2809388,19365536,3806922,925098,2525880,6955221,29012582,(-4540512),483232,3486359,252588]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr15,fr3,fr35,fr6,fr7,fr9,fr10,fr29,fr30,fr41],[1,465578,521811,334016,1893811,3930574,5912050,462549,3788820,1734431,6955221,6955221,4402771,(-2270256),241616,126294]⟩,⟨[fr0,fr1,fr22,fr23,fr15,fr42,fr3,fr6,fr38,fr8,fr9,fr10,fr29,fr30,fr43,fr44],[2,931156,1043622,668032,13785360,2396,925098,176413,3292449,2806992,2259276,21437338,(-4540512),483232,3787622,252588]⟩,⟨[fr0,fr1,fr22,fr23,fr3,fr35,fr45,fr38,fr29,fr30,fr39,fr46,fr47,fr48,fr49,fr50],[244,113601032,127321884,81499904,112861956,2788242080,3213253482,848536962,(-694463043),58954304,425335798,34853026,400590716,8074580,4100159896,2213240078]⟩,⟨[fr0,fr1,fr22,fr23,fr3,fr35,fr38,fr27,fr29,fr30,fr39,fr46,fr47,fr48,fr49,fr51],[508,236513624,265079988,169680128,234974892,10019131520,1766626134,6426506964,(-2762756451),122740928,885535186,125239144,3994593932,122163584,2109891508,1028469388]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr46,fr60],[4,1862312,2087244,1336064,3508840,39855588,1850196,40414080,6937724,7613844,31781008,17717364,(-9730013),966464,505176,2595956]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr6,fr7,fr27,fr9,fr29,fr30,fr33,fr46,fr63],[36,16760808,18785196,12024576,38315240,641598852,16651764,62439516,68524596,286029072,159456276,26936443,8698176,2694272,505176,380777196]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr64],[1,465578,521811,334016,2754101,5596164,462549,8840580,1734431,1903461,4191470,4429341,1876891,(-2270256),241616,126294]⟩,⟨[fr0,fr1,fr22,fr23,fr15,fr3,fr25,fr65,fr66,fr27,fr9,fr10,fr32,fr28,fr67,fr68],[24,11173872,12523464,8016384,103501856,11101176,858819,65454864,1734431,157883194,61141806,113314733,858819,165626941,(-43237532),5798784]⟩,⟨[fr0,fr1,fr22,fr23,fr37,fr15,fr16,fr3,fr25,fr65,fr66,fr9,fr10,fr32,fr69,fr70],[24,11173872,12523464,8016384,7743747,434755738,157883194,11101176,858819,65454864,1734431,61141806,278941674,858819,43237532,5798784]⟩,⟨[fr76,fr77,fr78,fr34,fr2,fr16,fr3,fr4,fr5,fr6,fr81,fr83,fr84,fr29,fr90,fr86],[6,3130866,2004096,21255846,11061614,3663070,16632596,13857302,1515528,10406586,41731326,2793468,82388038,884755,1449696,55588628]⟩,⟨[fr76,fr77,fr78,fr2,fr16,fr3,fr4,fr5,fr38,fr81,fr83,fr91,fr92,fr93,fr94,fr95],[6,3130866,2004096,87463414,18932678,16632596,13857302,1515528,10406586,20918154,2793468,5543564,28789218,26799410,3464333,1449696]⟩,⟨[fr76,fr1,fr2,fr3,fr4,fr5,fr6,fr45,fr38,fr115,fr100,fr116,fr117,fr118,fr119,fr113],[6,2793468,51351588,14863086,12087792,1515528,1176507,21255846,9230079,11635584,1769510,22697198,31582686,3130866,2004096,1449696]⟩,⟨[fr76,fr1,fr77,fr78,fr34,fr2,fr3,fr4,fr5,fr6,fr117,fr145,fr146,fr147,fr49,fr148],[6,2793468,3130866,2004096,21255846,62987172,16632596,13857302,1515528,10406586,31582686,884755,1449696,55588628,45394396,41731326]⟩,⟨[fr76,fr1,fr77,fr34,fr16,fr3,fr5,fr6,fr117,fr171,fr14,fr172,fr173,fr169,fr148,fr174],[4,1862312,2087244,14170564,67215736,1850196,1010352,6937724,21055124,2899387,1336064,966464,136921788,27820884,27820884,27714604]⟩,⟨[fr76,fr1,fr77,fr37,fr2,fr3,fr4,fr5,fr117,fr171,fr14,fr172,fr178,fr49,fr148,fr149],[6,2793468,3130866,34332782,62987172,16632596,13857302,1515528,31582686,884755,2004096,1449696,55588628,45394396,41731326,10406586]⟩,⟨[fr76,fr1,fr78,fr34,fr2,fr3,fr38,fr117,fr183,fr13,fr98,fr39,fr49,fr202,fr207,fr209],[4,1862312,1336064,14170564,69706052,1850196,13910442,21055124,2899387,2087244,966464,6972718,67215736,27820884,27714604,1010352]⟩,⟨[fr426,fr1,fr2,fr15,fr243,fr244,fr12,fr5,fr6,fr7,fr9,fr10,fr11,fr13,fr14,fr42],[1,15000000020,991387679,1086273090,1404,19300007,15000010000,25026263,166320062,594460862,594459458,781107355,(-354510759),1525607,45917918,27655400]⟩,⟨[fr426,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr5,fr38,fr71,fr27,fr72,fr73,fr74,fr283],[2,30000000040,3051214,91835836,1498603950,2046388926,38600014,30000020000,50052526,332640124,523635860,1252529676,1038595698,1188916108,344596329,55310800]⟩,⟨[fr526,fr1,fr2,fr15,fr243,fr244,fr12,fr5,fr6,fr7,fr9,fr10,fr11,fr13,fr14,fr42],[1,131206233,991387679,1086273090,1404,19300007,10000,25026263,166320062,594460862,594459458,781107355,(-354510759),1525607,45917918,27655400]⟩,⟨[fr526,fr1,fr77,fr78,fr2,fr244,fr12,fr5,fr6,fr7,fr71,fr27,fr72,fr73,fr74,fr283],[2,262412466,3051214,91835836,3544992876,38600014,20000,50052526,332640124,84021727,1272937835,2751133626,289293723,1188916108,344596329,55310800]⟩,⟨[fr538,fr1,fr2,fr3,fr4,fr12,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr13,fr14,fr42],[2,76191300,1092670017,7020,7020,20000,50350048,402285954,346786859,1092708017,346779839,1328009456,(-757130800),102643274,22743772,74490106]⟩,⟨[fr538,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr13,fr14,fr84,fr172],[2,76191300,1092670017,7020,7020,50350048,402285954,346786859,1092708017,346779839,1328009456,(-757130800),102643274,22743772,20000,74490106]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr6,fr7,fr27,fr9,fr29,fr30,fr162,fr61,fr62],[2,76191300,102643274,857371478,3984053548,20000,402285954,1439480836,470644998,1439480836,142721419,22743772,74490106,50350048,1328030516]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr3,fr4,fr12,fr5,fr38,fr71,fr27,fr73,fr74,fr75,fr303],[3,114286950,153964911,513079139,4410451832,346560794,346560794,30000,75525072,603428931,952363392,3638166829,2505782048,651540468,34115658,111735159]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr3,fr4,fr5,fr38,fr71,fr27,fr73,fr74,fr75,fr84,fr172],[3,114286950,153964911,513079139,4410451832,346560794,346560794,75525072,603428931,952363392,3638166829,2505782048,651540468,34115658,30000,111735159]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr5,fr38,fr71,fr27,fr72,fr73,fr75,fr300,fr541],[1,38095650,51321637,402066909,1354630346,10000,25175024,201142977,317454464,981681747,346560794,719740418,11371886,179935103,37245053]⟩,⟨[fr556,fr1,fr2,fr3,fr12,fr5,fr6,fr7,fr8,fr9,fr10,fr73,fr11,fr13,fr14,fr42],[2,75669922,1075935187,145402788,200,52320418,77889754,392051259,1135186713,392083259,1348559148,32000,(-781209898),110229540,17520388,89268148]⟩,⟨[fr556,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr73,fr11,fr13,fr14,fr84,fr172],[2,75669922,1075935187,145402788,52320418,77889754,392051259,1135186713,392083259,1348559148,32000,(-781209898),110229540,17520388,200,89268148]⟩]
private theorem frk13:FQ.allOk 15 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr556,fr1,fr77,fr2,fr3,fr12,fr5,fr38,fr81,fr71,fr27,fr72,fr73,fr74,fr75,fr303],[4,151339844,220459080,7119362096,290805576,400,104640836,155779508,434254884,2308790044,5751658240,388328252,3054603944,942187283,35040776,178536296]⟩,⟨[fr556,fr1,fr77,fr2,fr3,fr5,fr38,fr81,fr71,fr27,fr72,fr73,fr74,fr75,fr84,fr172],[4,151339844,220459080,7119362096,290805576,104640836,155779508,434254884,2308790044,5751658240,388328252,3054603944,942187283,35040776,400,178536296]⟩,⟨[fr556,fr1,fr77,fr2,fr3,fr12,fr5,fr38,fr81,fr71,fr27,fr72,fr73,fr75,fr300,fr541],[4,151339844,220459080,7119362096,290805576,400,104640836,155779508,434254884,2308790044,5751658240,388328252,3054603944,35040776,763650987,178536296]⟩]
private theorem frk14:FQ.allOk 15 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr76,fr77,fr78,fr34,fr2,fr16,fr79,fr3,fr5,fr80,fr38,fr81,fr82,fr83,fr84,fr85,fr86],[4,2087244,1336064,14170559,67440679,53270310,27714664,1850196,1010347,5,6937724,13945421,5,1862312,36448916,966464,27820864]⟩,⟨[fr76,fr77,fr78,fr34,fr2,fr15,fr87,fr3,fr4,fr5,fr38,fr82,fr83,fr84,fr88,fr85,fr89],[30,15654330,10020480,106279230,148169976,30246122,131902294,138751608,124875138,7577640,52032930,34863590,13967340,189585678,10472649,7248480,166765884]⟩,⟨[fr76,fr77,fr78,fr34,fr2,fr15,fr87,fr3,fr4,fr5,fr6,fr82,fr83,fr84,fr29,fr90,fr89],[10,5218110,3340160,35426410,49389992,21644914,32404558,46250536,41625046,2525880,17344310,23184070,4655780,63195226,10739363,2416160,55588628]⟩,⟨[fr76,fr77,fr78,fr34,fr2,fr3,fr6,fr80,fr7,fr81,fr82,fr83,fr92,fr93,fr96,fr97,fr98],[1,521811,334016,2143387,9596285,462549,1734431,252588,10353889,16551346,252588,465578,4798203,1146666,9959707,1512492,241616]⟩,⟨[fr76,fr77,fr78,fr34,fr2,fr3,fr6,fr80,fr7,fr81,fr82,fr83,fr92,fr93,fr96,fr99,fr90],[1,521811,334016,2143387,9596285,462549,1734431,252588,10353889,16551346,252588,465578,4798203,1146666,9959707,1512492,241616]⟩,⟨[fr76,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr81,fr84,fr100,fr13,fr101,fr105,fr103,fr106],[3,1396734,10627923,3699272,7431543,6043896,757764,5203293,1831535,22697198,39797285,884755,1565433,1002048,13897157,724848,13897157]⟩,⟨[fr76,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr81,fr84,fr100,fr110,fr108,fr14,fr109,fr106],[3,1396734,10627923,3699272,7431543,6043896,757764,5203293,1831535,22697198,39797285,884755,13897157,1565433,1002048,724848,13897157]⟩,⟨[fr76,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr81,fr84,fr100,fr114,fr108,fr112,fr113,fr106],[3,1396734,10627923,3699272,7431543,6043896,757764,5203293,1831535,22697198,39797285,884755,13897157,1565433,1002048,724848,13897157]⟩,⟨[fr76,fr34,fr2,fr3,fr4,fr5,fr38,fr81,fr8,fr83,fr100,fr116,fr124,fr125,fr122,fr126,fr106],[3,2500454,13882067,7431543,6043896,757764,5203293,2331608,8127469,1396734,884755,10182795,1565433,1002048,4573491,724848,4742025]⟩,⟨[fr76,fr1,fr78,fr15,fr3,fr4,fr5,fr6,fr38,fr82,fr84,fr134,fr135,fr136,fr67,fr13,fr137],[12,5586936,4008192,47482122,103597768,13023796,3031056,19562913,1250259,26987378,75832768,42511692,13963582,(-69499070),15679952,6261732,2899392]⟩,⟨[fr76,fr1,fr77,fr78,fr34,fr2,fr3,fr4,fr5,fr65,fr84,fr136,fr145,fr146,fr49,fr149,fr150],[10,4655780,5218110,3340160,35426410,49389992,46250536,41625046,2525880,69552210,58539446,(-55588628),10739363,2416160,1539156,17344310,55588628]⟩,⟨[fr76,fr1,fr77,fr78,fr2,fr3,fr6,fr80,fr91,fr136,fr117,fr145,fr146,fr158,fr159,fr148,fr160],[1,465578,521811,334016,32170515,462549,1734431,252588,22574230,9959707,25183195,(-1512492),241616,(-5770296),9707119,6955221,25864283]⟩,⟨[fr76,fr1,fr2,fr15,fr3,fr4,fr5,fr6,fr38,fr82,fr84,fr134,fr136,fr161,fr13,fr101,fr162],[10,4655780,13963582,18623062,81676946,6198636,2525880,12811532,4532778,20162218,58539446,35426410,(-55588628),10739363,5218110,3340160,2416160]⟩,⟨[fr76,fr1,fr77,fr37,fr2,fr3,fr5,fr6,fr136,fr117,fr171,fr14,fr172,fr178,fr49,fr148,fr179],[1,465578,521811,17269882,17426513,462549,252588,1734431,6928651,19121083,(-1007316),334016,241616,20812523,16803934,6955221,6928651]⟩,⟨[fr76,fr1,fr77,fr2,fr3,fr4,fr5,fr6,fr84,fr136,fr171,fr14,fr172,fr178,fr49,fr148,fr180],[5,2327890,2609055,35322919,19582627,17269882,1262940,8672155,8013877,(-17166391),3598361,1670080,1208080,17713205,14940142,34776105,17166391]⟩,⟨[fr76,fr1,fr77,fr34,fr15,fr16,fr3,fr4,fr6,fr80,fr84,fr136,fr171,fr14,fr172,fr148,fr181],[2,931156,1043622,122809122,89356964,221668,46139516,45214418,3468862,505176,104691102,(-57609332),19582225,668032,483232,13910442,58114508]⟩,⟨[fr76,fr1,fr77,fr34,fr2,fr3,fr4,fr5,fr65,fr84,fr136,fr171,fr14,fr172,fr49,fr149,fr150],[10,4655780,5218110,35426410,49389992,46250536,41625046,2525880,69552210,58539446,(-55588628),10739363,3340160,2416160,1539156,17344310,55588628]⟩,⟨[fr76,fr1,fr77,fr2,fr3,fr5,fr6,fr91,fr136,fr117,fr171,fr14,fr172,fr178,fr158,fr159,fr148],[1,465578,521811,34696395,462549,252588,1734431,17269882,6928651,19121083,(-1007316),334016,241616,20812523,(-465948),6928651,6955221]⟩,⟨[fr76,fr1,fr78,fr16,fr3,fr82,fr91,fr182,fr136,fr117,fr183,fr13,fr98,fr184,fr49,fr185,fr186],[9,4190202,3006144,29169745,4162941,30160941,31541498,72516620,198755379,154818307,(-31798764),4696299,2174544,2273292,60363222,25309377,20457813]⟩,⟨[fr76,fr1,fr78,fr37,fr3,fr80,fr82,fr91,fr182,fr136,fr117,fr183,fr13,fr98,fr184,fr49,fr187],[162,75423636,54110592,118927627,74932938,25309377,323549004,544432539,860978986,2362746726,2134310030,(-369902736),84533382,39141792,15609879,1854255765,272930250]⟩,⟨[fr76,fr1,fr78,fr3,fr80,fr82,fr91,fr182,fr136,fr191,fr117,fr183,fr13,fr98,fr49,fr192,fr193],[12,5586936,4008192,5550588,3031056,13945436,15275444,33919319,90843577,28672907,109175250,(-18149904),6261732,2899392,57734700,20813172,20836761]⟩,⟨[fr76,fr1,fr78,fr3,fr38,fr136,fr117,fr183,fr13,fr98,fr39,fr200,fr201,fr49,fr202,fr203,fr186],[36,16760808,12024576,16651764,125193978,255938993,701374102,(-88752686),18785196,8698176,62754462,203449683,5248931,401491941,628223309,1404694,279364290]⟩,⟨[fr76,fr1,fr78,fr37,fr2,fr3,fr38,fr136,fr117,fr183,fr13,fr98,fr39,fr204,fr201,fr49,fr187],[2,931156,668032,1773400,24244330,925098,6955221,13243351,37014264,(-4540512),1043622,483232,3486359,10717471,252588,33607868,19576153]⟩,⟨[fr76,fr1,fr78,fr3,fr38,fr136,fr117,fr183,fr13,fr98,fr39,fr204,fr200,fr49,fr202,fr205,fr206],[2,931156,668032,925098,6955221,45194257,100916076,(-21147435),1043622,483232,3486359,27767744,17426513,16181355,59104699,505176,76531212]⟩,⟨[fr76,fr1,fr78,fr34,fr3,fr38,fr136,fr117,fr183,fr13,fr98,fr39,fr200,fr201,fr49,fr207,fr208],[82,38177396,27389312,177674606,37929018,285164061,369780528,1171191098,(-47110443),42788502,19812512,142940719,56410978,31336955,1321511610,1395436076,41961694]⟩,⟨[fr76,fr1,fr78,fr34,fr2,fr3,fr6,fr136,fr191,fr117,fr183,fr13,fr98,fr201,fr158,fr159,fr148],[3,1396734,1002048,10627923,10502212,1387647,5203293,10076950,25864283,35945243,(-6810768),1565433,724848,378882,(-53045330),6288130,20865663]⟩,⟨[fr76,fr1,fr78,fr34,fr2,fr3,fr38,fr136,fr117,fr183,fr13,fr98,fr39,fr218,fr49,fr207,fr208],[80,37246240,26721280,839828960,1366300156,37003920,278208840,(-139104420),142893640,162316055,41744880,19329280,139454360,13910442,1622523560,1528023020,7613844]⟩,⟨[fr76,fr1,fr78,fr34,fr2,fr87,fr3,fr38,fr84,fr136,fr183,fr13,fr98,fr39,fr49,fr207,fr209],[8,3724624,2672128,28341128,139412104,27820884,3700392,27820884,13531520,(-27820884),12753995,4174488,1932928,13945436,134431472,83250092,2020704]⟩,⟨[fr76,fr1,fr78,fr37,fr15,fr3,fr38,fr91,fr182,fr136,fr117,fr183,fr13,fr98,fr39,fr221,fr222],[6,2793468,2004096,19955618,4521444,2775294,20865663,105345048,59359346,159079632,112304566,(-21199176),3130866,1449696,10459077,26576046,1515528]⟩,⟨[fr76,fr1,fr77,fr78,fr16,fr3,fr80,fr81,fr82,fr91,fr182,fr136,fr191,fr117,fr99,fr223,fr184],[162,75423636,84533382,54110592,244979373,74932938,25309377,254178255,238822919,214727081,685276151,1920364306,442382420,1952356530,369902736,39141792,15609879]⟩,⟨[fr76,fr1,fr77,fr78,fr2,fr3,fr38,fr82,fr182,fr136,fr191,fr117,fr99,fr223,fr39,fr200,fr201],[72,33521616,37570392,24049152,52259458,33303528,177070191,48878510,144517108,530881016,276432054,862685832,163458432,17396352,52191159,55276522,9093168]⟩,⟨[fr76,fr1,fr77,fr78,fr34,fr2,fr3,fr38,fr81,fr136,fr191,fr224,fr117,fr99,fr223,fr39,fr218],[6,2793468,3130866,2004096,23834866,8428164,2775294,13449293,14832740,(-7577640),25286536,13865770,71890486,13621536,1449696,3042707,757764]⟩]
private theorem frk15:FQ.allOk 16 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr76,fr1,fr77,fr78,fr37,fr15,fr3,fr38,fr91,fr182,fr136,fr117,fr99,fr223,fr39,fr221,fr222],[6,2793468,3130866,2004096,19955618,4521444,2775294,20865663,105345048,59359346,159079632,112304566,21199176,1449696,10459077,26576046,1515528]⟩,⟨[fr76,fr1,fr77,fr78,fr34,fr16,fr3,fr6,fr80,fr38,fr82,fr182,fr136,fr191,fr117,fr90,fr225],[6,2793468,3130866,2004096,4119090,9772084,2775294,3201543,1515528,7205043,9107080,15621228,39272132,20486110,47642038,1449696,9074952]⟩,⟨[fr76,fr77,fr78,fr2,fr15,fr3,fr4,fr5,fr6,fr38,fr82,fr134,fr136,fr226,fr227,fr162,fr228],[10,5218110,3340160,13963582,18623062,81676946,6198636,2525880,12811532,4532778,20162218,35426410,(-55588628),(-63195226),(-4655780),2416160,10739363]⟩,⟨[fr76,fr78,fr2,fr15,fr3,fr4,fr5,fr6,fr38,fr82,fr134,fr136,fr226,fr227,fr162,fr229,fr13],[10,3340160,13963582,18623062,81676946,6198636,2525880,12811532,4532778,20162218,35426410,(-55588628),(-63195226),(-4655780),2416160,10739363,5218110]⟩,⟨[fr76,fr77,fr78,fr16,fr3,fr80,fr82,fr91,fr182,fr136,fr191,fr226,fr227,fr162,fr230,fr184,fr49],[54,28177794,18036864,81659791,24977646,8436459,107849668,99817722,256667412,696605492,90976750,625644298,(-25141212),13047264,123300912,5203293,254178255]⟩,⟨[fr76,fr77,fr78,fr87,fr3,fr38,fr182,fr136,fr191,fr226,fr227,fr162,fr230,fr39,fr200,fr201,fr49],[6,3130866,2004096,8428164,2775294,20865663,20753002,61659904,9971140,69097018,(-2793468),1449696,13621536,10459077,251422,757764,60687622]⟩,⟨[fr76,fr77,fr78,fr34,fr2,fr3,fr6,fr136,fr191,fr226,fr227,fr162,fr230,fr201,fr158,fr159,fr148],[3,1565433,1002048,10627923,10502212,1387647,5203293,10076950,25864283,34548509,(-1396734),724848,6810768,378882,(-53045330),6288130,20865663]⟩,⟨[fr76,fr77,fr78,fr34,fr2,fr3,fr38,fr182,fr136,fr226,fr227,fr162,fr230,fr39,fr218,fr49,fr234],[6,3130866,2004096,20027944,8428164,2775294,20865663,31538462,87037746,76710862,(-2793468),1449696,13621536,10459077,757764,115978884,11420766]⟩,⟨[fr76,fr77,fr78,fr37,fr15,fr3,fr38,fr91,fr182,fr136,fr226,fr227,fr162,fr230,fr39,fr221,fr222],[6,3130866,2004096,19955618,4521444,2775294,20865663,105345048,59359346,159079632,109511098,(-2793468),1449696,21199176,10459077,26576046,1515528]⟩,⟨[fr76,fr77,fr78,fr2,fr15,fr3,fr4,fr5,fr6,fr38,fr82,fr134,fr136,fr235,fr236,fr162,fr237],[30,15654330,10020480,41890746,55869186,245030838,18595908,7577640,38434596,13598334,60486654,106279230,(-166765884),(-184929898),4655780,7248480,32218089]⟩,⟨[fr76,fr2,fr3,fr5,fr6,fr38,fr82,fr182,fr134,fr136,fr191,fr235,fr236,fr162,fr238,fr13,fr101],[12,35892828,76745904,3031056,7411146,13402026,18886200,6914034,35597658,(-33741756),10092594,(-35698900),1862312,2899392,5711037,6261732,4008192]⟩,⟨[fr76,fr77,fr78,fr34,fr16,fr3,fr6,fr80,fr38,fr82,fr182,fr136,fr191,fr235,fr236,fr162,fr239],[6,3130866,2004096,4119090,9772084,2775294,3201543,1515528,7205043,9107080,15621228,39272132,20486110,45779726,931156,1449696,9074952]⟩,⟨[fr76,fr77,fr78,fr34,fr2,fr3,fr5,fr6,fr38,fr82,fr182,fr134,fr136,fr191,fr240,fr241,fr162],[6,3130866,2004096,3807358,29368488,26950878,1515528,3705573,6701013,9443100,5360696,12087792,(-5448804),10757334,757706,2793468,1449696]⟩,⟨[fr242,fr1,fr2,fr243,fr244,fr12,fr5,fr6,fr45,fr7,fr9,fr10,fr11,fr13,fr14,fr42,fr87],[2,30000000040,2306437036,42,24820126,30000000000,50101210,484992256,125253057,1261354426,1386607441,1241956072,(-1098507246),96048986,73661612,11954076,52063626]⟩,⟨[fr242,fr1,fr2,fr243,fr244,fr5,fr6,fr45,fr7,fr9,fr10,fr11,fr13,fr14,fr42,fr84,fr245],[2,30000000040,2306437036,42,24820126,50101210,484992256,125253057,1261354426,1386607441,1241956072,(-1098507246),96048986,73661612,11954076,30000000000,52063626]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr38,fr29,fr98,fr39,fr49,fr254,fr272,fr61,fr62],[4,60000000080,192097972,147323224,5507633140,7096786720,49640252,60000000000,1511860456,827654683,23908152,541875944,10514254052,104127252,3023720912,100202420,5507633560]⟩,⟨[fr242,fr1,fr77,fr34,fr2,fr3,fr4,fr12,fr5,fr283,fr284,fr101,fr254,fr49,fr285,fr148,fr149],[12,180000000240,576293916,4967824036,13987542972,2334991892,2483912648,180000000000,300607260,71724456,(-620978165),441969672,312381756,21607111564,11555075384,9071162736,2909953536]⟩,⟨[fr242,fr1,fr77,fr2,fr244,fr4,fr12,fr5,fr6,fr283,fr284,fr101,fr254,fr49,fr285,fr148,fr262],[2,30000000040,96048986,3548393150,24820021,105,30000000000,50101210,484992256,11954076,(-310489029),73661612,52063626,5257126606,2753816570,1511860456,1241956009]⟩,⟨[fr242,fr1,fr77,fr2,fr79,fr244,fr12,fr5,fr6,fr283,fr284,fr101,fr254,fr49,fr285,fr148,fr262],[2,30000000040,96048986,3548393150,210,24820126,30000000000,50101210,484992256,11954076,(-310489029),73661612,52063626,5257127026,2753816570,1511860456,1241956114]⟩,⟨[fr242,fr1,fr77,fr34,fr15,fr3,fr4,fr12,fr5,fr6,fr27,fr74,fr283,fr101,fr254,fr148,fr288],[4,60000000080,192097972,4392609772,1616036436,2704176528,2753816780,60000000000,100202420,969984512,1115023368,755930227,23908152,147323224,104127252,3023720912,5777537692]⟩,⟨[fr242,fr1,fr77,fr2,fr244,fr12,fr5,fr6,fr74,fr283,fr101,fr254,fr158,fr292,fr148,fr258,fr127],[4,60000000080,192097972,7096786720,49640252,60000000000,100202420,969984512,755930227,23908152,147323224,104127252,10514254052,2753816780,3023720912,5507633140,5777537692]⟩,⟨[fr242,fr1,fr77,fr37,fr2,fr244,fr12,fr5,fr6,fr283,fr284,fr101,fr254,fr158,fr148,fr298,fr299],[4,60000000080,192097972,420,7096786720,49640252,60000000000,100202420,969984512,23908152,(-620978163),147323224,104127252,10514254052,3023720912,2483912648,5507633560]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr5,fr38,fr81,fr71,fr27,fr72,fr73,fr74,fr283,fr84,fr245],[12,180000000240,576293916,441969672,21290358900,148920756,300607260,2909953536,2206299392,1044956272,16522899420,6406781672,9071162736,2267790681,71724456,180000000000,312381756]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr5,fr38,fr81,fr71,fr27,fr72,fr73,fr283,fr300,fr301],[12,180000000240,576293916,441969672,21290358900,148920756,180000000000,300607260,2909953536,2206299392,1044956272,16522899420,6406781672,9071162736,71724456,2267790681,312381756]⟩,⟨[fr426,fr1,fr77,fr78,fr15,fr87,fr244,fr12,fr80,fr7,fr27,fr9,fr10,fr28,fr29,fr98,fr184],[36,540000000720,54921852,1653045048,25937238524,2231505964,694800252,540000360000,568305344,6874843472,8705580788,12474466088,26108852428,28789387184,(-7653659303),995594400,332640124]⟩,⟨[fr426,fr1,fr77,fr78,fr15,fr244,fr12,fr7,fr27,fr9,fr10,fr427,fr28,fr29,fr98,fr428,fr184],[108,1620000002160,164765556,4959135144,61899165940,2084400756,1620001080000,20123945472,39756070620,37173105792,63800910812,13514182020,87504772240,(-25234199285),2986783200,568305344,997920372]⟩,⟨[fr426,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr429,fr6,fr7,fr27,fr9,fr29,fr98,fr428,fr430],[6,90000000120,9153642,275507508,79147576,4899895614,115800042,90000060000,6939058344,997920372,563596764,5858818128,2065172544,(-2954761381),165932400,50052526,7689846234]⟩,⟨[fr426,fr1,fr77,fr78,fr2,fr15,fr244,fr12,fr429,fr38,fr9,fr10,fr28,fr29,fr98,fr39,fr431],[4,60000000080,6102428,183671672,361768844,2843516580,77200028,60000040000,500525260,813184932,375731176,4876273446,1251341230,(-855041635),110621600,147904684,50052526]⟩,⟨[fr426,fr1,fr77,fr78,fr2,fr15,fr24,fr244,fr12,fr45,fr38,fr10,fr29,fr98,fr39,fr435,fr436],[4,60000000080,6102428,183671672,361768844,2592635648,28080,77200028,60000040000,625965726,1188916108,4626038896,(-855041635),110621600,523635860,750787890,50052526]⟩,⟨[fr426,fr1,fr77,fr78,fr244,fr12,fr429,fr38,fr27,fr29,fr98,fr39,fr437,fr438,fr49,fr127,fr439],[116,1740000002320,176970412,5326478488,2238800812,1740001160000,210998394554,34478567132,143163861278,(-43084752935),3208026400,15185439940,3280377806,3657709104,49959960898,106213237996,51431829926]⟩,⟨[fr426,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr429,fr38,fr10,fr29,fr98,fr39,fr437,fr49,fr440],[4,60000000080,6102428,183671672,5130693066,173903256,77200028,60000040000,4692592928,1188916108,121311556,(-855041635),110621600,523635860,50052526,6416819032,688390848]⟩,⟨[fr426,fr1,fr77,fr78,fr34,fr244,fr12,fr429,fr6,fr38,fr8,fr27,fr29,fr98,fr437,fr49,fr298],[4,60000000080,6102428,183671672,3239423778,77200028,60000040000,4004202080,225410766,439869482,1498093252,514487592,(-855041635),110621600,50052526,6144954552,121311556]⟩]
private theorem frk16:FQ.allOk 16 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr426,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr29,fr98,fr437,fr438,fr158,fr159,fr148,fr258,fr259],[60,900000001200,91536420,2755075080,73543344762,1158000420,900000600000,9979203720,(-13128903415),1659324000,781115779,60655778,99891632160,62489262320,35667483240,78628429885,145023692300]⟩,⟨[fr426,fr1,fr77,fr78,fr2,fr15,fr244,fr12,fr429,fr6,fr7,fr9,fr10,fr29,fr98,fr437,fr441],[20,300000000400,30512140,918358360,19827637516,21725443080,386000140,300000200000,149760,3326401240,11889086200,11889123640,15622203260,(-1772600595),553108000,1872,500521516]⟩,⟨[fr426,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr429,fr6,fr7,fr27,fr9,fr10,fr29,fr98,fr442],[4,60000000080,6102428,183671672,1091706250,2022923444,77200028,60000040000,3503676820,665280248,375731176,1661154600,1376781696,1122362076,(-855041635),110621600,50052526]⟩,⟨[fr426,fr1,fr77,fr78,fr15,fr244,fr12,fr80,fr65,fr66,fr27,fr9,fr10,fr427,fr28,fr67,fr223],[12,180000000240,18307284,551015016,4764944728,231600084,180000120000,50835063,4046967696,83160031,8168662226,2042224662,6245079805,50835063,8626262033,(-1996819561),331864800]⟩,⟨[fr426,fr1,fr77,fr78,fr37,fr15,fr16,fr244,fr12,fr80,fr65,fr66,fr9,fr10,fr427,fr69,fr90],[12,180000000240,18307284,551015016,457599807,22017468794,8168662226,231600084,180000120000,50835063,4046967696,83160031,2042224662,14871341838,50835063,1996819561,331864800]⟩,⟨[fr443,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr71,fr83,fr84,fr91,fr306,fr86],[2,3051214,91835836,179289486,3214834296,150869194,189469208,30000020000,50052526,235094037,97546087,993823934,30000000040,31971277100,2571844240,55310800,1378385316]⟩,⟨[fr443,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr81,fr83,fr84,fr91,fr29,fr312,fr86],[12,18307284,551015016,12168143548,6208951276,2892863032,3124463116,180000120000,300315156,1995840744,3141815160,180000000240,195802958336,4338658808,498682433,331864800,10257959764]⟩,⟨[fr443,fr101,fr303,fr37,fr2,fr3,fr13,fr5,fr38,fr81,fr83,fr84,fr91,fr447,fr92,fr94,fr316],[8,12204856,367343344,7591351846,13060916104,1407831502,120000080000,200210104,1330560496,2094543440,120000000160,123175921862,4975414616,1562231558,6317895990,591646571,221243200]⟩,⟨[fr443,fr1,fr37,fr2,fr243,fr244,fr13,fr5,fr6,fr71,fr115,fr100,fr116,fr117,fr330,fr331,fr344],[18,270000000360,24760203534,14861626905,411938103,347400126,270000180000,450472734,2993761116,4733542338,2983351317,2284971022,10413802780,7069442148,27460926,826522524,497797200]⟩,⟨[fr443,fr1,fr101,fr303,fr15,fr3,fr4,fr13,fr5,fr6,fr91,fr117,fr145,fr245,fr148,fr160,fr457],[4,60000000080,6102428,183671672,38838941344,7446456736,7523656764,60000040000,100105052,665280248,15403756432,1570987144,(-1454314787),110621600,2377832216,9901488980,19446507176]⟩,⟨[fr443,fr1,fr101,fr303,fr2,fr15,fr244,fr13,fr5,fr6,fr91,fr117,fr145,fr245,fr148,fr160,fr458],[1,15000000020,1525607,45917918,3742528375,305164381,19300007,15000010000,25026263,166320062,1970024917,392746786,106649851,27655400,594458054,594458054,781115779]⟩,⟨[fr443,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr91,fr117,fr161,fr14,fr320,fr385,fr463,fr148],[12,180000000240,19284288152,19608726200,2892863032,3124463116,180000120000,300315156,1995840744,7480473968,4712961432,498682433,18307284,551015016,331864800,10257959764,7133496648]⟩,⟨[fr443,fr1,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr91,fr117,fr171,fr42,fr387,fr178,fr148,fr149],[12,180000000240,18307284,19284288152,19608726200,2892863032,3124463116,180000120000,300315156,7480473968,4712961432,498682433,551015016,331864800,10257959764,7133496648,1995840744]⟩,⟨[fr443,fr1,fr101,fr303,fr15,fr244,fr13,fr91,fr224,fr117,fr99,fr422,fr497,fr187,fr148,fr481,fr482],[8,120000000160,12204856,367343344,47351655548,154400056,120000080000,60670539836,14970113500,63022428288,17859443067,221243200,1330560496,19725777932,4755664432,200210104,68601641268]⟩,⟨[fr526,fr1,fr77,fr78,fr15,fr244,fr12,fr80,fr45,fr27,fr9,fr10,fr427,fr28,fr29,fr98,fr184],[36,4723424388,54921852,1653045048,10136371196,694800252,360000,568305344,7900433664,8705580788,9037044352,21645840500,2231505964,28789387184,(-7653659303),995594400,332640124]⟩,⟨[fr526,fr1,fr77,fr78,fr15,fr244,fr12,fr7,fr27,fr9,fr10,fr427,fr28,fr29,fr98,fr428,fr184],[108,14170273164,164765556,4959135144,61899165940,2084400756,1080000,20123945472,39756070620,37173105792,63800910812,13514182020,87504772240,(-25234199285),2986783200,568305344,997920372]⟩,⟨[fr526,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr429,fr6,fr7,fr27,fr9,fr29,fr98,fr428,fr430],[6,787237398,9153642,275507508,79147576,4899895614,115800042,60000,6939058344,997920372,563596764,5858818128,2065172544,(-2954761381),165932400,50052526,7689846234]⟩,⟨[fr526,fr1,fr77,fr78,fr37,fr2,fr15,fr24,fr244,fr12,fr429,fr38,fr10,fr29,fr98,fr39,fr431],[4,524824932,6102428,183671672,875610054,361768844,4594736688,375731176,77200028,40000,500525260,1188916108,6127614676,(-855041635),110621600,523635860,50052526]⟩,⟨[fr526,fr1,fr77,fr78,fr34,fr2,fr15,fr244,fr12,fr429,fr6,fr7,fr9,fr10,fr29,fr98,fr434],[4,524824932,6102428,183671672,750759810,1362819364,2343047480,77200028,40000,1501575780,665280248,2377832216,2377832216,2123412596,(-855041635),110621600,50052526]⟩,⟨[fr526,fr1,fr77,fr78,fr15,fr24,fr244,fr12,fr45,fr38,fr8,fr10,fr29,fr98,fr39,fr435,fr436],[4,524824932,6102428,183671672,2592635648,28080,77200028,40000,264196882,1008031686,361768844,4626038896,(-855041635),110621600,342751438,750787890,50052526]⟩,⟨[fr526,fr1,fr77,fr78,fr244,fr12,fr429,fr38,fr27,fr29,fr98,fr39,fr437,fr438,fr49,fr127,fr439],[116,15219923028,176970412,5326478488,2238800812,1160000,210998394554,34478567132,143163861278,(-43084752935),3208026400,15185439940,3280377806,3657709104,49959960898,106213237996,51431829926]⟩,⟨[fr526,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr429,fr38,fr10,fr29,fr98,fr39,fr437,fr49,fr440],[4,524824932,6102428,183671672,5130693066,173903256,77200028,40000,4692592928,1188916108,121311556,(-855041635),110621600,523635860,50052526,6416819032,688390848]⟩,⟨[fr526,fr1,fr77,fr78,fr34,fr244,fr12,fr429,fr6,fr38,fr8,fr27,fr29,fr98,fr437,fr49,fr298],[4,524824932,6102428,183671672,3239423778,77200028,40000,4004202080,225410766,439869482,1498093252,514487592,(-855041635),110621600,50052526,6144954552,121311556]⟩,⟨[fr526,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr29,fr98,fr437,fr438,fr158,fr159,fr148,fr258,fr259],[60,7872373980,91536420,2755075080,73543344762,1158000420,600000,9979203720,(-13128903415),1659324000,781115779,60655778,99891632160,62489262320,35667483240,78628429885,145023692300]⟩,⟨[fr526,fr1,fr77,fr78,fr2,fr15,fr244,fr12,fr429,fr6,fr7,fr9,fr10,fr29,fr98,fr437,fr441],[20,2624124660,30512140,918358360,19827637516,21725443080,386000140,200000,149760,3326401240,11889086200,11889123640,15622203260,(-1772600595),553108000,1872,500521516]⟩,⟨[fr526,fr1,fr77,fr78,fr15,fr244,fr12,fr80,fr65,fr66,fr27,fr9,fr10,fr427,fr28,fr67,fr223],[12,1574474796,18307284,551015016,4764944728,231600084,120000,50835063,4046967696,83160031,8168662226,2042224662,6245079805,50835063,8626262033,(-1996819561),331864800]⟩,⟨[fr526,fr1,fr77,fr78,fr37,fr15,fr244,fr12,fr80,fr65,fr66,fr27,fr9,fr10,fr427,fr69,fr90],[12,1574474796,18307284,551015016,8626262033,22017468794,231600084,120000,50835063,4046967696,83160031,8168662226,2042224662,14871341838,50835063,1996819561,331864800]⟩,⟨[fr527,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr71,fr83,fr84,fr91,fr306,fr86],[2,3051214,91835836,179289486,3214834296,150869194,189469208,20000,50052526,235094037,97546087,993823934,262412466,2233689526,2571844240,55310800,1378385316]⟩,⟨[fr527,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr83,fr84,fr91,fr29,fr312,fr86],[12,18307284,551015016,9026328388,9350766436,2892863032,3124463116,120000,300315156,3141815160,1995840744,1574474796,17377432892,7480473968,498682433,331864800,10257959764]⟩,⟨[fr527,fr101,fr303,fr37,fr2,fr3,fr13,fr5,fr65,fr38,fr83,fr84,fr91,fr447,fr92,fr94,fr316],[8,12204856,367343344,5496808406,15155459544,1407831502,80000,200210104,2094543440,1330560496,1049649864,4225571566,7069958056,1562231558,6317895990,591646571,221243200]⟩,⟨[fr527,fr1,fr37,fr2,fr24,fr243,fr244,fr13,fr5,fr6,fr115,fr91,fr100,fr117,fr330,fr331,fr344],[12,1574474796,517935388,24318770792,5627662315,1063549125,231600084,120000,300315156,1995840744,3566748324,15988866968,997364866,4712961432,18307284,551015016,331864800]⟩,⟨[fr527,fr1,fr101,fr303,fr15,fr3,fr4,fr13,fr5,fr6,fr91,fr117,fr145,fr245,fr148,fr160,fr457],[4,524824932,6102428,183671672,38838941344,7446456736,7523656764,40000,100105052,665280248,15403756432,1570987144,(-1454314787),110621600,2377832216,9901488980,19446507176]⟩]
private theorem frk17:FQ.allOk 16 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr5,fr6,fr91,fr117,fr145,fr245,fr148,fr160,fr458],[1,131206233,1525607,45917918,305164381,3437363994,19300007,10000,25026263,166320062,1664860536,392746786,106649851,27655400,594458054,594458054,781115779]⟩,⟨[fr527,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr91,fr117,fr161,fr14,fr320,fr385,fr463,fr148],[12,1574474796,19284288152,19608726200,2892863032,3124463116,120000,300315156,1995840744,7480473968,4712961432,498682433,18307284,551015016,331864800,10257959764,7133496648]⟩,⟨[fr527,fr1,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr91,fr117,fr171,fr42,fr387,fr178,fr148,fr149],[12,1574474796,18307284,19284288152,19608726200,2892863032,3124463116,120000,300315156,7480473968,4712961432,498682433,551015016,331864800,10257959764,7133496648,1995840744]⟩,⟨[fr527,fr1,fr101,fr303,fr15,fr244,fr13,fr91,fr224,fr117,fr99,fr422,fr497,fr187,fr148,fr481,fr482],[8,1049649864,12204856,367343344,47351655548,154400056,80000,60670539836,14970113500,63022428288,17859443067,221243200,1330560496,19725777932,4755664432,200210104,68601641268]⟩,⟨[fr528,fr1,fr2,fr15,fr244,fr12,fr5,fr6,fr45,fr71,fr9,fr10,fr11,fr13,fr14,fr42,fr87],[2,577584192,2306211366,663107828,24537198,312190272,50102308,484659334,755793535,14042,755779493,1242298612,(-1098653102),96060330,73718412,11970460,52028378]⟩,⟨[fr528,fr1,fr2,fr15,fr244,fr5,fr6,fr45,fr71,fr9,fr10,fr11,fr13,fr14,fr42,fr84,fr245],[2,577584192,2306211366,663107828,24537198,50102308,484659334,755793535,14042,755779493,1242298612,(-1098653102),96060330,73718412,11970460,312190272,52028378]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr6,fr7,fr27,fr9,fr29,fr98,fr254,fr61,fr62],[4,1155168384,192120660,147436824,1864792572,7716852692,49074396,624380544,969318668,3023146056,619804652,3023146056,71822755,23940920,104056756,100204616,2484625308]⟩,⟨[fr528,fr1,fr77,fr34,fr2,fr3,fr4,fr12,fr5,fr283,fr284,fr101,fr254,fr285,fr49,fr148,fr149],[2,577584192,96060330,828194394,2330748564,389567020,414104218,312190272,50102308,11970460,(-103526057),73718412,52028378,1925677246,1676631510,1511573028,484659334]⟩,⟨[fr528,fr1,fr77,fr2,fr79,fr244,fr12,fr5,fr6,fr283,fr284,fr101,fr254,fr285,fr49,fr148,fr262],[4,1155168384,192120660,7097019956,28084,49074396,624380544,100204616,969318668,23940920,(-621149311),147436824,104056756,5507743280,6666096764,3023146056,2484597224]⟩,⟨[fr528,fr1,fr77,fr34,fr15,fr3,fr4,fr12,fr5,fr6,fr27,fr74,fr283,fr101,fr254,fr148,fr288],[4,1155168384,192120660,4392208670,5464980574,2704811286,2753885682,624380544,100204616,969318668,1115534610,755786509,23940920,147436824,104056756,3023146056,5777031738]⟩,⟨[fr528,fr1,fr77,fr2,fr244,fr12,fr5,fr6,fr74,fr283,fr101,fr254,fr158,fr292,fr148,fr258,fr127],[4,1155168384,192120660,7097048040,49074396,624380544,100204616,969318668,755786509,23940920,147436824,104056756,6666096764,2753885682,3023146056,5507743280,5777031738]⟩,⟨[fr528,fr1,fr77,fr2,fr244,fr12,fr5,fr6,fr72,fr74,fr283,fr101,fr254,fr158,fr148,fr258,fr533],[4,1155168384,192120660,4612422732,49074396,624380544,100204616,969318668,2484625308,755786509,23940920,147436824,104056756,(-1326299908),3023146056,5507743280,3023146056]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr244,fr5,fr38,fr71,fr27,fr72,fr73,fr74,fr283,fr84,fr245],[4,1155168384,192120660,147436824,1641879692,5455140264,49074396,100204616,969318668,1084508720,3865863588,1400116588,3023146056,755786509,23940920,624380544,104056756]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr5,fr38,fr71,fr27,fr72,fr73,fr283,fr300,fr301],[4,1155168384,192120660,147436824,1641879692,5455140264,49074396,624380544,100204616,969318668,1084508720,3865863588,1400116588,3023146056,23940920,755786509,104056756]⟩,⟨[fr538,fr1,fr77,fr15,fr24,fr12,fr80,fr82,fr27,fr9,fr10,fr28,fr29,fr30,fr184,fr162],[6,228573900,307929822,5058090789,1446357599,60000,84002485,419240780,1078832293,1195121789,5609297074,3405683834,(-1406340190),68231316,67047659,223470318]⟩,⟨[fr538,fr1,fr77,fr15,fr24,fr80,fr82,fr27,fr9,fr10,fr28,fr29,fr30,fr184,fr84,fr172],[6,228573900,307929822,5058090789,1446357599,84002485,419240780,1078832293,1195121789,5609297074,3405683834,(-1406340190),68231316,67047659,60000,223470318]⟩,⟨[fr538,fr1,fr77,fr15,fr12,fr45,fr27,fr9,fr10,fr427,fr28,fr29,fr30,fr428,fr184,fr162],[18,685721700,923789466,5660731793,180000,2951874327,5252556519,5471948877,9805368775,2265752160,14724129269,(-4555030510),204693948,84002485,201142977,670410954]⟩,⟨[fr538,fr1,fr77,fr15,fr45,fr27,fr9,fr10,fr427,fr28,fr29,fr30,fr428,fr184,fr84,fr172],[18,685721700,923789466,5660731793,2951874327,5252556519,5471948877,9805368775,2265752160,14724129269,(-4555030510),204693948,84002485,201142977,180000,670410954]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr429,fr6,fr7,fr27,fr9,fr29,fr30,fr428,fr430,fr162],[6,228573900,307929822,809862754,4040765352,60000,6249843708,1206857862,1297439628,4432937874,2807941068,(-2822632717),68231316,50350048,7005094428,223470318]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr429,fr6,fr7,fr27,fr9,fr29,fr30,fr428,fr430,fr84,fr172],[6,228573900,307929822,809862754,4040765352,6249843708,1206857862,1297439628,4432937874,2807941068,(-2822632717),68231316,50350048,7005094428,60000,223470318]⟩,⟨[fr538,fr1,fr77,fr37,fr2,fr15,fr24,fr12,fr429,fr38,fr10,fr29,fr30,fr39,fr431,fr162],[1,38095650,51321637,98454882,186388153,911978381,216239938,10000,125875120,359870209,1419265978,(-220518225),11371886,158727232,12587512,37245053]⟩,⟨[fr538,fr1,fr77,fr37,fr2,fr15,fr24,fr429,fr38,fr10,fr29,fr30,fr39,fr431,fr84,fr172],[1,38095650,51321637,98454882,186388153,911978381,216239938,125875120,359870209,1419265978,(-220518225),11371886,158727232,12587512,10000,37245053]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr15,fr12,fr429,fr6,fr7,fr9,fr10,fr29,fr30,fr434,fr162],[1,38095650,51321637,188805660,438138393,589207537,10000,377625360,201142977,719740418,719740418,412265018,(-220518225),11371886,12587512,37245053]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr15,fr429,fr6,fr7,fr9,fr10,fr29,fr30,fr434,fr84,fr172],[1,38095650,51321637,188805660,438138393,589207537,377625360,201142977,719740418,719740418,412265018,(-220518225),11371886,12587512,10000,37245053]⟩,⟨[fr538,fr1,fr77,fr15,fr87,fr12,fr45,fr38,fr8,fr10,fr29,fr30,fr39,fr435,fr436,fr162],[2,76191300,102643274,817011962,28080,20000,185564650,533366305,372748226,2083309316,(-441036450),22743772,131080351,377611320,25175024,74490106]⟩,⟨[fr538,fr1,fr77,fr15,fr87,fr45,fr38,fr8,fr10,fr29,fr30,fr39,fr435,fr436,fr84,fr172],[2,76191300,102643274,817011962,28080,185564650,533366305,372748226,2083309316,(-441036450),22743772,131080351,377611320,25175024,20000,74490106]⟩,⟨[fr538,fr1,fr77,fr12,fr429,fr45,fr38,fr29,fr30,fr39,fr437,fr162,fr47,fr48,fr49,fr50],[122,4647669300,6261239714,1220000,140536342000,160033814657,43904165498,(-35211600316),1387370092,19364722304,1756704275,4543896466,24392395024,442055622,204326006870,107359569161]⟩,⟨[fr538,fr1,fr77,fr34,fr12,fr429,fr38,fr29,fr30,fr39,fr437,fr162,fr47,fr48,fr49,fr166],[10,380956500,513216370,12038135515,100000,28789616720,3598702090,(-8283148130),113718860,1587272320,359870209,372450530,14952059960,467990178,16748033350,26337122748]⟩,⟨[fr538,fr1,fr77,fr12,fr429,fr38,fr27,fr29,fr30,fr39,fr437,fr162,fr47,fr49,fr51,fr173],[2,76191300,102643274,20000,2014001920,719740418,2641622192,(-486654181),22743772,317454464,25175024,74490106,182470924,707984478,935980356,3083677814]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr429,fr6,fr7,fr27,fr9,fr29,fr30,fr437,fr162,fr60],[2,76191300,102643274,227995878,1919701580,20000,2014001920,402285954,432479876,1477645958,935980356,(-486654181),22743772,25175024,74490106,182470924]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr6,fr7,fr27,fr9,fr29,fr30,fr428,fr437,fr162,fr63],[54,2057165100,2771368398,7162889666,94125982980,540000,10861720758,11676956652,39896440866,25271469612,3979353433,614081844,402800384,75525072,2011232862,55493342652]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr429,fr6,fr7,fr27,fr9,fr29,fr30,fr428,fr437,fr84,fr172],[150,5714347500,7698245550,17327779505,153557342010,138733356630,30171446550,32435990700,110823446850,70198526700,(-32621556440),1705782900,91235462,1751273607,1500000,5586757950]⟩]
private theorem frk18:FQ.allOk 16 frc18=true:=by decide +kernel
@[reducible] private noncomputable def frc19:List FQ.C:=[⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr429,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr442,fr162],[1,38095650,51321637,274512717,604181576,10000,881125840,201142977,216239938,417793423,467990178,160514778,(-220518225),11371886,12587512,37245053]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr429,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr442,fr84,fr172],[1,38095650,51321637,274512717,604181576,881125840,201142977,216239938,417793423,467990178,160514778,(-220518225),11371886,12587512,10000,37245053]⟩,⟨[fr538,fr1,fr77,fr15,fr24,fr12,fr80,fr82,fr27,fr9,fr10,fr28,fr67,fr68,fr184,fr146],[6,228573900,307929822,5058090789,1446357599,60000,84002485,419240780,1078832293,1195121789,5609297074,3405683834,(-1406340190),68231316,67047659,223470318]⟩,⟨[fr538,fr1,fr77,fr15,fr12,fr45,fr27,fr9,fr10,fr427,fr28,fr67,fr68,fr428,fr184,fr146],[18,685721700,923789466,5660731793,180000,2951874327,5252556519,5471948877,9805368775,2265752160,14724129269,(-4555030510),204693948,84002485,201142977,670410954]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr429,fr6,fr7,fr27,fr9,fr67,fr68,fr428,fr430,fr146],[6,228573900,307929822,809862754,4040765352,60000,6249843708,1206857862,1297439628,4432937874,2807941068,(-2822632717),68231316,50350048,7005094428,223470318]⟩,⟨[fr538,fr1,fr77,fr37,fr2,fr15,fr24,fr12,fr429,fr38,fr10,fr67,fr68,fr39,fr431,fr146],[1,38095650,51321637,98454882,186388153,911978381,216239938,10000,125875120,359870209,1419265978,(-220518225),11371886,158727232,12587512,37245053]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr15,fr12,fr429,fr6,fr7,fr9,fr10,fr67,fr68,fr434,fr146],[1,38095650,51321637,188805660,438138393,589207537,10000,377625360,201142977,719740418,719740418,412265018,(-220518225),11371886,12587512,37245053]⟩,⟨[fr538,fr1,fr77,fr15,fr87,fr12,fr45,fr38,fr8,fr10,fr67,fr68,fr39,fr435,fr436,fr146],[2,76191300,102643274,817011962,28080,20000,185564650,533366305,372748226,2083309316,(-441036450),22743772,131080351,377611320,25175024,74490106]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr429,fr6,fr7,fr27,fr9,fr67,fr68,fr428,fr437,fr146],[150,5714347500,7698245550,17327779505,153557342010,1500000,138733356630,30171446550,32435990700,110823446850,70198526700,(-32621556440),1705782900,91235462,1751273607,5586757950]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr429,fr6,fr7,fr27,fr9,fr10,fr67,fr68,fr442,fr146],[1,38095650,51321637,274512717,604181576,10000,881125840,201142977,216239938,417793423,467990178,160514778,(-220518225),11371886,12587512,37245053]⟩,⟨[fr538,fr1,fr77,fr37,fr15,fr16,fr24,fr12,fr80,fr82,fr9,fr10,fr69,fr70,fr184,fr146],[6,228573900,307929822,2326851541,11869458457,1078832293,1446357599,60000,84002485,419240780,1195121789,9014980908,1406340190,68231316,67047659,223470318]⟩,⟨[fr538,fr1,fr77,fr37,fr15,fr16,fr24,fr12,fr82,fr9,fr10,fr69,fr70,fr428,fr184,fr146],[18,685721700,923789466,7652574503,39640494651,5252556519,1818998247,180000,2265752160,2073320637,29061002364,4555030510,204693948,84002485,201142977,670410954]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr429,fr6,fr7,fr27,fr9,fr69,fr70,fr428,fr430,fr146],[6,228573900,307929822,809862754,4040765352,60000,6249843708,1206857862,1297439628,4432937874,2807941068,2822632717,68231316,50350048,7005094428,223470318]⟩,⟨[fr538,fr1,fr77,fr37,fr2,fr15,fr24,fr12,fr429,fr38,fr10,fr69,fr70,fr39,fr431,fr146],[1,38095650,51321637,98454882,186388153,911978381,216239938,10000,125875120,359870209,1419265978,220518225,11371886,158727232,12587512,37245053]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr15,fr12,fr429,fr6,fr7,fr9,fr10,fr69,fr70,fr434,fr146],[1,38095650,51321637,188805660,438138393,589207537,10000,377625360,201142977,719740418,719740418,412265018,220518225,11371886,12587512,37245053]⟩,⟨[fr538,fr1,fr77,fr2,fr15,fr24,fr12,fr45,fr38,fr10,fr69,fr70,fr39,fr435,fr436,fr146],[1,38095650,51321637,186388153,408477901,7020,10000,279170478,359870209,1041640618,220518225,11371886,158727232,188812680,12587512,37245053]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr429,fr6,fr7,fr27,fr9,fr69,fr70,fr428,fr437,fr146],[150,5714347500,7698245550,17327779505,153557342010,1500000,138733356630,30171446550,32435990700,110823446850,70198526700,32621556440,1705782900,91235462,1751273607,5586757950]⟩,⟨[fr538,fr1,fr77,fr34,fr2,fr12,fr429,fr6,fr7,fr27,fr9,fr10,fr69,fr70,fr442,fr146],[1,38095650,51321637,274512717,604181576,10000,881125840,201142977,216239938,417793423,467990178,160514778,220518225,11371886,12587512,37245053]⟩,⟨[fr542,fr101,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr81,fr83,fr84,fr85,fr86,fr308,fr245],[3,153964911,1118776704,663958258,209127719,664015258,664015258,30000,75525072,603428931,2159221254,114286950,4167472475,34115658,2823236512,54268660,111735159]⟩,⟨[fr542,fr101,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr81,fr83,fr84,fr29,fr90,fr86,fr245],[3,153964911,1118776704,663958258,209127719,664015258,664015258,30000,75525072,603428931,2159221254,114286950,4167472475,48078314,34115658,2823236512,111735159]⟩,⟨[fr542,fr101,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr81,fr29,fr90,fr86,fr122,fr227,fr245],[3,153964911,1118776704,454830539,664015258,664015258,30000,75525072,603428931,209127719,2368348973,48078314,34115658,2823236512,4167472475,(-114286950),111735159]⟩,⟨[fr542,fr101,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr81,fr29,fr90,fr86,fr235,fr236,fr245],[3,153964911,1118776704,454830539,664015258,664015258,30000,75525072,603428931,209127719,2368348973,48078314,34115658,2823236512,(-4129376825),38095650,111735159]⟩,⟨[fr542,fr101,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr81,fr29,fr90,fr86,fr240,fr241,fr245],[3,153964911,1118776704,663958258,209127719,664015258,664015258,30000,75525072,603428931,2159221254,48078314,34115658,2823236512,4053185525,114286950,111735159]⟩,⟨[fr542,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr81,fr83,fr91,fr92,fr93,fr94,fr95,fr14,fr245],[3,3503526310,664015258,664015258,30000,75525072,595263161,8165770,2142889714,114286950,225459259,1479000549,1344235963,54268660,34115658,153964911,111735159]⟩,⟨[fr542,fr1,fr2,fr3,fr4,fr13,fr5,fr6,fr45,fr38,fr115,fr100,fr116,fr117,fr330,fr113,fr544],[6,228573900,5515563459,1135717260,1135717260,60000,151050144,88207251,2237553408,1118650611,1040570643,192313256,2368348973,3186574998,307929822,68231316,223470318]⟩,⟨[fr542,fr1,fr101,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr117,fr145,fr146,fr254,fr147,fr49,fr148],[3,114286950,153964911,1118776704,3278067051,664015258,664015258,30000,75525072,603428931,1593287499,48078314,34115658,111735159,2823236512,2368348973,2159221254]⟩,⟨[fr542,fr1,fr101,fr34,fr16,fr13,fr5,fr6,fr117,fr172,fr171,fr387,fr173,fr169,fr148,fr174],[2,76191300,102643274,745851136,3349606670,20000,50350048,402285954,1062191666,22743772,142721419,74490106,6863015220,1439480836,1439480836,1328030516]⟩,⟨[fr542,fr1,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr117,fr171,fr172,fr387,fr178,fr49,fr148,fr149],[3,114286950,153964911,1704459808,3278067051,664015258,664015258,30000,75525072,1593287499,48078314,34115658,111735159,2823236512,2368348973,2159221254,603428931]⟩,⟨[fr556,fr1,fr77,fr15,fr24,fr3,fr12,fr80,fr115,fr9,fr10,fr427,fr28,fr29,fr30,fr557,fr162],[4,151339844,220459080,4019906164,1201185669,290805576,400,65695959,1130043039,202534548,5288703348,260420344,12618388,(-911461637),35040776,38944877,178536296]⟩,⟨[fr556,fr1,fr77,fr15,fr24,fr3,fr80,fr115,fr9,fr10,fr427,fr28,fr29,fr30,fr557,fr84,fr172],[4,151339844,220459080,4019906164,1201185669,290805576,65695959,1130043039,202534548,5288703348,260420344,12618388,(-911461637),35040776,38944877,400,178536296]⟩,⟨[fr556,fr1,fr77,fr15,fr24,fr3,fr12,fr115,fr9,fr10,fr427,fr28,fr29,fr30,fr428,fr557,fr162],[4,151339844,220459080,3932311552,675617997,290805576,400,604475367,728102220,4719338370,523204180,581983366,(-999056249),35040776,21898653,38944877,178536296]⟩,⟨[fr556,fr1,fr77,fr15,fr24,fr3,fr115,fr9,fr10,fr427,fr28,fr29,fr30,fr428,fr557,fr84,fr172],[4,151339844,220459080,3932311552,675617997,290805576,604475367,728102220,4719338370,523204180,581983366,(-999056249),35040776,21898653,38944877,400,178536296]⟩]
private theorem frk19:FQ.allOk 16 frc19=true:=by decide +kernel
@[reducible] private noncomputable def frc20:List FQ.C:=[⟨[fr556,fr1,fr77,fr34,fr2,fr3,fr12,fr429,fr6,fr7,fr27,fr9,fr29,fr30,fr428,fr430,fr162],[12,454019532,661377240,1868648408,7665023412,872416728,1200,12800192508,467338524,2885361672,8838535380,6024586752,(-5810722469),105122328,104640836,14369805048,535608888]⟩,⟨[fr556,fr1,fr77,fr34,fr2,fr3,fr429,fr6,fr7,fr27,fr9,fr29,fr30,fr428,fr430,fr84,fr172],[12,454019532,661377240,1868648408,7665023412,872416728,12800192508,467338524,2885361672,8838535380,6024586752,(-5810722469),105122328,104640836,14369805048,1200,535608888]⟩,⟨[fr556,fr1,fr77,fr37,fr2,fr15,fr3,fr12,fr429,fr38,fr9,fr10,fr29,fr30,fr39,fr431,fr162],[4,151339844,220459080,1308074450,655237704,5587283212,290805576,400,523204180,565514748,961787224,5836343376,(-913825129),35040776,409735240,52320418,178536296]⟩,⟨[fr556,fr1,fr77,fr37,fr2,fr15,fr3,fr429,fr38,fr9,fr10,fr29,fr30,fr39,fr431,fr84,fr172],[4,151339844,220459080,1308074450,655237704,5587283212,290805576,523204180,565514748,961787224,5836343376,(-913825129),35040776,409735240,52320418,400,178536296]⟩,⟨[fr556,fr1,fr77,fr37,fr2,fr24,fr3,fr12,fr429,fr38,fr10,fr28,fr29,fr30,fr39,fr162,fr560],[4,151339844,220459080,868851654,655237704,961787224,290805576,400,523204180,1527301972,4004488994,1831854382,(-913825129),35040776,1371522464,178536296,52320418]⟩,⟨[fr556,fr1,fr77,fr2,fr15,fr24,fr3,fr12,fr429,fr38,fr10,fr29,fr30,fr39,fr162,fr561,fr562],[4,151339844,220459080,655237704,524483684,2008195584,290805576,400,523204180,1527301972,3743526656,(-913825129),35040776,1371522464,178536296,438519044,52320418]⟩,⟨[fr556,fr1,fr77,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr29,fr30,fr39,fr434,fr162,fr561,fr563],[4,151339844,220459080,1178441884,524483684,2531399764,290805576,400,1527301972,3743526656,(-913825129),35040776,1371522464,26160209,178536296,569320089,26160209]⟩,⟨[fr556,fr1,fr77,fr2,fr15,fr24,fr3,fr12,fr429,fr38,fr10,fr29,fr30,fr39,fr162,fr561,fr564],[12,454019532,661377240,1965713112,1573451052,6024586752,872416728,1200,1046408360,4581905916,11230579968,(-2741475387),105122328,4114567392,535608888,792352952,26160209]⟩,⟨[fr556,fr1,fr77,fr37,fr2,fr15,fr24,fr3,fr12,fr429,fr38,fr10,fr29,fr30,fr39,fr162,fr565],[24,908039064,1322754480,508110816,3931426224,7332535544,12049173504,1744833456,2400,1046408360,9163811832,24553976656,(-5482950774),210244656,8229134784,1071217776,26160209]⟩,⟨[fr556,fr1,fr77,fr37,fr2,fr3,fr12,fr38,fr9,fr10,fr28,fr29,fr30,fr39,fr162,fr566,fr560],[4,151339844,220459080,868851654,1178441884,290805576,400,565514748,961787224,3042701770,2793641606,(-913825129),35040776,409735240,178536296,523204180,52320418]⟩,⟨[fr556,fr1,fr77,fr2,fr15,fr3,fr12,fr6,fr7,fr9,fr10,fr28,fr29,fr30,fr162,fr566,fr567],[4,151339844,220459080,3271258604,1401521772,290805576,400,155779508,3054603944,3054603944,1127441756,523268180,(-913825129),35040776,178536296,1569612540,52320418]⟩,⟨[fr556,fr1,fr77,fr37,fr2,fr15,fr3,fr12,fr6,fr7,fr9,fr10,fr29,fr30,fr434,fr162,fr563],[4,151339844,220459080,1962079675,1178441884,5587283212,290805576,400,155779508,2008195584,2531399764,3743526656,(-913825129),35040776,26160209,178536296,26160209]⟩,⟨[fr556,fr1,fr77,fr37,fr2,fr15,fr3,fr12,fr6,fr7,fr9,fr10,fr29,fr30,fr162,fr566,fr564],[12,454019532,661377240,5232233800,3012121472,13622624556,872416728,1200,467338524,2885361672,6024586752,11230579968,(-2741475387),105122328,535608888,1046408360,26160209]⟩,⟨[fr556,fr1,fr77,fr37,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr29,fr30,fr39,fr162,fr566,fr565],[24,908039064,1322754480,508110816,4977834584,7332535544,12049173504,1744833456,2400,9163811832,24553976656,(-5482950774),210244656,8229134784,1071217776,1046408360,26160209]⟩,⟨[fr556,fr1,fr77,fr34,fr2,fr15,fr3,fr429,fr6,fr7,fr9,fr10,fr29,fr30,fr434,fr84,fr172],[4,151339844,220459080,784742270,1701646064,2448058132,290805576,1569612540,155779508,3054603944,3054603944,1650709936,(-913825129),35040776,52320418,400,178536296]⟩,⟨[fr556,fr1,fr77,fr15,fr87,fr3,fr12,fr38,fr8,fr9,fr10,fr29,fr30,fr39,fr435,fr436,fr162],[4,151339844,220459080,2707323264,128000,290805576,400,631659510,655109704,568087610,4266858836,(-913825129),35040776,475880002,784742270,52320418,178536296]⟩,⟨[fr556,fr1,fr77,fr15,fr87,fr3,fr38,fr8,fr9,fr10,fr29,fr30,fr39,fr435,fr436,fr84,fr172],[4,151339844,220459080,2707323264,128000,290805576,631659510,655109704,568087610,4266858836,(-913825129),35040776,475880002,784742270,52320418,400,178536296]⟩,⟨[fr556,fr1,fr77,fr37,fr2,fr15,fr24,fr3,fr12,fr429,fr38,fr10,fr29,fr30,fr39,fr162,fr560],[4,151339844,220459080,2700706036,655237704,3663708764,961787224,290805576,400,523204180,1527301972,5836343376,(-913825129),35040776,1371522464,178536296,52320418]⟩,⟨[fr556,fr1,fr77,fr2,fr15,fr24,fr3,fr12,fr429,fr38,fr8,fr10,fr29,fr30,fr39,fr162,fr562],[4,151339844,220459080,216718660,524483684,1569676540,290805576,400,523204180,1308042450,438519044,3743526656,(-913825129),35040776,1152262942,178536296,52320418]⟩,⟨[fr556,fr1,fr77,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr28,fr29,fr30,fr39,fr437,fr162,fr563],[44,1664738284,2425049880,8777227284,6522268432,22090151424,3198861336,4400,16800321692,41555267170,3809159486,(-10052076419),385448536,15086747104,156961254,1963899256,418563344]⟩,⟨[fr556,fr1,fr77,fr2,fr15,fr24,fr3,fr12,fr429,fr38,fr8,fr10,fr29,fr30,fr39,fr162,fr564],[12,454019532,661377240,1173360160,1573451052,5232233800,872416728,1200,1046408360,4185729440,792352952,11230579968,(-2741475387),105122328,3718390916,535608888,26160209]⟩,⟨[fr556,fr1,fr77,fr2,fr15,fr24,fr3,fr12,fr429,fr38,fr10,fr28,fr29,fr30,fr39,fr162,fr565],[24,908039064,1322754480,3931426224,6316313912,12049173504,1744833456,2400,1046408360,9163811832,24045865840,508110816,(-5482950774),210244656,8229134784,1071217776,26160209]⟩,⟨[fr556,fr1,fr77,fr34,fr2,fr3,fr429,fr6,fr7,fr27,fr9,fr29,fr30,fr428,fr437,fr84,fr172],[100,3783496100,5511477000,13576263810,99799707720,7270139400,94693433360,3894487700,24044680600,73654461500,50204889600,(-22477205905),876019400,73684464,1197483754,10000,4463407400]⟩,⟨[fr556,fr1,fr77,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr28,fr29,fr30,fr39,fr442,fr162,fr563],[20,756699220,1102295400,3276188520,3606781690,10040977920,1454027880,2000,7636509860,19209814915,2123839265,(-4569125645),175203880,6857612320,78480627,892681480,183121463]⟩,⟨[fr556,fr1,fr77,fr34,fr2,fr3,fr429,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr442,fr84,fr172],[4,151339844,220459080,1139983682,2392813012,290805576,3662429260,155779508,961787224,1737575308,2008195584,604301576,(-913825129),35040776,52320418,400,178536296]⟩,⟨[fr556,fr1,fr77,fr15,fr24,fr3,fr12,fr80,fr115,fr9,fr10,fr427,fr28,fr67,fr68,fr557,fr146],[4,151339844,220459080,4019906164,1201185669,290805576,400,65695959,1130043039,202534548,5288703348,260420344,12618388,(-911461637),35040776,38944877,178536296]⟩,⟨[fr556,fr1,fr77,fr15,fr24,fr3,fr12,fr115,fr9,fr10,fr427,fr28,fr67,fr68,fr428,fr557,fr146],[4,151339844,220459080,3932311552,675617997,290805576,400,604475367,728102220,4719338370,523204180,581983366,(-999056249),35040776,21898653,38944877,178536296]⟩,⟨[fr556,fr1,fr77,fr34,fr2,fr3,fr12,fr429,fr6,fr7,fr27,fr9,fr67,fr68,fr428,fr430,fr146],[12,454019532,661377240,1868648408,7665023412,872416728,1200,12800192508,467338524,2885361672,8838535380,6024586752,(-5810722469),105122328,104640836,14369805048,535608888]⟩,⟨[fr556,fr1,fr77,fr37,fr2,fr15,fr3,fr12,fr429,fr38,fr9,fr10,fr67,fr68,fr39,fr431,fr146],[4,151339844,220459080,1308074450,655237704,5587283212,290805576,400,523204180,565514748,961787224,5836343376,(-913825129),35040776,409735240,52320418,178536296]⟩,⟨[fr556,fr1,fr77,fr34,fr2,fr15,fr3,fr12,fr429,fr6,fr7,fr9,fr10,fr67,fr68,fr434,fr146],[4,151339844,220459080,784742270,1701646064,2448058132,290805576,400,1569612540,155779508,3054603944,3054603944,1650709936,(-913825129),35040776,52320418,178536296]⟩,⟨[fr556,fr1,fr77,fr15,fr87,fr3,fr12,fr45,fr38,fr8,fr10,fr67,fr68,fr39,fr435,fr436,fr146],[4,151339844,220459080,1571148044,128000,290805576,400,568087610,1199747120,655109704,4266858836,(-913825129),35040776,1043967612,784742270,52320418,178536296]⟩,⟨[fr556,fr1,fr77,fr34,fr2,fr3,fr12,fr429,fr6,fr7,fr27,fr9,fr67,fr68,fr428,fr437,fr146],[100,3783496100,5511477000,13576263810,99799707720,7270139400,10000,94693433360,3894487700,24044680600,73654461500,50204889600,(-22477205905),876019400,73684464,1197483754,4463407400]⟩]
private theorem frk20:FQ.allOk 16 frc20=true:=by decide +kernel
@[reducible] private noncomputable def frc21:List FQ.C:=[⟨[fr556,fr1,fr77,fr34,fr2,fr3,fr12,fr429,fr6,fr7,fr27,fr9,fr10,fr67,fr68,fr442,fr146],[4,151339844,220459080,1139983682,2392813012,290805576,400,3662429260,155779508,961787224,1737575308,2008195584,604301576,(-913825129),35040776,52320418,178536296]⟩,⟨[fr556,fr1,fr77,fr37,fr15,fr24,fr87,fr3,fr12,fr80,fr115,fr9,fr10,fr69,fr70,fr557,fr146],[4,151339844,220459080,533459076,5086824316,680344981,260420344,290805576,400,65695959,1130043039,202534548,5822162424,911461637,35040776,38944877,178536296]⟩,⟨[fr556,fr1,fr77,fr37,fr15,fr24,fr87,fr3,fr12,fr82,fr115,fr10,fr69,fr70,fr428,fr557,fr146],[4,151339844,220459080,900289506,6218292044,357311857,37802700,290805576,400,485401480,604475367,6347730096,999056249,35040776,21898653,38944877,178536296]⟩,⟨[fr556,fr1,fr77,fr34,fr2,fr3,fr12,fr429,fr6,fr7,fr27,fr9,fr69,fr70,fr428,fr430,fr146],[12,454019532,661377240,1868648408,7665023412,872416728,1200,12800192508,467338524,2885361672,8838535380,6024586752,5810722469,105122328,104640836,14369805048,535608888]⟩,⟨[fr556,fr1,fr77,fr37,fr2,fr15,fr3,fr12,fr429,fr38,fr9,fr10,fr69,fr70,fr39,fr431,fr146],[4,151339844,220459080,1308074450,655237704,5587283212,290805576,400,523204180,565514748,961787224,5836343376,913825129,35040776,409735240,52320418,178536296]⟩,⟨[fr556,fr1,fr77,fr34,fr2,fr15,fr3,fr12,fr429,fr6,fr7,fr9,fr10,fr69,fr70,fr434,fr146],[4,151339844,220459080,784742270,1701646064,2448058132,290805576,400,1569612540,155779508,3054603944,3054603944,1650709936,913825129,35040776,52320418,178536296]⟩,⟨[fr556,fr1,fr77,fr2,fr15,fr24,fr3,fr12,fr45,fr38,fr10,fr69,fr70,fr39,fr435,fr436,fr146],[4,151339844,220459080,655237704,1570892044,64000,290805576,400,1223325314,1527301972,4266730836,913825129,35040776,1371522464,784806270,52320418,178536296]⟩,⟨[fr556,fr1,fr77,fr34,fr2,fr3,fr12,fr429,fr6,fr7,fr27,fr9,fr69,fr70,fr428,fr437,fr146],[100,3783496100,5511477000,13576263810,99799707720,7270139400,10000,94693433360,3894487700,24044680600,73654461500,50204889600,22477205905,876019400,73684464,1197483754,4463407400]⟩,⟨[fr556,fr1,fr77,fr34,fr2,fr3,fr12,fr429,fr6,fr7,fr27,fr9,fr10,fr69,fr70,fr442,fr146],[4,151339844,220459080,1139983682,2392813012,290805576,400,3662429260,155779508,961787224,1737575308,2008195584,604301576,913825129,35040776,52320418,178536296]⟩,⟨[fr568,fr101,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr81,fr71,fr83,fr84,fr91,fr85,fr86,fr543],[1,55114770,1993196951,213351429,72701395,1,100,26160209,38944877,89371415,674279571,37834961,998037665,1437919559,8760194,763650987,44634074]⟩,⟨[fr568,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr83,fr84,fr91,fr85,fr86,fr308,fr245],[4,220459080,2385266336,3835076324,1189845008,899039432,400,104640836,2743044928,155779508,151339844,5790229516,3366411900,35040776,3953643376,46223561,178536296]⟩,⟨[fr568,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr83,fr84,fr91,fr29,fr90,fr86,fr245],[4,220459080,2385266336,3835076324,1189845008,899039432,400,104640836,2743044928,155779508,151339844,5790229516,3366411900,58898767,35040776,3953643376,178536296]⟩,⟨[fr568,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr91,fr29,fr90,fr86,fr122,fr227,fr245],[4,220459080,2385266336,3835076324,1189845008,899039432,400,104640836,2743044928,155779508,3366411900,58898767,35040776,3953643376,5790229516,(-151339844),178536296]⟩,⟨[fr568,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr91,fr29,fr90,fr86,fr235,fr236,fr245],[12,661377240,7155799008,11505228972,3569535024,2697118296,1200,313922508,8229134784,467338524,10099235700,176696301,105122328,11860930128,(-17219348704),151339844,535608888]⟩,⟨[fr568,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr91,fr29,fr90,fr86,fr240,fr241,fr245],[4,220459080,2385266336,3835076324,1189845008,899039432,400,104640836,2743044928,155779508,3366411900,58898767,35040776,3953643376,5638889672,151339844,178536296]⟩,⟨[fr568,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr83,fr84,fr91,fr92,fr94,fr95,fr14,fr245],[4,2385266336,7788719700,1189845008,899039432,400,104640836,2743044928,155779508,151339844,1836586140,3366411900,3953643376,46223561,35040776,220459080,178536296]⟩,⟨[fr568,fr1,fr37,fr2,fr24,fr3,fr4,fr13,fr5,fr6,fr115,fr91,fr100,fr117,fr330,fr113,fr544],[2,75669922,1192633168,3130708864,1213170702,536023737,390620949,200,52320418,77889754,763650986,1683205950,58898767,1134198540,110229540,17520388,89268148]⟩,⟨[fr568,fr1,fr101,fr2,fr3,fr4,fr13,fr5,fr6,fr117,fr145,fr146,fr254,fr147,fr148,fr456,fr49],[4,151339844,220459080,4422307800,1189845008,899039432,400,104640836,155779508,2268397080,58898767,35040776,178536296,9705321612,3054603944,5751678236,3366411900]⟩,⟨[fr568,fr1,fr101,fr15,fr3,fr4,fr13,fr5,fr6,fr91,fr117,fr145,fr146,fr254,fr148,fr160,fr457],[8,302679688,440918160,83315966484,16507319428,15925708276,800,209281672,311559016,33538272636,4536794160,(-3414109819),70081552,357072592,6109207888,22034916164,42382888236]⟩,⟨[fr568,fr1,fr101,fr37,fr2,fr3,fr13,fr5,fr6,fr91,fr117,fr145,fr146,fr254,fr148,fr160,fr458],[4,151339844,220459080,1843712552,14081995724,290805576,400,104640836,155779508,6962569628,2268397080,283658625,35040776,178536296,3054603944,3054603944,2697118296]⟩,⟨[fr568,fr1,fr101,fr15,fr3,fr4,fr13,fr5,fr91,fr117,fr171,fr172,fr387,fr178,fr148,fr576,fr577],[8,302679688,440918160,83315966484,16507319428,15925708276,800,209281672,33538272636,4536794160,(-3414109819),70081552,357072592,22034916164,5486089856,311559016,42382888236]⟩,⟨[fr568,fr1,fr101,fr37,fr2,fr3,fr13,fr5,fr91,fr117,fr171,fr172,fr387,fr178,fr148,fr576,fr578],[4,151339844,220459080,1843712552,14081995724,290805576,400,104640836,6962569628,2268397080,283658625,35040776,178536296,3054603944,2743044928,155779508,2697118296]⟩]
private theorem frk21:FQ.allOk 16 frc21=true:=by decide +kernel
@[reducible] private noncomputable def frc22:List FQ.C:=[⟨[fr76,fr1,fr34,fr2,fr15,fr87,fr3,fr4,fr5,fr6,fr82,fr84,fr100,fr13,fr101,fr102,fr103,fr104],[10,4655780,35426410,49389992,21644914,32404558,24771810,20146320,2525880,17344310,23184070,58539446,21478726,5218110,3340160,13897157,2416160,13897157]⟩,⟨[fr76,fr1,fr34,fr2,fr15,fr87,fr3,fr4,fr5,fr6,fr82,fr84,fr100,fr107,fr108,fr14,fr109,fr104],[10,4655780,35426410,49389992,21644914,32404558,24771810,20146320,2525880,17344310,23184070,58539446,21478726,13897157,5218110,3340160,2416160,13897157]⟩,⟨[fr76,fr1,fr34,fr2,fr15,fr87,fr3,fr4,fr5,fr6,fr82,fr84,fr100,fr111,fr108,fr112,fr113,fr104],[10,4655780,35426410,49389992,21644914,32404558,24771810,20146320,2525880,17344310,23184070,58539446,21478726,13897157,5218110,3340160,2416160,13897157]⟩,⟨[fr76,fr34,fr2,fr15,fr87,fr3,fr4,fr5,fr6,fr82,fr83,fr100,fr101,fr120,fr121,fr122,fr123,fr104],[10,35426410,49389992,21644914,32404558,24771810,20146320,2525880,17344310,23184070,4655780,21478726,1909593,5218110,1430567,63195226,2416160,13897157]⟩,⟨[fr242,fr1,fr77,fr78,fr37,fr15,fr16,fr24,fr244,fr12,fr251,fr9,fr10,fr252,fr29,fr98,fr253,fr254],[36,540000000720,1728881748,1325909016,15227997240,34788861168,5507338244,10348123776,446762268,540000000000,416829524,11181782824,50773121872,2841790804,(-10626864971),215173368,484992256,937145268]⟩,⟨[fr242,fr1,fr77,fr78,fr37,fr15,fr16,fr24,fr244,fr251,fr9,fr10,fr252,fr29,fr98,fr253,fr84,fr245],[36,540000000720,1728881748,1325909016,15227997240,34788861168,5507338244,10348123776,446762268,416829524,11181782824,50773121872,2841790804,(-10626864971),215173368,484992256,540000000000,937145268]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr45,fr38,fr66,fr27,fr29,fr98,fr39,fr256,fr49,fr254],[12,180000000240,576293916,441969672,5758983800,148920756,180000000000,13463883144,3059017536,5136795888,100202420,7704898084,(-6015756107),71724456,4631700432,13463883144,23837864072,312381756]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr255,fr45,fr38,fr66,fr27,fr29,fr98,fr39,fr256,fr49,fr84,fr245],[12,180000000240,576293916,441969672,5758983800,148920756,13463883144,3059017536,5136795888,100202420,7704898084,(-6015756107),71724456,4631700432,13463883144,23837864072,180000000000,312381756]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr66,fr29,fr98,fr256,fr158,fr257,fr148,fr258,fr259,fr254],[12,180000000240,576293916,441969672,5758985060,148920756,180000000000,505095456,100202420,(-6015756107),71724456,13463883144,31542762156,13463883144,10273591776,16522899420,29986783824,312381756]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr6,fr66,fr29,fr98,fr256,fr158,fr257,fr148,fr258,fr259,fr84,fr245],[12,180000000240,576293916,441969672,5758985060,148920756,505095456,100202420,(-6015756107),71724456,13463883144,31542762156,13463883144,10273591776,16522899420,29986783824,180000000000,312381756]⟩,⟨[fr242,fr1,fr77,fr78,fr37,fr2,fr24,fr244,fr12,fr255,fr38,fr9,fr10,fr29,fr98,fr39,fr260,fr254],[4,60000000080,192097972,147323224,501012036,1005586952,751518634,49640252,60000000000,501012100,1243706578,268153878,5489985248,(-1050265807),23908152,273722066,50101210,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr37,fr2,fr24,fr244,fr255,fr38,fr9,fr10,fr29,fr98,fr39,fr260,fr84,fr245],[4,60000000080,192097972,147323224,501012036,1005586952,751518634,49640252,501012100,1243706578,268153878,5489985248,(-1050265807),23908152,273722066,50101210,60000000000,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr244,fr12,fr255,fr6,fr45,fr38,fr8,fr27,fr10,fr29,fr98,fr261,fr49,fr254],[4,60000000080,192097972,147323224,49640252,60000000000,1503036300,837688497,264592030,132296015,2759128882,751517730,1481888448,(-1050265807),23908152,50101210,6798959426,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr244,fr255,fr6,fr45,fr38,fr8,fr27,fr10,fr29,fr98,fr261,fr49,fr84,fr245],[4,60000000080,192097972,147323224,49640252,1503036300,837688497,264592030,132296015,2759128882,751517730,1481888448,(-1050265807),23908152,50101210,6798959426,60000000000,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr29,fr98,fr261,fr158,fr257,fr148,fr258,fr259,fr262,fr254],[4,60000000080,192097972,147323224,4992535900,49640252,60000000000,969984512,(-1050265807),23908152,50101210,10514254052,1503036300,3023720912,5257127090,7511681960,1481888448,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr6,fr29,fr98,fr261,fr158,fr257,fr148,fr258,fr259,fr262,fr84,fr245],[4,60000000080,192097972,147323224,4992535900,49640252,969984512,(-1050265807),23908152,50101210,10514254052,1503036300,3023720912,5257127090,7511681960,1481888448,60000000000,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr244,fr12,fr255,fr6,fr45,fr38,fr8,fr29,fr98,fr267,fr49,fr254,fr268,fr269],[600,9000000012000,28814695800,22098483600,7446037800,9000000000000,287412948190,141619927525,344071825130,3877749275,445802638250,(-154929071290),3586222800,6731941572,1577138107800,15619087800,522159952,243309978290]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr255,fr38,fr29,fr98,fr39,fr49,fr254,fr268,fr270,fr271],[12,180000000240,576293916,441969672,16021887320,3710084760,148920756,180000000000,8261450340,4535581368,(-2649785321),71724456,1625627832,31542762156,312381756,100202420,13463883144,9764486640]⟩,⟨[fr242,fr1,fr77,fr78,fr244,fr12,fr255,fr38,fr27,fr29,fr98,fr39,fr267,fr49,fr254,fr272,fr48,fr273],[116,1740000002320,5570841188,4272373496,1439567308,1740000000000,211202061020,43843953224,143303689260,(-48763701103),693336408,15714402376,3283534360,161609678248,3019690308,124978594808,3661198540,51480687780]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr255,fr38,fr29,fr98,fr39,fr267,fr49,fr254,fr272,fr274],[4,60000000080,192097972,147323224,5257127090,234670720,49640252,60000000000,4757865180,1511860456,(-1050265807),23908152,541875944,50101210,10514254052,104127252,522159952,749768380]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr6,fr38,fr8,fr27,fr29,fr98,fr267,fr49,fr254,fr60],[4,60000000080,192097972,147323224,2198172766,49640252,60000000000,4008096800,468972412,501012100,2021696712,1037257612,(-1180805795),23908152,50101210,9476996440,104127252,522159952]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr255,fr6,fr38,fr8,fr66,fr27,fr29,fr98,fr267,fr49,fr84,fr245],[300,4500000006000,14407347900,11049241800,189796095158,3723018900,269277662880,23424331980,43058586996,143794854120,261079976,62651682292,(-77464535645),1793111400,3365970786,725917371608,4500000000000,7809543900]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr66,fr29,fr98,fr267,fr158,fr257,fr148,fr258,fr259,fr254],[300,4500000006000,14407347900,11049241800,350420834708,3723018900,4500000000000,66482918976,261079976,(-77464535645),1793111400,3365970786,788569053900,269277662880,229912028112,396242631570,682350179880,7809543900]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr6,fr66,fr29,fr98,fr267,fr158,fr257,fr148,fr258,fr259,fr84,fr245],[300,4500000006000,14407347900,11049241800,350420834708,3723018900,66482918976,261079976,(-77464535645),1793111400,3365970786,788569053900,269277662880,229912028112,396242631570,682350179880,4500000000000,7809543900]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr6,fr38,fr8,fr27,fr10,fr29,fr98,fr275,fr49,fr254],[4,60000000080,192097972,147323224,1739456370,49640252,60000000000,3507084700,468972412,501012100,2021696712,1016109760,479864248,(-1050265807),23908152,50101210,8538415796,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr255,fr6,fr38,fr8,fr27,fr10,fr29,fr98,fr275,fr49,fr84,fr245],[4,60000000080,192097972,147323224,1739456370,49640252,3507084700,468972412,501012100,2021696712,1016109760,479864248,(-1050265807),23908152,50101210,8538415796,60000000000,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr29,fr98,fr275,fr158,fr257,fr148,fr258,fr259,fr262,fr254],[4,60000000080,192097972,147323224,4992535900,49640252,60000000000,969984512,(-1050265807),23908152,50101210,10514254052,3507084700,3023720912,5257127090,9515730360,479864248,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr6,fr29,fr98,fr275,fr158,fr257,fr148,fr258,fr259,fr262,fr84,fr245],[4,60000000080,192097972,147323224,4992535900,49640252,969984512,(-1050265807),23908152,50101210,10514254052,3507084700,3023720912,5257127090,9515730360,479864248,60000000000,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr37,fr15,fr16,fr24,fr244,fr12,fr251,fr9,fr10,fr252,fr67,fr223,fr253,fr245],[36,540000000720,1728881748,1325909016,15227997240,34788861168,5507338244,10348123776,446762268,540000000000,416829524,11181782824,50773121872,2841790804,(-10626864971),215173368,484992256,937145268]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr45,fr38,fr66,fr27,fr67,fr223,fr39,fr256,fr49,fr245],[12,180000000240,576293916,441969672,5758983800,148920756,180000000000,13463883144,3059017536,5136795888,100202420,7704898084,(-6015756107),71724456,4631700432,13463883144,23837864072,312381756]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr66,fr67,fr223,fr256,fr158,fr257,fr148,fr258,fr259,fr245],[12,180000000240,576293916,441969672,5758985060,148920756,180000000000,505095456,100202420,(-6015756107),71724456,13463883144,31542762156,13463883144,10273591776,16522899420,29986783824,312381756]⟩,⟨[fr242,fr1,fr77,fr78,fr37,fr2,fr24,fr244,fr12,fr255,fr38,fr9,fr10,fr67,fr223,fr39,fr260,fr245],[4,60000000080,192097972,147323224,501012036,1005586952,751518634,49640252,60000000000,501012100,1243706578,268153878,5489985248,(-1050265807),23908152,273722066,50101210,104127252]⟩]
private theorem frk22:FQ.allOk 17 frc22=true:=by decide +kernel
@[reducible] private noncomputable def frc23:List FQ.C:=[⟨[fr242,fr1,fr77,fr78,fr244,fr12,fr255,fr6,fr45,fr38,fr8,fr27,fr10,fr67,fr223,fr261,fr49,fr245],[4,60000000080,192097972,147323224,49640252,60000000000,1503036300,837688497,264592030,132296015,2759128882,751517730,1481888448,(-1050265807),23908152,50101210,6798959426,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr67,fr223,fr261,fr158,fr257,fr148,fr258,fr259,fr262,fr245],[4,60000000080,192097972,147323224,4992535900,49640252,60000000000,969984512,(-1050265807),23908152,50101210,10514254052,1503036300,3023720912,5257127090,7511681960,1481888448,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr6,fr38,fr8,fr66,fr27,fr67,fr223,fr267,fr49,fr245],[300,4500000006000,14407347900,11049241800,189796095158,3723018900,4500000000000,269277662880,23424331980,43058586996,143794854120,261079976,62651682292,(-77464535645),1793111400,3365970786,725917371608,7809543900]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr66,fr67,fr223,fr267,fr158,fr257,fr148,fr258,fr259,fr245],[300,4500000006000,14407347900,11049241800,350420834708,3723018900,4500000000000,66482918976,261079976,(-77464535645),1793111400,3365970786,788569053900,269277662880,229912028112,396242631570,682350179880,7809543900]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr6,fr38,fr8,fr27,fr10,fr67,fr223,fr275,fr49,fr245],[4,60000000080,192097972,147323224,1739456370,49640252,60000000000,3507084700,468972412,501012100,2021696712,1016109760,479864248,(-1050265807),23908152,50101210,8538415796,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr67,fr223,fr275,fr158,fr257,fr148,fr258,fr259,fr262,fr245],[4,60000000080,192097972,147323224,4992535900,49640252,60000000000,969984512,(-1050265807),23908152,50101210,10514254052,3507084700,3023720912,5257127090,9515730360,479864248,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr37,fr15,fr16,fr24,fr244,fr12,fr251,fr9,fr10,fr252,fr69,fr90,fr253,fr245],[36,540000000720,1728881748,1325909016,15227997240,34788861168,5507338244,10348123776,446762268,540000000000,416829524,11181782824,50773121872,2841790804,10626864971,215173368,484992256,937145268]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr45,fr38,fr66,fr27,fr69,fr90,fr39,fr256,fr49,fr245],[12,180000000240,576293916,441969672,5758983800,148920756,180000000000,13463883144,3059017536,5136795888,100202420,7704898084,6015756107,71724456,4631700432,13463883144,23837864072,312381756]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr66,fr69,fr90,fr256,fr158,fr257,fr148,fr258,fr259,fr245],[12,180000000240,576293916,441969672,5758985060,148920756,180000000000,505095456,100202420,6015756107,71724456,13463883144,31542762156,13463883144,10273591776,16522899420,29986783824,312381756]⟩,⟨[fr242,fr1,fr77,fr78,fr37,fr2,fr24,fr244,fr12,fr255,fr38,fr9,fr10,fr69,fr90,fr39,fr260,fr245],[4,60000000080,192097972,147323224,501012036,1005586952,751518634,49640252,60000000000,501012100,1243706578,268153878,5489985248,1050265807,23908152,273722066,50101210,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr244,fr12,fr255,fr6,fr45,fr38,fr8,fr27,fr10,fr69,fr90,fr261,fr49,fr245],[4,60000000080,192097972,147323224,49640252,60000000000,1503036300,837688497,264592030,132296015,2759128882,751517730,1481888448,1050265807,23908152,50101210,6798959426,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr69,fr90,fr261,fr158,fr257,fr148,fr258,fr259,fr262,fr245],[4,60000000080,192097972,147323224,4992535900,49640252,60000000000,969984512,1050265807,23908152,50101210,10514254052,1503036300,3023720912,5257127090,7511681960,1481888448,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr6,fr38,fr8,fr66,fr27,fr69,fr90,fr267,fr49,fr245],[300,4500000006000,14407347900,11049241800,189796095158,3723018900,4500000000000,269277662880,23424331980,43058586996,143794854120,261079976,62651682292,77464535645,1793111400,3365970786,725917371608,7809543900]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr66,fr69,fr90,fr267,fr158,fr257,fr148,fr258,fr259,fr245],[300,4500000006000,14407347900,11049241800,350420834708,3723018900,4500000000000,66482918976,261079976,77464535645,1793111400,3365970786,788569053900,269277662880,229912028112,396242631570,682350179880,7809543900]⟩,⟨[fr242,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr6,fr38,fr8,fr27,fr10,fr69,fr90,fr275,fr49,fr245],[4,60000000080,192097972,147323224,1739456370,49640252,60000000000,3507084700,468972412,501012100,2021696712,1016109760,479864248,1050265807,23908152,50101210,8538415796,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr69,fr90,fr275,fr158,fr257,fr148,fr258,fr259,fr262,fr245],[4,60000000080,192097972,147323224,4992535900,49640252,60000000000,969984512,1050265807,23908152,50101210,10514254052,3507084700,3023720912,5257127090,9515730360,479864248,104127252]⟩,⟨[fr242,fr1,fr77,fr34,fr2,fr3,fr4,fr12,fr6,fr251,fr74,fr283,fr101,fr254,fr49,fr148,fr289,fr265],[1,15000000020,48024493,1351857680,113503171,286434876,298844939,15000000000,242496128,25050605,440151046,5977038,36830806,26031813,1433183757,755930228,1984297309,1004673957]⟩,⟨[fr242,fr1,fr77,fr34,fr2,fr3,fr4,fr12,fr6,fr74,fr283,fr101,fr254,fr49,fr148,fr289,fr265,fr261],[2,30000000040,96048986,2628563545,1028625702,472667332,497487458,30000000000,484992256,880302092,11954076,73661612,52063626,3267177194,1511860456,4770213978,2009347914,25050605]⟩,⟨[fr242,fr1,fr77,fr34,fr2,fr3,fr4,fr12,fr6,fr74,fr283,fr101,fr254,fr49,fr148,fr289,fr265,fr267],[12,180000000240,576293916,15771381270,4668717912,3337016092,3485936848,180000000000,2909953536,6158583727,71724456,441969672,312381756,17599014764,9071162736,31126344368,9551026984,150303630]⟩,⟨[fr242,fr1,fr77,fr34,fr2,fr3,fr4,fr12,fr6,fr74,fr283,fr101,fr254,fr49,fr148,fr289,fr265,fr275],[6,90000000120,288146958,7885690635,1582840806,1919014096,1993474474,90000000000,1454976768,3141918376,35862228,220984836,156190878,7797483182,4535581368,15312666134,5026019542,75151815]⟩,⟨[fr242,fr1,fr77,fr34,fr2,fr244,fr12,fr5,fr71,fr74,fr283,fr101,fr254,fr49,fr285,fr290,fr291,fr253],[36,540000000720,1728881748,29630093892,12416331288,446762268,540000000000,416829524,51454749192,2424961271,215173368,1325909016,937145268,94628286468,17513643088,29091183544,2424961280,484992256]⟩,⟨[fr302,fr101,fr303,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr83,fr84,fr91,fr306,fr86,fr308,fr309],[12,576293916,441969672,20788323488,10787729356,2334991892,2483912648,180000000000,300607260,2909953536,3251255664,180000000240,194147819956,7568126544,71724456,11555075384,620978165,312381756]⟩,⟨[fr302,fr101,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr83,fr84,fr91,fr29,fr312,fr86,fr42,fr309],[12,576293916,20788323488,10787729356,2334991892,2483912648,180000000000,300607260,2909953536,3251255664,180000000240,194147819956,7568126544,(-405804797),71724456,11555075384,441969672,312381756]⟩,⟨[fr302,fr101,fr303,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr91,fr29,fr312,fr86,fr122,fr227,fr309],[12,576293916,441969672,20788323488,10787729356,2334991892,2483912648,180000000000,300607260,2909953536,3251255664,7568126544,(-405804797),71724456,11555075384,194147819956,(-180000000240),312381756]⟩,⟨[fr302,fr101,fr303,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr91,fr29,fr312,fr86,fr235,fr236,fr309],[12,576293916,441969672,20788323488,10787729356,2334991892,2483912648,180000000000,300607260,2909953536,3251255664,7568126544,(-405804797),71724456,11555075384,(-134147819876),60000000080,312381756]⟩,⟨[fr302,fr101,fr303,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr91,fr29,fr312,fr86,fr240,fr241,fr309],[12,576293916,441969672,20788323488,10787729356,2334991892,2483912648,180000000000,300607260,2909953536,3251255664,7568126544,(-405804797),71724456,11555075384,14147819716,180000000240,312381756]⟩,⟨[fr302,fr303,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr83,fr84,fr91,fr94,fr316,fr14,fr309,fr86],[12,441969672,20788323488,10787729356,2334991892,2483912648,180000000000,300607260,2909953536,3251255664,180000000240,194147819956,7568126544,620978165,71724456,576293916,312381756,11555075384]⟩,⟨[fr302,fr1,fr15,fr3,fr4,fr13,fr5,fr65,fr38,fr91,fr319,fr117,fr325,fr327,fr344,fr328,fr350,fr351],[2,30000000040,13382158769,3148394057,3173214183,30000000000,50101210,541875944,484992256,5946429063,(-3029765273),1493721842,96048986,73661612,11954076,52063626,4685074639,8277686225]⟩,⟨[fr302,fr1,fr37,fr2,fr244,fr13,fr5,fr38,fr319,fr117,fr325,fr327,fr344,fr328,fr350,fr352,fr49,fr39],[1,15000000020,1386607440,1774196680,12410063,15000000000,25050605,377965114,71724455,746860921,48024493,36830806,5977038,26031813,755930228,620978162,2628563513,135468986]⟩,⟨[fr302,fr1,fr37,fr2,fr244,fr13,fr5,fr65,fr319,fr117,fr325,fr327,fr344,fr328,fr350,fr352,fr49,fr355],[1,15000000020,1386607440,1774196680,12410063,15000000000,25050605,755930228,71724455,746860921,48024493,36830806,5977038,26031813,755930228,620978162,2628563513,242496128]⟩,⟨[fr302,fr1,fr2,fr244,fr13,fr5,fr6,fr91,fr319,fr117,fr325,fr327,fr344,fr328,fr350,fr158,fr148,fr361],[1,15000000020,3160804120,12410063,15000000000,25050605,242496128,1386607440,71724455,746860921,48024493,36830806,5977038,26031813,755930228,1241956073,755930228,620978162]⟩,⟨[fr302,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr115,fr91,fr319,fr116,fr117,fr330,fr331,fr344,fr332],[3,45000000060,753,4255021284,583747973,620978162,45000000000,75151815,727488384,1133895342,1892030883,(-405804797),1754873504,2240582763,144073479,110492418,17931114,78095439]⟩]
private theorem frk23:FQ.allOk 17 frc23=true:=by decide +kernel
@[reducible] private noncomputable def frc24:List FQ.C:=[⟨[fr302,fr1,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr117,fr171,fr42,fr387,fr324,fr178,fr49,fr148,fr149],[12,180000000240,576293916,19123201928,13987542972,2334991892,2483912648,180000000000,300607260,8962331052,(-405804797),441969672,71724456,312381756,11555075384,21607111564,9071162736,2909953536]⟩,⟨[fr426,fr1,fr77,fr78,fr34,fr15,fr244,fr12,fr6,fr432,fr7,fr433,fr27,fr9,fr10,fr29,fr98,fr434],[4,60000000080,6102428,183671672,612003394,2481803896,77200028,60000040000,665280248,1501575780,2377832216,1501575780,138756416,2377832216,2123412596,(-855041635),110621600,50052526]⟩,⟨[fr443,fr101,fr303,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr84,fr88,fr306,fr446],[60,91536420,2755075080,82534011780,29867381868,15518630296,18884718212,24722274924,25880275344,900000600000,1501575780,9979203720,11889161080,900000001200,937982952624,2644420047,1659324000,30773879292]⟩,⟨[fr443,fr101,fr303,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr84,fr29,fr312,fr446],[60,91536420,2755075080,82534011780,29867381868,15518630296,18884718212,24722274924,25880275344,900000600000,1501575780,9979203720,11889161080,900000001200,937982952624,7622392047,1659324000,30773879292]⟩,⟨[fr443,fr101,fr303,fr2,fr244,fr13,fr251,fr38,fr81,fr445,fr83,fr84,fr91,fr92,fr93,fr96,fr97,fr254],[4,6102428,183671672,9799137748,77200028,60000040000,100105052,665280248,746956564,100105052,60000000080,60196416920,5812380528,1767403984,210008024,4325723740,554726479,110621600]⟩,⟨[fr443,fr101,fr303,fr2,fr244,fr13,fr251,fr38,fr81,fr445,fr83,fr84,fr91,fr92,fr93,fr96,fr99,fr312],[4,6102428,183671672,9799137748,77200028,60000040000,100105052,665280248,746956564,100105052,60000000080,60196416920,5812380528,1767403984,210008024,4325723740,554726479,110621600]⟩,⟨[fr443,fr1,fr37,fr2,fr244,fr13,fr5,fr38,fr81,fr84,fr91,fr319,fr100,fr14,fr320,fr102,fr321,fr449],[6,90000000120,6084071774,2988675596,115800042,90000060000,150157578,997920372,1570907580,7901479048,2169329404,(-2127098250),1562231558,9153642,275507508,2564489941,165932400,2564489941]⟩,⟨[fr443,fr1,fr37,fr2,fr244,fr13,fr5,fr38,fr81,fr84,fr91,fr319,fr100,fr107,fr325,fr42,fr341,fr449],[6,90000000120,6084071774,2988675596,115800042,90000060000,150157578,997920372,1570907580,7901479048,2169329404,(-2127098250),1562231558,2564489941,9153642,275507508,165932400,2564489941]⟩,⟨[fr443,fr1,fr37,fr2,fr244,fr13,fr5,fr38,fr81,fr84,fr91,fr319,fr100,fr111,fr325,fr327,fr344,fr449],[6,90000000120,6084071774,2988675596,115800042,90000060000,150157578,997920372,1570907580,7901479048,2169329404,(-2127098250),1562231558,2564489941,9153642,275507508,165932400,2564489941]⟩,⟨[fr443,fr37,fr2,fr24,fr3,fr4,fr13,fr5,fr6,fr115,fr83,fr91,fr100,fr451,fr452,fr122,fr453,fr449],[6,4513164194,6456072238,1780689020,947749083,1063549125,90000060000,150157578,997920372,1783374162,90000000120,3740236984,498682433,9153642,275507508,90773352804,165932400,782458350]⟩,⟨[fr443,fr1,fr303,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr91,fr135,fr454,fr67,fr14,fr380],[12,180000000240,551015016,49584233388,7523656764,12437881228,12669481312,180000120000,300315156,1995840744,2377832216,15090016528,16506802356,18733565608,(-9901488980),5271191531,18307284,331864800]⟩,⟨[fr443,fr1,fr101,fr303,fr2,fr3,fr13,fr5,fr6,fr84,fr455,fr454,fr145,fr245,fr147,fr148,fr456,fr49],[2,30000000040,3051214,91835836,459143814,1523631544,30000020000,50052526,332640124,776737986,781115779,(-781115779),213299702,55310800,3940049834,1188916108,3532249505,205257956]⟩,⟨[fr443,fr1,fr101,fr303,fr15,fr3,fr4,fr13,fr5,fr65,fr84,fr91,fr454,fr145,fr245,fr149,fr291,fr457],[12,180000000240,18307284,551015016,47206401172,12437881228,12669481312,180000120000,300315156,7133496648,15090016528,16506802356,(-9901488980),587800129,331864800,1995840744,9901488980,18733565608]⟩,⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr5,fr81,fr84,fr454,fr145,fr245,fr290,fr149,fr291,fr458],[4,60000000080,6102428,183671672,5502267452,7090013832,77200028,60000040000,100105052,6659442144,806845072,(-1188916108),723828431,110621600,4281609928,665280248,1188916108,4313379224]⟩,⟨[fr443,fr1,fr2,fr15,fr3,fr13,fr5,fr38,fr445,fr84,fr455,fr454,fr161,fr14,fr320,fr385,fr461,fr462],[6,90000000120,330159722,955133712,5094530492,90000060000,150157578,997920372,523635860,3901121538,2605165267,(-3128801127),770808071,9153642,275507508,165932400,10858566445,10772877782]⟩,⟨[fr443,fr1,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr65,fr84,fr454,fr161,fr14,fr320,fr385,fr149,fr291],[20,300000000400,27511337260,9955793956,1209823072,8240758308,8626758448,300000200000,500525260,11889161080,12660983808,(-10257959764),2540797349,30512140,918358360,553108000,3326401240,10257959764]⟩,⟨[fr443,fr1,fr101,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr91,fr454,fr171,fr42,fr387,fr388],[6,90000000120,9153642,8400246787,6103524083,3877244913,3993044955,90000060000,150157578,997920372,1188916108,12228399666,1228314075,(-7292440191),1464747915,275507508,165932400,7025087103]⟩,⟨[fr443,fr1,fr101,fr37,fr2,fr244,fr13,fr5,fr6,fr91,fr454,fr117,fr171,fr42,fr387,fr178,fr148,fr464],[4,60000000080,6102428,7469583756,13749455976,77200028,60000040000,100105052,665280248,6659442144,3124463116,7819913376,(-354516375),183671672,110621600,8626758448,2377832216,3124463116]⟩,⟨[fr443,fr1,fr101,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr84,fr454,fr171,fr42,fr387,fr148,fr465],[20,300000000400,30512140,27511337260,9955793956,1209823072,8240758308,8626758448,300000200000,500525260,3326401240,12660983808,(-10257959764),2540797349,918358360,553108000,11889161080,10257959764]⟩,⟨[fr443,fr1,fr101,fr34,fr15,fr16,fr3,fr4,fr13,fr6,fr251,fr84,fr454,fr171,fr42,fr387,fr148,fr466],[4,60000000080,6102428,15914597544,17067185920,161661440,8503662884,8580862912,60000040000,665280248,100105052,19745772800,(-10658379972),3735704977,183671672,110621600,2377832216,10758485024]⟩,⟨[fr443,fr1,fr101,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr65,fr84,fr454,fr171,fr42,fr387,fr149,fr291],[20,300000000400,30512140,27511337260,9955793956,1209823072,8240758308,8626758448,300000200000,500525260,11889161080,12660983808,(-10257959764),2540797349,918358360,553108000,3326401240,10257959764]⟩,⟨[fr443,fr1,fr101,fr303,fr16,fr244,fr13,fr445,fr468,fr454,fr191,fr117,fr99,fr422,fr253,fr469,fr186,fr202],[4,60000000080,6102428,183671672,1999154376,77200028,60000040000,458927232,2679609358,8080426102,1050340134,7013401916,1355566895,110621600,100105052,1136610688,8682402070,8090989168]⟩,⟨[fr443,fr1,fr101,fr303,fr15,fr244,fr13,fr91,fr454,fr224,fr117,fr99,fr422,fr253,fr187,fr148,fr481,fr482],[36,540000000720,54921852,1653045048,208924448416,694800252,540000360000,268859427712,1663200620,66533910440,283600927296,78080592949,995594400,332640124,84607999144,18074088704,568305344,286254177336]⟩,⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr91,fr454,fr117,fr483,fr422,fr253,fr469,fr187,fr148,fr484],[4,60000000080,6102428,183671672,720132264,13749455976,77200028,60000040000,6659442144,500525260,2572037664,801993349,110621600,100105052,1136610688,1376781696,1376781696,8630240976]⟩,⟨[fr443,fr1,fr101,fr303,fr15,fr244,fr13,fr65,fr91,fr454,fr224,fr117,fr99,fr422,fr253,fr469,fr482,fr494],[4,60000000080,6102428,183671672,8071888264,77200028,60000040000,1376781696,14731330408,500525260,4364268848,20029113056,4653342711,110621600,100105052,1136610688,13191103264,5741050544]⟩,⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr81,fr454,fr117,fr483,fr422,fr253,fr469,fr290,fr495,fr484],[20,300000000400,30512140,918358360,33455917800,35450069160,386000140,300000200000,33297210720,5944580540,19744096800,6591432425,553108000,1188916108,18074088704,33297210720,688390848,81012701520]⟩,⟨[fr443,fr1,fr101,fr303,fr15,fr244,fr13,fr65,fr91,fr454,fr224,fr117,fr99,fr422,fr253,fr496,fr482,fr494],[108,1620000002160,164765556,4959135144,203733349528,2084400756,1620001080000,54222266112,383538287416,4989601860,114993732176,512370785312,128481779917,2986783200,997920372,1704916032,435722536288,169215998288]⟩,⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr81,fr454,fr117,fr483,fr422,fr253,fr469,fr290,fr291,fr484],[4,60000000080,6102428,183671672,6002792712,7090013832,77200028,60000040000,6659442144,(-187865588),1195255968,974091061,110621600,100105052,1136610688,5282660448,688390848,9318631824]⟩,⟨[fr443,fr1,fr101,fr303,fr16,fr244,fr13,fr251,fr468,fr454,fr117,fr99,fr422,fr497,fr186,fr202,fr49,fr148],[12,180000000240,18307284,551015016,716584404,231600084,180000120000,300315156,4225618688,12977171220,13764829120,1664179437,331864800,1995840744,21032736200,27565602536,19261742028,7133496648]⟩,⟨[fr443,fr1,fr101,fr303,fr15,fr244,fr13,fr251,fr91,fr454,fr224,fr117,fr99,fr422,fr497,fr187,fr148,fr482],[8,120000000160,12204856,367343344,37541360452,154400056,120000080000,200210104,50860244740,200210104,11766751836,50609401840,13705083409,221243200,1330560496,16121996060,4755664432,50382521804]⟩,⟨[fr443,fr1,fr101,fr303,fr15,fr244,fr13,fr251,fr91,fr454,fr117,fr483,fr422,fr253,fr187,fr148,fr500,fr484],[288,4320000005760,439374816,13224360384,41314781548,5558402016,4320002880000,33266955220,520794615916,46572560180,206256194728,65644577223,7964755200,2661120992,78058799192,144592709632,28720512468,737259506332]⟩,⟨[fr443,fr1,fr101,fr303,fr15,fr244,fr13,fr251,fr65,fr91,fr454,fr224,fr117,fr99,fr422,fr510,fr482,fr494],[3,45000000060,4576821,137753754,4001762632,57900021,45000030000,75078789,785453790,8996344240,75078789,2397282431,10917527660,2620344394,82966200,498960186,8817198139,4030499015]⟩]
private theorem frk24:FQ.allOk 17 frc24=true:=by decide +kernel
@[reducible] private noncomputable def frc25:List FQ.C:=[⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr251,fr81,fr454,fr117,fr483,fr422,fr290,fr510,fr484,fr494],[4,60000000080,6102428,183671672,5602372504,3986757220,77200028,60000040000,100105052,6659442144,100105052,1771197248,501678193,110621600,5612170424,665280248,4225618688,2177622112]⟩,⟨[fr443,fr1,fr101,fr303,fr244,fr13,fr6,fr38,fr445,fr454,fr191,fr117,fr99,fr422,fr516,fr517,fr186,fr202],[28,420000000560,42716996,1285701704,540400196,420000280000,133121842,4523839894,2532381908,14624852572,7607538860,40246615152,5985291445,774351200,13653557660,350367682,65822987484,76441714340]⟩,⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr38,fr91,fr454,fr117,fr99,fr422,fr39,fr517,fr187,fr464],[4,60000000080,6102428,183671672,9471684796,11647249884,77200028,60000040000,1188916108,6659442144,5126564156,11824115456,855041635,110621600,523635860,50052526,10628859488,4626038896]⟩,⟨[fr443,fr1,fr101,fr303,fr244,fr13,fr38,fr91,fr454,fr117,fr99,fr422,fr39,fr518,fr187,fr519,fr520,fr49],[124,1860000002480,189175268,5693821832,2393200868,1860001240000,36856399348,94581954708,235555597048,519811795560,85840575125,3429269600,16232711660,160705029548,84716693244,7485056750,11866856888,111860751756]⟩,⟨[fr443,fr1,fr101,fr303,fr2,fr244,fr13,fr38,fr91,fr454,fr117,fr99,fr422,fr39,fr518,fr187,fr465,fr521],[4,60000000080,6102428,183671672,13749455976,77200028,60000040000,1188916108,6659442144,1257067177,4085121498,354516375,110621600,523635860,1867395939,3024570631,610328762,100105052]⟩,⟨[fr443,fr1,fr101,fr303,fr2,fr244,fr13,fr38,fr91,fr454,fr117,fr99,fr422,fr39,fr518,fr516,fr187,fr522],[4,60000000080,6102428,183671672,11811955137,77200028,60000040000,1188916108,6714343895,2813544708,7198076560,855041635,110621600,523635860,2367921199,946148769,3689801144,50052526]⟩,⟨[fr443,fr1,fr101,fr303,fr2,fr244,fr13,fr38,fr84,fr454,fr483,fr422,fr39,fr423,fr466,fr523,fr49,fr484],[12,180000000240,18307284,551015016,28721521516,231600084,180000120000,3566748324,544577184,(-2628769308),2969576811,331864800,1570907580,2748704060,1127193528,150157578,26857375580,22138806864]⟩,⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr38,fr91,fr468,fr454,fr117,fr99,fr422,fr39,fr524,fr525],[4,60000000080,6102428,183671672,8018410540,263445516,77200028,60000040000,1188916108,6659442144,3794601456,10507547932,7407677184,1355566895,110621600,523635860,1376781696,100105052]⟩,⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr251,fr445,fr91,fr468,fr454,fr191,fr117,fr312,fr225,fr253],[108,1620000002160,164765556,4959135144,105985260808,65577509448,2084400756,1620001080000,1704916032,18074088704,103073822624,53803344336,150030462196,14664256640,127264199936,2986783200,22960977909,997920372]⟩,⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr15,fr244,fr13,fr38,fr454,fr191,fr117,fr312,fr225,fr39,fr518,fr517],[12,180000000240,18307284,551015016,13257545156,7583820932,9540082720,231600084,180000120000,3566748324,4750832980,7379602288,14214627392,331864800,2565124905,1570907580,3249257200,150157578]⟩,⟨[fr443,fr1,fr101,fr303,fr2,fr244,fr13,fr38,fr91,fr454,fr191,fr224,fr117,fr312,fr225,fr39,fr423,fr523],[12,180000000240,18307284,551015016,15141959119,231600084,180000120000,3566748324,8664141769,(-1501575780),4253397908,3126204380,14214627392,331864800,2565124905,1570907580,2696255409,150157578]⟩,⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr38,fr91,fr468,fr454,fr117,fr312,fr225,fr39,fr524,fr525],[4,60000000080,6102428,183671672,8018410540,263445516,77200028,60000040000,1188916108,6659442144,3794601456,10507547932,7407677184,110621600,1355566895,523635860,1376781696,100105052]⟩,⟨[fr443,fr101,fr303,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr38,fr445,fr454,fr191,fr226,fr227,fr385],[6,9153642,275507508,8253401178,5019376066,5472972730,947749083,1063549125,90000060000,150157578,781671285,216249087,1044750050,(-1044750050),2540797349,(-89733019504),(-90000000120),165932400]⟩,⟨[fr443,fr101,fr303,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr38,fr445,fr454,fr191,fr235,fr236,fr385],[6,9153642,275507508,8253401178,5019376066,5472972730,947749083,1063549125,90000060000,150157578,781671285,216249087,1044750050,(-1044750050),2540797349,(-59733019464),30000000040,165932400]⟩,⟨[fr443,fr101,fr303,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr38,fr445,fr83,fr454,fr191,fr241,fr385],[6,9153642,275507508,8253401178,5019376066,5472972730,947749083,1063549125,90000060000,150157578,781671285,216249087,1044750050,266980616,(-1044750050),2540797349,89733019504,165932400]⟩,⟨[fr526,fr1,fr77,fr78,fr34,fr244,fr12,fr429,fr6,fr432,fr7,fr433,fr27,fr9,fr10,fr29,fr98,fr442],[4,524824932,6102428,183671672,1091706250,77200028,40000,1480753376,665280248,2022923444,375731176,2022923444,1661154600,1376781696,1122362076,(-855041635),110621600,50052526]⟩,⟨[fr527,fr101,fr303,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr84,fr88,fr306,fr446],[60,91536420,2755075080,82534011780,29867381868,15518630296,18884718212,24722274924,25880275344,600000,1501575780,9979203720,11889161080,7872373980,45855325404,2644420047,1659324000,30773879292]⟩,⟨[fr527,fr101,fr303,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr84,fr29,fr312,fr446],[60,91536420,2755075080,82534011780,29867381868,15518630296,18884718212,24722274924,25880275344,600000,1501575780,9979203720,11889161080,7872373980,45855325404,7622392047,1659324000,30773879292]⟩,⟨[fr527,fr101,fr303,fr2,fr244,fr13,fr251,fr65,fr38,fr81,fr445,fr83,fr91,fr92,fr93,fr96,fr97,fr254],[4,6102428,183671672,10520379520,77200028,40000,100105052,721241772,665280248,25714792,100105052,524824932,6533622300,1046162212,931249796,4325723740,554726479,110621600]⟩,⟨[fr527,fr101,fr303,fr2,fr244,fr13,fr251,fr65,fr38,fr81,fr445,fr83,fr91,fr92,fr93,fr96,fr99,fr312],[4,6102428,183671672,10520379520,77200028,40000,100105052,721241772,665280248,25714792,100105052,524824932,6533622300,1046162212,931249796,4325723740,554726479,110621600]⟩,⟨[fr527,fr1,fr37,fr2,fr244,fr13,fr5,fr65,fr38,fr84,fr91,fr319,fr100,fr14,fr320,fr102,fr321,fr449],[6,787237398,4513164194,4559583176,115800042,60000,150157578,1570907580,997920372,7901479048,3740236984,(-2127098250),1562231558,9153642,275507508,2564489941,165932400,2564489941]⟩,⟨[fr527,fr1,fr37,fr2,fr244,fr13,fr5,fr65,fr38,fr84,fr91,fr319,fr100,fr107,fr325,fr42,fr341,fr449],[6,787237398,4513164194,4559583176,115800042,60000,150157578,1570907580,997920372,7901479048,3740236984,(-2127098250),1562231558,2564489941,9153642,275507508,165932400,2564489941]⟩,⟨[fr527,fr1,fr37,fr2,fr244,fr13,fr5,fr65,fr38,fr84,fr91,fr319,fr100,fr111,fr325,fr327,fr344,fr449],[6,787237398,4513164194,4559583176,115800042,60000,150157578,1570907580,997920372,7901479048,3740236984,(-2127098250),1562231558,2564489941,9153642,275507508,165932400,2564489941]⟩,⟨[fr527,fr37,fr2,fr243,fr244,fr13,fr5,fr38,fr71,fr83,fr319,fr100,fr116,fr451,fr452,fr122,fr453,fr449],[1,1375566863,730568229,4101237,19300007,10000,25026263,166320062,261817930,131206233,(-76293497),164896809,502636650,1525607,45917918,260098347,27655400,130409725]⟩,⟨[fr527,fr1,fr303,fr15,fr3,fr4,fr13,fr5,fr38,fr445,fr84,fr91,fr455,fr135,fr454,fr67,fr14,fr380],[12,1574474796,551015016,57107890152,21292098488,3815264052,120000,300315156,1995840744,1047271720,15090016528,25361019616,8854217260,18733565608,(-9901488980),5271191531,18307284,331864800]⟩,⟨[fr527,fr1,fr101,fr303,fr2,fr3,fr13,fr5,fr6,fr84,fr455,fr454,fr145,fr245,fr147,fr148,fr456,fr49],[2,262412466,3051214,91835836,459143814,1523631544,20000,50052526,332640124,776737986,781115779,(-781115779),213299702,55310800,3940049834,1188916108,3532249505,205257956]⟩,⟨[fr527,fr1,fr101,fr303,fr15,fr3,fr4,fr13,fr5,fr65,fr84,fr91,fr454,fr145,fr245,fr149,fr291,fr457],[12,1574474796,18307284,551015016,47206401172,12437881228,12669481312,120000,300315156,7133496648,15090016528,16506802356,(-9901488980),587800129,331864800,1995840744,9901488980,18733565608]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr5,fr81,fr84,fr454,fr145,fr245,fr290,fr149,fr291,fr458],[4,524824932,6102428,183671672,5502267452,7090013832,77200028,40000,100105052,6659442144,806845072,(-1188916108),723828431,110621600,4281609928,665280248,1188916108,4313379224]⟩,⟨[fr527,fr1,fr2,fr15,fr3,fr13,fr5,fr38,fr445,fr84,fr455,fr454,fr161,fr14,fr320,fr385,fr461,fr462],[6,787237398,330159722,955133712,5094530492,60000,150157578,997920372,523635860,3901121538,2605165267,(-3128801127),770808071,9153642,275507508,165932400,10858566445,10772877782]⟩,⟨[fr527,fr1,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr65,fr84,fr454,fr161,fr14,fr320,fr385,fr149,fr291],[20,2624124660,27511337260,9955793956,1209823072,8240758308,8626758448,200000,500525260,11889161080,12660983808,(-10257959764),2540797349,30512140,918358360,553108000,3326401240,10257959764]⟩,⟨[fr527,fr1,fr101,fr15,fr3,fr13,fr5,fr6,fr7,fr445,fr84,fr91,fr455,fr454,fr171,fr42,fr387,fr388],[2,262412466,3051214,4834590290,2623429956,20000,50052526,332640124,2110479128,1099798412,4076133222,1740453010,1331014985,(-2430813397),488249305,91835836,55310800,2341695701]⟩,⟨[fr527,fr1,fr101,fr37,fr2,fr244,fr13,fr5,fr6,fr91,fr454,fr117,fr171,fr42,fr387,fr178,fr148,fr464],[4,524824932,6102428,7469583756,13749455976,77200028,40000,100105052,665280248,6659442144,3124463116,7819913376,(-354516375),183671672,110621600,8626758448,2377832216,3124463116]⟩]
private theorem frk25:FQ.allOk 17 frc25=true:=by decide +kernel
@[reducible] private noncomputable def frc26:List FQ.C:=[⟨[fr527,fr1,fr101,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr84,fr454,fr171,fr42,fr387,fr148,fr465],[20,2624124660,30512140,27511337260,9955793956,1209823072,8240758308,8626758448,200000,500525260,3326401240,12660983808,(-10257959764),2540797349,918358360,553108000,11889161080,10257959764]⟩,⟨[fr527,fr1,fr101,fr34,fr15,fr3,fr4,fr13,fr6,fr251,fr84,fr91,fr454,fr171,fr42,fr387,fr148,fr466],[4,524824932,6102428,16076258984,17067185920,8503662884,8580862912,40000,665280248,100105052,19745772800,161661440,(-10658379972),3735704977,183671672,110621600,2377832216,10758485024]⟩,⟨[fr527,fr1,fr101,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr65,fr84,fr454,fr171,fr42,fr387,fr149,fr291],[20,2624124660,30512140,27511337260,9955793956,1209823072,8240758308,8626758448,200000,500525260,11889161080,12660983808,(-10257959764),2540797349,918358360,553108000,3326401240,10257959764]⟩,⟨[fr527,fr1,fr101,fr303,fr16,fr244,fr13,fr445,fr468,fr454,fr191,fr117,fr99,fr422,fr253,fr469,fr186,fr202],[4,524824932,6102428,183671672,1999154376,77200028,40000,458927232,2679609358,8080426102,1050340134,7013401916,1355566895,110621600,100105052,1136610688,8682402070,8090989168]⟩,⟨[fr527,fr1,fr101,fr303,fr15,fr244,fr13,fr91,fr454,fr224,fr117,fr99,fr422,fr253,fr187,fr148,fr481,fr482],[36,4723424388,54921852,1653045048,208924448416,694800252,360000,268859427712,1663200620,66533910440,283600927296,78080592949,995594400,332640124,84607999144,18074088704,568305344,286254177336]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr91,fr454,fr117,fr483,fr422,fr253,fr469,fr187,fr148,fr484],[4,524824932,6102428,183671672,720132264,13749455976,77200028,40000,6659442144,500525260,2572037664,801993349,110621600,100105052,1136610688,1376781696,1376781696,8630240976]⟩,⟨[fr527,fr1,fr101,fr303,fr15,fr244,fr13,fr65,fr91,fr454,fr224,fr117,fr99,fr422,fr253,fr469,fr482,fr494],[4,524824932,6102428,183671672,8071888264,77200028,40000,1376781696,14731330408,500525260,4364268848,20029113056,4653342711,110621600,100105052,1136610688,13191103264,5741050544]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr81,fr454,fr117,fr483,fr422,fr253,fr469,fr290,fr495,fr484],[20,2624124660,30512140,918358360,33455917800,35450069160,386000140,200000,33297210720,5944580540,19744096800,6591432425,553108000,1188916108,18074088704,33297210720,688390848,81012701520]⟩,⟨[fr527,fr1,fr101,fr303,fr15,fr244,fr13,fr65,fr91,fr454,fr224,fr117,fr99,fr422,fr253,fr496,fr482,fr494],[108,14170273164,164765556,4959135144,203733349528,2084400756,1080000,54222266112,383538287416,4989601860,114993732176,512370785312,128481779917,2986783200,997920372,1704916032,435722536288,169215998288]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr81,fr454,fr117,fr483,fr422,fr253,fr469,fr290,fr291,fr484],[4,524824932,6102428,183671672,6002792712,7090013832,77200028,40000,6659442144,(-187865588),1195255968,974091061,110621600,100105052,1136610688,5282660448,688390848,9318631824]⟩,⟨[fr527,fr1,fr101,fr303,fr16,fr244,fr13,fr251,fr468,fr454,fr117,fr99,fr422,fr497,fr186,fr202,fr49,fr148],[12,1574474796,18307284,551015016,716584404,231600084,120000,300315156,4225618688,12977171220,13764829120,1664179437,331864800,1995840744,21032736200,27565602536,19261742028,7133496648]⟩,⟨[fr527,fr1,fr101,fr303,fr15,fr244,fr13,fr251,fr91,fr454,fr224,fr117,fr99,fr422,fr497,fr187,fr148,fr482],[8,1049649864,12204856,367343344,37541360452,154400056,80000,200210104,50860244740,200210104,11766751836,50609401840,13705083409,221243200,1330560496,16121996060,4755664432,50382521804]⟩,⟨[fr527,fr1,fr101,fr303,fr15,fr244,fr13,fr251,fr91,fr454,fr117,fr483,fr422,fr253,fr187,fr148,fr500,fr484],[288,37787395104,439374816,13224360384,41314781548,5558402016,2880000,33266955220,520794615916,46572560180,206256194728,65644577223,7964755200,2661120992,78058799192,144592709632,28720512468,737259506332]⟩,⟨[fr527,fr1,fr101,fr303,fr15,fr244,fr13,fr251,fr65,fr91,fr454,fr224,fr117,fr99,fr422,fr510,fr482,fr494],[3,393618699,4576821,137753754,4001762632,57900021,30000,75078789,785453790,8996344240,75078789,2397282431,10917527660,2620344394,82966200,498960186,8817198139,4030499015]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr251,fr81,fr454,fr117,fr483,fr422,fr290,fr510,fr484,fr494],[4,524824932,6102428,183671672,5602372504,3986757220,77200028,40000,100105052,6659442144,100105052,1771197248,501678193,110621600,5612170424,665280248,4225618688,2177622112]⟩,⟨[fr527,fr1,fr101,fr303,fr244,fr13,fr6,fr38,fr445,fr454,fr191,fr117,fr99,fr422,fr516,fr517,fr186,fr202],[28,3673774524,42716996,1285701704,540400196,280000,133121842,4523839894,2532381908,14624852572,7607538860,40246615152,5985291445,774351200,13653557660,350367682,65822987484,76441714340]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr38,fr91,fr454,fr117,fr99,fr422,fr39,fr517,fr187,fr464],[4,524824932,6102428,183671672,9471684796,11647249884,77200028,40000,1188916108,6659442144,5126564156,11824115456,855041635,110621600,523635860,50052526,10628859488,4626038896]⟩,⟨[fr527,fr1,fr101,fr303,fr244,fr13,fr38,fr91,fr454,fr117,fr99,fr422,fr39,fr518,fr187,fr519,fr520,fr49],[124,16269572892,189175268,5693821832,2393200868,1240000,36856399348,94581954708,235555597048,519811795560,85840575125,3429269600,16232711660,160705029548,84716693244,7485056750,11866856888,111860751756]⟩,⟨[fr527,fr1,fr101,fr303,fr2,fr244,fr13,fr38,fr91,fr454,fr117,fr99,fr422,fr39,fr518,fr187,fr465,fr521],[4,524824932,6102428,183671672,13749455976,77200028,40000,1188916108,6659442144,1257067177,4085121498,354516375,110621600,523635860,1867395939,3024570631,610328762,100105052]⟩,⟨[fr527,fr1,fr101,fr303,fr2,fr244,fr13,fr38,fr91,fr454,fr117,fr99,fr422,fr39,fr518,fr516,fr187,fr522],[4,524824932,6102428,183671672,11811955137,77200028,40000,1188916108,6714343895,2813544708,7198076560,855041635,110621600,523635860,2367921199,946148769,3689801144,50052526]⟩,⟨[fr527,fr1,fr101,fr303,fr2,fr244,fr13,fr38,fr84,fr454,fr483,fr422,fr39,fr423,fr466,fr523,fr49,fr484],[12,1574474796,18307284,551015016,28721521516,231600084,120000,3566748324,544577184,(-2628769308),2969576811,331864800,1570907580,2748704060,1127193528,150157578,26857375580,22138806864]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr38,fr91,fr468,fr454,fr117,fr99,fr422,fr39,fr524,fr525],[4,524824932,6102428,183671672,8018410540,263445516,77200028,40000,1188916108,6659442144,3794601456,10507547932,7407677184,1355566895,110621600,523635860,1376781696,100105052]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr251,fr445,fr91,fr468,fr454,fr191,fr117,fr312,fr225,fr253],[108,14170273164,164765556,4959135144,105985260808,65577509448,2084400756,1080000,1704916032,18074088704,103073822624,53803344336,150030462196,14664256640,127264199936,2986783200,22960977909,997920372]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr15,fr244,fr13,fr38,fr454,fr191,fr117,fr312,fr225,fr39,fr518,fr517],[12,1574474796,18307284,551015016,13257545156,7583820932,9540082720,231600084,120000,3566748324,4750832980,7379602288,14214627392,331864800,2565124905,1570907580,3249257200,150157578]⟩,⟨[fr527,fr1,fr101,fr303,fr2,fr244,fr13,fr38,fr91,fr468,fr191,fr224,fr117,fr312,fr225,fr39,fr423,fr523],[12,1574474796,18307284,551015016,15392221749,231600084,120000,3566748324,9414929659,500525260,4003135278,2875941750,14214627392,331864800,2565124905,1570907580,2445992779,150157578]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr38,fr91,fr468,fr454,fr117,fr312,fr225,fr39,fr524,fr525],[4,524824932,6102428,183671672,8018410540,263445516,77200028,40000,1188916108,6659442144,3794601456,10507547932,7407677184,110621600,1355566895,523635860,1376781696,100105052]⟩,⟨[fr527,fr101,fr303,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr445,fr455,fr454,fr226,fr227,fr385,fr228],[60,91536420,2755075080,108071532472,4329861176,8865827816,50259795616,342754652,600000,1501575780,9979203720,5236358600,25537520692,(-30773879292),(-45855325404),(-7872373980),1659324000,7622392047]⟩,⟨[fr527,fr303,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr445,fr455,fr454,fr226,fr227,fr385,fr229,fr14],[60,2755075080,108071532472,4329861176,8865827816,50259795616,342754652,600000,1501575780,9979203720,5236358600,25537520692,(-30773879292),(-45855325404),(-7872373980),1659324000,7622392047,91536420]⟩,⟨[fr527,fr101,fr303,fr37,fr244,fr13,fr6,fr251,fr38,fr445,fr91,fr468,fr454,fr191,fr226,fr227,fr385,fr230],[12,18307284,551015016,18138529684,231600084,120000,146523249,300315156,1849317495,1144953886,1861538290,3192950462,8734212656,4242958564,7835110100,(-1574474796),331864800,1664179437]⟩,⟨[fr527,fr101,fr303,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr445,fr455,fr454,fr235,fr236,fr385,fr237],[60,91536420,2755075080,108071532472,4329861176,8865827816,50259795616,342754652,600000,1501575780,9979203720,5236358600,25537520692,(-30773879292),(-43231200744),2624124660,1659324000,7622392047]⟩,⟨[fr527,fr37,fr2,fr13,fr5,fr6,fr38,fr445,fr468,fr455,fr454,fr191,fr235,fr236,fr385,fr238,fr14,fr320],[42,64935046574,37360452438,420000,1051103046,918568590,6066874014,4277830080,6755938181,405300147,15584684316,16006277961,16967206396,1836887262,1161526800,(-3519771864),64075494,1928552556]⟩,⟨[fr527,fr101,fr303,fr37,fr244,fr13,fr6,fr251,fr38,fr445,fr91,fr468,fr454,fr191,fr235,fr236,fr385,fr239],[12,18307284,551015016,18138529684,231600084,120000,146523249,300315156,1849317495,1144953886,1861538290,3192950462,8734212656,4242958564,8359935032,524824932,331864800,1664179437]⟩]
private theorem frk26:FQ.allOk 17 frc26=true:=by decide +kernel
@[reducible] private noncomputable def frc27:List FQ.C:=[⟨[fr527,fr101,fr303,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr445,fr83,fr455,fr454,fr191,fr241,fr385],[6,9153642,275507508,8774515368,4498261876,4951858540,1468863273,542434935,60000,150157578,997920372,523635860,266980616,521114190,(-1044750050),2540797349,520256782,165932400]⟩,⟨[fr528,fr1,fr77,fr78,fr15,fr244,fr12,fr251,fr7,fr27,fr9,fr10,fr252,fr28,fr29,fr98,fr253,fr254],[18,5198257728,864542970,663465708,13978479961,220834782,2809712448,208591105,10346496162,2753295241,10763678372,9847631707,1420239440,15535576579,(-5312479954),107734140,242329667,468255402]⟩,⟨[fr528,fr1,fr77,fr78,fr15,fr244,fr251,fr7,fr27,fr9,fr10,fr252,fr28,fr29,fr98,fr253,fr84,fr245],[18,5198257728,864542970,663465708,13978479961,220834782,208591105,10346496162,2753295241,10763678372,9847631707,1420239440,15535576579,(-5312479954),107734140,242329667,2809712448,468255402]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr45,fr38,fr66,fr27,fr29,fr98,fr39,fr256,fr49,fr254],[12,3465505152,576361980,442310472,5759344388,147223188,1873141632,13466152884,3057161208,5135946780,100204616,7706724244,(-6016585097),71822760,4632901560,13466152884,12291566048,312170268]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr244,fr255,fr45,fr38,fr66,fr27,fr29,fr98,fr39,fr256,fr49,fr84,fr245],[12,3465505152,576361980,442310472,5759344388,147223188,13466152884,3057161208,5135946780,100204616,7706724244,(-6016585097),71822760,4632901560,13466152884,12291566048,1873141632,312170268]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr66,fr29,fr98,fr256,fr158,fr257,fr148,fr258,fr259,fr254],[12,3465505152,576361980,442310472,5759428640,147223188,1873141632,503045220,100204616,(-6016585097),71822760,13466152884,19998290292,13466152884,10271893560,16523229840,29989466976,312170268]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr244,fr6,fr66,fr29,fr98,fr256,fr158,fr257,fr148,fr258,fr259,fr84,fr245],[12,3465505152,576361980,442310472,5759428640,147223188,503045220,100204616,(-6016585097),71822760,13466152884,19998290292,13466152884,10271893560,16523229840,29989466976,1873141632,312170268]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr15,fr244,fr12,fr255,fr6,fr38,fr9,fr10,fr28,fr29,fr98,fr260,fr254],[1,288792096,48030165,36859206,251264139,711580139,12268599,156095136,125255770,119199844,123129823,254763434,1059544501,313146446,(-262589163),5985230,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr15,fr244,fr255,fr6,fr38,fr9,fr10,fr28,fr29,fr98,fr260,fr84,fr245],[1,288792096,48030165,36859206,251264139,711580139,12268599,125255770,119199844,123129823,254763434,1059544501,313146446,(-262589163),5985230,12525577,156095136,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr15,fr244,fr12,fr255,fr6,fr7,fr9,fr10,fr29,fr98,fr261,fr254],[1,288792096,48030165,36859206,187876634,501775679,586338411,12268599,156095136,375767310,242329667,755786514,755786514,370644787,(-262589163),5985230,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr15,fr244,fr255,fr6,fr7,fr9,fr10,fr29,fr98,fr261,fr84,fr245],[1,288792096,48030165,36859206,187876634,501775679,586338411,12268599,375767310,242329667,755786514,755786514,370644787,(-262589163),5985230,12525577,156095136,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr15,fr444,fr244,fr12,fr45,fr38,fr10,fr29,fr98,fr39,fr265,fr266,fr254],[1,288792096,48030165,36859206,251250097,327351167,14042,12268599,156095136,317370256,377893257,996937679,(-262589163),5985230,135563590,187876634,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr15,fr444,fr244,fr45,fr38,fr10,fr29,fr98,fr39,fr265,fr266,fr84,fr245],[1,288792096,48030165,36859206,251250097,327351167,14042,12268599,317370256,377893257,996937679,(-262589163),5985230,135563590,187876634,12525577,156095136,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr244,fr12,fr255,fr45,fr38,fr29,fr98,fr39,fr267,fr254,fr47,fr48,fr49,fr50],[244,70465271424,11719360260,8993646264,2993538156,38087213184,283881921600,318229719980,92205954708,(-84331912445),1460396120,33077515960,3548524020,6347462116,61349297412,984566464,406631902604,204788290964]⟩,⟨[fr528,fr1,fr77,fr78,fr244,fr12,fr255,fr38,fr27,fr29,fr98,fr39,fr267,fr254,fr47,fr48,fr49,fr51],[508,146706384768,24399323820,18724476648,6232448292,79296329088,1008383305600,191969774556,636459439960,(-305998293115),3040496840,68866303720,12604791320,13215208012,440740065084,12483596408,210134849068,131843722712]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr255,fr6,fr7,fr27,fr9,fr29,fr98,fr267,fr254,fr60],[4,1155168384,192120660,147436824,612234872,3608463436,49074396,624380544,4008184640,969318668,1019053736,2623896972,2021099896,(-1180734945),23940920,50102308,104056756,521513172]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr244,fr12,fr38,fr27,fr29,fr98,fr39,fr267,fr254,fr268,fr63,fr529,fr49],[180,51982577280,8645429700,6634657080,136669225258,2208347820,28097124480,68020786260,87245982732,4491668165,1077341400,24401446200,755786514,4682554020,4030861408,308312632500,9094949532,212728371648]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr15,fr244,fr12,fr6,fr7,fr9,fr29,fr98,fr267,fr254,fr268,fr63,fr269],[2180,629566769280,104705759700,80353069080,2434235105520,2145162234580,26745545820,340287396480,528278674060,4130570370440,2889092485480,(-237180362965),13047801400,12965045552,56710932020,9560474872,1149846552060,893796521080]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr38,fr27,fr9,fr29,fr98,fr254,fr268,fr63,fr532,fr271],[260,75085944960,12487842900,9583393560,551944824424,3189835740,40584735360,49370405920,13635307500,264062411020,84616939320,13992441935,1556159800,6763689140,1864792572,273388199340,918922324,27971888580]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr244,fr255,fr6,fr7,fr66,fr27,fr9,fr29,fr98,fr267,fr84,fr245],[100,28879209600,4803016500,3685920600,13350197405,97860445756,1226859900,89774352560,22146914012,19218185336,86918862,70812556020,47919931540,(-25824321990),598523000,1122179407,15609513600,2601418900]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr255,fr6,fr7,fr27,fr9,fr10,fr29,fr98,fr275,fr254],[1,288792096,48030165,36859206,273191965,666971888,12268599,156095136,876790390,242329667,254763434,415707749,505274974,120133247,(-262589163),5985230,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr244,fr255,fr6,fr7,fr27,fr9,fr10,fr29,fr98,fr275,fr84,fr245],[1,288792096,48030165,36859206,273191965,666971888,12268599,876790390,242329667,254763434,415707749,505274974,120133247,(-262589163),5985230,12525577,156095136,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr15,fr244,fr12,fr251,fr7,fr27,fr9,fr10,fr252,fr28,fr67,fr223,fr253,fr245],[18,5198257728,864542970,663465708,13978479961,220834782,2809712448,208591105,10346496162,2753295241,10763678372,9847631707,1420239440,15535576579,(-5312479954),107734140,242329667,468255402]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr45,fr38,fr66,fr27,fr67,fr223,fr39,fr256,fr49,fr245],[12,3465505152,576361980,442310472,5759344388,147223188,1873141632,13466152884,3057161208,5135946780,100204616,7706724244,(-6016585097),71822760,4632901560,13466152884,12291566048,312170268]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr66,fr67,fr223,fr256,fr158,fr257,fr148,fr258,fr259,fr245],[12,3465505152,576361980,442310472,5759428640,147223188,1873141632,503045220,100204616,(-6016585097),71822760,13466152884,19998290292,13466152884,10271893560,16523229840,29989466976,312170268]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr15,fr244,fr12,fr255,fr6,fr38,fr9,fr10,fr28,fr67,fr223,fr260,fr245],[1,288792096,48030165,36859206,251264139,711580139,12268599,156095136,125255770,119199844,123129823,254763434,1059544501,313146446,(-262589163),5985230,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr15,fr244,fr12,fr255,fr6,fr7,fr9,fr10,fr67,fr223,fr261,fr245],[1,288792096,48030165,36859206,187876634,501775679,586338411,12268599,156095136,375767310,242329667,755786514,755786514,370644787,(-262589163),5985230,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr15,fr444,fr244,fr12,fr45,fr38,fr10,fr67,fr223,fr39,fr265,fr266,fr245],[1,288792096,48030165,36859206,251250097,327351167,14042,12268599,156095136,317370256,377893257,996937679,(-262589163),5985230,135563590,187876634,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr255,fr6,fr7,fr66,fr27,fr9,fr67,fr223,fr267,fr245],[100,28879209600,4803016500,3685920600,13350197405,97860445756,1226859900,15609513600,89774352560,22146914012,19218185336,86918862,70812556020,47919931540,(-25824321990),598523000,1122179407,2601418900]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr255,fr6,fr7,fr27,fr9,fr10,fr67,fr223,fr275,fr245],[1,288792096,48030165,36859206,273191965,666971888,12268599,156095136,876790390,242329667,254763434,415707749,505274974,120133247,(-262589163),5985230,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr15,fr244,fr12,fr251,fr7,fr27,fr9,fr10,fr252,fr28,fr69,fr90,fr253,fr245],[18,5198257728,864542970,663465708,13978479961,220834782,2809712448,208591105,10346496162,2753295241,10763678372,9847631707,1420239440,15535576579,5312479954,107734140,242329667,468255402]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr244,fr12,fr255,fr45,fr38,fr66,fr27,fr69,fr90,fr39,fr256,fr49,fr245],[12,3465505152,576361980,442310472,5759344388,147223188,1873141632,13466152884,3057161208,5135946780,100204616,7706724244,6016585097,71822760,4632901560,13466152884,12291566048,312170268]⟩]
private theorem frk27:FQ.allOk 17 frc27=true:=by decide +kernel
@[reducible] private noncomputable def frc28:List FQ.C:=[⟨[fr528,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr66,fr69,fr90,fr256,fr158,fr257,fr148,fr258,fr259,fr245],[12,3465505152,576361980,442310472,5759428640,147223188,1873141632,503045220,100204616,6016585097,71822760,13466152884,19998290292,13466152884,10271893560,16523229840,29989466976,312170268]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr15,fr244,fr12,fr255,fr6,fr38,fr9,fr10,fr28,fr69,fr90,fr260,fr245],[1,288792096,48030165,36859206,251264139,711580139,12268599,156095136,125255770,119199844,123129823,254763434,1059544501,313146446,262589163,5985230,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr15,fr244,fr12,fr255,fr6,fr7,fr9,fr10,fr69,fr90,fr261,fr245],[1,288792096,48030165,36859206,187876634,501775679,586338411,12268599,156095136,375767310,242329667,755786514,755786514,370644787,262589163,5985230,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr2,fr15,fr444,fr244,fr12,fr45,fr38,fr10,fr69,fr90,fr39,fr265,fr266,fr245],[1,288792096,48030165,36859206,251250097,327351167,14042,12268599,156095136,317370256,377893257,996937679,262589163,5985230,135563590,187876634,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr255,fr6,fr7,fr66,fr27,fr9,fr69,fr90,fr267,fr245],[100,28879209600,4803016500,3685920600,13350197405,97860445756,1226859900,15609513600,89774352560,22146914012,19218185336,86918862,70812556020,47919931540,25824321990,598523000,1122179407,2601418900]⟩,⟨[fr528,fr1,fr77,fr78,fr34,fr2,fr244,fr12,fr255,fr6,fr7,fr27,fr9,fr10,fr69,fr90,fr275,fr245],[1,288792096,48030165,36859206,273191965,666971888,12268599,156095136,876790390,242329667,254763434,415707749,505274974,120133247,262589163,5985230,12525577,26014189]⟩,⟨[fr528,fr1,fr77,fr34,fr2,fr3,fr4,fr12,fr6,fr251,fr74,fr283,fr101,fr254,fr49,fr148,fr289,fr265],[6,1732752576,288180990,8111307996,679354884,1719826448,1793438042,936570816,1453978002,150306924,2640565583,35911380,221155236,156085134,2825392978,4534719084,11904779632,6027543278]⟩,⟨[fr528,fr1,fr77,fr34,fr2,fr3,fr4,fr12,fr6,fr74,fr283,fr101,fr254,fr49,fr148,fr289,fr265,fr261],[6,1732752576,288180990,7885847610,3084265668,1419212600,1492824194,936570816,1453978002,2640565583,35911380,221155236,156085134,4027848370,4534719084,14309690416,6027543278,75153462]⟩,⟨[fr528,fr1,fr77,fr34,fr2,fr3,fr4,fr12,fr6,fr74,fr283,fr101,fr254,fr49,fr148,fr289,fr265,fr267],[3,866376288,144090495,3942923805,1166365524,834862070,871667867,468285408,726989001,1539480389,17955690,110577618,78042567,1512901105,2267359542,7781124058,2387492789,37576731]⟩,⟨[fr528,fr1,fr77,fr34,fr2,fr3,fr4,fr12,fr6,fr74,fr283,fr101,fr254,fr49,fr148,fr289,fr265,fr275],[2,577584192,96060330,2628615870,527065476,640078560,664615758,312190272,484659334,1047196221,11970460,73718412,52028378,674585350,1511573028,5103912192,1675165706,25051154]⟩,⟨[fr528,fr1,fr77,fr34,fr2,fr244,fr12,fr5,fr71,fr74,fr283,fr101,fr254,fr285,fr49,fr290,fr291,fr253],[36,10396515456,1729085940,29631265026,12432244548,441669564,5619424896,417182210,51441187812,2423296625,215468280,1326931416,936510804,17515127824,59994870876,29079466648,2423296670,484659334]⟩,⟨[fr534,fr101,fr303,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr81,fr83,fr84,fr91,fr306,fr86,fr308,fr309],[2,96060330,73718412,1666129364,389567020,414104218,312190272,50102308,126680896,484659334,415573464,577584192,2935398316,1261058046,11970460,1925677246,103526057,52028378]⟩,⟨[fr534,fr101,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr81,fr83,fr84,fr91,fr29,fr312,fr86,fr42,fr309],[2,96060330,1666129364,389567020,414104218,312190272,50102308,126680896,484659334,415573464,577584192,2935398316,1261058046,(-67614677),11970460,1925677246,73718412,52028378]⟩,⟨[fr534,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr81,fr91,fr29,fr312,fr86,fr122,fr227,fr309],[2,96060330,73718412,126680896,1539448468,389567020,414104218,312190272,50102308,484659334,542254360,1134377150,(-67614677),11970460,1925677246,2935398316,(-577584192),52028378]⟩,⟨[fr534,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr81,fr91,fr29,fr312,fr86,fr235,fr236,fr309],[2,96060330,73718412,126680896,1539448468,389567020,414104218,312190272,50102308,484659334,542254360,1134377150,(-67614677),11970460,1925677246,(-2742870252),192528064,52028378]⟩,⟨[fr534,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr81,fr91,fr29,fr312,fr86,fr240,fr241,fr309],[2,96060330,73718412,126680896,1539448468,389567020,414104218,312190272,50102308,484659334,542254360,1134377150,(-67614677),11970460,1925677246,2357814124,577584192,52028378]⟩,⟨[fr534,fr303,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr81,fr83,fr84,fr91,fr94,fr316,fr14,fr309,fr86],[2,73718412,1666129364,389567020,414104218,312190272,50102308,126680896,484659334,415573464,577584192,2935398316,1261058046,103526057,11970460,96060330,52028378,1925677246]⟩,⟨[fr534,fr1,fr2,fr3,fr4,fr13,fr5,fr6,fr91,fr319,fr117,fr325,fr327,fr344,fr328,fr158,fr148,fr350],[1,288792096,2758741928,194783510,207052109,156095136,25051154,242329667,1593367646,(-135229354),746770184,48030165,36859206,5985230,26014189,(-755051891),755786514,962838623]⟩,⟨[fr534,fr1,fr37,fr2,fr243,fr3,fr4,fr13,fr5,fr38,fr115,fr319,fr116,fr117,fr330,fr331,fr344,fr332],[10,2887920960,6305290230,10298106920,816234311,315366478,438052468,1560951360,250511540,2423296670,1355635900,(-1352293540),7456516019,7467701840,480301650,368592060,59852300,260141890]⟩,⟨[fr534,fr1,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr91,fr117,fr171,fr42,fr387,fr324,fr178,fr148,fr149],[2,577584192,96060330,1510103782,4007380074,389567020,414104218,312190272,50102308,1676631510,1493540368,(-67614677),73718412,11970460,52028378,1925677246,1511573028,484659334]⟩,⟨[fr542,fr101,fr34,fr2,fr16,fr79,fr13,fr5,fr251,fr38,fr81,fr445,fr83,fr84,fr85,fr86,fr543],[2,102643274,745851133,3460594829,2714697748,1328030552,20000,50350045,3,402285954,634908919,3,76191300,1892961282,22743772,1439480824,74490106]⟩,⟨[fr542,fr101,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr38,fr445,fr83,fr84,fr88,fr85,fr446,fr543],[15,769824555,5593883520,7920625719,1038473503,6882437216,6143312802,6143312802,150000,377625360,3017144655,1587272320,571434750,9544416327,581599161,170578290,8469709536,558675795]⟩,⟨[fr542,fr101,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr84,fr88,fr85,fr446,fr245],[15,769824555,5593883520,7920625719,3049903273,4871007446,6143312802,6143312802,150000,377625360,3017144655,3598702090,571434750,9544416327,1140274956,170578290,8469709536,558675795]⟩,⟨[fr542,fr101,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr84,fr29,fr90,fr446,fr245],[15,769824555,5593883520,7920625719,3049903273,4871007446,6143312802,6143312802,150000,377625360,3017144655,3598702090,571434750,9544416327,1652009826,170578290,8469709536,558675795]⟩,⟨[fr542,fr101,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr29,fr90,fr446,fr122,fr227,fr245],[15,769824555,5593883520,7920625719,3049903273,4871007446,6143312802,6143312802,150000,377625360,3017144655,3598702090,1652009826,170578290,8469709536,9544416327,(-571434750),558675795]⟩,⟨[fr542,fr101,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr29,fr90,fr446,fr235,fr236,fr245],[15,769824555,5593883520,7920625719,3049903273,4871007446,6143312802,6143312802,150000,377625360,3017144655,3598702090,1652009826,170578290,8469709536,(-9353938077),190478250,558675795]⟩,⟨[fr542,fr101,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr29,fr90,fr446,fr240,fr241,fr245],[15,769824555,5593883520,7920625719,3049903273,4871007446,6143312802,6143312802,150000,377625360,3017144655,3598702090,1652009826,170578290,8469709536,8972981577,571434750,558675795]⟩,⟨[fr542,fr101,fr34,fr2,fr13,fr6,fr251,fr7,fr81,fr445,fr83,fr92,fr93,fr96,fr95,fr69,fr245],[1,51321637,221710405,976278531,10000,201142977,25175024,1005412965,1649628311,25175024,38095650,493000183,126040139,966115546,11371886,179108811,37245053]⟩,⟨[fr542,fr101,fr34,fr2,fr13,fr6,fr251,fr7,fr81,fr445,fr83,fr92,fr93,fr96,fr97,fr98,fr245],[1,51321637,221710405,976278531,10000,201142977,25175024,1005412965,1649628311,25175024,38095650,493000183,126040139,966115546,144993153,11371886,37245053]⟩,⟨[fr542,fr101,fr34,fr2,fr13,fr6,fr251,fr7,fr81,fr445,fr83,fr92,fr93,fr96,fr99,fr90,fr245],[1,51321637,221710405,976278531,10000,201142977,25175024,1005412965,1649628311,25175024,38095650,493000183,126040139,966115546,144993153,11371886,37245053]⟩,⟨[fr542,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr81,fr84,fr100,fr14,fr102,fr103,fr449,fr254],[3,114286950,1118776704,454830539,567858630,567858630,30000,75525072,603428931,209127719,2368348973,4053185525,96156628,153964911,1411618256,34115658,1411618256,111735159]⟩]
private theorem frk28:FQ.allOk 17 frc28=true:=by decide +kernel
@[reducible] private noncomputable def frc29:List FQ.C:=[⟨[fr542,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr81,fr84,fr100,fr14,fr103,fr449,fr102,fr254],[3,114286950,1118776704,454830539,567858630,567858630,30000,75525072,603428931,209127719,2368348973,4053185525,96156628,153964911,34115658,1411618256,1411618256,111735159]⟩,⟨[fr542,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr81,fr84,fr100,fr107,fr325,fr109,fr449,fr387],[3,114286950,1118776704,454830539,567858630,567858630,30000,75525072,603428931,209127719,2368348973,4053185525,96156628,1411618256,153964911,34115658,1411618256,111735159]⟩,⟨[fr542,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr81,fr84,fr100,fr325,fr109,fr449,fr107,fr387],[3,114286950,1118776704,454830539,567858630,567858630,30000,75525072,603428931,209127719,2368348973,4053185525,96156628,153964911,34115658,1411618256,1411618256,111735159]⟩,⟨[fr542,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr81,fr100,fr117,fr325,fr113,fr449,fr545,fr387],[3,114286950,1118776704,454830539,567858630,567858630,30000,75525072,603428931,209127719,2368348973,96156628,1593287499,153964911,34115658,1411618256,1411618256,111735159]⟩,⟨[fr542,fr1,fr15,fr3,fr4,fr13,fr5,fr6,fr38,fr445,fr84,fr455,fr135,fr454,fr67,fr14,fr137,fr245],[4,152382600,1551237466,3336740548,353336004,40000,100700096,670537625,134034283,870297702,2599616616,1491702272,517053822,(-2361999974),543946718,205286548,45487544,148980212]⟩,⟨[fr542,fr1,fr101,fr34,fr2,fr3,fr4,fr13,fr5,fr65,fr84,fr454,fr145,fr146,fr254,fr49,fr149,fr291],[5,190478250,256608185,1864627840,2640208573,2047770934,2047770934,50000,125875120,3598702090,2990993859,(-2823236512),550669942,56859430,186225265,182932939,1005714885,2823236512]⟩,⟨[fr542,fr1,fr101,fr2,fr13,fr6,fr251,fr91,fr454,fr117,fr145,fr146,fr254,fr158,fr257,fr148,fr160],[1,38095650,51321637,3179799401,10000,201142977,25175024,2203520870,966115546,2463326925,(-144993153),11371886,37245053,(-528717535),940940522,719740418,2551271414]⟩,⟨[fr542,fr1,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr38,fr445,fr84,fr455,fr454,fr161,fr14,fr162,fr554],[5,190478250,775580733,775675733,3912398774,183143094,50000,125875120,644276848,361438037,958608672,2990993859,1864627840,(-2823236512),550669942,256608185,56859430,186225265]⟩,⟨[fr542,fr1,fr101,fr37,fr2,fr13,fr5,fr6,fr454,fr117,fr171,fr172,fr387,fr178,fr49,fr148,fr464],[1,38095650,51321637,1674845366,1756704275,10000,25175024,201142977,664015258,1859126349,(-94643105),11371886,37245053,2047770934,1674803335,719740418,664015258]⟩,⟨[fr542,fr1,fr101,fr2,fr3,fr4,fr13,fr5,fr6,fr84,fr454,fr171,fr172,fr387,fr178,fr49,fr148,fr465],[5,190478250,256608185,3758985277,1674845366,1674845366,50000,125875120,1005714885,753440451,(-1704459808),364207158,56859430,186225265,1864627840,1674635211,3598702090,1704459808]⟩,⟨[fr542,fr1,fr101,fr34,fr2,fr15,fr3,fr4,fr13,fr6,fr251,fr84,fr454,fr171,fr172,fr387,fr148,fr466],[1,38095650,51321637,6245973808,35338009,4494970081,2279721262,2279721262,10000,201142977,25175024,5316777383,(-2923936608),994867478,11371886,37245053,719740418,2949111632]⟩,⟨[fr542,fr1,fr101,fr34,fr2,fr3,fr4,fr13,fr5,fr65,fr84,fr454,fr171,fr172,fr387,fr49,fr149,fr291],[5,190478250,256608185,1864627840,2640208573,2047770934,2047770934,50000,125875120,3598702090,2990993859,(-2823236512),550669942,56859430,186225265,182932939,1005714885,2823236512]⟩,⟨[fr542,fr1,fr101,fr2,fr13,fr5,fr6,fr91,fr454,fr117,fr171,fr172,fr387,fr178,fr158,fr257,fr148],[1,38095650,51321637,3431549641,10000,25175024,201142977,1674845366,664015258,1859126349,(-94643105),11371886,37245053,2047770934,(-42031),664015258,719740418]⟩,⟨[fr542,fr1,fr16,fr13,fr251,fr81,fr445,fr91,fr468,fr454,fr191,fr117,fr183,fr14,fr98,fr253,fr385],[54,2057165100,6953799729,540000,756022365,8295949623,8178581213,7161105101,23525918753,66172342066,14962486106,66920184102,(-12657061710),2771368398,614081844,603428931,2011232862]⟩,⟨[fr542,fr1,fr13,fr38,fr454,fr117,fr183,fr14,fr98,fr39,fr516,fr517,fr385,fr49,fr186,fr202,fr206],[4,152382600,40000,1439480836,2959558022,8043499376,(-1068461053),205286548,45487544,634908928,2456057542,50350048,148980212,4243155798,3420412812,7748431066,745552612]⟩,⟨[fr542,fr1,fr34,fr444,fr13,fr38,fr117,fr14,fr98,fr39,fr517,fr183,fr385,fr49,fr186,fr208,fr207],[42,1600017300,55701947300,17567042750,420000,15114548778,22306024986,2155508754,477619212,6666543744,1756704275,2997149799,1564292226,70341740070,40039073444,2456057542,98156811836]⟩,⟨[fr542,fr444,fr13,fr38,fr83,fr454,fr117,fr183,fr14,fr98,fr39,fr516,fr385,fr49,fr186,fr202,fr209],[2,2185378034,20000,719740418,76191300,(-428673759),128652848,(-189286210),102643274,22743772,317454464,1756704275,74490106,1592902395,2767557414,1592986457,50350048]⟩,⟨[fr542,fr1,fr37,fr2,fr13,fr38,fr454,fr117,fr183,fr14,fr98,fr39,fr518,fr517,fr385,fr49,fr187],[1,38095650,95064610,1228028771,10000,359870209,646695429,1824486691,(-220518225),51321637,11371886,158727232,520820309,12587512,37245053,1674803335,988810487]⟩,⟨[fr542,fr1,fr34,fr2,fr13,fr6,fr454,fr191,fr117,fr183,fr14,fr98,fr517,fr385,fr158,fr257,fr148],[3,114286950,1118776704,1132814899,30000,603428931,951275800,2551271414,3495839099,(-661554675),153964911,34115658,37762536,111735159,(-5180675651),573650440,2159221254]⟩]
private theorem frk29:FQ.allOk 17 frc29=true:=by decide +kernel
@[reducible] private noncomputable def frc30:List FQ.C:=[⟨[fr542,fr1,fr34,fr2,fr13,fr38,fr454,fr117,fr183,fr14,fr98,fr39,fr523,fr49,fr385,fr207,fr555],[4,152382600,3505704192,6926117004,40000,1439480836,(-935980356),252422620,771188167,205286548,45487544,634908928,50350048,7706214300,148980212,6613044268,432479876]⟩,⟨[fr542,fr1,fr34,fr2,fr444,fr13,fr38,fr84,fr454,fr183,fr14,fr98,fr39,fr49,fr385,fr207,fr209],[4,152382600,1491702272,7026817100,1439480836,40000,1439480836,754578340,(-1439480836),645313047,205286548,45487544,634908928,6699213340,148980212,4095541868,100700096]⟩,⟨[fr542,fr1,fr37,fr15,fr13,fr38,fr91,fr468,fr454,fr117,fr183,fr14,fr98,fr39,fr524,fr525,fr385],[1,38095650,340346385,81789828,10000,359870209,1756593163,994873978,2642506876,1836613673,(-346393345),51321637,11371886,158727232,467990178,25175024,37245053]⟩,⟨[fr542,fr1,fr101,fr16,fr13,fr251,fr81,fr445,fr91,fr468,fr454,fr191,fr117,fr99,fr223,fr253,fr245],[54,2057165100,2771368398,6953799729,540000,756022365,8295949623,8178581213,7161105101,23525918753,66172342066,14962486106,66920184102,12657061710,614081844,603428931,2011232862]⟩,⟨[fr542,fr1,fr101,fr2,fr13,fr38,fr445,fr468,fr454,fr191,fr117,fr99,fr223,fr39,fr516,fr517,fr245],[72,2742886800,3695157864,6785740114,720000,15959344695,6634206902,13952994028,50736607256,26875702446,83900138376,15877312200,818775792,1477050351,6448823434,906300864,2681643816]⟩,⟨[fr542,fr1,fr101,fr34,fr2,fr444,fr13,fr38,fr468,fr454,fr117,fr99,fr223,fr39,fr523,fr49,fr245],[3,114286950,153964911,976017077,234804552,324359907,30000,1079610627,1653261067,4257797934,3495839099,661554675,34115658,476181696,37762536,5779660725,111735159]⟩,⟨[fr542,fr1,fr101,fr37,fr15,fr13,fr38,fr91,fr468,fr454,fr117,fr99,fr223,fr39,fr524,fr525,fr245],[1,38095650,51321637,340346385,81789828,10000,359870209,1756593163,994873978,2642506876,1836613673,346393345,11371886,158727232,467990178,25175024,37245053]⟩,⟨[fr542,fr1,fr101,fr16,fr13,fr251,fr81,fr445,fr91,fr468,fr454,fr191,fr117,fr90,fr225,fr253,fr245],[54,2057165100,2771368398,6953799729,540000,756022365,8295949623,8178581213,7161105101,23525918753,66172342066,14962486106,66920184102,614081844,12657061710,603428931,2011232862]⟩,⟨[fr542,fr1,fr101,fr2,fr13,fr38,fr445,fr468,fr454,fr191,fr117,fr90,fr225,fr39,fr516,fr517,fr245],[72,2742886800,3695157864,6785740114,720000,15959344695,6634206902,13952994028,50736607256,26875702446,83900138376,818775792,15877312200,1477050351,6448823434,906300864,2681643816]⟩,⟨[fr542,fr1,fr101,fr34,fr2,fr444,fr13,fr38,fr468,fr454,fr117,fr90,fr225,fr39,fr523,fr49,fr245],[3,114286950,153964911,976017077,234804552,324359907,30000,1079610627,1653261067,4257797934,3495839099,34115658,661554675,476181696,37762536,5779660725,111735159]⟩,⟨[fr542,fr1,fr101,fr37,fr15,fr13,fr38,fr91,fr468,fr454,fr117,fr90,fr225,fr39,fr524,fr525,fr245],[1,38095650,51321637,340346385,81789828,10000,359870209,1756593163,994873978,2642506876,1836613673,11371886,346393345,158727232,467990178,25175024,37245053]⟩,⟨[fr542,fr101,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr38,fr445,fr455,fr454,fr226,fr227,fr162,fr554,fr228],[5,256608185,775580733,775675733,3912398774,183143094,50000,125875120,644276848,361438037,958608672,1864627840,(-2823236512),(-3181472109),(-190478250),56859430,186225265,550669942]⟩,⟨[fr542,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr38,fr445,fr455,fr454,fr226,fr227,fr162,fr554,fr229,fr14],[5,775580733,775675733,3912398774,183143094,50000,125875120,644276848,361438037,958608672,1864627840,(-2823236512),(-3181472109),(-190478250),56859430,186225265,550669942,256608185]⟩,⟨[fr542,fr101,fr16,fr13,fr251,fr81,fr445,fr91,fr468,fr454,fr191,fr226,fr227,fr162,fr554,fr230,fr253],[54,2771368398,6953799729,540000,756022365,8295949623,8178581213,7161105101,23525918753,66172342066,14962486106,64863019002,(-2057165100),614081844,2011232862,12657061710,603428931]⟩,⟨[fr542,fr101,fr2,fr13,fr38,fr445,fr468,fr454,fr191,fr226,fr227,fr162,fr554,fr230,fr39,fr516,fr517],[72,3695157864,6785740114,720000,15959344695,6634206902,13952994028,50736607256,26875702446,81157251576,(-2742886800),818775792,2681643816,15877312200,1477050351,6448823434,906300864]⟩,⟨[fr542,fr101,fr34,fr2,fr13,fr38,fr81,fr454,fr191,fr224,fr226,fr227,fr162,fr554,fr230,fr39,fr523],[6,307929822,2600753968,1118328918,60000,1632242105,1053958298,(-755250720),2626340788,1328901160,6763104298,(-228573900),68231316,223470318,1323109350,425384243,75525072]⟩,⟨[fr542,fr101,fr37,fr15,fr13,fr38,fr91,fr468,fr454,fr226,fr227,fr162,fr554,fr230,fr39,fr524,fr525],[1,51321637,340346385,81789828,10000,359870209,1756593163,994873978,2642506876,1798518023,(-38095650),11371886,37245053,346393345,158727232,467990178,25175024]⟩,⟨[fr542,fr101,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr38,fr445,fr455,fr454,fr235,fr236,fr162,fr554,fr237],[5,256608185,775580733,775675733,3912398774,183143094,50000,125875120,644276848,361438037,958608672,1864627840,(-2823236512),(-3117979359),63492750,56859430,186225265,550669942]⟩,⟨[fr542,fr2,fr3,fr13,fr5,fr6,fr38,fr445,fr468,fr455,fr454,fr191,fr235,fr236,fr162,fr554,fr238,fr14],[28,7342506980,18436152148,280000,704900672,2780587526,2851415830,4816633348,1223839830,9218076074,(-10363189932),1301388934,(-11462174660),355559400,318412808,1042861484,1959031097,1437005836]⟩,⟨[fr542,fr101,fr34,fr16,fr13,fr6,fr251,fr38,fr445,fr468,fr454,fr191,fr235,fr236,fr162,fr554,fr239],[3,153964911,287991412,377696041,30000,249383406,75525072,354045525,483710068,755260220,1857595664,1040750974,2211246647,38095650,34115658,111735159,434979459]⟩,⟨[fr542,fr101,fr34,fr2,fr3,fr13,fr5,fr6,fr38,fr445,fr468,fr455,fr454,fr191,fr240,fr241,fr162,fr554],[42,2155508754,3918062194,22767947052,15900041640,420000,1057351008,4170881289,4277123745,7224950022,3794790842,7950020820,(-3790598316),7829176692,454335014,1600017300,477619212,1564292226]⟩,⟨[fr568,fr101,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr84,fr88,fr85,fr446,fr543],[60,3306886200,86275173540,30751826616,12220561732,20309770664,29708605248,25346521608,6000,1569612540,2336692620,15273019720,2270097660,39409722228,2559067209,525611640,35582790384,2678044440]⟩,⟨[fr568,fr101,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr84,fr88,fr85,fr446,fr245],[60,3306886200,86275173540,30751826616,12220561732,20309770664,29708605248,25346521608,6000,1569612540,2336692620,15273019720,2270097660,39409722228,5237111649,525611640,35582790384,2678044440]⟩,⟨[fr568,fr101,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr84,fr29,fr90,fr446,fr245],[60,3306886200,86275173540,30751826616,12220561732,20309770664,29708605248,25346521608,6000,1569612540,2336692620,15273019720,2270097660,39409722228,6813946569,525611640,35582790384,2678044440]⟩,⟨[fr568,fr101,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr29,fr90,fr446,fr122,fr227,fr245],[60,3306886200,86275173540,30751826616,12220561732,20309770664,29708605248,25346521608,6000,1569612540,2336692620,15273019720,6813946569,525611640,35582790384,39409722228,(-2270097660),2678044440]⟩,⟨[fr568,fr101,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr29,fr90,fr446,fr235,fr236,fr245],[60,3306886200,86275173540,30751826616,12220561732,20309770664,29708605248,25346521608,6000,1569612540,2336692620,15273019720,6813946569,525611640,35582790384,(-38653023008),756699220,2678044440]⟩,⟨[fr568,fr101,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr29,fr90,fr446,fr240,fr241,fr245],[60,3306886200,86275173540,30751826616,12220561732,20309770664,29708605248,25346521608,6000,1569612540,2336692620,15273019720,6813946569,525611640,35582790384,37139624568,2270097660,2678044440]⟩,⟨[fr568,fr101,fr2,fr3,fr13,fr251,fr65,fr38,fr81,fr445,fr83,fr84,fr91,fr92,fr96,fr95,fr69,fr245],[4,220459080,9731879252,290805576,400,104640836,1427512700,155779508,1001609720,104640836,151339844,518983364,5856319072,2636040600,3952808328,35040776,705024949,178536296]⟩,⟨[fr568,fr101,fr2,fr3,fr13,fr251,fr65,fr38,fr81,fr445,fr83,fr91,fr92,fr93,fr96,fr97,fr98,fr245],[4,220459080,10250862616,290805576,400,104640836,1946496064,155779508,482626356,104640836,151339844,6375302436,2117057236,518983364,3952808328,599902621,35040776,178536296]⟩,⟨[fr568,fr101,fr2,fr3,fr13,fr251,fr65,fr38,fr81,fr445,fr83,fr91,fr92,fr93,fr96,fr99,fr90,fr245],[4,220459080,10250862616,290805576,400,104640836,1946496064,155779508,482626356,104640836,151339844,6375302436,2117057236,518983364,3952808328,599902621,35040776,178536296]⟩,⟨[fr568,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr84,fr91,fr100,fr14,fr102,fr103,fr449,fr254],[2,75669922,1192633168,1917538162,536023737,390620949,200,52320418,1371522464,77889754,2819444836,1683205950,58898767,110229540,988410844,17520388,988410844,89268148]⟩]
private theorem frk30:FQ.allOk 17 frc30=true:=by decide +kernel
@[reducible] private noncomputable def frc31:List FQ.C:=[⟨[fr568,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr84,fr91,fr100,fr14,fr103,fr449,fr102,fr254],[2,75669922,1192633168,1917538162,536023737,390620949,200,52320418,1371522464,77889754,2819444836,1683205950,58898767,110229540,17520388,988410844,988410844,89268148]⟩,⟨[fr568,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr84,fr91,fr100,fr107,fr325,fr109,fr449,fr387],[2,75669922,1192633168,1917538162,536023737,390620949,200,52320418,1371522464,77889754,2819444836,1683205950,58898767,988410844,110229540,17520388,988410844,89268148]⟩,⟨[fr568,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr84,fr91,fr100,fr325,fr109,fr449,fr107,fr387],[2,75669922,1192633168,1917538162,536023737,390620949,200,52320418,1371522464,77889754,2819444836,1683205950,58898767,110229540,17520388,988410844,988410844,89268148]⟩,⟨[fr568,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr91,fr100,fr117,fr325,fr113,fr449,fr545,fr387],[2,75669922,1192633168,1917538162,536023737,390620949,200,52320418,1371522464,77889754,1683205950,58898767,1134198540,110229540,17520388,988410844,988410844,89268148]⟩,⟨[fr568,fr1,fr15,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr91,fr455,fr135,fr454,fr67,fr14,fr137,fr245],[12,454019532,58869201234,21706375198,4908250194,1200,313922508,467338524,3054603944,15229724924,25217888846,7962854138,19504500026,(-11017458082),5263689319,661377240,105122328,535608888]⟩,⟨[fr568,fr1,fr101,fr15,fr3,fr4,fr13,fr5,fr65,fr84,fr454,fr145,fr146,fr254,fr149,fr291,fr457,fr569],[1,37834961,55114770,632499625,665986902,593285508,100,26160209,763650986,789837224,(-678468247),92210341,8760194,44634074,38944877,678468247,427108703,1437919559]⟩,⟨[fr568,fr1,fr101,fr37,fr2,fr3,fr13,fr5,fr65,fr454,fr117,fr145,fr146,fr254,fr458,fr49,fr572,fr573],[16,605359376,881836320,23785610484,35955120768,1163222304,1600,262783836,10660620696,778897540,10631383400,1718807655,140163104,714145184,19356346124,27850278512,155779508,10660620696]⟩,⟨[fr568,fr1,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr455,fr454,fr161,fr14,fr162,fr554],[60,2270097660,106584944204,10442055952,12220561732,50018375912,5036750944,6000,1569612540,2336692620,15273019720,37139624568,20309770664,(-35582790384),6813946569,3306886200,525611640,2678044440]⟩,⟨[fr568,fr1,fr101,fr15,fr3,fr4,fr13,fr5,fr6,fr7,fr445,fr84,fr91,fr454,fr171,fr172,fr387,fr388],[16,605359376,881836320,39483268260,11823194738,10659972434,1600,418563344,623118032,51355916578,21191444118,33309299916,3502212918,(-21191444118),3767502421,140163104,714145184,19504500026]⟩,⟨[fr568,fr1,fr101,fr37,fr2,fr3,fr13,fr5,fr6,fr91,fr454,fr117,fr171,fr172,fr387,fr178,fr148,fr464],[4,151339844,220459080,7237949144,14081995724,290805576,400,104640836,155779508,6962569628,2697118296,7662633672,(-390620949),35040776,178536296,8448840536,3054603944,2697118296]⟩,⟨[fr568,fr1,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr84,fr91,fr454,fr171,fr172,fr387,fr148,fr465],[20,756699220,1102295400,27740905184,11268094868,9902868416,8448840536,2000,523204180,778897540,12379874856,1017485996,(-11860930128),2271315523,175203880,892681480,15273019720,11860930128]⟩,⟨[fr568,fr1,fr101,fr34,fr2,fr15,fr3,fr4,fr13,fr6,fr251,fr84,fr454,fr171,fr172,fr387,fr148,fr466],[4,151339844,220459080,18911949544,27392688,18808544208,9829617612,9538812036,400,155779508,104640836,22290589864,(-12279493472),4169503397,35040776,178536296,3054603944,12384134308]⟩,⟨[fr568,fr1,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr81,fr84,fr454,fr171,fr172,fr387,fr149,fr291],[20,756699220,1102295400,28758391180,10250608872,9902868416,8448840536,2000,523204180,14255533724,1017485996,12379874856,(-11860930128),2271315523,175203880,892681480,778897540,11860930128]⟩,⟨[fr568,fr1,fr2,fr3,fr13,fr251,fr445,fr468,fr454,fr191,fr117,fr183,fr14,fr98,fr572,fr385,fr186,fr202],[24,908039064,3012469950,1744833456,2400,394175754,5330310348,9863161991,25821697689,9111276855,25801129894,(-5468769822),1322754480,210244656,233669262,1071217776,45935753471,41366435456]⟩,⟨[fr568,fr1,fr3,fr13,fr251,fr445,fr468,fr454,fr191,fr117,fr183,fr14,fr98,fr572,fr385,fr186,fr579,fr202],[1284,48580089924,93348589896,128400,25607107764,288184073568,462660023431,1165316107449,486700194255,1208147583854,(-256429546077),70767364680,11248089096,7982600592,57310151016,2374468847911,18074819700,2160888151096]⟩,⟨[fr568,fr1,fr15,fr3,fr13,fr251,fr91,fr454,fr117,fr183,fr14,fr98,fr572,fr385,fr148,fr585,fr586,fr207],[203,7680497083,16057836935,14758382982,20300,36325631544,369408245556,77510575079,270142301968,72528606528,11188298310,1778319382,8236988707,9060717022,72651263088,39252097824,25042144797,989495079391]⟩,⟨[fr568,fr1,fr15,fr3,fr13,fr251,fr91,fr454,fr224,fr117,fr183,fr14,fr98,fr572,fr385,fr187,fr148,fr206],[32,1210718752,198643145252,2326444608,3200,525567672,254343702276,2083362752,61992269196,270282978928,(-73658545431),1763672640,280326208,311559016,1428290368,82262375244,21321241392,265467409340]⟩,⟨[fr568,fr1,fr15,fr3,fr13,fr251,fr91,fr454,fr117,fr183,fr14,fr98,fr572,fr385,fr187,fr148,fr585,fr207],[512,19371500032,140669133428,37223113728,51200,70401351948,1031878045812,95326073228,481006972696,107802858921,28218762240,4485219328,4984944256,22852645888,200337158376,341139862272,61992269196,1393817947396]⟩,⟨[fr568,fr1,fr15,fr3,fr13,fr91,fr454,fr224,fr117,fr183,fr14,fr98,fr572,fr385,fr187,fr148,fr587,fr206],[32,1210718752,224395961180,2326444608,3200,280096518204,1557795080,70401351948,302868174592,(-84564074625),1763672640,280326208,311559016,1428290368,91722593340,21321241392,525567672,313294067492]⟩]
private theorem frk31:FQ.allOk 17 frc31=true:=by decide +kernel
@[reducible] private noncomputable def frc32:List FQ.C:=[⟨[fr568,fr1,fr15,fr3,fr13,fr251,fr65,fr91,fr454,fr224,fr117,fr183,fr14,fr98,fr572,fr385,fr206,fr494],[16,605359376,30769593256,1163222304,1600,262783836,10660620696,58619871768,1041681376,17285738724,80299905968,(-19691277873),881836320,140163104,155779508,714145184,64181725300,27420791748]⟩,⟨[fr568,fr1,fr2,fr3,fr13,fr251,fr81,fr454,fr117,fr183,fr14,fr98,fr572,fr385,fr290,fr207,fr494,fr591],[4,151339844,6952205463,290805576,400,65695959,6962569628,260420344,2789237768,478973883,220459080,35040776,38944877,178536296,4297414454,5561742080,8545861836,6012098580]⟩,⟨[fr568,fr1,fr37,fr2,fr3,fr13,fr251,fr81,fr454,fr117,fr183,fr14,fr98,fr572,fr385,fr290,fr207,fr592],[4,151339844,8545861836,6952205463,290805576,400,65695959,6962569628,260420344,2789237768,478973883,220459080,35040776,38944877,178536296,4297414454,5561742080,2533763256]⟩,⟨[fr568,fr1,fr3,fr13,fr38,fr445,fr454,fr191,fr117,fr183,fr14,fr98,fr39,fr516,fr517,fr385,fr186,fr202],[28,1059378908,2035639032,2800,3811117912,4586663928,12456307568,7692695308,40791394696,(-6396775903),1543213560,245285432,2720661356,13380542236,366242926,1249754072,67022832124,77594720284]⟩,⟨[fr568,fr1,fr37,fr2,fr3,fr13,fr38,fr91,fr454,fr117,fr183,fr14,fr98,fr39,fr517,fr385,fr187,fr464],[4,151339844,9330765864,11884538168,290805576,400,1527301972,6962569628,4789935016,11848267112,(-913825129),220459080,35040776,1371522464,52320418,178536296,10541657256,4266730836]⟩,⟨[fr568,fr1,fr2,fr3,fr13,fr38,fr91,fr454,fr117,fr183,fr14,fr98,fr39,fr518,fr385,fr187,fr519,fr408],[20,756699220,51050996824,1454027880,2000,7636509860,34812848140,18265999190,47873983780,(-6562386125),1102295400,175203880,6857612320,13656717810,892681480,19711174770,460928138,398652096]⟩,⟨[fr568,fr1,fr2,fr3,fr13,fr38,fr91,fr454,fr117,fr183,fr14,fr98,fr39,fr518,fr385,fr187,fr465,fr409],[4,151339844,14081995724,290805576,400,1527301972,6962569628,887631010,4043659100,(-390620949),220459080,35040776,1371522464,1809487286,178536296,3020378678,921856276,104640836]⟩,⟨[fr568,fr1,fr2,fr3,fr13,fr38,fr91,fr454,fr117,fr183,fr14,fr98,fr39,fr518,fr516,fr385,fr187,fr522],[4,151339844,12482516312,290805576,400,1527301972,7161895676,2656569598,7581536276,(-913825129),220459080,35040776,1371522464,2332691466,847082312,178536296,4141561002,52320418]⟩,⟨[fr568,fr1,fr2,fr3,fr13,fr38,fr84,fr454,fr183,fr14,fr98,fr39,fr423,fr466,fr523,fr385,fr49,fr207],[6,227009766,15142826630,436208364,600,2290952958,1052378592,(-2227487106),1735433058,330688620,52561164,2057283696,867643534,1442680836,78480627,267804444,14323791352,12424683006]⟩,⟨[fr568,fr1,fr37,fr15,fr3,fr13,fr38,fr91,fr468,fr454,fr117,fr183,fr14,fr98,fr39,fr524,fr525,fr385],[12,454019532,25664916512,1752651828,872416728,1200,4581905916,22640360712,12468755444,32951292120,22832753704,(-4311087927),661377240,105122328,4114567392,6024586752,313922508,535608888]⟩,⟨[fr568,fr1,fr101,fr15,fr444,fr3,fr13,fr251,fr445,fr91,fr468,fr191,fr117,fr99,fr223,fr572,fr245,fr186],[32,1210718752,1763672640,138674081985,4974987577,2326444608,3200,525567672,7107080464,958360977,3332901763,46577299392,4815569588,7291693096,280326208,311559016,1428290368,50471329426]⟩,⟨[fr568,fr1,fr101,fr37,fr2,fr3,fr13,fr251,fr91,fr468,fr454,fr117,fr99,fr223,fr572,fr245,fr187,fr148],[12,454019532,661377240,10311618704,25059099033,872416728,1200,197087877,20887708884,5561742080,17466487272,19491197464,2734384911,105122328,116834631,535608888,7601289768,7995465522]⟩,⟨[fr568,fr1,fr101,fr15,fr3,fr13,fr251,fr65,fr91,fr454,fr224,fr117,fr99,fr223,fr572,fr245,fr187,fr482],[32,1210718752,1763672640,198643145252,2326444608,3200,525567672,21321241392,254343702276,2083362752,61992269196,270282978928,73658545431,280326208,311559016,1428290368,82262375244,265467409340]⟩,⟨[fr568,fr1,fr101,fr37,fr2,fr3,fr13,fr251,fr81,fr454,fr117,fr483,fr223,fr572,fr245,fr290,fr291,fr484],[4,151339844,220459080,6012098580,6952205463,290805576,400,65695959,6962569628,(-1006461284),255474512,795694290,35040776,38944877,178536296,4297414454,1266881628,6828623708]⟩,⟨[fr568,fr1,fr101,fr15,fr444,fr3,fr13,fr38,fr91,fr454,fr191,fr117,fr99,fr223,fr39,fr517,fr245,fr186],[4,151339844,220459080,14634591872,1037095172,290805576,400,1527301972,381857468,(-513890992),5303826008,1240615096,913825129,35040776,1371522464,52320418,178536296,5369820768]⟩,⟨[fr568,fr1,fr101,fr37,fr2,fr3,fr13,fr38,fr91,fr454,fr117,fr99,fr223,fr39,fr518,fr517,fr245,fr187],[4,151339844,220459080,797304192,11884538168,290805576,400,1527301972,6962569628,2656569598,7581536276,913825129,35040776,1371522464,2133365418,52320418,178536296,4141561002]⟩,⟨[fr568,fr1,fr101,fr2,fr3,fr13,fr38,fr91,fr468,fr191,fr224,fr117,fr99,fr223,fr39,fr423,fr523,fr245],[12,454019532,661377240,14930565515,872416728,1200,4581905916,6145867449,523204180,5322639748,2437278076,14461486824,2741475387,105122328,4114567392,3409492477,156961254,535608888]⟩,⟨[fr568,fr1,fr101,fr37,fr15,fr3,fr13,fr38,fr91,fr468,fr454,fr117,fr99,fr223,fr39,fr524,fr525,fr245],[12,454019532,661377240,25664916512,1752651828,872416728,1200,4581905916,22640360712,12468755444,32951292120,22832753704,4311087927,105122328,4114567392,6024586752,313922508,535608888]⟩,⟨[fr568,fr1,fr101,fr37,fr2,fr3,fr13,fr251,fr445,fr91,fr468,fr454,fr191,fr117,fr90,fr225,fr572,fr245],[12,454019532,661377240,14590793708,10644871005,872416728,1200,197087877,2665155174,9138636030,5693133998,15195507852,2270979420,14423670952,105122328,2734384911,116834631,535608888]⟩,⟨[fr568,fr1,fr101,fr37,fr2,fr15,fr3,fr13,fr38,fr454,fr191,fr117,fr90,fr225,fr39,fr518,fr517,fr245],[4,151339844,220459080,4998833152,2160927872,4081593044,290805576,400,1527301972,1276049264,2761040668,4820495608,35040776,913825129,1371522464,752845084,52320418,178536296]⟩,⟨[fr568,fr1,fr101,fr2,fr3,fr13,fr38,fr91,fr468,fr191,fr224,fr117,fr90,fr225,fr39,fr423,fr523,fr245],[12,454019532,661377240,14930565515,872416728,1200,4581905916,6145867449,523204180,5322639748,2437278076,14461486824,105122328,2741475387,4114567392,3409492477,156961254,535608888]⟩,⟨[fr568,fr1,fr101,fr37,fr15,fr3,fr13,fr38,fr91,fr468,fr454,fr117,fr90,fr225,fr39,fr524,fr525,fr245],[12,454019532,661377240,25664916512,1752651828,872416728,1200,4581905916,22640360712,12468755444,32951292120,22832753704,105122328,4311087927,4114567392,6024586752,313922508,535608888]⟩,⟨[fr568,fr101,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr445,fr455,fr454,fr226,fr227,fr162,fr554,fr228],[60,3306886200,106584944204,10442055952,12220561732,50018375912,5036750944,6000,1569612540,2336692620,15273019720,20309770664,(-35582790384),(-39409722228),(-2270097660),525611640,2678044440,6813946569]⟩,⟨[fr568,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr445,fr455,fr454,fr226,fr227,fr162,fr554,fr229,fr14],[60,106584944204,10442055952,12220561732,50018375912,5036750944,6000,1569612540,2336692620,15273019720,20309770664,(-35582790384),(-39409722228),(-2270097660),525611640,2678044440,6813946569,3306886200]⟩,⟨[fr568,fr101,fr37,fr2,fr3,fr13,fr251,fr445,fr91,fr468,fr454,fr191,fr226,fr227,fr162,fr554,fr230,fr572],[12,661377240,14590793708,10644871005,872416728,1200,197087877,2665155174,9138636030,5693133998,15195507852,2270979420,13969651420,(-454019532),105122328,535608888,2734384911,116834631]⟩,⟨[fr568,fr101,fr37,fr2,fr15,fr3,fr13,fr38,fr454,fr191,fr226,fr227,fr162,fr554,fr230,fr39,fr518,fr517],[4,220459080,4998833152,2160927872,4081593044,290805576,400,1527301972,1276049264,2761040668,4669155764,(-151339844),35040776,178536296,913825129,1371522464,752845084,52320418]⟩,⟨[fr568,fr101,fr2,fr3,fr13,fr38,fr91,fr468,fr191,fr224,fr226,fr227,fr162,fr554,fr230,fr39,fr423,fr523],[12,661377240,14930565515,872416728,1200,4581905916,6145867449,523204180,5322639748,2437278076,14007467292,(-454019532),105122328,535608888,2741475387,4114567392,3409492477,156961254]⟩,⟨[fr568,fr101,fr37,fr15,fr3,fr13,fr38,fr91,fr468,fr454,fr226,fr227,fr162,fr554,fr230,fr39,fr524,fr525],[12,661377240,25664916512,1752651828,872416728,1200,4581905916,22640360712,12468755444,32951292120,22378734172,(-454019532),105122328,535608888,4311087927,4114567392,6024586752,313922508]⟩,⟨[fr568,fr101,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr445,fr455,fr454,fr235,fr236,fr162,fr554,fr237],[60,3306886200,106584944204,10442055952,12220561732,50018375912,5036750944,6000,1569612540,2336692620,15273019720,20309770664,(-35582790384),(-38653023008),756699220,525611640,2678044440,6813946569]⟩,⟨[fr568,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr445,fr468,fr455,fr191,fr235,fr236,fr162,fr554,fr238,fr14],[144,237114083168,95794957128,45643910826,8422033746,14400,3767070096,5608062288,36655247328,16677228500,13376438172,31700842902,11321224624,1816078128,1261467936,6427306656,(-3163118205),7936526880]⟩,⟨[fr568,fr101,fr37,fr2,fr3,fr13,fr251,fr38,fr445,fr91,fr468,fr454,fr191,fr235,fr236,fr162,fr554,fr239],[12,661377240,15369691248,3284289252,872416728,1200,313922508,467338524,2743044928,5945156116,3745890148,8808548024,3049876960,9136047008,151339844,105122328,535608888,1799707863]⟩,⟨[fr568,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr445,fr468,fr455,fr454,fr191,fr240,fr241,fr162,fr554],[24,1322754480,40221929018,13857080718,9716063941,1403672291,2400,627845016,934677048,6109207888,2428080505,3283779097,(-2108745470),4229101082,319430480,908039064,210244656,1071217776]⟩]
private theorem frk32:FQ.allOk 17 frc32=true:=by decide +kernel
@[reducible] private noncomputable def frc33:List FQ.C:=[⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr263,fr45,fr38,fr264,fr9,fr10,fr29,fr98,fr265,fr266,fr254],[4,60000000080,192097972,147323224,1005586532,49640252,60000000000,728302134,210,64,241682378,210,1270178078,3986948948,(-1050265807),23908152,751518150,50101210,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr6,fr263,fr45,fr38,fr264,fr9,fr10,fr29,fr98,fr265,fr266,fr84,fr245],[4,60000000080,192097972,147323224,1005586532,49640252,728302134,210,64,241682378,210,1270178078,3986948948,(-1050265807),23908152,751518150,50101210,60000000000,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr263,fr45,fr38,fr264,fr9,fr10,fr67,fr223,fr265,fr266,fr245],[4,60000000080,192097972,147323224,1005586532,49640252,60000000000,728302134,210,64,241682378,210,1270178078,3986948948,(-1050265807),23908152,751518150,50101210,104127252]⟩,⟨[fr242,fr1,fr77,fr78,fr2,fr244,fr12,fr6,fr263,fr45,fr38,fr264,fr9,fr10,fr69,fr90,fr265,fr266,fr245],[4,60000000080,192097972,147323224,1005586532,49640252,60000000000,728302134,210,64,241682378,210,1270178078,3986948948,1050265807,23908152,751518150,50101210,104127252]⟩,⟨[fr242,fr1,fr77,fr79,fr4,fr12,fr5,fr6,fr286,fr27,fr283,fr101,fr254,fr49,fr285,fr148,fr256,fr287,fr288],[1,15000000020,48024493,2370354612,12410063,15000000000,25050605,242496128,1774196575,620978058,5977038,36830806,26031813,1957945203,755930227,755930228,1774196575,1774196575,3560803214]⟩,⟨[fr302,fr101,fr303,fr2,fr16,fr244,fr13,fr5,fr6,fr304,fr38,fr305,fr71,fr83,fr84,fr91,fr306,fr86,fr307],[8,384195944,294646448,24206814344,15983090404,99280504,120000000000,200404838,1400160775,2,539808249,2,4967825320,120000000160,126119996424,5045417698,47816304,6047441816,208254504]⟩,⟨[fr302,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr83,fr84,fr91,fr88,fr306,fr311,fr307],[20,960489860,736616120,3563534196,20807506280,7743344948,7991546208,300000000000,501012100,4849922560,19546621592,11555075384,300000000400,308172932748,9050010044,890882289,119540760,11555075384,520636260]⟩,⟨[fr302,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr83,fr84,fr91,fr88,fr306,fr311,fr309],[20,960489860,736616120,3563534196,20807506280,7743344948,7991546208,300000000000,501012100,4849922560,19546621592,11555075384,300000000400,308172932748,9050010044,890882289,119540760,11555075384,520636260]⟩,⟨[fr302,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr83,fr84,fr91,fr29,fr312,fr311,fr42,fr309],[20,960489860,3563534196,20807506280,7743344948,7991546208,300000000000,501012100,4849922560,19546621592,11555075384,300000000400,308172932748,9050010044,1249504569,119540760,11555075384,736616120,520636260]⟩,⟨[fr302,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr91,fr29,fr312,fr311,fr122,fr227,fr309],[20,960489860,736616120,3563534196,20807506280,7743344948,7991546208,300000000000,501012100,4849922560,19546621592,11555075384,9050010044,1249504569,119540760,11555075384,308172932748,(-300000000400),520636260]⟩,⟨[fr302,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr91,fr29,fr312,fr311,fr235,fr236,fr309],[60,2881469580,2209848360,10690602588,62422518840,23230034844,23974638624,900000000000,1503036300,14549767680,58639864776,34665226152,27150030132,3748513707,358622280,34665226152,(-624518797844),300000000400,1561908780]⟩,⟨[fr302,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr91,fr29,fr312,fr311,fr240,fr241,fr309],[20,960489860,736616120,3563534196,20807506280,7743344948,7991546208,300000000000,501012100,4849922560,19546621592,11555075384,9050010044,1249504569,119540760,11555075384,8172932348,300000000400,520636260]⟩,⟨[fr302,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr83,fr84,fr91,fr316,fr67,fr14,fr309,fr311],[20,736616120,3563534196,20807506280,7743344948,7991546208,300000000000,501012100,4849922560,19546621592,11555075384,300000000400,308172932748,9050010044,119540760,890882289,960489860,520636260,11555075384]⟩,⟨[fr302,fr101,fr303,fr2,fr16,fr244,fr13,fr304,fr38,fr81,fr305,fr83,fr84,fr91,fr93,fr96,fr316,fr69,fr309],[4,192097972,147323224,13621418704,4385084504,49640252,60000000000,100202420,969984512,783144628,100202420,60000000080,57012556396,5245822500,2622911232,3686341688,23908152,821383003,104127252]⟩,⟨[fr302,fr101,fr303,fr2,fr16,fr244,fr13,fr304,fr38,fr81,fr305,fr83,fr84,fr91,fr93,fr96,fr97,fr254,fr309],[4,192097972,147323224,13621418704,4385084504,49640252,60000000000,100202420,969984512,783144628,100202420,60000000080,57012556396,5245822500,2622911232,3686341688,749658547,23908152,104127252]⟩,⟨[fr302,fr101,fr303,fr2,fr16,fr244,fr13,fr304,fr38,fr81,fr305,fr83,fr84,fr91,fr93,fr96,fr99,fr312,fr309],[4,192097972,147323224,13621418704,4385084504,49640252,60000000000,100202420,969984512,783144628,100202420,60000000080,57012556396,5245822500,2622911232,3686341688,749658547,23908152,104127252]⟩,⟨[fr302,fr1,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr84,fr91,fr319,fr14,fr320,fr333,fr321,fr334,fr324],[3,45000000060,5197080872,2696932339,583747973,620978162,45000000000,75151815,727488384,812813916,3536954929,1892031636,(-405804797),144073479,110492418,1444384423,17931114,1444384423,78095439]⟩,⟨[fr302,fr1,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr84,fr91,fr319,fr14,fr320,fr321,fr334,fr333,fr324],[3,45000000060,5197080872,2696932339,583747973,620978162,45000000000,75151815,727488384,812813916,3536954929,1892031636,(-405804797),144073479,110492418,17931114,1444384423,1444384423,78095439]⟩,⟨[fr302,fr1,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr84,fr91,fr319,fr343,fr325,fr42,fr341,fr334,fr326],[3,45000000060,5197080872,2696932339,583747973,620978162,45000000000,75151815,727488384,812813916,3536954929,1892031636,(-405804797),1444384423,144073479,110492418,17931114,1444384423,78095439]⟩,⟨[fr302,fr1,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr84,fr91,fr319,fr325,fr42,fr341,fr334,fr343,fr326],[3,45000000060,5197080872,2696932339,583747973,620978162,45000000000,75151815,727488384,812813916,3536954929,1892031636,(-405804797),144073479,110492418,17931114,1444384423,1444384423,78095439]⟩]
private theorem frk33:FQ.allOk 18 frc33=true:=by decide +kernel
@[reducible] private noncomputable def frc34:List FQ.C:=[⟨[fr302,fr1,fr34,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr319,fr117,fr325,fr327,fr344,fr334,fr348,fr328,fr349],[3,45000000060,3305049236,4588963975,583747973,620978162,45000000000,75151815,727488384,812813916,(-405804797),2240582763,144073479,110492418,17931114,4042924859,4042924859,78095439,5197080872]⟩,⟨[fr302,fr1,fr37,fr2,fr244,fr13,fr65,fr305,fr319,fr117,fr325,fr327,fr344,fr328,fr350,fr352,fr49,fr353,fr354],[1,15000000020,1010848365,1774196680,12410063,15000000000,129665103,125253025,572736555,746860921,48024493,36830806,5977038,26031813,254918128,2124014462,2503310488,25050605,208414762]⟩,⟨[fr302,fr1,fr303,fr15,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr84,fr91,fr135,fr379,fr67,fr14,fr380,fr309],[12,180000000240,441969672,24072056946,9520215064,9669135820,180000000000,300607260,2909953536,19039285098,9370149278,9777967504,7568126544,12185520238,(-9370149278),3186806789,576293916,71724456,312381756]⟩,⟨[fr302,fr1,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr84,fr91,fr379,fr145,fr245,fr326],[20,300000000400,960489860,736616120,3563534196,20807506280,7743344948,7991546208,300000000000,501012100,4849922560,19546621592,11555075384,8172932348,9050010044,(-11555075384),1249504569,119540760,520636260]⟩,⟨[fr302,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr84,fr91,fr379,fr161,fr14,fr320,fr385,fr328],[20,300000000400,3563534196,20807506280,7743344948,7991546208,300000000000,501012100,4849922560,19546621592,11555075384,8172932348,9050010044,(-11555075384),1249504569,960489860,736616120,119540760,520636260]⟩,⟨[fr302,fr1,fr101,fr34,fr3,fr13,fr5,fr6,fr7,fr305,fr84,fr386,fr379,fr171,fr42,fr387,fr324,fr388,fr174],[4,60000000080,192097972,1189224400,3523573234,60000000000,100202420,969984512,7079760328,3367827080,7321423962,1786606743,(-5154433823),913681225,147323224,23908152,104127252,5498539991,2278526242]⟩,⟨[fr302,fr1,fr101,fr37,fr2,fr244,fr13,fr5,fr6,fr379,fr117,fr171,fr42,fr387,fr324,fr178,fr49,fr148,fr389],[4,60000000080,192097972,10514255056,7096786720,49640252,60000000000,100202420,969984512,2483912648,7955268980,(-549253707),147323224,23908152,104127252,7991546208,10514254052,3023720912,2483912648]⟩,⟨[fr302,fr1,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr84,fr379,fr171,fr42,fr387,fr324,fr49,fr148,fr390],[20,300000000400,960489860,12613544240,11757496236,7743344948,7991546208,300000000000,501012100,4849922560,8172932348,(-11555075384),1249504569,736616120,119540760,520636260,20605085428,15118604560,11555075384]⟩,⟨[fr302,fr1,fr101,fr34,fr2,fr15,fr3,fr4,fr13,fr6,fr304,fr84,fr379,fr171,fr42,fr387,fr324,fr148,fr391],[4,60000000080,192097972,21489263700,454012684,14360744112,9183131160,9232771412,60000000000,969984512,100202420,20924326444,(-11955885064),3866727159,147323224,23908152,104127252,3023720912,12056087484]⟩,⟨[fr302,fr1,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr84,fr379,fr171,fr42,fr387,fr324,fr49,fr149,fr392],[20,300000000400,960489860,12613544240,11757496236,7743344948,7991546208,300000000000,501012100,15118604560,8172932348,(-11555075384),1249504569,736616120,119540760,520636260,20605085428,4849922560,11555075384]⟩,⟨[fr302,fr1,fr101,fr2,fr244,fr13,fr5,fr6,fr91,fr379,fr117,fr171,fr42,fr387,fr324,fr178,fr158,fr393,fr148],[4,60000000080,192097972,17611041776,49640252,60000000000,100202420,969984512,10514255056,2483912648,7955268980,(-549253707),147323224,23908152,104127252,7991546208,(-1004),2483912648,3023720912]⟩,⟨[fr302,fr1,fr303,fr2,fr244,fr13,fr304,fr81,fr305,fr91,fr394,fr379,fr191,fr117,fr183,fr14,fr254,fr353,fr309],[972,14580000019440,35799543432,906541875576,12062581236,14580000000000,11254397148,152951570124,150288234124,1128799890580,439053288808,1243599984008,280731009952,1456935627996,(-286925354217),46679807196,5809680936,13094790912,25302922236]⟩,⟨[fr302,fr1,fr303,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr400,fr401,fr309,fr186,fr202,fr49,fr206],[4,60000000080,147323224,49640252,60000000000,1511860456,2997280050,8982003784,(-1301662545),192097972,23908152,541875944,2496267950,50101210,104127252,7515244748,12033209410,8017986102,1005586952]⟩,⟨[fr302,fr1,fr303,fr34,fr329,fr244,fr13,fr38,fr117,fr14,fr254,fr39,fr401,fr183,fr309,fr186,fr49,fr208,fr207],[84,1260000001680,3093787704,25460709440,35483933600,1042445292,1260000000000,31749069576,62736317364,4034057412,502071192,11379394824,3548393360,1506213555,2186672292,78437595248,220799335092,4992535900,194097900008]⟩,⟨[fr302,fr1,fr303,fr329,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr400,fr309,fr186,fr202,fr49,fr209],[4,60000000080,147323224,4612874072,49640252,60000000000,1511860456,(-1064480712),858482260,(-549253707),192097972,23908152,541875944,3548393360,104127252,9619495568,6965861696,6965860692,100202420]⟩,⟨[fr302,fr1,fr303,fr37,fr2,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr401,fr309,fr187,fr49,fr389],[4,60000000080,147323224,12518303456,4992535900,49640252,60000000000,1511860456,4487961048,11963365780,(-1050265807),192097972,23908152,541875944,50101210,104127252,9995594608,10514254052,3986948948]⟩,⟨[fr302,fr1,fr303,fr244,fr13,fr38,fr91,fr379,fr117,fr183,fr14,fr254,fr39,fr406,fr309,fr187,fr49,fr407,fr408],[124,1860000002480,4567019944,1538847812,1860000000000,46867674136,45507157760,196540852044,485692458292,(-80242947317),5955037132,741152712,16798154264,133324769644,3227944812,100627953116,280434717852,6321608240,9536941460]⟩,⟨[fr302,fr1,fr303,fr2,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr406,fr309,fr187,fr49,fr390,fr409],[4,60000000080,147323224,7096786720,49640252,60000000000,1511860456,(-144651116),2698141452,(-549253707),192097972,23908152,541875944,2628563764,104127252,105854916,10514254052,2773214880,100202420]⟩,⟨[fr302,fr1,fr303,fr2,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr406,fr309,fr187,fr49,fr391,fr410],[12,180000000240,441969672,24066418820,148920756,180000000000,4535581368,7483459722,23929250496,(-3150797421),576293916,71724456,1625627832,10524828982,312381756,12045513558,36087167716,1538332960,150303630]⟩,⟨[fr302,fr1,fr303,fr2,fr244,fr13,fr6,fr91,fr379,fr117,fr183,fr14,fr254,fr401,fr309,fr187,fr158,fr393,fr148],[4,60000000080,147323224,17510839356,49640252,60000000000,969984512,12518303456,4487961048,11963365780,(-1050265807),192097972,23908152,50101210,104127252,9995594608,(-2004049404),3986948948,3023720912]⟩,⟨[fr302,fr1,fr303,fr2,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr391,fr418,fr49,fr309,fr207,fr419],[2,30000000040,73661612,3757622374,24820126,30000000000,755930228,(-570256734),353208374,336095714,96048986,11954076,270937972,129665112,25050605,5887804238,52063626,3444914470,190085572]⟩,⟨[fr302,fr1,fr303,fr2,fr329,fr244,fr13,fr38,fr84,fr379,fr183,fr14,fr254,fr39,fr391,fr49,fr309,fr207,fr209],[2,30000000040,73661612,4809747784,440591622,24820126,30000000000,755930228,648815826,(-1071268834),461348739,96048986,11954076,270937972,630677212,5887804238,52063626,2943902370,50101210]⟩,⟨[fr302,fr1,fr303,fr37,fr2,fr244,fr13,fr38,fr91,fr394,fr379,fr117,fr183,fr14,fr254,fr39,fr420,fr421,fr309],[12,180000000240,441969672,6153184096,10405052340,148920756,180000000000,4535581368,31542762156,12038439172,31553263680,23915101724,(-4653833721),576293916,71724456,1625627832,6065090136,300607260,312381756]⟩]
private theorem frk34:FQ.allOk 18 frc34=true:=by decide +kernel
@[reducible] private noncomputable def frc35:List FQ.C:=[⟨[fr302,fr1,fr101,fr303,fr2,fr244,fr13,fr304,fr81,fr305,fr91,fr394,fr379,fr191,fr117,fr99,fr422,fr353,fr309],[972,14580000019440,46679807196,35799543432,906541875576,12062581236,14580000000000,11254397148,152951570124,150288234124,1128799890580,439053288808,1243599984008,280731009952,1456935627996,286925354217,5809680936,13094790912,25302922236]⟩,⟨[fr302,fr1,fr101,fr303,fr37,fr2,fr15,fr244,fr13,fr38,fr379,fr191,fr117,fr99,fr422,fr39,fr406,fr401,fr309],[12,180000000240,576293916,441969672,5602874308,6947265328,578607332,148920756,180000000000,4535581368,3468288536,8030342372,15898908124,3150797421,71724456,1625627832,1965252236,150303630,312381756]⟩,⟨[fr302,fr1,fr101,fr303,fr2,fr329,fr244,fr13,fr38,fr394,fr379,fr117,fr99,fr422,fr39,fr423,fr418,fr49,fr309],[36,540000000720,1728881748,1325909016,20575386160,4588526304,446762268,540000000000,13606744104,19502500812,49409867232,47696724372,9452392263,215173368,4876883496,8056814948,450910890,111703319216,937145268]⟩,⟨[fr302,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr38,fr91,fr394,fr379,fr117,fr99,fr422,fr39,fr420,fr421,fr309],[12,180000000240,576293916,441969672,6153184096,10405052340,148920756,180000000000,4535581368,31542762156,12038439172,31553263680,23915101724,4653833721,71724456,1625627832,6065090136,300607260,312381756]⟩,⟨[fr302,fr1,fr101,fr303,fr2,fr244,fr13,fr304,fr81,fr305,fr91,fr394,fr379,fr191,fr117,fr312,fr225,fr353,fr309],[972,14580000019440,46679807196,35799543432,906541875576,12062581236,14580000000000,11254397148,152951570124,150288234124,1128799890580,439053288808,1243599984008,280731009952,1456935627996,5809680936,286925354217,13094790912,25302922236]⟩,⟨[fr302,fr1,fr101,fr303,fr37,fr2,fr15,fr244,fr13,fr38,fr379,fr191,fr117,fr312,fr225,fr39,fr406,fr401,fr309],[12,180000000240,576293916,441969672,5602874308,6947265328,578607332,148920756,180000000000,4535581368,3468288536,8030342372,15898908124,71724456,3150797421,1625627832,1965252236,150303630,312381756]⟩,⟨[fr302,fr1,fr101,fr303,fr2,fr329,fr244,fr13,fr38,fr394,fr379,fr117,fr312,fr225,fr39,fr423,fr418,fr49,fr309],[36,540000000720,1728881748,1325909016,20575386160,4588526304,446762268,540000000000,13606744104,19502500812,49409867232,47696724372,215173368,9452392263,4876883496,8056814948,450910890,111703319216,937145268]⟩,⟨[fr302,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr38,fr91,fr394,fr379,fr117,fr312,fr225,fr39,fr420,fr421,fr309],[12,180000000240,576293916,441969672,6153184096,10405052340,148920756,180000000000,4535581368,31542762156,12038439172,31553263680,23915101724,71724456,4653833721,1625627832,6065090136,300607260,312381756]⟩,⟨[fr302,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr91,fr379,fr191,fr226,fr227,fr385,fr425],[2,96048986,73661612,689554638,2080750628,524433581,549253707,30000000000,50101210,484992256,955058504,822306320,571799786,(-822306320),416501523,(-30150890838),(-30000000040),11954076,52063626]⟩,⟨[fr302,fr101,fr303,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr91,fr379,fr191,fr235,fr236,fr385,fr425],[6,288146958,220984836,2068663914,6242251884,1573300743,1647761121,90000000000,150303630,1454976768,2865175512,2466918960,1715399358,(-2466918960),1249504569,(-60452672474),30000000040,35862228,156190878]⟩,⟨[fr302,fr101,fr303,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr91,fr394,fr379,fr191,fr240,fr241,fr385,fr425],[2,96048986,73661612,2770305266,524433581,549253707,30000000000,50101210,484992256,1299835823,937232093,1376280197,114925773,(-592454774),186649977,150890798,30000000040,11954076,52063626]⟩,⟨[fr443,fr1,fr37,fr2,fr15,fr444,fr244,fr13,fr5,fr6,fr445,fr84,fr319,fr100,fr14,fr320,fr333,fr321,fr448],[60,900000001200,82534011780,28709381448,15518630296,18884718212,1158000420,900000600000,1501575780,9979203720,11889161080,37982951424,(-21270982500),25880275344,91536420,2755075080,7693469823,1659324000,7693469823]⟩,⟨[fr443,fr1,fr37,fr2,fr15,fr444,fr244,fr13,fr5,fr6,fr445,fr84,fr319,fr100,fr343,fr325,fr42,fr341,fr448],[60,900000001200,82534011780,28709381448,15518630296,18884718212,1158000420,900000600000,1501575780,9979203720,11889161080,37982951424,(-21270982500),25880275344,7693469823,91536420,2755075080,1659324000,7693469823]⟩,⟨[fr443,fr1,fr37,fr2,fr15,fr444,fr244,fr13,fr5,fr6,fr445,fr84,fr319,fr100,fr347,fr325,fr327,fr344,fr448],[60,900000001200,82534011780,28709381448,15518630296,18884718212,1158000420,900000600000,1501575780,9979203720,11889161080,37982951424,(-21270982500),25880275344,7693469823,91536420,2755075080,1659324000,7693469823]⟩,⟨[fr443,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr100,fr14,fr320,fr372,fr122,fr450,fr448],[60,82534011780,29867381868,15518630296,18884718212,9477490830,10635491250,900000600000,1501575780,9979203720,11889161080,900000001200,15244784094,91536420,39577257,2715497823,937982952624,1659324000,7693469823]⟩,⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr251,fr286,fr91,fr454,fr117,fr99,fr422,fr253,fr187,fr148,fr287],[36,540000000720,54921852,1653045048,114087879048,106127638120,694800252,540000360000,568305344,52666733648,59934979296,54898239612,123935363520,7653659303,995594400,332640124,122270945312,18074088704,52666733648]⟩,⟨[fr443,fr1,fr101,fr303,fr2,fr244,fr13,fr501,fr91,fr454,fr117,fr483,fr422,fr253,fr187,fr148,fr484,fr502,fr503],[2,30000000040,3051214,91835836,6874727988,38600014,30000020000,180033066,3329721072,70229564,925952700,446004941,55310800,50052526,328324716,688390848,4495153554,180033066,568305344]⟩,⟨[fr443,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr251,fr501,fr91,fr117,fr483,fr422,fr187,fr148,fr484,fr502,fr506],[1,15000000020,1525607,45917918,230085592,2661549841,19300007,15000010000,25026263,25026263,1664860536,392746786,131676114,27655400,494353002,261817930,1081430935,25026263,166320062]⟩,⟨[fr527,fr1,fr37,fr2,fr15,fr444,fr244,fr13,fr5,fr6,fr445,fr84,fr319,fr100,fr14,fr320,fr333,fr321,fr448],[60,7872373980,82534011780,28709381448,15518630296,18884718212,1158000420,600000,1501575780,9979203720,11889161080,37982951424,(-21270982500),25880275344,91536420,2755075080,7693469823,1659324000,7693469823]⟩,⟨[fr527,fr1,fr37,fr2,fr15,fr444,fr244,fr13,fr5,fr6,fr445,fr84,fr319,fr100,fr343,fr325,fr42,fr341,fr448],[60,7872373980,82534011780,28709381448,15518630296,18884718212,1158000420,600000,1501575780,9979203720,11889161080,37982951424,(-21270982500),25880275344,7693469823,91536420,2755075080,1659324000,7693469823]⟩,⟨[fr527,fr1,fr37,fr2,fr15,fr444,fr244,fr13,fr5,fr6,fr445,fr84,fr319,fr100,fr347,fr325,fr327,fr344,fr448],[60,7872373980,82534011780,28709381448,15518630296,18884718212,1158000420,600000,1501575780,9979203720,11889161080,37982951424,(-21270982500),25880275344,7693469823,91536420,2755075080,1659324000,7693469823]⟩,⟨[fr527,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr100,fr14,fr320,fr372,fr122,fr450,fr448],[60,82534011780,29867381868,15518630296,18884718212,9477490830,10635491250,600000,1501575780,9979203720,11889161080,7872373980,15244784094,91536420,39577257,2715497823,45855325404,1659324000,7693469823]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr251,fr286,fr91,fr454,fr117,fr99,fr422,fr253,fr187,fr148,fr287],[36,4723424388,54921852,1653045048,114087879048,106127638120,694800252,360000,568305344,52666733648,59934979296,54898239612,123935363520,7653659303,995594400,332640124,122270945312,18074088704,52666733648]⟩,⟨[fr527,fr1,fr101,fr303,fr2,fr244,fr13,fr501,fr91,fr454,fr117,fr483,fr422,fr253,fr187,fr148,fr484,fr502,fr503],[2,262412466,3051214,91835836,6874727988,38600014,20000,180033066,3329721072,70229564,925952700,446004941,55310800,50052526,328324716,688390848,4495153554,180033066,568305344]⟩,⟨[fr527,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr251,fr501,fr91,fr117,fr483,fr422,fr187,fr148,fr484,fr502,fr506],[1,131206233,1525607,45917918,230085592,2661549841,19300007,10000,25026263,25026263,1664860536,392746786,131676114,27655400,494353002,261817930,1081430935,25026263,166320062]⟩,⟨[fr528,fr1,fr77,fr79,fr4,fr12,fr5,fr6,fr286,fr27,fr283,fr101,fr254,fr285,fr49,fr148,fr256,fr287,fr288],[1,288792096,48030165,2370874123,12268599,156095136,25051154,242329667,1774254989,621149311,5985230,36859206,26014189,755786509,996300484,755786514,1774254989,1774254989,3560778582]⟩,⟨[fr534,fr101,fr303,fr2,fr16,fr244,fr13,fr5,fr6,fr304,fr38,fr305,fr71,fr83,fr84,fr91,fr306,fr86,fr307],[8,384241320,294873648,16510746480,8287961324,98148792,1248761088,200409222,1400116663,10,538520673,10,4969250736,2310336768,8428759440,5044232194,47881840,6046292072,208113512]⟩,⟨[fr534,fr101,fr303,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr83,fr84,fr88,fr306,fr311,fr307],[5,240150825,184296030,3152645115,2938355541,2548291586,1936756173,1998099168,780475680,125255770,1211648335,4886615037,2888515869,1443960480,3487141298,222604169,29926150,2888515869,130070945]⟩,⟨[fr534,fr101,fr303,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr83,fr84,fr88,fr306,fr311,fr309],[5,240150825,184296030,3152645115,2938355541,2548291586,1936756173,1998099168,780475680,125255770,1211648335,4886615037,2888515869,1443960480,3487141298,222604169,29926150,2888515869,130070945]⟩,⟨[fr534,fr101,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr83,fr84,fr29,fr312,fr311,fr42,fr309],[5,240150825,3152645115,2938355541,919419907,1628871679,1936756173,1998099168,780475680,125255770,1211648335,1259644190,1443960480,3487141298,312382619,29926150,2888515869,184296030,130070945]⟩,⟨[fr534,fr101,fr303,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr29,fr312,fr311,fr122,fr227,fr309],[5,240150825,184296030,3152645115,2938355541,919419907,1628871679,1936756173,1998099168,780475680,125255770,1211648335,1259644190,312382619,29926150,2888515869,3487141298,(-1443960480),130070945]⟩,⟨[fr534,fr101,fr303,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr29,fr312,fr311,fr235,fr236,fr309],[5,240150825,184296030,3152645115,2938355541,919419907,1628871679,1936756173,1998099168,780475680,125255770,1211648335,1259644190,312382619,29926150,2888515869,(-3005821138),481320160,130070945]⟩]
private theorem frk35:FQ.allOk 18 frc35=true:=by decide +kernel
@[reducible] private noncomputable def frc36:List FQ.C:=[⟨[fr534,fr101,fr303,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr29,fr312,fr311,fr240,fr241,fr309],[5,240150825,184296030,3152645115,2938355541,919419907,1628871679,1936756173,1998099168,780475680,125255770,1211648335,1259644190,312382619,29926150,2888515869,2043180818,1443960480,130070945]⟩,⟨[fr534,fr303,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr305,fr83,fr84,fr91,fr92,fr94,fr316,fr14,fr309,fr311],[18,663465708,30699496410,55619344,4048357540,4269192322,2809712448,450920772,4361934006,1626763080,5198257728,9629743990,11349522414,14619823414,660607333,107734140,864542970,468255402,1626763080]⟩,⟨[fr534,fr101,fr303,fr34,fr2,fr244,fr13,fr304,fr38,fr81,fr305,fr83,fr91,fr92,fr93,fr96,fr316,fr69,fr309],[1,48030165,36859206,592315332,2443175555,12268599,156095136,25051154,242329667,195973718,25051154,288792096,1445499319,457978088,197603810,921770175,5985230,205391391,26014189]⟩,⟨[fr534,fr101,fr303,fr2,fr16,fr244,fr13,fr304,fr38,fr81,fr305,fr83,fr91,fr92,fr93,fr96,fr97,fr254,fr309],[1,48030165,36859206,2443175555,592315332,12268599,156095136,25051154,242329667,195973718,25051154,288792096,853183987,457978088,197603810,921770175,187435701,5985230,26014189]⟩,⟨[fr534,fr101,fr303,fr2,fr16,fr244,fr13,fr304,fr38,fr81,fr305,fr83,fr91,fr92,fr93,fr96,fr99,fr312,fr309],[1,48030165,36859206,2443175555,592315332,12268599,156095136,25051154,242329667,195973718,25051154,288792096,853183987,457978088,197603810,921770175,187435701,5985230,26014189]⟩,⟨[fr534,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr81,fr84,fr91,fr319,fr14,fr320,fr333,fr321,fr334,fr324],[2,577584192,126680896,1539448468,389567020,414104218,312190272,50102308,484659334,542254360,2357814124,1134377150,(-270458708),96060330,73718412,962838623,11970460,962838623,52028378]⟩,⟨[fr534,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr81,fr84,fr91,fr319,fr14,fr320,fr321,fr334,fr333,fr324],[2,577584192,126680896,1539448468,389567020,414104218,312190272,50102308,484659334,542254360,2357814124,1134377150,(-270458708),96060330,73718412,11970460,962838623,962838623,52028378]⟩,⟨[fr534,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr81,fr84,fr91,fr319,fr343,fr325,fr42,fr341,fr334,fr326],[2,577584192,126680896,1539448468,389567020,414104218,312190272,50102308,484659334,542254360,2357814124,1134377150,(-270458708),962838623,96060330,73718412,11970460,962838623,52028378]⟩,⟨[fr534,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr81,fr84,fr91,fr319,fr325,fr42,fr341,fr334,fr343,fr326],[2,577584192,126680896,1539448468,389567020,414104218,312190272,50102308,484659334,542254360,2357814124,1134377150,(-270458708),96060330,73718412,11970460,962838623,962838623,52028378]⟩,⟨[fr534,fr1,fr15,fr3,fr4,fr13,fr5,fr65,fr38,fr91,fr319,fr117,fr325,fr327,fr344,fr334,fr348,fr328,fr351],[4,1155168384,2501111800,1612198722,1661273118,624380544,100204616,1084508720,969318668,2522116092,(-1373982098),2987080736,192120660,147436824,23940920,2342209587,2342209587,104056756,2499194046]⟩,⟨[fr534,fr1,fr37,fr2,fr244,fr13,fr5,fr38,fr319,fr117,fr325,fr327,fr344,fr334,fr348,fr328,fr352,fr49,fr39],[1,288792096,630529023,1018475496,12268599,156095136,25051154,377893257,71822755,746770184,48030165,36859206,5985230,377893257,377893257,26014189,621156327,1666524191,135563590]⟩,⟨[fr534,fr1,fr37,fr2,fr244,fr13,fr5,fr65,fr319,fr117,fr325,fr327,fr344,fr334,fr348,fr328,fr352,fr49,fr355],[1,288792096,630529023,1018475496,12268599,156095136,25051154,755786514,71822755,746770184,48030165,36859206,5985230,377893257,377893257,26014189,621156327,1666524191,242329667]⟩,⟨[fr534,fr1,fr303,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr84,fr91,fr135,fr379,fr67,fr14,fr380,fr309],[1,288792096,36859206,2438679846,528807691,793417945,805686544,156095136,25051154,242329667,251928838,814702874,630529023,1015166776,(-780736529),265509879,48030165,5985230,26014189]⟩,⟨[fr534,fr1,fr101,fr303,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr84,fr379,fr145,fr245,fr326],[5,1443960480,240150825,184296030,3152645115,2938355541,919419907,1628871679,1936756173,1998099168,780475680,125255770,1211648335,1259644190,2043180818,(-2888515869),312382619,29926150,130070945]⟩,⟨[fr534,fr1,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr84,fr379,fr161,fr14,fr320,fr385,fr328],[5,1443960480,3152645115,2938355541,919419907,1628871679,1936756173,1998099168,780475680,125255770,1211648335,1259644190,2043180818,(-2888515869),312382619,240150825,184296030,29926150,130070945]⟩,⟨[fr534,fr1,fr101,fr15,fr3,fr13,fr5,fr6,fr7,fr305,fr84,fr386,fr379,fr171,fr42,fr387,fr324,fr388,fr174],[8,2310336768,384241320,6505313492,7047973644,1248761088,200409232,1938637336,10589494332,5545262148,12262485260,3573061218,(-9118323366),1529961047,294873648,47881840,208113512,8617293402,3368390328]⟩]
private theorem frk36:FQ.allOk 18 frc36=true:=by decide +kernel
@[reducible] private noncomputable def frc37:List FQ.C:=[⟨[fr534,fr1,fr101,fr37,fr2,fr244,fr13,fr5,fr6,fr91,fr379,fr117,fr171,fr42,fr387,fr324,fr178,fr148,fr389],[1,288792096,48030165,962104000,3440786201,12268599,156095136,25051154,242329667,1666524191,621156327,1989082838,(-137333393),36859206,5985230,26014189,1998099168,755786514,621156327]⟩,⟨[fr534,fr1,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr84,fr91,fr379,fr171,fr42,fr387,fr324,fr148,fr390],[5,1443960480,240150825,2812420832,3278579824,1936756173,1998099168,780475680,125255770,1211648335,2043180818,340224283,(-2888515869),312382619,184296030,29926150,130070945,3778932570,2888515869]⟩,⟨[fr534,fr1,fr101,fr34,fr2,fr15,fr3,fr4,fr13,fr6,fr304,fr84,fr379,fr171,fr42,fr387,fr324,fr148,fr391],[2,577584192,96060330,10743926202,226451628,9104107804,4591637668,4616174866,312190272,484659334,50102308,10461341572,(-5977440970),1933216031,73718412,11970460,52028378,1511573028,6027543278]⟩,⟨[fr534,fr1,fr101,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr81,fr84,fr379,fr171,fr42,fr387,fr324,fr149,fr392],[5,1443960480,240150825,3152645115,2938355541,1936756173,1998099168,780475680,125255770,3438708287,340224283,2043180818,(-2888515869),312382619,184296030,29926150,130070945,1211648335,2888515869]⟩,⟨[fr534,fr1,fr303,fr37,fr2,fr244,fr13,fr304,fr305,fr91,fr394,fr379,fr191,fr117,fr183,fr14,fr254,fr353,fr309],[54,15594773184,1990397124,26435725574,23914161939,662504346,8429137344,625773315,11180860582,39094189924,27220629936,74741747546,9929313952,80926565284,(-15937439862),2593628910,323202420,726989001,1404766206]⟩,⟨[fr534,fr1,fr303,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr400,fr401,fr309,fr186,fr202,fr49,fr206],[4,1155168384,147436824,49074396,624380544,1511573028,2997398632,8981878000,(-1301620791),192120660,23940920,542254360,2496375552,50102308,104056756,7514867196,12032342644,4169721212,1005056556]⟩,⟨[fr534,fr1,fr303,fr34,fr329,fr244,fr13,fr38,fr117,fr14,fr254,fr39,fr401,fr183,fr309,fr186,fr49,fr208,fr207],[28,8086178688,1032057768,8496818564,11828413400,343520772,4370663808,10581011196,20909565152,1344844620,167586440,3795780520,1182841340,502759285,728397292,26151631208,46662677348,1664250368,64706030756]⟩,⟨[fr534,fr1,fr303,fr329,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr400,fr309,fr186,fr202,fr49,fr209],[1,288792096,36859206,1153105683,12268599,156095136,377893257,(-265974678),214820828,(-137333393),48030165,5985230,135563590,887131005,26014189,2404791033,1741497186,779393186,25051154]⟩,⟨[fr534,fr1,fr303,fr37,fr2,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr401,fr309,fr187,fr49,fr389],[1,288792096,36859206,3129651271,1248187776,12268599,156095136,377893257,1122179407,2991128998,(-262589163),48030165,5985230,135563590,12525577,26014189,2499122248,1666524191,996923637]⟩,⟨[fr534,fr1,fr303,fr244,fr13,fr38,fr91,fr379,fr117,fr183,fr14,fr254,fr39,fr406,fr309,fr187,fr49,fr407,fr408],[62,17905109952,2285270772,760653138,9677898432,23429381934,22740012354,98270284812,242840321032,(-40120445836),2977870230,371084260,8404942580,66664509342,1612879718,50311722270,80584487488,3160577547,4767983546]⟩,⟨[fr534,fr1,fr303,fr2,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr406,fr309,fr187,fr49,fr390,fr409],[4,1155168384,147436824,7097048040,49074396,624380544,1511573028,(-144002883),2699074970,(-549333572),192120660,23940920,542254360,2628628191,104056756,106512099,6666096764,2772631074,100204616]⟩,⟨[fr534,fr1,fr303,fr2,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr406,fr309,fr187,fr49,fr391,fr410],[6,1732752576,221155236,12032342644,73611594,936570816,2267359542,3742305531,11965232166,(-1575534978),288180990,35911380,813381540,5262378905,156085134,6022420755,12270753140,768538754,75153462]⟩,⟨[fr534,fr1,fr303,fr2,fr244,fr13,fr6,fr91,fr379,fr117,fr183,fr14,fr254,fr401,fr309,fr187,fr158,fr393,fr148],[1,288792096,36859206,4377839047,12268599,156095136,242329667,3129651271,1122179407,2991128998,(-262589163),48030165,5985230,12525577,26014189,2499122248,(-1463127080),996923637,755786514]⟩,⟨[fr534,fr1,fr303,fr2,fr244,fr13,fr38,fr379,fr117,fr183,fr14,fr254,fr39,fr391,fr418,fr309,fr49,fr207,fr419],[16,4620673536,589747296,30059468784,196297584,2497522176,6046292112,(-4560223564),2827875816,2688404957,768482640,95763680,2169017440,1036047544,200409232,416227024,31708619240,27559326260,1520083700]⟩,⟨[fr534,fr1,fr303,fr2,fr329,fr244,fr13,fr38,fr84,fr379,fr183,fr14,fr254,fr39,fr391,fr309,fr49,fr207,fr209],[16,4620673536,589747296,38476656528,3524176020,196297584,2497522176,6046292112,5188493464,(-8568408204),3690451117,768482640,95763680,2169017440,5044232184,416227024,31708619240,23551141620,400818464]⟩,⟨[fr534,fr1,fr303,fr37,fr15,fr244,fr13,fr38,fr91,fr394,fr379,fr117,fr183,fr14,fr254,fr39,fr420,fr421,fr309],[3,866376288,110577618,4139074309,284423334,36805797,468285408,1133679771,5283995907,3009519745,7888501623,5979234818,(-1163534799),144090495,17955690,406690770,1515824922,75153462,78042567]⟩,⟨[fr534,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr304,fr305,fr91,fr394,fr379,fr191,fr117,fr99,fr422,fr353,fr309],[54,15594773184,2593628910,1990397124,26435725574,23914161939,662504346,8429137344,625773315,11180860582,39094189924,27220629936,74741747546,9929313952,80926565284,15937439862,323202420,726989001,1404766206]⟩,⟨[fr534,fr1,fr101,fr303,fr37,fr2,fr15,fr244,fr13,fr38,fr379,fr191,fr117,fr99,fr422,fr39,fr406,fr401,fr309],[3,866376288,144090495,110577618,1399938406,1737089743,3030321767,36805797,468285408,1133679771,867415973,2007473585,3975142498,787767489,17955690,406690770,491648663,37576731,78042567]⟩,⟨[fr534,fr1,fr101,fr303,fr2,fr244,fr13,fr38,fr91,fr394,fr191,fr224,fr117,fr99,fr422,fr39,fr423,fr418,fr309],[12,3465505152,576361980,442310472,8368363963,147223188,1873141632,4534719084,3005973989,501023080,5293016234,2235855026,15900569992,3151069956,71822760,1626763080,1173610153,150306924,312170268]⟩,⟨[fr534,fr1,fr101,fr303,fr37,fr15,fr244,fr13,fr38,fr91,fr394,fr379,fr117,fr99,fr422,fr39,fr420,fr421,fr309],[3,866376288,144090495,110577618,4139074309,284423334,36805797,468285408,1133679771,5283995907,3009519745,7888501623,5979234818,1163534799,17955690,406690770,1515824922,75153462,78042567]⟩,⟨[fr534,fr1,fr101,fr303,fr37,fr2,fr244,fr13,fr304,fr305,fr91,fr394,fr379,fr191,fr117,fr312,fr225,fr353,fr309],[54,15594773184,2593628910,1990397124,26435725574,23914161939,662504346,8429137344,625773315,11180860582,39094189924,27220629936,74741747546,9929313952,80926565284,323202420,15937439862,726989001,1404766206]⟩,⟨[fr534,fr1,fr101,fr303,fr37,fr2,fr15,fr244,fr13,fr38,fr379,fr191,fr117,fr312,fr225,fr39,fr406,fr401,fr309],[3,866376288,144090495,110577618,1399938406,1737089743,3030321767,36805797,468285408,1133679771,867415973,2007473585,3975142498,17955690,787767489,406690770,491648663,37576731,78042567]⟩,⟨[fr534,fr1,fr101,fr303,fr2,fr244,fr13,fr38,fr91,fr394,fr191,fr224,fr117,fr312,fr225,fr39,fr423,fr418,fr309],[12,3465505152,576361980,442310472,8368363963,147223188,1873141632,4534719084,3005973989,501023080,5293016234,2235855026,15900569992,71822760,3151069956,1626763080,1173610153,150306924,312170268]⟩,⟨[fr534,fr1,fr101,fr303,fr37,fr15,fr244,fr13,fr38,fr91,fr394,fr379,fr117,fr312,fr225,fr39,fr420,fr421,fr309],[3,866376288,144090495,110577618,4139074309,284423334,36805797,468285408,1133679771,5283995907,3009519745,7888501623,5979234818,17955690,1163534799,406690770,1515824922,75153462,78042567]⟩,⟨[fr534,fr101,fr303,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr379,fr191,fr226,fr227,fr385,fr425],[3,144090495,110577618,1891587069,2262825515,1551276325,477510817,787194561,824000358,468285408,75153462,726989001,755786514,(-1233297331),624765238,(-1092660398),(-866376288),17955690,78042567]⟩,⟨[fr534,fr101,fr303,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr379,fr191,fr235,fr236,fr385,fr425],[3,144090495,110577618,1891587069,2262825515,1551276325,477510817,787194561,824000358,468285408,75153462,726989001,755786514,(-1233297331),624765238,(-803868302),288792096,17955690,78042567]⟩,⟨[fr534,fr101,fr303,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr379,fr191,fr240,fr241,fr385,fr425],[3,144090495,110577618,1891587069,2262825515,1551276325,477510817,787194561,824000358,468285408,75153462,726989001,755786514,(-1233297331),624765238,226284110,866376288,17955690,78042567]⟩,⟨[fr542,fr1,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr100,fr14,fr103,fr448,fr333,fr254],[15,571434750,5593883520,7920625719,3049903273,4871007446,2839293150,2839293150,150000,377625360,3017144655,3598702090,8972981577,3304019652,769824555,170578290,2117427384,2117427384,558675795]⟩]
private theorem frk37:FQ.allOk 18 frc37=true:=by decide +kernel
@[reducible] private noncomputable def frc38:List FQ.C:=[⟨[fr542,fr1,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr100,fr325,fr109,fr448,fr343,fr387],[15,571434750,5593883520,7920625719,3049903273,4871007446,2839293150,2839293150,150000,377625360,3017144655,3598702090,8972981577,3304019652,769824555,170578290,2117427384,2117427384,558675795]⟩,⟨[fr542,fr1,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr100,fr325,fr113,fr448,fr347,fr387],[15,571434750,5593883520,7920625719,3049903273,4871007446,2839293150,2839293150,150000,377625360,3017144655,3598702090,8972981577,3304019652,769824555,170578290,2117427384,2117427384,558675795]⟩,⟨[fr542,fr1,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr100,fr325,fr113,fr448,fr348,fr387],[15,571434750,5593883520,7920625719,3049903273,4871007446,2839293150,2839293150,150000,377625360,3017144655,3598702090,503272041,3304019652,769824555,170578290,2117427384,2117427384,558675795]⟩,⟨[fr542,fr1,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr100,fr347,fr325,fr113,fr448,fr387],[15,571434750,5593883520,7920625719,3049903273,4871007446,2839293150,2839293150,150000,377625360,3017144655,3598702090,8972981577,3304019652,2117427384,769824555,170578290,2117427384,558675795]⟩,⟨[fr542,fr1,fr2,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr115,fr8,fr100,fr116,fr371,fr117,fr113,fr448,fr544],[24,914295600,11880447009,2463690762,4542869040,4542869040,240000,604200576,4827431448,2463186390,466998615,8950213632,2411545408,4957217929,1231719288,2892545688,272925264,1231719288,893881272]⟩,⟨[fr542,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr81,fr83,fr100,fr451,fr122,fr551,fr550,fr449,fr545,fr334],[3,1118776704,454830539,567858630,567858630,30000,75525072,603428931,209127719,2368348973,114286950,96156628,153964911,440128263,111735159,34115658,1309271282,931836053,102346974]⟩,⟨[fr542,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr8,fr83,fr100,fr116,fr122,fr551,fr550,fr449,fr340,fr553,fr334],[12,6556020102,2271434520,2271434520,120000,302100288,332826624,2080889100,4475106816,457147800,384626512,4736697946,1760513052,446940636,136462632,631182747,615859644,262698525,409387896]⟩,⟨[fr568,fr1,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr100,fr14,fr103,fr448,fr333,fr254],[30,1135048830,43137586770,15375913308,6110280866,10154885332,8040356055,5859314235,3000,784806270,1168346310,7636509860,18569812284,6813946569,1653443100,262805820,4447848798,4447848798,1339022220]⟩,⟨[fr568,fr1,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr100,fr325,fr109,fr448,fr343,fr387],[30,1135048830,43137586770,15375913308,6110280866,10154885332,8040356055,5859314235,3000,784806270,1168346310,7636509860,18569812284,6813946569,1653443100,262805820,4447848798,4447848798,1339022220]⟩,⟨[fr568,fr1,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr100,fr325,fr113,fr448,fr347,fr387],[30,1135048830,43137586770,15375913308,6110280866,10154885332,8040356055,5859314235,3000,784806270,1168346310,7636509860,18569812284,6813946569,1653443100,262805820,4447848798,4447848798,1339022220]⟩,⟨[fr568,fr1,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr100,fr325,fr113,fr448,fr348,fr387],[30,1135048830,43137586770,15375913308,6110280866,10154885332,8040356055,5859314235,3000,784806270,1168346310,7636509860,778417092,6813946569,1653443100,262805820,4447848798,4447848798,1339022220]⟩]
private theorem frk38:FQ.allOk 18 frc38=true:=by decide +kernel
@[reducible] private noncomputable def frc39:List FQ.C:=[⟨[fr568,fr1,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr84,fr100,fr347,fr325,fr113,fr448,fr387],[30,1135048830,43137586770,15375913308,6110280866,10154885332,8040356055,5859314235,3000,784806270,1168346310,7636509860,18569812284,6813946569,4447848798,1653443100,262805820,4447848798,1339022220]⟩,⟨[fr568,fr1,fr37,fr2,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr8,fr91,fr100,fr371,fr117,fr113,fr448,fr544],[2,75669922,3117596764,1528478094,345803532,536023737,390620949,200,52320418,77889754,95114628,1241958088,1000200442,205871487,110229540,252362220,17520388,110229540,89268148]⟩,⟨[fr568,fr37,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr83,fr91,fr100,fr451,fr122,fr551,fr550,fr449,fr545,fr334],[2,1192633168,1917538162,536023737,390620949,200,52320418,1371522464,77889754,75669922,1683205950,58898767,110229540,306779382,89268148,17520388,935849680,647083844,52561164]⟩,⟨[fr568,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr115,fr83,fr91,fr100,fr122,fr551,fr550,fr449,fr340,fr334],[2,1192633168,1917538162,536023737,390620949,200,52320418,77889754,1501951564,1514626768,75669922,1683205950,58898767,306779382,89268148,17520388,178536296,110229540,52561164]⟩,⟨[fr568,fr1,fr37,fr2,fr3,fr13,fr251,fr286,fr91,fr454,fr117,fr183,fr14,fr98,fr572,fr385,fr187,fr148,fr287],[4,151339844,12706776368,13914775091,290805576,400,65695959,5561742080,6962569628,5822162424,13912721928,(-911461637),220459080,35040776,38944877,178536296,13657247416,2665155174,5561742080]⟩,⟨[fr568,fr1,fr37,fr2,fr3,fr13,fr501,fr91,fr117,fr183,fr14,fr98,fr572,fr385,fr187,fr148,fr207,fr502,fr588],[4,151339844,274100012,19104755852,290805576,400,523204180,6962569628,2268397080,806862805,220459080,35040776,104640836,178536296,961787224,2008195584,8975568456,523204180,262783836]⟩,⟨[fr568,fr1,fr2,fr3,fr13,fr251,fr501,fr91,fr454,fr117,fr183,fr14,fr98,fr385,fr187,fr148,fr207,fr502,fr589],[8,302679688,21676259616,581611152,800,209281672,1739071716,13925139256,(-1529790044),1477214072,1159046433,440918160,70081552,357072592,2212501112,6109207888,9435406700,1739071716,311559016]⟩]
private theorem frk39:FQ.allOk 18 frc39=true:=by decide +kernel
@[reducible] private noncomputable def frc40:List FQ.C:=[⟨[fr302,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr84,fr91,fr319,fr14,fr320,fr321,fr322,fr323,fr324],[10,150000000200,1781767098,10403753140,3871672474,3995773104,150000000000,250506050,2424961280,9773310796,5777537692,4086466174,4525005022,2499009138,480244930,368308060,59770380,1444384423,1444384423,260318130]⟩,⟨[fr302,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr84,fr91,fr319,fr325,fr42,fr341,fr322,fr342,fr326],[10,150000000200,1781767098,10403753140,3871672474,3995773104,150000000000,250506050,2424961280,9773310796,5777537692,4086466174,4525005022,2499009138,480244930,368308060,59770380,1444384423,1444384423,260318130]⟩,⟨[fr302,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr84,fr91,fr319,fr325,fr327,fr344,fr322,fr345,fr328],[10,150000000200,1781767098,10403753140,3871672474,3995773104,150000000000,250506050,2424961280,9773310796,5777537692,4086466174,4525005022,2499009138,480244930,368308060,59770380,1444384423,1444384423,260318130]⟩,⟨[fr302,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr91,fr319,fr117,fr325,fr327,fr344,fr322,fr346,fr328],[10,150000000200,1781767098,10403753140,3871672474,3995773104,150000000000,250506050,2424961280,9773310796,5777537692,4525005022,2499009138,1691071518,480244930,368308060,59770380,1444384423,1444384423,260318130]⟩,⟨[fr302,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr84,fr91,fr319,fr345,fr325,fr327,fr344,fr322,fr328],[10,150000000200,1781767098,10403753140,3871672474,3995773104,150000000000,250506050,2424961280,9773310796,5777537692,4086466174,4525005022,2499009138,1444384423,480244930,368308060,59770380,1444384423,260318130]⟩,⟨[fr302,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr91,fr319,fr116,fr362,fr363,fr117,fr344,fr322,fr332],[3,45000000060,1249527849,3121125942,923169169,960399358,45000000000,75151815,727488384,787000080,1018263588,642503787,273037595,1191662866,144073479,110492418,204055587,17931114,254565897,78095439]⟩,⟨[fr302,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr81,fr83,fr91,fr319,fr371,fr372,fr122,fr373,fr369,fr334,fr348,fr374],[3,5197080872,2696932339,583747973,620978162,45000000000,75151815,727488384,812813916,45000000060,1892031636,(-405804797),144073479,110492418,44617617765,78095439,17931114,1390591081,979834306,53793342]⟩,⟨[fr302,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr115,fr83,fr91,fr319,fr116,fr372,fr122,fr373,fr369,fr340,fr376,fr374],[6,8510043321,1167495946,1241956324,90000000000,150303630,1239804153,215172615,2052618069,90000000120,3784063272,(-811609594),3509746255,220984836,89235235530,156190878,35862228,288146958,533366592,107586684]⟩,⟨[fr534,fr1,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr84,fr319,fr14,fr320,fr321,fr322,fr323,fr324],[20,5775841920,12610580460,11753422164,3677679628,6515486716,7747024692,7992396672,3121902720,501023080,4846593340,5038576760,8172723272,4998121904,960603300,737184120,119704600,2888515869,2888515869,520283780]⟩]
private theorem frk40:FQ.allOk 19 frc40=true:=by decide +kernel
@[reducible] private noncomputable def frc41:List FQ.C:=[⟨[fr534,fr1,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr84,fr319,fr325,fr42,fr341,fr322,fr342,fr326],[20,5775841920,12610580460,11753422164,3677679628,6515486716,7747024692,7992396672,3121902720,501023080,4846593340,5038576760,8172723272,4998121904,960603300,737184120,119704600,2888515869,2888515869,520283780]⟩,⟨[fr534,fr1,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr84,fr319,fr325,fr327,fr344,fr322,fr345,fr328],[20,5775841920,12610580460,11753422164,3677679628,6515486716,7747024692,7992396672,3121902720,501023080,4846593340,5038576760,8172723272,4998121904,960603300,737184120,119704600,2888515869,2888515869,520283780]⟩,⟨[fr534,fr1,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr319,fr117,fr325,fr327,fr344,fr322,fr346,fr328],[20,5775841920,12610580460,11753422164,3677679628,6515486716,7747024692,7992396672,3121902720,501023080,4846593340,5038576760,4998121904,3381340204,960603300,737184120,119704600,2888515869,2888515869,520283780]⟩,⟨[fr534,fr1,fr37,fr2,fr15,fr329,fr3,fr4,fr13,fr5,fr6,fr305,fr84,fr319,fr345,fr325,fr327,fr344,fr322,fr328],[20,5775841920,12610580460,11753422164,3677679628,6515486716,7747024692,7992396672,3121902720,501023080,4846593340,5038576760,8172723272,4998121904,2888515869,960603300,737184120,119704600,2888515869,520283780]⟩,⟨[fr534,fr1,fr37,fr2,fr244,fr13,fr65,fr305,fr319,fr117,fr325,fr327,fr344,fr374,fr346,fr328,fr352,fr49,fr353,fr354],[1,288792096,755784793,1519498576,12268599,156095136,129507664,125255770,572845835,746770184,48030165,36859206,5985230,127381717,127381717,26014189,2124225567,1541268421,25051154,208591105]⟩,⟨[fr534,fr1,fr37,fr2,fr243,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr319,fr116,fr362,fr363,fr117,fr344,fr322,fr332],[10,2887920960,6305290230,8258167980,747804007,1584085366,1706771356,1560951360,250511540,2423296670,2628859380,3395574840,911423020,3221290823,480301650,368592060,676552160,59852300,848893710,260141890]⟩,⟨[fr534,fr2,fr3,fr4,fr13,fr5,fr65,fr38,fr81,fr83,fr91,fr319,fr371,fr372,fr122,fr373,fr369,fr334,fr348,fr374],[2,1666129364,389567020,414104218,312190272,50102308,126680896,484659334,415573464,577584192,1261058046,(-270458708),96060330,73718412,323031336,52028378,11970460,926927243,653091745,35911380]⟩,⟨[fr534,fr37,fr2,fr243,fr3,fr4,fr13,fr5,fr38,fr115,fr319,fr116,fr372,fr122,fr373,fr369,fr340,fr376,fr374,fr227],[10,6305290230,9938993120,744411551,459011998,581697988,1560951360,250511540,2423296670,1355635900,(-1352293540),7169224979,368592060,1615156680,260141890,59852300,480301650,888875840,179556900,(-2887920960)]⟩,⟨[fr534,fr37,fr2,fr243,fr3,fr4,fr13,fr5,fr38,fr115,fr319,fr116,fr372,fr373,fr369,fr340,fr376,fr374,fr235,fr236],[10,6305290230,9938993120,744411551,459011998,581697988,1560951360,250511540,2423296670,1355635900,(-1352293540),7169224979,368592060,260141890,59852300,480301650,888875840,179556900,(-652516360),962640320]⟩,⟨[fr534,fr37,fr2,fr243,fr3,fr4,fr13,fr5,fr38,fr115,fr83,fr319,fr116,fr372,fr364,fr450,fr374,fr340,fr334,fr241],[2,1261058046,1632248288,77772243,234022534,258559732,312190272,50102308,484659334,271127180,254552856,(-270458708),1149404727,73718412,52028378,11970460,104056756,96060330,109629792,323031336]⟩,⟨[fr542,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr100,fr14,fr371,fr122,fr546,fr547,fr448,fr548],[15,5593883520,7920625719,3049903273,4871007446,2839293150,2839293150,150000,377625360,3017144655,3598702090,571434750,3304019652,281483631,488340924,9544416327,558675795,170578290,1605692514,511734870]⟩,⟨[fr542,fr34,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr8,fr83,fr100,fr371,fr122,fr546,fr547,fr448,fr374],[1,338823000,487108161,110092255,274701022,189286210,189286210,10000,25175024,201142977,228545950,34102568,38095650,199801200,51321637,649956393,37245053,11371886,125811743,34115658]⟩,⟨[fr542,fr34,fr2,fr444,fr3,fr4,fr13,fr5,fr6,fr7,fr445,fr83,fr100,fr371,fr122,fr549,fr550,fr374,fr346,fr448],[3,1118776704,1138328899,23895287,567858630,567858630,30000,75525072,603428931,844835505,1001352253,114286950,437905808,153964911,1465375803,111735159,34115658,557245306,333774988,256311885]⟩,⟨[fr542,fr34,fr2,fr444,fr3,fr4,fr13,fr5,fr6,fr7,fr445,fr8,fr83,fr100,fr371,fr122,fr549,fr550,fr552,fr448],[3,4286092,1138328899,23895287,567858630,567858630,30000,75525072,603428931,1959326117,1001352253,1114490612,114286950,437905808,153964911,1465375803,111735159,34115658,223470318,256311885]⟩,⟨[fr568,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr100,fr14,fr371,fr122,fr546,fr547,fr448,fr548],[30,43137586770,15375913308,6110280866,10154885332,8040356055,5859314235,3000,784806270,1168346310,7636509860,1135048830,6813946569,672056202,981386898,19704861114,1339022220,262805820,3659431338,788417460]⟩,⟨[fr568,fr37,fr2,fr15,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr83,fr100,fr371,fr362,fr122,fr546,fr547,fr448,fr374],[42,60392621478,20450988708,6403813366,12603904580,11256498477,8203039929,4200,1098728778,1635684834,10691113804,1589068362,9001880235,2074492380,240327960,29737385406,1874631108,367928148,5823754596,1344112404]⟩,⟨[fr568,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr445,fr83,fr91,fr100,fr371,fr122,fr549,fr550,fr374,fr346,fr448],[2,2712013072,832266802,536023737,390620949,200,52320418,77889754,426186476,651162816,75669922,163826046,275953039,110229540,957942198,89268148,17520388,445775164,267238868,162790704]⟩]
private theorem frk41:FQ.allOk 19 frc41=true:=by decide +kernel
@[reducible] private noncomputable def frc42:List FQ.C:=[⟨[fr568,fr37,fr2,fr444,fr3,fr4,fr13,fr5,fr6,fr445,fr115,fr83,fr91,fr100,fr371,fr122,fr549,fr550,fr374,fr448],[6,6640897268,3991942354,1495141948,1608071211,1171862847,600,156961254,233669262,458346500,1603433208,227009766,1986620086,827859117,330688620,2873826594,267804444,52561164,535608888,488372112]⟩]
private theorem frk42:FQ.allOk 19 frc42=true:=by decide +kernel
@[reducible] private noncomputable def frc43:List FQ.C:=[⟨[fr302,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr83,fr91,fr319,fr320,fr362,fr363,fr122,fr364,fr365,fr322,fr366],[10,1781767098,10403753140,3871672474,3995773104,150000000000,250506050,2424961280,9773310796,5777537692,150000000200,4525005022,2499009138,104115967,480244930,264192093,154086466374,260318130,59770380,1265073283,179311140]⟩,⟨[fr302,fr37,fr2,fr244,fr13,fr5,fr6,fr7,fr305,fr83,fr91,fr319,fr100,fr116,fr362,fr363,fr122,fr364,fr365,fr322,fr367],[3,409590969,3191482437,37230189,45000000000,75151815,727488384,2661290616,1643027100,45000000060,1482440667,(-1647761121),1168653862,42803662,144073479,110492418,46260644865,78095439,17931114,410756775,53793342]⟩,⟨[fr302,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr83,fr91,fr319,fr362,fr363,fr122,fr368,fr369,fr367,fr370,fr322],[3,631726691,3954166528,994893625,1032123814,45000000000,75151815,727488384,1432520184,1233436956,45000000060,2523758327,416486507,144073479,110492418,45851054721,78095439,17931114,416520293,260329415,308359239]⟩,⟨[fr302,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr83,fr91,fr319,fr116,fr362,fr363,fr122,fr368,fr369,fr375,fr322],[3,1034354481,3121125942,994893625,1032123814,45000000000,75151815,727488384,1432520184,1233436956,45000000060,857677155,416486507,833040586,144073479,110492418,45851054721,78095439,17931114,156190878,308359239]⟩,⟨[fr534,fr37,fr2,fr15,fr329,fr244,fr13,fr5,fr6,fr305,fr83,fr319,fr100,fr320,fr362,fr363,fr122,fr364,fr365,fr322,fr366],[20,12610580460,11508050184,3677679628,6515486716,245371980,3121902720,501023080,4846593340,5038576760,5775841920,(-10986671440),7992396672,208952911,960603300,528231209,13948565192,520283780,119704600,2529402069,359113800]⟩,⟨[fr534,fr37,fr2,fr15,fr329,fr243,fr244,fr13,fr5,fr6,fr305,fr83,fr319,fr100,fr362,fr363,fr122,fr364,fr365,fr322,fr367],[3,1891587069,1708569921,92109241,887226474,42426749,36805797,468285408,75153462,726989001,755786514,866376288,(-1478293720),1083973825,144090495,110577618,2127559992,78042567,17955690,410753247,53867070]⟩,⟨[fr534,fr37,fr2,fr329,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr83,fr319,fr362,fr363,fr122,fr368,fr369,fr367,fr370,fr322],[2,1261058046,953578310,243142962,663820516,688357714,312190272,50102308,484659334,227279550,579617526,577584192,278048284,96060330,73718412,1145791824,52028378,11970460,277204883,173148127,205690122]⟩,⟨[fr534,fr37,fr2,fr243,fr3,fr4,fr13,fr5,fr6,fr7,fr305,fr83,fr319,fr116,fr362,fr363,fr122,fr368,fr369,fr367,fr322],[2,1261058046,1299874564,93573547,476673422,501210620,312190272,50102308,484659334,956708436,822760488,577584192,278048284,252722707,96060330,73718412,1145791824,52028378,11970460,104056756,205690122]⟩]
private theorem frk43:FQ.allOk 20 frc43=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG256At256x65_0:Rules53 .g 256 ⟨17426513,17889062,-16803934,4029264,9854608,-13883273,-2899387,0,465578,10340632,252588,1734431,-5263781,0,521811,334016,241616⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 0 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.pay.pole.1 ut ue ezr erz z0x0 z0x1 d1x2 d1x3
    ·rcases step53 k (71) with d2x0|d2x0
     ·rcases step53 p (999) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 6 ζ h.q.hc h.q.hL h.q.hX h.b0 h.limit re ut z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 7 ζ h.q.hc h.q.hL h.q.hX h.b0 h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.he.1 h.q.hv.2 z0x0 d1x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases step53 k (70) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un ez ezr z0x0 z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.pay.floor um rb ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.pay.pos h.pay.floor ut uv av cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 14 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm ie gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 15 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 re ut ur hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv ue cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 9 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 12 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 2 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d0x0 d1x0
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 k (165) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d3x2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d1x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (19) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 18 ζ h.q.hc h.q.hX h.q.hv.2 h.b0 av ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 19 ζ h.q.hc h.q.hX h.q.he.1 h.b0 h.pay.floor av ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 20 ζ h.q.hc h.q.hX h.b0 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x4
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 h.q.ha hg high.eq d0x1 d2x0 d3x0
       ·rcases step53 p (825) with d4x0|d4x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 21 ζ h.q.hc h.q.hX h.b0 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 22 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d5x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 23 ζ h.q.hc h.q.hX h.b0 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d1x0 d3x0 d4x0 d5x0
         ·rcases step53 p (834) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 24 ζ h.q.hc h.q.hX h.q.he.2 h.b0 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 ut g0x0 wax0 wax1 wax2 d0x0 d1x0 d3x0 d5x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·rcases step53 p (834) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 ut hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 28 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 28 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 29 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 ut av lm high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut uv high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 2 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 3 ζ h.q.hX h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 4 ζ h.q.hL h.q.hX h.q.hv.2 h.b0 h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d2x4
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 5 ζ h.q.hL h.q.hX h.q.ha h.b0 ut lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d1x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (341) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 h.q.he.2 h.q.ha lm g0x0 d1x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x3 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 9 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 10 ζ h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem cLocalG256At256x65_1:MixRules62 .aux 256 ⟨1786606743,1774196680,-2628563513,549253707,827654683,-1376908285,-71724455,0,15000000020,2007585497,25050605,242496128,-746860921,15000000000,48024493,36830806,5977038⟩ 26031813:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 13 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 re un ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 14 ζ h.q.hc h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 re un ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor ezr erz az z0x0 z0x1 d0x1 d1x1 d1x2
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1 d2x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1 d2x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.limit ut ezr erz z0x0 z0x1 d0x0 d0x3 d1x1 d1x2
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 12 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit h.pay.pole.1 re ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 13 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit h.pay.pole.1 re ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1 d2x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1 d2x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.oddLimit re ut yn ezr erz z0x0 z0x1 d0x2 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 h.oddLimit re ut yn ezr erz z0x0 z0x1 d0x2 d0x3 d1x1 d1x2
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d3x0
      ·rcases step53 w (-7) with d4x0|d4x0
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 16 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit h.pay.pole.1 re ut ue z0x0 z0x1 d0x3 d1x0 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut z0x0 z0x1 d0x0 d1x0 d2x1 d3x0 d4x0 d5x0
       ·rcases step53 p (999) with d5x0|d5x0
        ·rcases step53 a (3) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 18 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d1x0 d2x1 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut z0x0 z0x1 d0x0 d0x3 d1x0 d2x1 d4x0 d6x0
        ·rcases step53 k (70) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d0x3 d1x0 d2x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut z0x0 z0x1 d0x0 d1x0 d2x1 d4x0 d5x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.limit h.pay.pole.1 ut ue rb ez z0x0 z0x1 d0x3 d1x0 d2x1 d2x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 rb z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr d2x1 d2x2
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.limit h.pay.pole.1 ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1 d2x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 26 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1 d2x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk22 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 0 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit h.pay.pole.1 re ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.oddLimit re ut yn ezr erz z0x0 z0x1 d0x2 d0x3 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue rb ez z0x0 z0x1 d0x3 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr d2x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 10 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit h.pay.pole.1 re ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.oddLimit re ut yn ezr erz z0x0 z0x1 d0x2 d0x3 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue rb ez z0x0 z0x1 d0x3 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr d2x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 h.q.hv.1 ez kwz z0x0 d2x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 4 ζ h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 18 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 20 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d1x3 d1x5 ve d2x0
     ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 1 z0x0 d1x0 ve d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d1x5 d2x0 d3x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 5 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut av uk cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 21 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 22 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 23 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 24 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 25 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 8 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 26 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 12 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x2 d0x0 d0x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 13 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm hg ie her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 14 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm hg ie her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 15 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm hg ie her hw z0x0 z0x1 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 16 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 17 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 17 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 18 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 19 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk33 19 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie hk g0x0 wax1 wax2 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hk wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0
       ·rcases step53 k (42) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 27 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut ie hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0 d7x0
          ·rcases step53 T (2) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz um av hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0 d7x2 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 29 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0 d8x0
         ·have vr:=hv d6x0
          rcases step53 k (44) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 6 h.q.hi ie hk d4x0 d6x0 d6x3 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 30 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d6x0 d6x5 d7x0
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie hk rv lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk23 31 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ie hk rv g0x0 wax0 wax1 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk43 0 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hk hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk43 1 ζ h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un av cm ie hk hs rv lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk43 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 6 ζ h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm ie hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk43 3 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hk rv lmu xmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 7 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ur cm ie hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0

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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 2 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
    ·rcases step53 k (165) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 5 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 d0x2 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d0x2 d3x0 d4x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d2x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 11 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (834) with d5x0|d5x0
        ·rcases step53 k (213) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 12 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut g0x0 wax1 wax2 d0x0 d0x3 d1x0 d1x2 d2x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 14 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d4x1 d5x0
        ·rcases step53 p (829) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 16 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 17 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x1 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 18 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x2 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 19 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 k (213) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
      ·rcases step53 p (834) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 4 h.q.he.2 high.eq g0x0 wax0 d0x2 d0x3 d1x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 20 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x2 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 21 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 22 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk34 22 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 10 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG256At256x65_3:MixRules62 .skip 256 ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,15000000020,2751133676,25026263,166320062,-392746786,15000010000,1525607,45917918,27655400⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 20 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor un ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit ut ezr erz hz.hw z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.oddLimit un ay ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 28 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (1179) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 29 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d3x0 d3x1 d3x5 ve vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um rb ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 4 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 5 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 uk ur hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 14 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 9 ζ h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur cm ie hs lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 7 h.q.he.2 hg high.eq wax0 d2x0 d3x1 d3x3
      ·rcases step53 k (141) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d1x0 d2x0 d3x0
     ·rcases step53 k (141) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg ie high.eq wax0 wax1 d1x1 d1x2 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos uv hg high.eq wax0 wax1 d1x0 d1x1 d1x2 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (102) with d0x0|d0x0
    ·rcases step53 r (204) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 14 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 15 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 d1x1 d1x2
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 16 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax2 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d1x0 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases step53 T (191) with d1x0|d1x0
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·rcases step53 r (170) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 8 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 21 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz av lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d2x0 d3x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 p (816) with d4x0|d4x0
         ·rcases splitGap53 h.modT (by decide) (47) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 0 h.q.hv.1 h.q.hv.2 ie high.eq high.w5 g0x0 wax0 d0x1 d2x0 d3x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 un d1x0 d5x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 y7 d0x1 d2x0 d3x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ie high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d5x0
        ·rcases step53 p (823) with d4x0|d4x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 5 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz um ie high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 eq7 y7 d0x1 d1x0 d3x0 d4x0 d5x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 5 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz um ie high.eq high.w5 g0x0 wax0 y7 d0x1 d4x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 eq7 y7 d0x1 d1x0 d3x0 d3x2 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·rcases step53 r (170) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 8 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d3x0
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.floor lm high.eq g0x0 wax0 y7 d1x0 d2x0 d3x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 9 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d5x2
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d1x0 d4x4
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 p (816) with d4x0|d4x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 29 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 y7 d1x0 d2x0 d3x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 30 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq g0x0 eq7 y7 d0x1 d2x0 d3x0 d4x0 d5x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ie high.w5 g0x0 wax0 y7 d1x0 d2x0 d3x0 d4x0 d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ay ie high.eq g0x0 wax0 y7 d0x1 d2x0 d3x0 d6x0
           ·rcases step53 T (192) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ya ie high.eq g0x0 eq7 y7 d0x1 d2x0 d3x0 d5x0 d6x0 d7x0
            ·rcases splitGap53 h.modT (by decide) (48) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 d3x0 d7x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ya ie g0x0 eq7 y7 d2x0 d3x0 d5x0 d6x0 d8x0
        ·rcases splitGap53 h.modT (by decide) (47) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 um d1x0 d4x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 5 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 31 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 y7 d4x0 d5x0 d7x0
          ·rcases step53 r (172) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 2 hg high.eq eq7 d3x2 d5x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor uv high.eq g0x0 eq7 y7 d3x0 d4x0 d5x0 d6x0
     ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
      ·rcases step53 r (170) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 1 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut av high.eq high.w2 g0x0 wax0 y7 d0x2 d0x3 d1x0 d2x0
      ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d2x1 d3x0
        ·rcases step53 p (2109) with d4x0|d4x0
         ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 3 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d1x0 d2x3 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 4 d2x1 d5x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d1x0 d2x3
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (277) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 8 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut hg high.eq eq7 y7 d0x0 d0x1 d0x2 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm high.eq high.w2 g0x1 y
theorem cLocalG256At256x65_4:MixRules62 .skip 256 ⟨1791803465,1772503458,-1664860536,354516375,1021057458,-1375566813,-426599404,0,131206233,2751133676,25026263,166320062,-392746786,10000,1525607,45917918,27655400⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 22 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor re ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (1179) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 20 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d3x0 d3x1 d3x5 ve vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 h.oddLimit un ay ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 27 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 16 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 28 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 17 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 29 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos um ut cm hg ie ef gr z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 18 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 19 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 18 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 20 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um ut hg ie hk hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 19 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um ut hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 20 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um ut hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 30 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ur ie hs g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 21 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 23 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos ut uk cm hk hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 24 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 7 h.q.he.2 hg high.eq wax0 d2x0 d3x1 d3x3
      ·rcases step53 k (141) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 31 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d1x0 d2x0 d3x0
     ·rcases step53 k (141) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg ie high.eq wax0 wax1 d1x1 d1x2 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos uv hg high.eq wax0 wax1 d1x0 d1x1 d1x2 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (102) with d0x0|d0x0
    ·rcases step53 r (204) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 28 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 29 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 d1x1 d1x2
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 30 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg ie high.eq wax0 wax1 wax2 d1x0 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases step53 T (191) with d1x0|d1x0
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·rcases step53 r (170) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 8 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz av lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d2x0 d3x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 p (816) with d4x0|d4x0
         ·rcases splitGap53 h.modT (by decide) (47) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 0 h.q.hv.1 h.q.hv.2 ie high.eq high.w5 g0x0 wax0 d0x1 d2x0 d3x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 un d1x0 d5x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 y7 d0x1 d2x0 d3x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ie high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d5x0
        ·rcases step53 p (823) with d4x0|d4x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 5 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz um ie high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 eq7 y7 d0x1 d1x0 d3x0 d4x0 d5x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 5 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz um ie high.eq high.w5 g0x0 wax0 y7 d0x1 d4x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz uv high.eq g0x0 eq7 y7 d0x1 d1x0 d3x0 d3x2 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·rcases step53 r (170) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 8 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d3x0
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.floor lm high.eq g0x0 wax0 y7 d1x0 d2x0 d3x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 9 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d5x2
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d1x0 d4x4
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 p (816) with d4x0|d4x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 y7 d1x0 d2x0 d3x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq g0x0 eq7 y7 d0x1 d2x0 d3x0 d4x0 d5x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ie high.w5 g0x0 wax0 y7 d1x0 d2x0 d3x0 d4x0 d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ay ie high.eq g0x0 wax0 y7 d0x1 d2x0 d3x0 d6x0
           ·rcases step53 T (192) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ya ie high.eq g0x0 eq7 y7 d0x1 d2x0 d3x0 d5x0 d6x0 d7x0
            ·rcases splitGap53 h.modT (by decide) (48) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 d3x0 d7x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ya ie g0x0 eq7 y7 d2x0 d3x0 d5x0 d6x0 d8x0
        ·rcases splitGap53 h.modT (by decide) (47) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 um d1x0 d4x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 5 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 y7 d4x0 d5x0 d7x0
          ·rcases step53 r (172) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 2 hg high.eq eq7 d3x2 d5x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor uv high.eq g0x0 eq7 y7 d3x0 d4x0 d5x0 d6x0
     ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
      ·rcases step53 r (170) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 15 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut av high.eq high.w2 g0x0 wax0 y7 d0x2 d0x3 d1x0 d2x0
      ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d2x1 d3x0
        ·rcases step53 p (2109) with d4x0|d4x0
         ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 17 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d1x0 d2x3 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 4 d2x1 d5x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 19 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d1x0 d2x3
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (277) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 8 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut hg high.eq eq7 y7 d0x0 d0x1 d0x2 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 26 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 27 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 28 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 29 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 30 ζ h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 31 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av cm la high.eq high.w2 g0x1 y
theorem cLocalG256At256x65_6:MixRules62 .aux 256 ⟨1786530609,1774262010,-1666524191,549333572,827609269,-1376935820,-71822755,0,288792096,2007464843,25051154,242329667,-746770184,156095136,48030165,36859206,5985230⟩ 26014189:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 4 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 re uk ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 5 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 re uk ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor un ez ezr erz az hz.hw z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.floor un ez ezr erz az hz.hw z0x0 z0x1 d0x1 d1x1 d1x2
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1 d2x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1 d2x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi re ut erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d2x0
     ·rcases step53 k (71) with d3x0|d3x0
      ·rcases step53 p (999) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 r (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 13 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit re ut z0x0 z0x1 d0x0 d0x3 d1x1 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 14 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d1x1 d3x0 d4x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.he.1 h.q.hv.2 z0x0 d0x3 d3x0 d4x0 d5x0 d5x1 vr
       ·rcases step53 k (70) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x1 d4x0 d5x0
      ·rcases step53 p (974) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ez z0x0 z0x1 d0x0 d0x3 d1x1 d2x0 d3x0 d4x0 d5x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 9 h.q.he.1 h.q.hv.2 z0x0 d0x3 d2x0 d4x0 d5x0 d5x1 vr
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x3 d1x1 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ez ezr z0x0 z0x1 d1x1 d2x0 d3x0 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor un ez ezr erz az hz.hw z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 30 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor un ez ezr erz az hz.hw z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 8 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 25 ζ h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 8 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d2x3 d2x5 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 11 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d2x0 d2x5 ve d3x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 26 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut av uk cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 11 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 27 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 28 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 12 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 29 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 30 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 31 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 16 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x2 d0x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 1 ζ h.q.hX h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av cm hg ie gr z0x0 z0x2 d0x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 3 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 4 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hk g0x0 wax1 wax2 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       rcases step53 k (42) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 9 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut ie hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0 d5x0 d6x0
         ·rcases step53 T (2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz um av hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0 d5x0 d6x2 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0 d5x0 d7x0
        ·have vr:=hv d5x0
         rcases splitGap53 h.q.hp (by decide) (63) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 10 h.q.he.2 h.q.hv.2 d0x0 d1x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 17 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie hk g0x0 wax1 wax2 wax3 d3x3 d5x0 d5x5 d6x0
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hk rv lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 18 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos ut ur hk rv g0x0 wax0 wax1 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk43 4 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm hk hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk43 5 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av cm hk hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk43 6 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm ie hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk43 7 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hk rv lmu xmu g0x0 y2 y d0x0 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 7 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos ut ur hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 8 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos ut ur hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 9 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos ut ur cm hk rv xmu y2 y d0x0 d1x0 d2x0 d3x1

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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 12 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
    ·rcases step53 k (165) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 15 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 d0x2 d1x0 d2x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d0x2 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (834) with d5x0|d5x0
        ·rcases step53 k (213) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 5 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut g0x0 wax1 wax2 d0x0 d0x3 d1x0 d1x2 d2x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 7 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d4x1 d5x0
        ·rcases step53 p (829) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 9 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 10 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x1 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 11 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x2 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 12 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (213) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d2x0 d3x0
      ·rcases step53 p (834) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 4 h.q.he.2 high.eq g0x0 wax0 d0x2 d0x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 13 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 14 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 24 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 25 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 26 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG256At256x65_7:MixRules62 .psi 256 ⟨1756704275,1756704275,-1674803335,378572420,1005183256,-1383748656,-285442838,0,38095650,1010823088,25175024,201142977,-531095833,10000,51321637,0,11371886⟩ 37245053:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 24 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 25 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1 d1x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 16 ζ h.q.hc h.q.hL h.q.hv.1 h.cz re ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 17 ζ h.q.hc h.q.hL h.q.hv.1 re ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 24 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 25 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases step53 k (71) with d3x0|d3x0
      ·rcases step53 p (999) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 r (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 26 ζ h.q.hc h.q.hL h.cz h.limit re ut z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0 d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 27 ζ h.q.hc h.q.hL h.q.he.2 h.cz h.limit ut z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 28 ζ h.q.hc h.q.hL h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d5x0 d6x0 d7x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.he.1 h.q.hv.2 z0x0 d1x3 d3x0 d4x0 d5x0 d5x1 vr
       ·rcases step53 k (70) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d2x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 10 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 3 ζ h.q.hc h.q.hL h.q.hv.1 h.cz re ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 11 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz av ezr erz z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 15 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 20 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.cz h.pay.pos h.pay.floor ut uv av cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 18 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 21 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 22 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 19 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 20 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 21 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 22 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 23 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 24 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 25 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 26 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 23 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie gr her z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 27 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 28 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 29 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x1 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 27 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 30 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 4 ζ h.q.hc h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 4 ζ h.q.hc h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 4 ζ h.q.hc h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur ue hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 24 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re ut ur hs rv g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 10 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 11 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 12 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 13 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hs rv g0x0 y2 y d0x0 d1x0 d1x1 d2x0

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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (230) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d0x1 d2x0 d3x1 d3x2
     ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 6 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d0x1 d2x0 d2x1 d2x5 d3x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 7 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
    ·rcases step53 i (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 2 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d2x0
     ·rcases step53 r (178) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d3x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 k (165) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.pos h.pay.pole.1 g0x0 wax2 d0x0 d0x2 d2x0 d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d1x0 d4x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax2 d0x2 d3x0 d4x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d0x2 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 12 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d2x1 d2x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 13 ζ h.q.hc h.q.hv.2 h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
      ·rcases step53 r (170) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d4x0
       ·rcases step53 p (834) with d5x0|d5x0
        ·rcases step53 k (213) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 14 ζ h.q.hc h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 15 ζ h.q.hc h.q.he.2 h.q.ha h.cz ut g0x0 wax1 wax2 d0x0 d0x3 d1x0 d1x2 d2x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 16 ζ h.q.ha h.cz ut cm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 17 ζ h.q.hc h.q.he.1 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 18 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 k (213) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
      ·rcases step53 p (834) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 4 h.q.he.2 high.eq g0x0 wax0 d0x2 d0x3 d1x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 0 ζ h.q.hc h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x2 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 3 ζ h.q.hc h.q.hL h.q.hv.2 h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 4 ζ h.q.hc h.q.hL h.q.hi h.cz ut av lm high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 7 ζ h.q.hc h.q.hL h.q.hv.2 h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 8 ζ h.q.hc h.q.hL h.q.hi h.cz ut av lm high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 11 ζ h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 12 ζ h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 13 ζ h.q.hL h.q.hv.2 h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 14 ζ h.q.hL h.q.hi h.cz ut av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 15 ζ h.q.hL h.q.he.2 h.q.hi h.cz ut uv high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 16 ζ h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 16 ζ h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 17 ζ h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 18 ζ h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 19 ζ h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 20 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG256At256x65_8:MixRules62 .psi 256 ⟨1779856524,1852557918,-1740642407,390620949,1047309611,-1437914560,-283658625,0,37834961,2875834119,26160209,38944877,-567099270,100,55114770,0,8760194⟩ 44634074:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 30 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 31 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 28 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor ur ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 29 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.pay.floor ur ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d2x0
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 30 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 31 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d1x1 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 6 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 7 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 10 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz ut ue ezr erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 16 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 ut ue ezr erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 18 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 19 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 20 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 21 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 18 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 23 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 20 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 10 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 25 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor ur ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 26 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 30 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 11 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ur ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz av ur erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 6 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 0 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 9 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 10 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 21 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 22 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 11 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 12 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 13 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 14 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 23 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 24 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 25 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 26 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 15 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie gr z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 27 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm hg ie gr hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 28 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 29 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x1 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 7 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 30 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 9 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 10 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue ie hs lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue ie hs lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue ie hs lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 16 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ie hs g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 14 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 15 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 16 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 2 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk42 0 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 3 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur cm ie hs g0x0 y2 y d0x0 d1x0 d2x0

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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (230) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 7 h.q.he.2 hg high.eq wax0 d3x0 d4x1 d4x3
      ·rcases step53 k (141) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 18 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0
     ·rcases step53 k (141) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 6 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d2x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 5 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d0x1 d2x1 d2x2 d3x0 d4x0
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x1 d4x0
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x1 d5x0
        ·rcases step53 r (232) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 3 hg high.eq wax0 d2x2 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos um high.eq g0x0 wax0 wax1 d0x1 d3x0 d4x1 d5x1 d6x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 7 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 8 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax2 d0x2 d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 7 d2x0 d3x0 d4x0
       ·rcases step53 k (166) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 20 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax2 d0x2 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ie g0x0 wax0 wax2 d0x2 d1x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax2 d0x2 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax2 d0x2 d2x0 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
       ·rcases step53 r (170) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 8 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 13 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0
       ·rcases step53 r (170) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 8 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 14 ζ h.q.hc h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 p (304) with d5x0|d5x0
        ·rcases step53 T (340) with d6x0|d6x0
         ·rcases step53 k (213) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 1 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 15 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0
         ·rcases step53 k (213) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 16 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 17 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
        ·rcases step53 k (213) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 18 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ay ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d7x0
          ·rcases step53 T (347) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ya ie g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 6 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.floor ya ie high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d4x0 d6x0 d7x0 d8x0
       ·rcases step53 k (213) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 7 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d5x0 d6x0
         ·rcases step53 r (172) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.hv.1 ya hg ie lm d3x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 0 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d5x0 d7x0
        ·rcases step53 r (172) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 4 hg high.eq wax0 d4x2 d5x0 d6x0
         ·rcases splitGap53 h.q.hp (by decide) (86) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 1 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d7x0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 3 ζ h.q.hc h.b0 h.cz ut av high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d3x1 d4x0
       ·rcases step53 p (829) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 5 ζ h.q.hc h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 6 ζ h.q.hc h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 7 ζ h.q.hc h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d1x2 d2x0 d3x3
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (213) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 8 ζ h.q.hc h.q.hi h.b0 h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.floor av ie lm high.w2 g0x0 wax0 y7 d1x1 d2x1 d3x0
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ie lm high.eq g0x0 wax0 y7 d1x1 d2x1 d3x0 d4x0
        ·rcases step53 k (277) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 12 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 y7 d1x1 d2x1 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 eq7 y7 d1x1 d2x1 d4x0 d4x2 d5x0
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x3 d1x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1 d2x0
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 16 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 20 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 22 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 23 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 24 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 25 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 26 ζ h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 27 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 27 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 28 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 29 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 30 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 31 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
