import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 150000450 (.sub (.v 0) (.v 1))) (.mul 148511328 (.v 1))) (.mul (-149999900) (.v 2))) (.mul 68406235 (.v 3))) (.mul 56042090 (.sub (.v 4) (.v 5)))) (.mul (-124447726) (.v 6))) (.mul (-20755365) (.sub (.v 7) (.v 5)))) (.mul 1500000 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 13373600 (.v 11))) (.mul 652645 (.v 12))) (.mul 3549490 (.v 10))) (.mul 14958004 (.v 13))) (.mul 3488550 (.v 14))) (.mul 5381365 (.v 15))) (.mul 1285139 (.v 16))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr10:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr11:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr12:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr13:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr17:FQ.R:=.le (.k 64) (.v 17)
private noncomputable def fr18:FQ.R:=.le (.v 17) (.v 13)
private noncomputable def fr19:FQ.R:=.le (.mul (-6) (.v 17)) (.v 16)
private noncomputable def fr20:FQ.R:=.le (.neg (.v 17)) (.v 14)
private noncomputable def fr21:FQ.R:=.le (.mul (-2) (.v 17)) (.v 15)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr25:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def fr26:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 17)
private noncomputable def fr27:FQ.R:=.le (.mul (-4) (.v 17)) (.v 16)
private noncomputable def fr28:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 12)
private noncomputable def fr29:FQ.R:=.le (.v 8) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr30:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr32:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 12) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr33:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr34:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr35:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr37:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.v 8) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 12))
private noncomputable def fr39:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 8))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def fr41:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def fr43:FQ.R:=.le (.v 12) (.k 219)
private noncomputable def fr44:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr45:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr46:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr47:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr48:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def fr49:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 12)
private noncomputable def fr50:FQ.R:=.le (.v 17) (.mul 16 (.k 4))
private noncomputable def fr51:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def fr52:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 17)
private noncomputable def fr53:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 12))
private noncomputable def fr54:FQ.R:=.le (.mul 2 (.v 17)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr56:FQ.R:=.le (.add (.add (.v 3) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr57:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 4)) (.v 0))
private noncomputable def fr58:FQ.R:=.le (.sub (.add (.v 2) (.v 4)) (.v 3)) (.mul 2 (.neg (.k 1)))
private noncomputable def fr59:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr60:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr61:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr63:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 17))
private noncomputable def fr64:FQ.R:=.le (.neg (.v 17)) (.v 15)
private noncomputable def fr65:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr66:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr67:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr68:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr69:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr70:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr71:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr72:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr73:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr74:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr75:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr76:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr77:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr78:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr79:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr80:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr81:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr82:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr83:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr84:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr85:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr86:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr87:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 17))
private noncomputable def fr88:FQ.R:=.le (.add (.mul (-6) (.v 17)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fr89:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 150000450 (.sub (.v 0) (.v 1))) (.mul 148511328 (.v 1))) (.mul (-149999900) (.v 2))) (.mul 68406235 (.v 3))) (.mul 56042090 (.sub (.v 4) (.v 5)))) (.mul (-124447726) (.v 6))) (.mul (-20755365) (.sub (.v 7) (.v 5)))) (.mul 1500000 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 13373600 (.v 11))) (.mul 50 (.v 6))) (.mul 652645 (.v 12))) (.mul 3549490 (.v 10))) (.mul (-49375322) (.v 18))) (.mul 14958004 (.v 13))) (.mul 3488550 (.v 14))) (.mul 5381365 (.v 15))) (.mul 1285139 (.v 16))) (.k 0)
private noncomputable def fr90:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr91:FQ.R:=.le (.v 17) (.v 18)
private noncomputable def fr92:FQ.R:=.le (.sub (.mul 2 (.v 18)) (.v 0)) (.v 4)
private noncomputable def fr93:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr94:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr95:FQ.R:=.le (.add (.mul 2 (.v 18)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr97:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 17)
private noncomputable def fr98:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 17))
private noncomputable def fr99:FQ.R:=.le (.sub (.v 18) (.v 17)) (.v 11)
private noncomputable def fr100:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr101:FQ.R:=.le (.add (.v 17) (.v 6)) (.v 4)
private noncomputable def fr102:FQ.R:=.le (.v 18) (.v 4)
private noncomputable def fr103:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr104:FQ.R:=.le (.mul 3 (.v 17)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr105:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr106:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr107:FQ.R:=.le (.sub (.v 19) (.v 17)) (.v 14)
private noncomputable def fr108:FQ.R:=.le (.sub (.v 19) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr109:FQ.R:=.le (.v 19) (.v 17)
private noncomputable def fr110:FQ.R:=.le (.mul (-2) (.v 17)) (.v 16)
private noncomputable def fr111:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 18))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fr112:FQ.R:=.le (.sub (.mul 4 (.v 18)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fr113:FQ.R:=.le (.v 19) (.mul 2 (.v 17))
private noncomputable def fr114:FQ.R:=.le (.mul 2 (.v 17)) (.v 14)
private noncomputable def fr115:FQ.R:=.le (.mul 0 (.v 17)) (.v 16)
private noncomputable def fr116:FQ.R:=.le (.v 19) (.mul 3 (.v 17))
private noncomputable def fr117:FQ.R:=.le (.mul 7 (.v 17)) (.v 16)
private noncomputable def fr118:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr119:FQ.R:=.eq (.v 18) (.v 17)
private noncomputable def fr120:FQ.R:=.le (.mul 4 (.v 17)) (.v 14)
private noncomputable def fr121:FQ.R:=.le (.mul 3 (.v 17)) (.v 15)
private noncomputable def fr122:FQ.R:=.le (.mul 15 (.v 17)) (.v 16)
private noncomputable def fr123:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr124:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr125:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fr126:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr127:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr128:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr129:FQ.R:=.le (.mul 2 (.v 17)) (.v 18)
private noncomputable def fr130:FQ.R:=.le (.add (.mul (-4) (.v 17)) (.mul 2 (.v 19))) (.v 16)
private noncomputable def fr131:FQ.R:=.le (.v 19) (.sub (.mul 4 (.v 18)) (.v 17))
private noncomputable def fr132:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fr133:FQ.R:=.le (.mul 2 (.v 0)) (.v 1)
private noncomputable def fr134:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def fr135:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr136:FQ.R:=.le (.mul 4 (.v 18)) (.v 14)
private noncomputable def fr137:FQ.R:=.le (.mul 4 (.v 18)) (.v 19)
private noncomputable def fr138:FQ.R:=.eq (.v 11) (.v 18)
private noncomputable def fr139:FQ.R:=.eq (.v 18) (.mul 3 (.v 17))
private noncomputable def fr140:FQ.R:=.le (.mul 4 (.v 17)) (.v 11)
private noncomputable def fr141:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr142:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr143:FQ.R:=.le (.v 7) (.v 8)
private noncomputable def fr144:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr145:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 4))
private noncomputable def fr146:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.v 7))
private noncomputable def fr147:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.v 7))
private noncomputable def fr148:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr149:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 18)) (.v 8)) (.v 4))
private noncomputable def fr150:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 17))
private noncomputable def fr151:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 17))
private noncomputable def fr152:FQ.R:=.le (.mul 3 (.v 17)) (.v 16)
private noncomputable def fr153:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr154:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr155:FQ.R:=.le (.k 64) (.v 8)
private noncomputable def fr156:FQ.R:=.le (.v 8) (.v 9)
private noncomputable def fr157:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr158:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 7)) (.v 4))
private noncomputable def fr159:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.v 8))
private noncomputable def fr160:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 10))
private noncomputable def fr161:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 17))
private noncomputable def fr162:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr163:FQ.R:=.le (.mul 4 (.add (.k 10) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr164:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr165:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 22))
private noncomputable def fr166:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fr167:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr168:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 11))
private noncomputable def fr169:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul 2 (.k 65))
private noncomputable def fr170:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr171:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr172:FQ.R:=.le (.mul 2 (.add (.k 65) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr173:FQ.R:=.le (.sub (.sub (.v 4) (.v 9)) (.v 5)) (.mul 2 (.neg (.k 12)))
private noncomputable def fr174:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 9))) (.v 5)) (.mul 2 (.k 2))
private noncomputable def fr175:FQ.R:=.le (.sub (.sub (.v 4) (.v 18)) (.v 6)) (.mul 2 (.neg (.k 12)))
private noncomputable def fr176:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 18))) (.v 6))
private noncomputable def fr177:FQ.R:=.le (.mul 2 (.add (.neg (.k 12)) (.k 1))) (.sub (.sub (.v 4) (.v 18)) (.v 6))
private noncomputable def fr178:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 18)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr179:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 17))
private noncomputable def fr180:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr181:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr182:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr183:FQ.R:=.eq (.v 8) (.v 7)
private noncomputable def fr184:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.v 7))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 6))
private noncomputable def fr186:FQ.R:=.le (.sub (.sub (.v 3) (.v 8)) (.v 4)) (.mul 2 (.neg (.k 12)))
private noncomputable def fr187:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 14))
private noncomputable def fr188:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr189:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fr190:FQ.R:=.le (.mul 4 (.add (.k 14) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr191:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 12))
private noncomputable def fr192:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr193:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr194:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr195:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr196:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr197:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr198:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def fr199:FQ.R:=.eq (.v 6) (.v 5)
private noncomputable def fr200:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 6 (.v 5))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fr202:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def fr203:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 79))
private noncomputable def fr204:FQ.R:=.eq (.v 5) (.v 4)
private noncomputable def fr205:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 6 (.v 4))
private noncomputable def fr206:FQ.R:=.le (.sub (.sub (.v 1) (.v 5)) (.v 2)) (.mul 2 (.neg (.k 12)))
private noncomputable def fr207:FQ.R:=.le (.mul 2 (.add (.k 79) (.k 1))) (.sub (.add (.v 0) (.v 3)) (.v 2))
private noncomputable def fr208:FQ.R:=.le (.v 4) (.mul 16 (.k 4))
private noncomputable def fr209:FQ.R:=.le (.v 12) (.k 213)
private noncomputable def fr210:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6))) (.mul 2 (.k 1))
private noncomputable def fr211:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 12)
private noncomputable def fr212:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6)))
private noncomputable def fr213:FQ.R:=.le (.v 17) (.mul 16 (.k 5))
private noncomputable def fr214:FQ.R:=.le (.mul 16 (.add (.k 5) (.k 1))) (.v 17)
private noncomputable def fr215:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr216:FQ.R:=.le (.v 12) (.k 194)
private noncomputable def fr217:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 12)
private noncomputable def fr218:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr219:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr220:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr221:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 9)) (.v 6)) (.v 3))
private noncomputable def fr222:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.v 8))
private noncomputable def fr223:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr224:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 7))
private noncomputable def fr225:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def fr226:FQ.R:=.le (.sub (.add (.v 2) (.v 5)) (.v 4)) (.mul 2 (.k 69))
private noncomputable def fr227:FQ.R:=.le (.v 7) (.k 194)
private noncomputable def fr228:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr229:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul 2 (.k 69))
private noncomputable def fr230:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr231:FQ.R:=.le (.mul 2 (.add (.k 69) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr232:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 7)
private noncomputable def fr233:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 17))
private noncomputable def fr234:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 18)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr235:FQ.R:=.le (.mul 4 (.add (.k 17) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr236:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 27))
private noncomputable def fr237:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr238:FQ.R:=.le (.mul 2 (.add (.k 27) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr239:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 14))
private noncomputable def fr240:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr241:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr242:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fr243:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr244:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr245:FQ.R:=.le (.mul 2 (.add (.k 27) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr246:FQ.R:=.le (.mul 4 (.add (.k 14) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr247:FQ.R:=.le (.v 4) (.mul 16 (.k 5))
private noncomputable def fr248:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 16))
private noncomputable def fr249:FQ.R:=.le (.add (.sub (.sub (.v 5) (.mul 2 (.v 3))) (.v 6)) (.mul 3 (.v 4))) (.mul 2 (.k 1))
private noncomputable def fr250:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.add (.sub (.sub (.v 5) (.v 3)) (.v 6)) (.mul 2 (.v 4)))
private noncomputable def fr251:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 21))
private noncomputable def fr252:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr253:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr254:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr255:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr256:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr257:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr258:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 4) (.mul 2 (.v 2))) (.v 5)) (.mul 3 (.v 3)))
private noncomputable def fr259:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr260:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr261:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr262:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr263:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr264:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 12)
private noncomputable def fr265:FQ.R:=.le (.mul 7 (.v 17)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr266:FQ.R:=.le (.mul 8 (.v 17)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr267:FQ.R:=.eq (.v 18) (.mul 2 (.v 17))
private noncomputable def fr268:FQ.R:=.le (.mul 4 (.v 17)) (.v 18)
private noncomputable def fr269:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18533909 (.sub (.v 0) (.v 1))) (.mul 17519734 (.v 1))) (.mul (-16454536) (.v 2))) (.mul 5119912 (.v 3))) (.mul 8476445 (.sub (.v 4) (.v 5)))) (.mul (-13595756) (.v 6))) (.mul 5459152 (.v 9))) (.mul 247361 (.v 10))) (.mul 3472599 (.v 8))) (.mul 2623074 (.v 11))) (.mul 359132 (.v 12))) (.mul 11189 (.v 13))) (.mul 437176 (.v 14))) (.k 0)
private noncomputable def fr270:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr271:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def fr272:FQ.R:=.le (.v 15) (.v 11)
private noncomputable def fr273:FQ.R:=.le (.mul (-6) (.v 15)) (.v 14)
private noncomputable def fr274:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18533909 (.sub (.v 0) (.v 1))) (.mul 17519734 (.v 1))) (.mul (-16454536) (.v 2))) (.mul 5119912 (.v 3))) (.mul 8476445 (.sub (.v 4) (.v 5)))) (.mul (-13595756) (.v 6))) (.mul 5459152 (.v 10))) (.mul 247361 (.v 11))) (.mul 3472599 (.v 9))) (.mul 2623074 (.v 12))) (.mul 359132 (.v 13))) (.mul 11189 (.v 14))) (.mul 437176 (.v 15))) (.k 0)
private noncomputable def fr275:FQ.R:=.le (.neg (.v 16)) (.v 13)
private noncomputable def fr276:FQ.R:=.le (.mul (-2) (.v 16)) (.v 14)
private noncomputable def fr277:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 11)
private noncomputable def fr278:FQ.R:=.le (.k 64) (.v 16)
private noncomputable def fr279:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 16)
private noncomputable def fr280:FQ.R:=.le (.mul (-4) (.v 16)) (.v 15)
private noncomputable def fr281:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 11)
private noncomputable def fr282:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr283:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 11) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def fr284:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fr285:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 11))
private noncomputable def fr286:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.v 8) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 11))
private noncomputable def fr287:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 8))) (.k 3)))) (.mul 2 (.v 11))
private noncomputable def fr288:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 11))
private noncomputable def fr289:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr290:FQ.R:=.le (.v 11) (.k 219)
private noncomputable def fr291:FQ.R:=.le (.v 8) (.k 3)
private noncomputable def fr292:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 8))) (.k 2)) (.mul 3 (.add (.add (.v 11) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr293:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 8)
private noncomputable def fr294:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.v 8)
private noncomputable def fr295:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 6))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 6)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 7))
private noncomputable def fr296:FQ.R:=.le (.v 7) (.k 219)
private noncomputable def fr297:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr298:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr299:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 11)
private noncomputable def fr300:FQ.R:=.le (.v 16) (.mul 16 (.k 4))
private noncomputable def fr301:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 16)
private noncomputable def fr302:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr303:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 11))
private noncomputable def fr304:FQ.R:=.le (.neg (.v 15)) (.v 12)
private noncomputable def fr305:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def fr306:FQ.R:=.le (.mul 2 (.v 5)) (.v 8)
private noncomputable def fr307:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 10) (.mul 8 (.v 8))) (.mul 4 (.v 5))))
private noncomputable def fr308:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 15)
private noncomputable def fr309:FQ.R:=.le (.mul 2 (.v 15)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr310:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 15))
private noncomputable def fr311:FQ.R:=.le (.neg (.v 15)) (.v 13)
private noncomputable def fr312:FQ.R:=.le (.mul (-4) (.v 15)) (.v 14)
private noncomputable def fr313:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18533909 (.sub (.v 0) (.v 1))) (.mul 17519734 (.v 1))) (.mul (-16454536) (.v 2))) (.mul 5119912 (.v 3))) (.mul 8476445 (.sub (.v 4) (.v 5)))) (.mul (-13595756) (.v 6))) (.mul 5459152 (.v 11))) (.mul 247361 (.v 12))) (.mul 3472599 (.v 10))) (.mul 2623074 (.v 13))) (.mul 359132 (.v 14))) (.mul 11189 (.v 15))) (.mul 437176 (.v 16))) (.k 0)
private noncomputable def fr314:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 16))
private noncomputable def fr315:FQ.R:=.le (.neg (.v 16)) (.v 14)
private noncomputable def fr316:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr317:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr318:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 15))
private noncomputable def fr319:FQ.R:=.le (.add (.mul (-6) (.v 15)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr320:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18533909 (.sub (.v 0) (.v 1))) (.mul 17519734 (.v 1))) (.mul (-16454536) (.v 2))) (.mul 5119912 (.v 3))) (.mul 8476445 (.sub (.v 4) (.v 5)))) (.mul (-13595756) (.v 6))) (.mul 5459152 (.v 9))) (.mul 9861370 (.v 6))) (.mul 247361 (.v 10))) (.mul 3472599 (.v 8))) (.mul (-8027680) (.v 16))) (.mul 2623074 (.v 11))) (.mul 359132 (.v 12))) (.mul 11189 (.v 13))) (.mul 437176 (.v 14))) (.k 0)
private noncomputable def fr321:FQ.R:=.le (.v 15) (.v 16)
private noncomputable def fr322:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr323:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18533909 (.sub (.v 0) (.v 1))) (.mul 17519734 (.v 1))) (.mul (-16454536) (.v 2))) (.mul 5119912 (.v 3))) (.mul 8476445 (.sub (.v 4) (.v 5)))) (.mul (-13595756) (.v 6))) (.mul 5459152 (.v 10))) (.mul 9861370 (.v 6))) (.mul 247361 (.v 11))) (.mul 3472599 (.v 9))) (.mul (-8027680) (.v 17))) (.mul 2623074 (.v 12))) (.mul 359132 (.v 13))) (.mul 11189 (.v 14))) (.mul 437176 (.v 15))) (.k 0)
private noncomputable def fr324:FQ.R:=.le (.v 16) (.v 17)
private noncomputable def fr325:FQ.R:=.le (.add (.mul (-6) (.v 16)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr326:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fr327:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 16)
private noncomputable def fr328:FQ.R:=.le (.mul (-6) (.v 16)) (.v 15)
private noncomputable def fr329:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 9)
private noncomputable def fr330:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr331:FQ.R:=.le (.add (.v 15) (.v 6)) (.v 4)
private noncomputable def fr332:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr333:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 10)
private noncomputable def fr334:FQ.R:=.le (.v 17) (.v 4)
private noncomputable def fr335:FQ.R:=.le (.add (.v 16) (.v 6)) (.v 4)
private noncomputable def fr336:FQ.R:=.le (.mul 3 (.v 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr337:FQ.R:=.le (.sub (.v 18) (.v 16)) (.v 13)
private noncomputable def fr338:FQ.R:=.le (.sub (.v 18) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr339:FQ.R:=.le (.v 18) (.v 16)
private noncomputable def fr340:FQ.R:=.le (.mul (-2) (.v 16)) (.v 15)
private noncomputable def fr341:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr342:FQ.R:=.le (.sub (.v 17) (.v 15)) (.v 12)
private noncomputable def fr343:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 15))) (.v 13)
private noncomputable def fr344:FQ.R:=.le (.v 17) (.v 15)
private noncomputable def fr345:FQ.R:=.le (.mul (-2) (.v 15)) (.v 14)
private noncomputable def fr346:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr347:FQ.R:=.le (.v 18) (.mul 2 (.v 16))
private noncomputable def fr348:FQ.R:=.le (.mul 2 (.v 16)) (.v 13)
private noncomputable def fr349:FQ.R:=.le (.mul 0 (.v 16)) (.v 15)
private noncomputable def fr350:FQ.R:=.le (.v 17) (.mul 2 (.v 15))
private noncomputable def fr351:FQ.R:=.le (.mul 2 (.v 15)) (.v 12)
private noncomputable def fr352:FQ.R:=.le (.mul 0 (.v 15)) (.v 14)
private noncomputable def fr353:FQ.R:=.le (.v 18) (.mul 3 (.v 16))
private noncomputable def fr354:FQ.R:=.le (.mul 7 (.v 16)) (.v 15)
private noncomputable def fr355:FQ.R:=.le (.v 17) (.mul 3 (.v 15))
private noncomputable def fr356:FQ.R:=.le (.mul 7 (.v 15)) (.v 14)
private noncomputable def fr357:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr358:FQ.R:=.eq (.v 16) (.v 15)
private noncomputable def fr359:FQ.R:=.le (.mul 4 (.v 15)) (.v 12)
private noncomputable def fr360:FQ.R:=.le (.mul 3 (.v 15)) (.v 13)
private noncomputable def fr361:FQ.R:=.le (.mul 15 (.v 15)) (.v 14)
private noncomputable def fr362:FQ.R:=.le (.mul 2 (.v 16)) (.v 17)
private noncomputable def fr363:FQ.R:=.le (.add (.mul (-4) (.v 16)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr364:FQ.R:=.le (.mul 2 (.v 15)) (.v 16)
private noncomputable def fr365:FQ.R:=.le (.add (.mul (-4) (.v 15)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr366:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.v 15))
private noncomputable def fr367:FQ.R:=.le (.mul 4 (.v 16)) (.v 12)
private noncomputable def fr368:FQ.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def fr369:FQ.R:=.eq (.v 9) (.v 16)
private noncomputable def fr370:FQ.R:=.eq (.v 16) (.mul 3 (.v 15))
private noncomputable def fr371:FQ.R:=.le (.mul 4 (.v 15)) (.v 9)
private noncomputable def fr372:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr373:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 8)) (.v 4))
private noncomputable def fr374:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 16))
private noncomputable def fr375:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 16))
private noncomputable def fr376:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 16))
private noncomputable def fr377:FQ.R:=.le (.mul 3 (.v 16)) (.v 15)
private noncomputable def fr378:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 16))
private noncomputable def fr379:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr380:FQ.R:=.eq (.v 17) (.v 16)
private noncomputable def fr381:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 16))
private noncomputable def fr382:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr383:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 13))
private noncomputable def fr384:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 11))
private noncomputable def fr385:FQ.R:=.le (.mul 4 (.add (.k 13) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr386:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6))) (.mul 2 (.k 0))
private noncomputable def fr387:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul 2 (.k 71))
private noncomputable def fr388:FQ.R:=.le (.v 5) (.v 6)
private noncomputable def fr389:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr390:FQ.R:=.le (.add (.sub (.sub (.v 3) (.mul 2 (.v 1))) (.v 4)) (.mul 3 (.v 2))) (.mul 2 (.k 0))
private noncomputable def fr391:FQ.R:=.le (.mul 2 (.add (.k 71) (.k 1))) (.sub (.add (.v 0) (.v 3)) (.v 2))
private noncomputable def fr392:FQ.R:=.le (.sub (.add (.v 2) (.v 5)) (.v 4)) (.mul 2 (.k 70))
private noncomputable def fr393:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr394:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr395:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 3)) (.mul 3 (.v 1)))
private noncomputable def fr396:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.add (.sub (.sub (.v 3) (.mul 2 (.v 1))) (.v 4)) (.mul 3 (.v 2)))
private noncomputable def fr397:FQ.R:=.le (.mul 2 (.add (.k 70) (.k 1))) (.sub (.add (.v 0) (.v 3)) (.v 2))
private noncomputable def fr398:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 11))
private noncomputable def fr399:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def fr400:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 14))
private noncomputable def fr401:FQ.R:=.le (.mul 4 (.add (.k 14) (.k 1))) (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def fr402:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 11))
private noncomputable def fr403:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr404:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr405:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 5)
private noncomputable def fr406:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 16))
private noncomputable def fr407:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 13))
private noncomputable def fr408:FQ.R:=.eq (.v 9) (.v 8)
private noncomputable def fr409:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6)))) (.mul 2 (.v 7))
private noncomputable def fr410:FQ.R:=.le (.mul 16 (.add (.k 4) (.k 1))) (.v 8)
private noncomputable def fr411:FQ.R:=.le (.v 7) (.k 213)
private noncomputable def fr412:FQ.R:=.le (.mul 4 (.add (.k 13) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr413:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 17))
private noncomputable def fr414:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 11)
private noncomputable def fr415:FQ.R:=.le (.sub (.sub (.v 1) (.v 6)) (.v 2)) (.mul 2 (.neg (.k 15)))
private noncomputable def fr416:FQ.R:=.le (.add (.sub (.v 0) (.v 1)) (.v 3)) (.mul 4 (.k 33))
private noncomputable def fr417:FQ.R:=.le (.sub (.sub (.v 4) (.v 17)) (.v 6)) (.mul 2 (.neg (.k 15)))
private noncomputable def fr418:FQ.R:=.le (.sub (.add (.v 2) (.v 5)) (.v 4)) (.mul 2 (.k 97))
private noncomputable def fr419:FQ.R:=.le (.mul 4 (.add (.k 33) (.k 1))) (.add (.sub (.v 2) (.v 3)) (.v 5))
private noncomputable def fr420:FQ.R:=.le (.sub (.sub (.v 1) (.v 5)) (.v 2)) (.mul 2 (.neg (.k 15)))
private noncomputable def fr421:FQ.R:=.le (.mul 2 (.add (.k 97) (.k 1))) (.sub (.add (.v 0) (.v 3)) (.v 2))
private noncomputable def fr422:FQ.R:=.le (.mul 16 (.add (.k 5) (.k 1))) (.v 16)
private noncomputable def fr423:FQ.R:=.le (.mul 2 (.add (.neg (.k 15)) (.k 1))) (.sub (.sub (.v 4) (.v 17)) (.v 6))
private noncomputable def fr424:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 11))
private noncomputable def fr425:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 17)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr426:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr427:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 11)
private noncomputable def fr428:FQ.R:=.le (.mul 7 (.v 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr429:FQ.R:=.le (.mul 8 (.v 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr430:FQ.R:=.eq (.v 17) (.mul 2 (.v 16))
private noncomputable def fr431:FQ.R:=.eq (.v 10) (.v 17)
private noncomputable def fr432:FQ.R:=.eq (.v 17) (.mul 3 (.v 16))
private noncomputable def fr433:FQ.R:=.le (.mul 4 (.v 16)) (.v 10)
private noncomputable def fr434:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18568269 (.sub (.v 0) (.v 1))) (.mul 17508275 (.v 1))) (.mul (-16443695) (.v 2))) (.mul 5063789 (.v 3))) (.mul 8523645 (.sub (.v 4) (.v 5)))) (.mul (-7329507) (.v 6))) (.mul 5088514 (.v 9))) (.mul 247198 (.v 10))) (.mul 3526531 (.v 8))) (.mul 2462300 (.v 11))) (.mul 406732 (.v 12))) (.mul 82571 (.v 13))) (.mul 410380 (.v 14))) (.k 0)
private noncomputable def fr435:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18568269 (.sub (.v 0) (.v 1))) (.mul 17508275 (.v 1))) (.mul (-16443695) (.v 2))) (.mul 5063789 (.v 3))) (.mul 8523645 (.sub (.v 4) (.v 5)))) (.mul (-7329507) (.v 6))) (.mul 5088514 (.v 10))) (.mul 247198 (.v 11))) (.mul 3526531 (.v 9))) (.mul 2462300 (.v 12))) (.mul 406732 (.v 13))) (.mul 82571 (.v 14))) (.mul 410380 (.v 15))) (.k 0)
private noncomputable def fr436:FQ.R:=.le (.v 6) (.add (.add (.mul 2 (.v 3)) (.v 0)) (.k 1))
private noncomputable def fr437:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr438:FQ.R:=.le (.v 6) (.k 3)
private noncomputable def fr439:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr440:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fr441:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 10)
private noncomputable def fr442:FQ.R:=.le (.v 15) (.mul 16 (.k 4))
private noncomputable def fr443:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def fr444:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def fr445:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr446:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18568269 (.sub (.v 0) (.v 1))) (.mul 17508275 (.v 1))) (.mul (-16443695) (.v 2))) (.mul 5063789 (.v 3))) (.mul 8523645 (.sub (.v 4) (.v 5)))) (.mul (-7329507) (.v 6))) (.mul 5088514 (.v 9))) (.mul 3612093 (.v 6))) (.mul 247198 (.v 10))) (.mul 3526531 (.v 8))) (.mul (-8030294) (.v 16))) (.mul 2462300 (.v 11))) (.mul 406732 (.v 12))) (.mul 82571 (.v 13))) (.mul 410380 (.v 14))) (.k 0)
private noncomputable def fr447:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18568269 (.sub (.v 0) (.v 1))) (.mul 17508275 (.v 1))) (.mul (-16443695) (.v 2))) (.mul 5063789 (.v 3))) (.mul 8523645 (.sub (.v 4) (.v 5)))) (.mul (-7329507) (.v 6))) (.mul 5088514 (.v 10))) (.mul 3612093 (.v 6))) (.mul 247198 (.v 11))) (.mul 3526531 (.v 9))) (.mul (-8030294) (.v 17))) (.mul 2462300 (.v 12))) (.mul 406732 (.v 13))) (.mul 82571 (.v 14))) (.mul 410380 (.v 15))) (.k 0)
private noncomputable def fr448:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def fr449:FQ.R:=.le (.sub (.sub (.v 3) (.v 9)) (.v 4)) (.mul 2 (.neg (.k 14)))
private noncomputable def fr450:FQ.R:=.le (.sub (.sub (.v 4) (.v 17)) (.v 6)) (.mul 2 (.neg (.k 14)))
private noncomputable def fr451:FQ.R:=.le (.mul 2 (.add (.neg (.k 14)) (.k 1))) (.sub (.sub (.v 4) (.v 17)) (.v 6))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr79,fr59],[1,1]⟩,⟨[fr59,fr79],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr59,fr60,fr61],[2,1,1]⟩,⟨[fr126,fr79,fr127],[1,1,1]⟩,⟨[fr132,fr133,fr134],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr393,fr394,fr395,fr193],[2,1,1,4]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr55,fr56,fr57,fr58],[1,1,1,1]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr204,fr205,fr206,fr207,fr208],[4,1,4,4,10]⟩,⟨[fr244,fr204,fr245,fr246,fr247],[1,2,2,1,2]⟩,⟨[fr253,fr2,fr256,fr259,fr260,fr261],[2,1,1,1,(-3),1]⟩,⟨[fr244,fr204,fr403,fr404,fr208],[1,2,2,1,2]⟩,⟨[fr204,fr205,fr420,fr421,fr247],[4,1,4,4,10]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr197,fr23,fr198,fr199,fr200,fr201,fr202,fr203],[40,20,3,6,(-1),10,13,4]⟩,⟨[fr253,fr9,fr254,fr255,fr256,fr257,fr258],[80,24,7,14,3,12,17]⟩,⟨[fr3,fr23,fr382,fr198,fr199,fr200,fr201,fr383],[16,16,10,4,8,(-3),8,12]⟩,⟨[fr388,fr198,fr200,fr389,fr390,fr391],[6,(-3),1,13,3,4]⟩,⟨[fr388,fr198,fr200,fr396,fr397,fr398],[6,(-3),1,10,4,13]⟩,⟨[fr197,fr23,fr198,fr199,fr200,fr201,fr399,fr400],[8,12,3,6,(-1),6,5,4]⟩,⟨[fr197,fr388,fr198,fr200,fr389,fr399,fr401],[16,6,(-3),1,6,1,4]⟩,⟨[fr3,fr23,fr198,fr199,fr200,fr201,fr405,fr406],[16,16,4,8,(-3),8,10,12]⟩,⟨[fr23,fr198,fr199,fr200,fr201,fr415,fr416,fr66],[12,(-6),6,(-1),6,18,4,24]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr3,fr90,fr22,fr55,fr141,fr142,fr143,fr144,fr145,fr146],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[fr3,fr90,fr22,fr55,fr141,fr142,fr143,fr144,fr145,fr147],[14,6,1,2,2,1,2,5,(-1),1]⟩,⟨[fr180,fr55,fr181,fr22,fr182,fr183,fr184,fr185,fr186,fr187],[5,3,3,11,1,6,(-1),4,10,4]⟩,⟨[fr180,fr142,fr182,fr218,fr183,fr184,fr219,fr193,fr220],[14,10,4,12,8,(-3),6,6,12]⟩,⟨[fr2,fr22,fr182,fr218,fr183,fr184,fr219,fr193,fr232,fr233],[20,36,12,36,24,(-9),28,28,30,36]⟩,⟨[fr22,fr182,fr218,fr183,fr184,fr219,fr193,fr249,fr250,fr251],[96,32,121,114,(-19),48,48,50,95,76]⟩,⟨[fr23,fr181,fr155,fr294,fr295,fr9,fr296,fr260,fr297,fr298],[5,42,10,(-10),1,60,2,(-42),80,80]⟩,⟨[fr180,fr55,fr181,fr22,fr143,fr182,fr184,fr392,fr232],[10,6,6,6,8,2,(-3),12,26]⟩,⟨[fr180,fr55,fr181,fr22,fr143,fr182,fr184,fr418,fr419],[15,9,9,9,12,3,2,18,26]⟩,⟨[fr55,fr436,fr155,fr437,fr294,fr295,fr9,fr296,fr438,fr439],[82,40,10,82,(-10),1,60,2,40,87]⟩]
private theorem frk6:FQ.allOk 9 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr9,fr3,fr153,fr55,fr154,fr155,fr156,fr157,fr158,fr159,fr160],[16,56,24,8,8,13,8,24,(-4),(-1),20]⟩,⟨[fr164,fr3,fr90,fr55,fr154,fr155,fr156,fr158,fr159,fr165,fr166],[10,14,6,2,2,7,12,(-6),1,10,6]⟩,⟨[fr164,fr3,fr90,fr153,fr55,fr154,fr156,fr158,fr159,fr173,fr174],[4,14,6,6,2,2,5,(-6),1,1,3]⟩,⟨[fr180,fr155,fr156,fr221,fr222,fr223,fr224,fr193,fr225,fr226,fr227],[332,142,88,(-44),(-9),4,4,84,288,164,8]⟩,⟨[fr180,fr55,fr181,fr221,fr408,fr222,fr185,fr409,fr410,fr233,fr411],[80,336,336,220,440,(-85),120,8,70,20,16]⟩,⟨[fr180,fr55,fr181,fr221,fr408,fr222,fr185,fr409,fr410,fr449,fr411],[20,42,42,25,55,(-10),15,1,5,5,2]⟩]
private theorem frk7:FQ.allOk 10 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr269,fr270,fr2,fr5,fr1,fr8,fr24,fr9,fr118,fr11,fr12,fr84,fr13,fr7,fr6,fr14],[1,5459152,7030733,1014175,2623074,247361,3472599,3107356,5369089,3107356,5119311,601,(-5119311),359132,11189,437176]⟩,⟨[fr434,fr270,fr2,fr55,fr70,fr1,fr8,fr24,fr9,fr357,fr118,fr11,fr13,fr7,fr6,fr14],[6,30531084,48833361,3767614,10127578,14773800,1483188,21159186,56495913,17292406,14901113,29075929,(-10127578),2440392,495426,2462280]⟩]
private theorem frk8:FQ.allOk 15 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr269,fr270,fr2,fr5,fr8,fr24,fr9,fr118,fr271,fr11,fr12,fr84,fr13,fr7,fr6,fr272,fr273],[1,5459152,7030733,1014175,247361,3472599,3107356,5369089,18,3107356,5119311,601,(-5119311),359132,11189,2623074,437176]⟩,⟨[fr269,fr270,fr304,fr305,fr22,fr3,fr23,fr5,fr306,fr307,fr271,fr33,fr11,fr12,fr308,fr272,fr273],[6,32754912,2154792,67134,30229955,92915468,1739949,6085050,8962266,494722,10338136,31966298,19435401,60402792,(-12627088),15738444,2623056]⟩,⟨[fr269,fr270,fr304,fr305,fr22,fr3,fr5,fr1,fr24,fr306,fr307,fr271,fr33,fr11,fr12,fr309,fr273],[6,32754912,2154792,67134,31969904,96395366,6085050,15738444,1739949,7222317,494722,7226780,31966298,21175350,60402792,12627088,2623056]⟩,⟨[fr269,fr270,fr304,fr37,fr2,fr55,fr70,fr1,fr8,fr271,fr310,fr311,fr312,fr65,fr66,fr67,fr241],[12,65509824,4309584,40952084,160967964,8309548,20479648,31476888,2968332,1035,25429335,134268,5246112,122196988,115535840,101717340,41671188]⟩,⟨[fr269,fr270,fr304,fr2,fr73,fr5,fr1,fr8,fr24,fr271,fr62,fr310,fr311,fr312,fr66,fr67,fr45],[4,21836608,1436528,15693508,20479648,4056700,10492296,989444,13890396,345,33905780,8476445,44756,1748704,65818144,33905780,54383024]⟩,⟨[fr269,fr270,fr304,fr2,fr5,fr1,fr8,fr24,fr271,fr62,fr310,fr311,fr312,fr65,fr66,fr67,fr69],[4,21836608,1436528,70076532,4056700,10492296,989444,13890396,345,2404,8476445,44756,1748704,54383024,65818144,33905780,20479648]⟩,⟨[fr269,fr270,fr304,fr37,fr3,fr55,fr70,fr1,fr8,fr24,fr271,fr33,fr310,fr311,fr312,fr67,fr72],[4,21836608,1436528,46940518,50395218,23136014,27192714,10492296,989444,13890396,345,7442506,8476445,44756,1748704,33905780,61098494]⟩,⟨[fr269,fr270,fr304,fr2,fr5,fr1,fr8,fr24,fr271,fr310,fr311,fr312,fr85,fr316,fr67,fr86,fr153],[4,21836608,1436528,70078936,4056700,10492296,989444,13890396,345,8476445,44756,1748704,65818144,27192714,33905780,54383024,61098494]⟩,⟨[fr269,fr270,fr304,fr2,fr5,fr1,fr8,fr24,fr271,fr310,fr311,fr312,fr85,fr67,fr86,fr302,fr317],[4,21836608,1436528,70078936,4056700,10492296,989444,13890396,345,8476445,44756,1748704,11432716,33905780,54383024,20479648,54385428]⟩,⟨[fr269,fr270,fr304,fr305,fr37,fr2,fr5,fr8,fr306,fr80,fr271,fr33,fr84,fr62,fr310,fr272,fr273],[4,21836608,1436528,44756,17274200,52802332,4056700,989444,13890396,6124988,6950477,37108824,14354660,33905780,8476445,10492296,1748704]⟩,⟨[fr269,fr270,fr304,fr305,fr37,fr2,fr5,fr1,fr8,fr306,fr80,fr271,fr33,fr84,fr62,fr318,fr319],[4,21836608,1436528,44756,17274200,52802332,4056700,10492296,989444,13890396,6124988,4934626,37108824,14354660,33905780,8476445,1748704]⟩,⟨[fr434,fr270,fr2,fr55,fr70,fr8,fr24,fr9,fr357,fr118,fr271,fr11,fr13,fr7,fr6,fr272,fr273],[6,30531084,48833361,3767614,10127578,1483188,21159186,56495913,17292406,14901113,120,29075929,(-10127578),2440392,495426,14773800,2462280]⟩,⟨[fr434,fr270,fr304,fr305,fr2,fr5,fr1,fr46,fr306,fr12,fr308,fr312,fr440,fr66,fr441,fr442,fr47],[4,20354056,1626928,330284,49777944,4239976,9849200,34094580,17047290,20255156,(-5063789),1641520,2941166,25264468,988792,3789787,25031708]⟩,⟨[fr434,fr270,fr304,fr305,fr22,fr3,fr90,fr23,fr5,fr306,fr307,fr271,fr11,fr12,fr308,fr272,fr273],[12,61062168,4880784,990852,70626162,183092600,63256448,4468962,12719928,18587364,988792,18217039,38487258,120092988,(-25079287),29547600,4924560]⟩,⟨[fr434,fr270,fr304,fr305,fr90,fr5,fr1,fr24,fr306,fr307,fr271,fr33,fr11,fr12,fr35,fr309,fr273],[12,61062168,4880784,990852,42336310,12719928,29547600,4468962,14118402,988792,13748726,20920138,42956220,24077726,96015262,25079287,4924560]⟩,⟨[fr434,fr270,fr304,fr2,fr5,fr1,fr8,fr24,fr306,fr80,fr271,fr62,fr310,fr311,fr312,fr66,fr65],[4,20354056,1626928,45001392,4239976,9849200,988792,7186412,6919712,20255156,353,4776552,8523645,330284,1641520,65774780,29318028]⟩,⟨[fr434,fr270,fr304,fr2,fr5,fr1,fr8,fr24,fr271,fr310,fr311,fr312,fr85,fr316,fr67,fr86,fr153],[4,20354056,1626928,70033100,4239976,9849200,988792,14106124,353,8523645,330284,1641520,65774780,27174868,34094580,29318028,61269448]⟩,⟨[fr434,fr270,fr304,fr2,fr5,fr1,fr8,fr24,fr271,fr310,fr311,fr312,fr85,fr67,fr86,fr302,fr317],[4,20354056,1626928,70033100,4239976,9849200,988792,14106124,353,8523645,330284,1641520,11425044,34094580,29318028,20255156,54349736]⟩,⟨[fr434,fr270,fr304,fr305,fr2,fr5,fr8,fr306,fr30,fr80,fr271,fr33,fr84,fr62,fr310,fr272,fr273],[4,20354056,1626928,330284,45001392,4239976,988792,14106124,2570368,3311964,6236229,29318028,16943192,34094580,8523645,9849200,1641520]⟩,⟨[fr434,fr270,fr304,fr305,fr2,fr5,fr1,fr8,fr306,fr30,fr80,fr271,fr33,fr84,fr62,fr318,fr319],[4,20354056,1626928,330284,45001392,4239976,9849200,988792,14106124,2570368,3311964,4910674,29318028,16943192,34094580,8523645,1641520]⟩]
private theorem frk9:FQ.allOk 16 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16],[5,66868000,296748640,494477760,599,7445610,74790020,3263225,32747450,161434823,7500000,176434224,445804406,(-342028779),17442750,26906825,6425695]⟩,⟨[fr274,fr8,fr275,fr276,fr3,fr5,fr7,fr277,fr46,fr93,fr278,fr33,fr11,fr12,fr35,fr279,fr280,fr281],[6,32754912,2154792,67134,17346781,6085050,15738444,326633,15931255,6114298,7127180,9098267,10470223,39960493,64130555,(-19908464),2623056,1157533]⟩,⟨[fr274,fr8,fr275,fr276,fr37,fr2,fr5,fr7,fr29,fr270,fr282,fr283,fr278,fr33,fr11,fr279,fr280,fr34],[6,32754912,2154792,67134,4022670,24410218,6085050,15738444,60402792,1739949,7222317,494722,14946502,56376516,21175350,(-27727786),2623056,60402792]⟩,⟨[fr274,fr8,fr275,fr276,fr2,fr3,fr23,fr5,fr7,fr29,fr46,fr282,fr278,fr12,fr279,fr280,fr284,fr285],[2,10918304,718264,22378,6989652,12306676,6185227,2028350,5246148,2473610,873223,8476445,773138,25081484,(-5033566),874352,1531247,247361]⟩,⟨[fr274,fr8,fr275,fr276,fr37,fr2,fr3,fr5,fr7,fr29,fr270,fr9,fr278,fr11,fr12,fr279,fr280,fr286],[2,10918304,718264,22378,3709213,11936872,11581916,2028350,5246148,7420830,6945198,16952890,773138,16952890,5292604,(-5033566),874352,247361]⟩,⟨[fr274,fr8,fr275,fr276,fr3,fr24,fr5,fr7,fr270,fr46,fr282,fr118,fr278,fr12,fr279,fr280,fr39,fr287],[2,10918304,718264,22378,2417044,2404,2028350,5246148,1962377,1304401,4982821,6987248,773138,17663058,(-5033566),874352,3709213,247361]⟩,⟨[fr274,fr8,fr275,fr276,fr3,fr90,fr5,fr7,fr1,fr282,fr278,fr12,fr35,fr279,fr280,fr284,fr288,fr289],[36,196529472,12928752,402804,5453217372,5354885366,36510300,94430664,5514418,152576010,257590634,345347651,1364729281,(-334278338),15738336,27562446,1695289,135623120]⟩,⟨[fr274,fr8,fr275,fr276,fr5,fr7,fr29,fr282,fr278,fr33,fr279,fr280,fr284,fr288,fr153,fr290,fr66,fr291],[58,316630816,20829656,648962,58822150,152138292,1042755993,245816905,112801722,707496143,(-236354134),25356208,44406163,16211541,675737564,18076144,246866945,254167287]⟩,⟨[fr274,fr8,fr275,fr276,fr37,fr2,fr5,fr7,fr29,fr282,fr278,fr279,fr280,fr284,fr288,fr292,fr66,fr293],[150,818872800,53869800,1678350,1952355320,155990715,152126250,393461100,1623754695,635733375,46480760,(-366012860),65576400,114843525,15100698,2300918,2468180400,450212625]⟩,⟨[fr274,fr8,fr275,fr276,fr2,fr3,fr5,fr7,fr29,fr282,fr12,fr279,fr280,fr284,fr288,fr153,fr299,fr300],[150,818872800,53869800,1678350,588456066,1610534380,152126250,393461100,96160,635733375,2039357390,(-192008720),65576400,114843525,1202,1271442710,37101746,127523380]⟩,⟨[fr274,fr8,fr275,fr276,fr37,fr2,fr5,fr7,fr29,fr282,fr33,fr12,fr279,fr280,fr284,fr288,fr153,fr301],[2,10918304,718264,22378,449469,15558996,2028350,5246148,19788880,8476445,18101404,7403834,(-5033566),874352,1531247,247361,12005670,773138]⟩,⟨[fr274,fr8,fr275,fr276,fr2,fr5,fr7,fr29,fr270,fr9,fr118,fr278,fr11,fr279,fr280,fr288,fr292,fr302],[295,1610449840,105943940,3300755,1217249595,299181625,773806830,414491945,1024416705,3801189250,1447652405,21283490,2427044060,(-649696620),128966920,8659438,18550873,2103860140]⟩,⟨[fr274,fr8,fr275,fr276,fr37,fr2,fr5,fr7,fr29,fr270,fr9,fr278,fr33,fr11,fr12,fr279,fr280,fr303],[2,10918304,718264,22378,5396689,15196616,2028350,5246148,17315270,6945198,7058450,773138,8206964,12005670,345384,(-5033566),874352,247361]⟩,⟨[fr274,fr8,fr275,fr37,fr2,fr55,fr70,fr7,fr1,fr270,fr278,fr314,fr315,fr280,fr66,fr67,fr78,fr39],[6,32754912,2154792,81574536,80483982,4154774,10239824,15738444,1484166,20835594,15275141,27989291,67134,2623056,57767920,50858670,122196988,61098494]⟩,⟨[fr274,fr8,fr275,fr37,fr2,fr55,fr70,fr7,fr270,fr278,fr314,fr315,fr280,fr66,fr67,fr78,fr39,fr286],[12,65509824,4309584,155728242,83791332,13256768,25426868,31476888,41671188,31787087,57215387,134268,5246112,95746960,101717340,298813396,127144208,1484166]⟩,⟨[fr274,fr8,fr275,fr37,fr2,fr55,fr70,fr7,fr270,fr278,fr314,fr315,fr280,fr66,fr67,fr78,fr39,fr288],[2,10918304,718264,25954707,11491612,3033998,5062348,5246148,6945198,6740787,10978837,22378,874352,12659680,16952890,53924916,17068018,247361]⟩,⟨[fr274,fr8,fr275,fr37,fr2,fr55,fr70,fr7,fr270,fr278,fr314,fr315,fr280,fr66,fr67,fr78,fr39,fr303],[12,65509824,4309584,155728242,54108012,23151208,35321308,31476888,41671188,41681527,67109827,134268,5246112,56169200,101717340,318602276,107355328,1484166]⟩,⟨[fr274,fr8,fr275,fr37,fr2,fr5,fr7,fr1,fr80,fr278,fr314,fr315,fr280,fr65,fr66,fr81,fr82,fr281],[12,65509824,4309584,96157722,9893904,12170100,31476888,653266,200342904,1035,25429335,134268,5246112,55416020,197454432,121776224,11575330,2315066]⟩,⟨[fr320,fr270,fr304,fr305,fr37,fr2,fr90,fr5,fr1,fr8,fr24,fr306,fr80,fr271,fr321,fr319,fr322],[2,10918304,718264,22378,7468772,40755826,32909072,2028350,5246148,494722,3588665,3356533,10239824,11841288,17850420,874352,16952890]⟩,⟨[fr320,fr270,fr304,fr305,fr37,fr2,fr90,fr55,fr70,fr1,fr8,fr306,fr30,fr271,fr321,fr96,fr273,fr322],[3,16377456,1077396,33567,11203158,33982963,24290219,2077387,5119912,7869222,742083,10417797,4593741,28001756,37015454,1279978,1311528,30549247]⟩,⟨[fr320,fr305,fr2,fr90,fr55,fr70,fr1,fr8,fr306,fr30,fr329,fr271,fr171,fr330,fr331,fr332,fr7,fr273],[3,33567,64532210,12649714,2077387,5119912,7869222,742083,10417797,4593741,16377456,1089861,11640505,7705584,22843663,(-1279978),1077396,1311528]⟩,⟨[fr320,fr270,fr2,fr55,fr70,fr1,fr8,fr24,fr46,fr306,fr357,fr271,fr105,fr135,fr358,fr359,fr360,fr361],[6,32754912,70675764,4154774,10239824,15738444,1484166,5214477,22406316,15621117,9808218,330,(-10239824),28883960,48166080,2154792,67134,2623056]⟩,⟨[fr435,fr8,fr275,fr276,fr22,fr3,fr90,fr23,fr5,fr7,fr277,fr93,fr278,fr11,fr12,fr279,fr280,fr281],[36,183186504,14642352,2972556,463375276,879953722,54563062,95912480,38159784,88642800,1846066,37111376,40114669,62493236,627632916,(-119796853),14773680,7053062]⟩,⟨[fr435,fr8,fr275,fr276,fr22,fr5,fr7,fr29,fr270,fr9,fr30,fr283,fr278,fr33,fr11,fr279,fr280,fr34],[6,30531084,2440392,495426,9129292,6359964,14773800,60046494,9293682,9959324,24077726,494396,14270903,31628224,21478110,(-27551267),2462280,60046494]⟩,⟨[fr435,fr8,fr275,fr276,fr22,fr2,fr5,fr7,fr29,fr270,fr282,fr278,fr11,fr12,fr35,fr279,fr280,fr285],[4,20354056,1626928,330284,10985302,14181432,4239976,9849200,4943960,11377574,2728550,1154173,14318740,23512610,26406306,(-10007749),1641520,494396]⟩,⟨[fr435,fr8,fr275,fr276,fr22,fr2,fr23,fr5,fr7,fr29,fr270,fr9,fr278,fr11,fr12,fr279,fr280,fr286],[4,20354056,1626928,330284,6041342,24069352,11574426,4239976,9849200,14831880,14106124,10945728,1154173,22520154,10367236,(-10007749),1641520,494396]⟩,⟨[fr435,fr8,fr275,fr276,fr22,fr3,fr24,fr5,fr7,fr282,fr278,fr12,fr71,fr279,fr280,fr284,fr39,fr287],[4,20354056,1626928,330284,17940992,23799300,11940718,4239976,9849200,17047290,1154173,44787040,2240714,(-10007749),1641520,2941166,325224,494396]⟩,⟨[fr435,fr8,fr275,fr276,fr22,fr3,fr90,fr5,fr7,fr1,fr282,fr278,fr12,fr279,fr280,fr284,fr288,fr289],[12,61062168,4880784,990852,532530739,2742237710,1795193714,12719928,29547600,1829890,51141870,85231949,572184168,(-111792677),4924560,8823498,568243,45459440]⟩,⟨[fr435,fr8,fr275,fr276,fr23,fr5,fr7,fr29,fr282,fr278,fr279,fr280,fr284,fr288,fr66,fr153,fr290,fr45],[244,1241597416,99242608,20147324,514009896,258638536,600801200,2801324000,1039884690,118988493,(-659056629),100132720,179411126,35016550,4012261580,865428484,9716788,1613316958]⟩,⟨[fr435,fr8,fr275,fr276,fr37,fr2,fr5,fr7,fr29,fr282,fr278,fr279,fr280,fr284,fr288,fr66,fr292,fr293],[300,1526554200,122019600,24771300,2025214355,314961060,317998200,738690000,3239044980,1278546750,63041465,(-727059665),123114000,220587450,30023247,4933108500,4704302,907749750]⟩,⟨[fr435,fr8,fr275,fr276,fr2,fr23,fr5,fr7,fr29,fr282,fr278,fr279,fr280,fr284,fr288,fr66,fr153,fr45],[4,20354056,1626928,330284,9716788,14798056,4239976,9849200,39551680,17047290,1154173,(-10007749),1641520,2941166,494396,65774780,9408604,26846048]⟩,⟨[fr435,fr8,fr275,fr276,fr37,fr5,fr7,fr29,fr270,fr282,fr118,fr33,fr279,fr280,fr288,fr66,fr153,fr301],[4,20354056,1626928,330284,6966724,4239976,9849200,39551680,4457862,9648262,14798056,5081268,(-10007749),1641520,494396,60693512,9408604,1154173]⟩]
private theorem frk10:FQ.allOk 17 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr435,fr8,fr275,fr276,fr2,fr23,fr5,fr7,fr29,fr282,fr278,fr279,fr280,fr284,fr288,fr66,fr45,fr443],[2,10177028,813464,165142,4858394,12103330,2119988,4924600,19775840,8523645,1753162,(-6179950),820760,1470583,247198,32887390,13423024,4704302]⟩,⟨[fr435,fr8,fr275,fr276,fr2,fr23,fr5,fr7,fr282,fr279,fr280,fr284,fr288,fr66,fr292,fr45,fr444,fr300],[54,274779756,21963528,4458834,546469278,326789910,57239676,132964200,230138415,1235990,22160520,39705741,741594,887959530,3955168,372309568,466259046,120759266]⟩,⟨[fr435,fr8,fr275,fr276,fr2,fr23,fr5,fr7,fr29,fr282,fr279,fr280,fr284,fr288,fr66,fr292,fr45,fr301],[300,1526554200,122019600,24771300,1222710810,1815499500,317998200,738690000,2331295230,1278546750,(-727059665),123114000,220587450,30023247,4933108500,4704302,2025214355,63041465]⟩,⟨[fr435,fr8,fr275,fr276,fr2,fr5,fr7,fr29,fr46,fr282,fr279,fr280,fr284,fr288,fr66,fr292,fr302,fr47],[40,203540560,16269280,3302840,339544210,42399760,98492000,83890090,494232460,170472900,(-88535760),16415200,29411660,1481441,657747800,2308346,252165860,220001115]⟩,⟨[fr435,fr8,fr275,fr276,fr2,fr5,fr7,fr270,fr283,fr278,fr279,fr280,fr288,fr85,fr196,fr67,fr86,fr445],[300,1526554200,122019600,24771300,3262339316,317998200,738690000,945056052,4704302,63041465,(-727059665),123114000,30023247,4933108500,2401859760,2613545124,2048735865,6478089960]⟩,⟨[fr435,fr8,fr275,fr276,fr2,fr5,fr7,fr29,fr270,fr9,fr30,fr278,fr33,fr11,fr12,fr279,fr280,fr303],[4,20354056,1626928,330284,16341504,4239976,9849200,34607720,14106124,28561496,14242756,1154173,2160072,24206660,479316,(-10007749),1641520,494396]⟩,⟨[fr446,fr270,fr304,fr305,fr37,fr2,fr90,fr5,fr1,fr8,fr24,fr306,fr80,fr271,fr321,fr319,fr322],[1,5088514,406732,82571,3717414,20364536,16443695,1059994,2462300,247198,1796603,1729928,5063789,5982842,9016996,410380,8523645]⟩,⟨[fr446,fr270,fr304,fr305,fr37,fr2,fr90,fr55,fr70,fr1,fr8,fr306,fr30,fr271,fr321,fr96,fr273,fr322],[12,61062168,4880784,990852,44608968,138171584,98656720,7535228,20255156,29547600,2966376,42318372,17646996,112304416,148714264,5063789,4924560,122538896]⟩,⟨[fr446,fr305,fr2,fr90,fr55,fr70,fr1,fr8,fr306,fr30,fr329,fr271,fr171,fr330,fr331,fr332,fr7,fr273],[12,990852,260710480,56028152,7535228,20255156,29547600,2966376,42318372,17646996,61062168,4773882,42628568,35301360,87237536,(-5063789),4880784,4924560]⟩,⟨[fr446,fr270,fr2,fr55,fr70,fr1,fr8,fr24,fr46,fr306,fr357,fr271,fr105,fr135,fr358,fr359,fr360,fr361],[6,30531084,71137845,3767614,10127578,14773800,1483188,5477286,22304484,15681900,9889035,282,(-10127578),29075929,48181764,2440392,495426,2462280]⟩]
private theorem frk11:FQ.allOk 17 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr7,fr8,fr9,fr10,fr17,fr11,fr12,fr13,fr14,fr15,fr18,fr19],[5,66868000,296748640,494477760,599,7445610,3263225,32747450,161434823,7500000,36235850,176434224,445804406,(-342028779),17442750,26906825,74790020,6425695]⟩,⟨[fr0,fr1,fr20,fr21,fr22,fr2,fr3,fr23,fr24,fr5,fr6,fr25,fr10,fr17,fr11,fr12,fr26,fr27,fr28],[36,481449600,125587800,193729140,339950434,903613088,4088358460,343091390,75891140,53608392,538488144,10396240,54000000,69332299,623666150,4120511280,(-767438395),46265004,13098980]⟩,⟨[fr0,fr1,fr20,fr21,fr2,fr5,fr6,fr29,fr8,fr9,fr30,fr31,fr32,fr17,fr33,fr11,fr26,fr27,fr34],[12,160483200,41862600,64576380,1359488848,17869464,179496048,1208574000,15939960,118664328,3820188,18000000,2610580,305265973,1190566812,302805900,(-537968005),15421668,1226574000]⟩,⟨[fr0,fr1,fr20,fr21,fr2,fr3,fr5,fr6,fr29,fr8,fr9,fr10,fr17,fr11,fr12,fr35,fr26,fr27,fr36],[4,53494400,13954200,21525460,143418032,356423508,5956488,59832016,13052900,26197960,24723700,6000000,3891791,88935300,402329154,32634646,(-81459135),5140556,1305290]⟩,⟨[fr0,fr1,fr20,fr21,fr37,fr2,fr3,fr5,fr6,fr29,fr8,fr9,fr31,fr17,fr11,fr12,fr26,fr27,fr38],[4,53494400,13954200,21525460,7576954,175523832,367375400,5956488,59832016,33158700,26197960,153146900,6000000,3891791,153146900,330540600,(-81459135),5140556,1305290]⟩,⟨[fr0,fr1,fr20,fr21,fr2,fr3,fr24,fr5,fr6,fr8,fr9,fr10,fr17,fr11,fr12,fr26,fr27,fr39,fr40],[4,53494400,13954200,21525460,143413240,382529308,4792,5956488,59832016,26197960,37762224,6000000,3891791,95454562,395809892,(-81459135),5140556,19576954,1305290]⟩,⟨[fr0,fr1,fr20,fr21,fr2,fr5,fr6,fr29,fr8,fr41,fr31,fr17,fr33,fr11,fr12,fr26,fr27,fr42,fr43],[340,4547024000,1186107000,1829664100,24967303712,506301480,5085721360,32096768320,583877770,1642948830,510000000,3297151775,29548641640,4865794420,5859867760,(-9890376015),436947260,407584604,593269908]⟩,⟨[fr0,fr1,fr20,fr21,fr2,fr23,fr5,fr6,fr29,fr41,fr10,fr17,fr11,fr12,fr26,fr27,fr44,fr42,fr45],[4,53494400,13954200,21525460,156470932,93370300,5956488,59832016,104423200,54902650,6000000,3891791,21670800,278329000,(-81459135),5140556,28704690,1305290,191264654]⟩,⟨[fr0,fr1,fr20,fr21,fr2,fr5,fr6,fr46,fr41,fr31,fr17,fr33,fr12,fr26,fr27,fr44,fr42,fr47,fr48],[4,53494400,13954200,21525460,304235732,5956488,59832016,323887500,76573450,6000000,3891791,43341600,278329000,(-81459135),5140556,50375490,1305290,154293646,98423200]⟩,⟨[fr0,fr1,fr20,fr21,fr2,fr3,fr5,fr6,fr46,fr41,fr31,fr12,fr26,fr27,fr44,fr49,fr50,fr47,fr51],[4,53494400,13954200,21525460,237398912,113293200,5956488,59832016,141146900,76573450,6000000,356646400,(-68406235),5140556,50375490,2610580,9161109,2396,6000000]⟩,⟨[fr0,fr1,fr20,fr21,fr37,fr2,fr3,fr5,fr6,fr29,fr8,fr9,fr31,fr11,fr12,fr26,fr27,fr42,fr52],[4,53494400,13954200,21525460,85894354,162470932,210740600,5956488,59832016,98423200,26197960,100935300,6000000,127041100,278329000,(-81459135),5140556,1305290,3891791]⟩,⟨[fr0,fr1,fr20,fr21,fr37,fr2,fr3,fr5,fr6,fr29,fr8,fr9,fr31,fr17,fr11,fr12,fr26,fr27,fr53],[4,53494400,13954200,21525460,59788554,149418032,262952200,5956488,59832016,85370300,26197960,100935300,6000000,3891791,127041100,304434800,(-81459135),5140556,1305290]⟩,⟨[fr0,fr1,fr20,fr21,fr2,fr3,fr23,fr5,fr8,fr9,fr10,fr32,fr17,fr11,fr12,fr26,fr18,fr19],[12,160483200,41862600,64576380,150922036,1186746624,7188,17869464,15939960,42829764,18000000,2610580,147275185,266798712,1226574000,(-231324505),179496048,15421668]⟩,⟨[fr0,fr1,fr20,fr21,fr2,fr3,fr23,fr5,fr6,fr8,fr9,fr10,fr32,fr17,fr11,fr12,fr54,fr19],[12,160483200,41862600,64576380,150922036,1186746624,7188,17869464,179496048,15939960,42829764,18000000,2610580,199103642,266798712,1226574000,231324505,15421668]⟩,⟨[fr0,fr1,fr20,fr2,fr5,fr6,fr7,fr10,fr17,fr62,fr63,fr64,fr27,fr65,fr66,fr67,fr68,fr69],[2,26747200,6977100,297021458,2978244,29916008,1305290,3000000,103,1198,28021045,10762730,2570278,248895452,299999800,50375490,13098980,178323200]⟩,⟨[fr0,fr1,fr20,fr37,fr3,fr55,fr70,fr6,fr7,fr31,fr17,fr33,fr71,fr63,fr64,fr27,fr67,fr68,fr72],[2,26747200,6977100,169551377,277137575,121470081,124448325,29916008,1305290,3000000,103,79344075,3000000,28021045,10762730,2570278,50375490,13098980,201021775]⟩,⟨[fr0,fr1,fr20,fr2,fr73,fr5,fr6,fr7,fr8,fr10,fr17,fr62,fr63,fr64,fr27,fr66,fr67,fr45],[2,26747200,6977100,48126006,178323200,2978244,29916008,1305290,13098980,3000000,103,70573450,28021045,10762730,2570278,299999800,76573450,248895452]⟩,⟨[fr0,fr1,fr20,fr2,fr5,fr6,fr7,fr8,fr31,fr17,fr63,fr64,fr27,fr65,fr66,fr67,fr34,fr74,fr47],[2,26747200,6977100,297022656,2978244,29916008,1305290,13098980,178323200,103,28021045,10762730,2570278,427219850,299999800,76573450,178323200,175323200,178324398]⟩,⟨[fr0,fr1,fr20,fr2,fr5,fr6,fr7,fr8,fr17,fr62,fr63,fr64,fr27,fr65,fr66,fr67,fr75,fr69],[2,26747200,6977100,297021458,2978244,29916008,1305290,13098980,103,1198,28021045,10762730,2570278,248895452,299999800,76573450,3000000,178323200]⟩,⟨[fr0,fr1,fr20,fr3,fr55,fr70,fr6,fr7,fr8,fr17,fr33,fr63,fr64,fr27,fr67,fr75,fr72,fr76],[6,80241600,20931300,2042272364,539961620,548896352,89748024,3915870,39296940,309,746686356,84063135,32288190,7710834,229720350,9000000,760616702,351102754]⟩,⟨[fr0,fr1,fr20,fr37,fr2,fr5,fr6,fr7,fr8,fr17,fr63,fr64,fr27,fr66,fr67,fr75,fr72,fr77],[2,26747200,6977100,248895452,297022656,2978244,29916008,1305290,13098980,103,28021045,10762730,2570278,299999800,76573450,3000000,70573450,248896650]⟩,⟨[fr0,fr1,fr20,fr37,fr2,fr55,fr70,fr6,fr7,fr8,fr31,fr17,fr63,fr64,fr27,fr66,fr67,fr78,fr39],[12,160483200,41862600,1493372712,748066200,332776936,350646400,179496048,7831740,78593880,18000000,202522393,370648045,64576380,15421668,397413200,459440700,1602174200,810087100]⟩,⟨[fr0,fr1,fr20,fr37,fr2,fr55,fr70,fr6,fr8,fr31,fr17,fr63,fr64,fr27,fr66,fr67,fr78,fr39,fr38],[2,26747200,6977100,245632227,90740160,57638306,60616550,29916008,13098980,3000000,34297603,62318545,10762730,2570278,57533600,76573450,290959350,137190000,652645]⟩,⟨[fr0,fr1,fr20,fr37,fr2,fr55,fr70,fr6,fr8,fr31,fr17,fr63,fr64,fr27,fr66,fr67,fr78,fr39,fr42],[12,160483200,41862600,1473793362,505282260,358882736,376752200,179496048,78593880,18000000,228628193,396753845,64576380,15421668,292990000,459440700,1811020600,757875500,3915870]⟩,⟨[fr0,fr1,fr20,fr37,fr2,fr55,fr70,fr6,fr8,fr31,fr17,fr63,fr64,fr27,fr66,fr67,fr78,fr39,fr53],[6,80241600,20931300,736896681,233061780,185967818,194902550,89748024,39296940,9000000,115945709,200008535,32288190,7710834,120389200,229720350,898983850,385464200,1957935]⟩,⟨[fr0,fr1,fr20,fr37,fr2,fr5,fr6,fr80,fr31,fr17,fr63,fr64,fr27,fr65,fr66,fr81,fr82,fr28,fr83],[2,26747200,6977100,197901352,40382056,2978244,29916008,256640600,3000000,103,28021045,10762730,2570278,44467650,299999800,172327570,9526450,1305290,10396240]⟩,⟨[fr0,fr1,fr20,fr37,fr2,fr5,fr6,fr7,fr80,fr31,fr17,fr63,fr64,fr27,fr65,fr66,fr81,fr82,fr68],[2,26747200,6977100,178322002,118699456,2978244,29916008,1305290,178323200,3000000,103,28021045,10762730,2570278,70573450,299999800,127947710,3000000,13098980]⟩,⟨[fr0,fr1,fr20,fr2,fr5,fr6,fr7,fr8,fr10,fr17,fr84,fr62,fr63,fr64,fr27,fr85,fr67,fr86],[2,26747200,6977100,48126006,2978244,29916008,1305290,13098980,3000000,103,178323200,70573450,28021045,10762730,2570278,(-56646600),76573450,248895452]⟩,⟨[fr0,fr1,fr20,fr21,fr37,fr2,fr5,fr7,fr41,fr80,fr10,fr17,fr33,fr84,fr62,fr63,fr18,fr19],[2,26747200,6977100,10762730,204791072,92230386,2978244,1305290,13098980,50375490,3000000,14012825,44104380,127947710,70573450,28021045,29916008,2570278]⟩,⟨[fr0,fr1,fr20,fr21,fr37,fr2,fr5,fr6,fr7,fr41,fr80,fr10,fr17,fr33,fr84,fr62,fr87,fr88],[2,26747200,6977100,10762730,204791072,92230386,2978244,29916008,1305290,13098980,50375490,3000000,12117862,44104380,127947710,70573450,28021045,2570278]⟩,⟨[fr313,fr1,fr20,fr2,fr5,fr6,fr7,fr8,fr31,fr17,fr63,fr64,fr27,fr65,fr66,fr67,fr34,fr74,fr47],[4,21836608,1436528,70078936,4056700,10492296,989444,13890396,20479648,345,8476445,44756,1748704,74865076,65818144,33905780,20479648,20479648,20482052]⟩,⟨[fr323,fr8,fr275,fr276,fr37,fr2,fr3,fr24,fr55,fr70,fr7,fr1,fr270,fr93,fr278,fr324,fr94,fr325,fr326],[30,163774560,10773960,335670,112031580,219124428,40318826,98531032,81872364,112297614,78692220,7420830,104177970,84764450,35623584,125760564,17749467,13115280,183295482]⟩]
private theorem frk12:FQ.allOk 18 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr323,fr8,fr275,fr276,fr37,fr2,fr3,fr24,fr55,fr70,fr7,fr1,fr270,fr93,fr278,fr324,fr327,fr328,fr326],[30,163774560,10773960,335670,112031580,219124428,40318826,98531032,81872364,112297614,78692220,7420830,104177970,84764450,17874117,125760564,17749467,13115280,183295482]⟩,⟨[fr323,fr275,fr276,fr2,fr90,fr5,fr7,fr277,fr282,fr30,fr93,fr333,fr278,fr171,fr334,fr335,fr103,fr336,fr328],[1,359132,11189,25269554,13986563,1014175,2623074,247361,3472599,789164,247361,5459152,1778855,1431448,2568528,4918473,8088244,1774700,437176]⟩,⟨[fr320,fr270,fr37,fr2,fr55,fr70,fr1,fr8,fr9,fr306,fr30,fr271,fr321,fr105,fr342,fr343,fr344,fr345,fr346],[6,32754912,22406316,19385488,4154774,10239824,15738444,1484166,48580438,20835594,57767920,38168415,74030908,(-10239824),2154792,67134,28327321,2623056,30549247]⟩,⟨[fr320,fr270,fr37,fr2,fr55,fr70,fr1,fr8,fr9,fr306,fr30,fr271,fr321,fr105,fr350,fr351,fr6,fr352,fr346],[6,32754912,22406316,19385488,4154774,10239824,15738444,1484166,48580438,20835594,57767920,17241998,74030908,(-10239824),30549247,2154792,67134,2623056,30549247]⟩,⟨[fr320,fr270,fr37,fr2,fr55,fr70,fr1,fr8,fr9,fr306,fr30,fr271,fr321,fr105,fr342,fr343,fr355,fr356,fr346],[6,32754912,22406316,19385488,4154774,10239824,15738444,1484166,48580438,20835594,57767920,5121277,74030908,(-10239824),2154792,67134,28327321,2623056,30549247]⟩,⟨[fr320,fr37,fr2,fr55,fr70,fr1,fr8,fr24,fr9,fr30,fr329,fr271,fr105,fr342,fr343,fr364,fr365,fr346,fr366],[6,22406316,19385488,4154774,10239824,15738444,1484166,20835594,6909250,57767920,32754912,6466981,(-10239824),2154792,67134,14460984,2623056,30549247,23081209]⟩,⟨[fr320,fr2,fr55,fr70,fr1,fr8,fr24,fr306,fr118,fr271,fr105,fr135,fr343,fr364,fr365,fr346,fr367,fr368,fr369],[6,48269448,4154774,10239824,15738444,1484166,6609417,14226177,22406316,18295476,(-10239824),28883960,67134,14460984,2623056,4904109,2154792,409137,(-32754912)]⟩,⟨[fr320,fr2,fr55,fr70,fr1,fr8,fr24,fr306,fr118,fr329,fr271,fr105,fr135,fr343,fr365,fr346,fr367,fr368,fr370],[6,48269448,4154774,10239824,15738444,1484166,6609417,14226177,22406316,32754912,1548,(-10239824),28883960,67134,2623056,4904109,2154792,409137,(-14460984)]⟩,⟨[fr320,fr2,fr55,fr70,fr1,fr8,fr46,fr306,fr118,fr329,fr271,fr105,fr135,fr343,fr365,fr346,fr367,fr368,fr371],[6,61488282,4154774,10239824,15738444,1484166,13218834,20835594,9187482,18293928,28923516,(-10239824),28883960,67134,2623056,4904109,2154792,409137,14460984]⟩,⟨[fr323,fr8,fr276,fr3,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr324,fr171,fr148,fr372,fr373,fr374,fr6,fr328],[6,32754912,67134,37491510,53113042,15738444,1484166,11350977,9484617,10629812,2179722,32291636,7192730,29599046,17848808,(-40228858),7119655,2154792,2623056]⟩,⟨[fr323,fr8,fr275,fr276,fr22,fr2,fr3,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr324,fr148,fr373,fr375,fr349],[10,54591520,3591320,111890,88678,35608938,8850748,64723326,26230740,2473610,27842699,6883291,23665956,20355621,41920188,37432538,(-61098494),5916489,4371760]⟩,⟨[fr323,fr8,fr22,fr2,fr3,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr324,fr148,fr373,fr376,fr6,fr315,fr377],[10,54591520,88678,35608938,8850748,64723326,26230740,2473610,27842699,6883291,23665956,31257622,41920188,37432538,(-61098494),5916489,3591320,111890,4371760]⟩,⟨[fr323,fr8,fr275,fr22,fr2,fr3,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr324,fr148,fr373,fr378,fr14,fr340],[10,54591520,3591320,88678,35608938,8850748,64723326,26230740,2473610,27842699,6883291,23665956,2903,41920188,37432538,(-61098494),5916489,111890,4371760]⟩,⟨[fr323,fr8,fr276,fr2,fr5,fr7,fr277,fr30,fr93,fr278,fr171,fr379,fr373,fr195,fr380,fr381,fr6,fr328,fr281],[162,884382624,1812618,13668435,164296350,424937988,8819091,173550534,295699882,97714440,389935480,829819966,2358846062,451612234,2698896420,(-537528528),58179384,70822512,31253391]⟩,⟨[fr323,fr8,fr276,fr2,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr384,fr66,fr385,fr386,fr387],[78,425813856,872742,272596428,79105650,204599772,330581355,229588502,583083316,873971664,(-180052586),28012296,34099728,59718633,9647079,1283453808,101631881,100521099,36605929]⟩,⟨[fr323,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr373,fr380,fr381,fr6,fr328,fr284,fr192,fr384,fr66,fr385,fr300],[16,87346432,179024,85152920,55917216,16226800,41969184,67811560,7087508,142617896,(-19432531),5746112,6994816,12249976,70642616,1978888,192629960,83343988,68349654]⟩,⟨[fr323,fr8,fr276,fr22,fr2,fr5,fr7,fr282,fr373,fr380,fr381,fr6,fr328,fr284,fr188,fr384,fr66,fr167,fr402],[2,10918304,22378,4536898,24650306,2028350,5246148,8476445,4427584,24910528,(-5033566),718264,874352,1531247,8830327,247361,32909072,7083291,6876353]⟩,⟨[fr323,fr8,fr276,fr22,fr2,fr5,fr7,fr282,fr373,fr380,fr381,fr6,fr328,fr284,fr188,fr384,fr66,fr301,fr407],[4,21836608,44756,9073796,49300612,4056700,10492296,16952890,1771877,35654474,(-10067132),1436528,1748704,3062494,17660654,494722,65818144,14166582,20835997]⟩,⟨[fr323,fr8,fr276,fr24,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr188,fr66,fr412,fr413,fr414],[24,131019648,268536,380635348,24340200,62953776,101717340,140157872,339516181,311065194,(-62425935),8619168,10492224,18374964,41519810,394908864,131332251,126825852,5936664]⟩,⟨[fr323,fr8,fr276,fr90,fr24,fr5,fr7,fr282,fr373,fr380,fr381,fr6,fr328,fr284,fr192,fr384,fr66,fr417,fr47],[2,10918304,22378,7176930,14166582,2028350,5246148,8476445,4220646,24910528,(-5033566),718264,874352,1531247,15913618,247361,9818524,413876,23944588]⟩,⟨[fr323,fr8,fr276,fr2,fr24,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr188,fr384,fr66,fr422],[18,98264736,201402,12652872,55282688,18255150,47215332,76288005,69733294,178694030,222953124,(-45302094),6464376,7869168,13781223,2514346,2226249,296181648,1241628]⟩,⟨[fr323,fr8,fr276,fr2,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr192,fr384,fr66,fr235,fr423],[26,141937952,290914,90865476,26368550,68199924,110193785,72834618,219092792,268171390,(-56158779),9337432,11366576,19906211,5542324,3215693,422275612,37110316,87395402]⟩,⟨[fr323,fr8,fr276,fr37,fr2,fr5,fr7,fr270,fr278,fr373,fr195,fr380,fr381,fr6,fr328,fr384,fr85,fr196,fr67],[6,32754912,67134,22406316,26623940,6085050,15738444,20835594,413876,13075814,47326978,74317708,(-15100698),2154792,2623056,742083,(-90580696),5654984,50858670]⟩,⟨[fr323,fr8,fr276,fr37,fr2,fr24,fr5,fr7,fr282,fr324,fr373,fr381,fr6,fr328,fr284,fr424,fr66,fr228,fr229],[14,76428128,156646,224605046,241813222,76235856,14198450,36723036,59335115,74714732,(-93551126),6279776,5027848,6120464,10718729,1731527,264994044,269121514,103062562]⟩,⟨[fr323,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr373,fr380,fr381,fr6,fr328,fr284,fr424,fr66,fr228,fr231,fr300],[2,10918304,22378,10304762,34544746,2028350,5246148,8476445,(-2473610),11108140,3619820,718264,874352,1531247,247361,37856292,27555094,7058450,38117928]⟩,⟨[fr323,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr379,fr425,fr380,fr381,fr6,fr328,fr284,fr424,fr66,fr235,fr236],[38,207447776,425182,906915048,132803388,38538650,99676812,161052455,94784922,47838404,117265768,(-36298710),13647016,16612688,29093693,4699859,719269548,237356176,292763398]⟩,⟨[fr323,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr424,fr66,fr238,fr239],[6,32754912,67134,3359192,20968956,6085050,15738444,25429335,27555094,68392940,74731584,(-15100698),2154792,2623056,4593741,742083,113568876,7472326,6851512]⟩,⟨[fr323,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr424,fr66,fr422,fr248],[6,32754912,67134,3359192,20968956,6085050,15738444,25429335,27555094,64656777,67259258,(-15100698),2154792,2623056,4593741,742083,113568876,7472326,10587675]⟩,⟨[fr323,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr424,fr66,fr210,fr426],[6,32754912,67134,3359192,20968956,6085050,15738444,25429335,27555094,68392940,74731584,(-15100698),2154792,2623056,4593741,742083,113568876,7472326,620814]⟩,⟨[fr323,fr8,fr276,fr22,fr3,fr5,fr7,fr282,fr278,fr171,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr262,fr427],[2,10918304,22378,8002168,3901496,2028350,5246148,8476445,1787032,36810568,20486958,51928814,37965156,(-7507176),718264,874352,1531247,12005670,494722]⟩,⟨[fr323,fr8,fr275,fr276,fr37,fr3,fr5,fr7,fr270,fr277,fr282,fr93,fr278,fr379,fr373,fr195,fr380,fr428,fr328],[6,32754912,2154792,67134,9139870,8386416,6085050,15738444,13502199,1484166,7333395,12063960,5938952,11782280,24767046,23762418,50571052,10648200,2623056]⟩,⟨[fr323,fr8,fr275,fr276,fr37,fr3,fr5,fr7,fr270,fr277,fr282,fr93,fr278,fr379,fr373,fr195,fr380,fr328,fr429],[6,32754912,2154792,67134,9139870,8386416,6085050,15738444,13502199,1484166,7333395,12063960,16587152,11782280,24767046,23762418,50571052,2623056,10648200]⟩]
private theorem frk13:FQ.allOk 18 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr323,fr275,fr276,fr37,fr2,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr379,fr148,fr373,fr195,fr430,fr431,fr280],[14,5027848,156646,9149814,81214702,57480318,36723036,3463054,41635003,6981383,34902488,152056884,7292206,35839384,(-48865254),13025870,(-90939940),(-76428128),6120464]⟩,⟨[fr323,fr275,fr276,fr37,fr2,fr55,fr7,fr1,fr270,fr282,fr93,fr333,fr278,fr379,fr148,fr373,fr195,fr432,fr280],[14,5027848,156646,9149814,81214702,57480318,36723036,3463054,41635003,6981383,34902488,76428128,166568696,7292206,35839384,(-48865254),13025870,(-90939940),6120464]⟩,⟨[fr323,fr275,fr276,fr37,fr2,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr379,fr148,fr373,fr195,fr368,fr433,fr280],[14,5027848,156646,9149814,81214702,57480318,36723036,3463054,41635003,6981383,34902488,333936764,7292206,35839384,(-48865254),13025870,14511812,76428128,6120464]⟩,⟨[fr447,fr8,fr275,fr276,fr37,fr2,fr24,fr55,fr70,fr7,fr1,fr270,fr282,fr93,fr278,fr324,fr94,fr325,fr326],[20,101770280,8134640,1651420,74348280,147550704,92084564,53405012,74604892,49246000,4943960,30975668,39554952,30454332,23788832,84471912,11983501,8207600,122538896]⟩,⟨[fr447,fr8,fr275,fr276,fr37,fr2,fr24,fr55,fr70,fr7,fr1,fr270,fr282,fr93,fr278,fr324,fr327,fr328,fr326],[20,101770280,8134640,1651420,74348280,147550704,92084564,53405012,74604892,49246000,4943960,30975668,39554952,30454332,11805331,84471912,11983501,8207600,122538896]⟩,⟨[fr447,fr275,fr276,fr2,fr90,fr5,fr7,fr277,fr282,fr30,fr93,fr333,fr278,fr171,fr334,fr335,fr103,fr336,fr328],[4,1626928,330284,101250580,57378604,4239976,9849200,988792,14106124,2915956,988792,20354056,7005739,4491428,11767120,18372292,32120660,7041373,1641520]⟩,⟨[fr446,fr270,fr37,fr2,fr55,fr70,fr1,fr8,fr24,fr9,fr30,fr271,fr321,fr105,fr342,fr343,fr344,fr345,fr346],[3,15265542,11152242,9878716,1883807,5063789,7386900,741594,10579593,3504994,29075929,19151211,37178566,(-5063789),1220196,247713,13849453,1231140,15317362]⟩,⟨[fr446,fr270,fr37,fr2,fr55,fr70,fr1,fr8,fr24,fr9,fr30,fr271,fr321,fr105,fr350,fr351,fr6,fr352,fr346],[3,15265542,11152242,9878716,1883807,5063789,7386900,741594,10579593,3504994,29075929,8984234,37178566,(-5063789),15317362,1220196,247713,1231140,15317362]⟩,⟨[fr446,fr270,fr37,fr2,fr55,fr70,fr1,fr8,fr24,fr9,fr30,fr271,fr321,fr105,fr342,fr343,fr355,fr356,fr346],[3,15265542,11152242,9878716,1883807,5063789,7386900,741594,10579593,3504994,29075929,2532565,37178566,(-5063789),1220196,247713,13849453,1231140,15317362]⟩,⟨[fr446,fr37,fr2,fr55,fr70,fr1,fr8,fr24,fr9,fr30,fr329,fr271,fr105,fr342,fr343,fr364,fr365,fr346,fr366],[3,11152242,9878716,1883807,5063789,7386900,741594,10579593,3504994,29075929,15265542,3272281,(-5063789),1220196,247713,6895416,1231140,15317362,11387173]⟩,⟨[fr446,fr2,fr55,fr70,fr1,fr8,fr24,fr306,fr118,fr271,fr105,fr135,fr343,fr364,fr365,fr346,fr367,fr368,fr369],[12,97666722,7535228,20255156,29547600,2966376,13480986,28837386,44608968,33483384,(-20255156),58151858,990852,27581664,4924560,9889035,4880784,950937,(-61062168)]⟩,⟨[fr446,fr2,fr55,fr70,fr1,fr8,fr24,fr306,fr118,fr329,fr271,fr105,fr135,fr343,fr365,fr346,fr367,fr368,fr370],[12,97666722,7535228,20255156,29547600,2966376,13480986,28837386,44608968,61062168,2880,(-20255156),58151858,990852,4924560,9889035,4880784,950937,(-27581664)]⟩,⟨[fr446,fr2,fr55,fr70,fr1,fr8,fr46,fr306,fr118,fr329,fr271,fr105,fr135,fr343,fr365,fr346,fr367,fr368,fr371],[12,124628694,7535228,20255156,29547600,2966376,26961972,42318372,17646996,33480504,55166208,(-20255156),58151858,990852,4924560,9889035,4880784,950937,27581664]⟩,⟨[fr447,fr8,fr276,fr3,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr324,fr171,fr148,fr372,fr373,fr374,fr6,fr328],[4,20354056,330284,25507984,35362304,9849200,988792,7778914,6327210,7146720,1591294,21774544,4931484,19801140,12200404,(-26947860),4836781,1626928,1641520]⟩,⟨[fr447,fr8,fr275,fr276,fr22,fr2,fr3,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr324,fr148,fr373,fr375,fr349],[20,101770280,8134640,1651420,256612,72945812,17479672,128009904,49246000,4943960,57195176,13335444,47934004,37083929,84471912,74604892,(-122538896),11983501,8207600]⟩,⟨[fr447,fr8,fr22,fr2,fr3,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr324,fr148,fr373,fr376,fr6,fr315,fr377],[20,101770280,256612,72945812,17479672,128009904,49246000,4943960,57195176,13335444,47934004,59509288,84471912,74604892,(-122538896),11983501,8134640,1651420,8207600]⟩,⟨[fr447,fr8,fr275,fr22,fr2,fr3,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr324,fr148,fr373,fr378,fr14,fr340],[20,101770280,8134640,256612,72945812,17479672,128009904,49246000,4943960,57195176,13335444,47934004,4567,84471912,74604892,(-122538896),11983501,1651420,8207600]⟩,⟨[fr447,fr8,fr276,fr2,fr5,fr7,fr277,fr30,fr93,fr278,fr171,fr379,fr373,fr195,fr380,fr381,fr6,fr328,fr281],[972,4946035608,80259012,138522870,1030314168,2393355600,49843782,1003663668,1792330844,601700634,2402049236,5013368492,14249781784,2696306948,16251535368,(-3234515031),395343504,398889360,190432674]⟩,⟨[fr447,fr8,fr276,fr2,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr384,fr66,fr385,fr386,fr387],[78,396904092,6440538,276537924,82679532,192059400,332422155,228065734,576759974,867619944,(-178759810),31725096,32009640,57352737,9640722,1282608210,102534328,101310120,36969146]⟩,⟨[fr447,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr373,fr380,fr381,fr6,fr328,fr284,fr192,fr384,fr66,fr385,fr300],[16,81416224,1321136,86131192,56725728,16959904,39396800,68189160,6449556,141383816,(-19155907),6507712,6566080,11764664,70174072,1977584,192925048,83500356,68487126]⟩,⟨[fr447,fr8,fr276,fr22,fr2,fr5,fr7,fr282,fr373,fr380,fr381,fr6,fr328,fr284,fr188,fr384,fr66,fr167,fr402],[4,20354056,330284,9337004,49268468,4239976,9849200,17047290,8707815,49536806,(-10007749),1626928,1641520,2941166,17543518,494396,65774780,14190852,13779663]⟩,⟨[fr447,fr8,fr276,fr37,fr3,fr24,fr5,fr7,fr282,fr373,fr195,fr380,fr381,fr6,fr328,fr284,fr450,fr413,fr414],[6,30531084,495426,32799496,321536430,74666916,6359964,14773800,25570935,(-26480266),105049650,102089544,(-19642346),2440392,2462280,4411749,106868312,48186650,1483188]⟩,⟨[fr447,fr8,fr276,fr90,fr24,fr5,fr7,fr282,fr373,fr380,fr381,fr6,fr328,fr284,fr192,fr384,fr66,fr417,fr47],[4,20354056,330284,14200272,28381704,4239976,9849200,17047290,8296626,49536806,(-10007749),1626928,1641520,2941166,31734370,494396,19840138,822378,47776706]⟩,⟨[fr447,fr8,fr276,fr2,fr24,fr5,fr7,fr282,fr379,fr373,fr195,fr380,fr381,fr6,fr328,fr284,fr384,fr66,fr422],[4,20354056,330284,2938568,11242864,4239976,9849200,17047290,14869656,38310064,1720932,49262680,(-10007749),1626928,1641520,2941166,494396,58891052,274126]⟩,⟨[fr447,fr8,fr276,fr2,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr192,fr384,fr66,fr235,fr423],[26,132301364,2146846,92179308,27559844,64019800,110807385,72375858,217363988,265936630,(-55708267),10575032,10669880,19117579,5469080,3213574,422066990,37368406,88075558]⟩,⟨[fr447,fr8,fr276,fr22,fr2,fr5,fr7,fr282,fr373,fr380,fr381,fr6,fr328,fr284,fr188,fr384,fr66,fr301,fr451],[4,20354056,330284,9337004,49268468,4239976,9849200,17047290,22487478,35345954,(-10007749),1626928,1641520,2941166,17543518,494396,65774780,14190852,41750178]⟩,⟨[fr447,fr8,fr276,fr37,fr2,fr5,fr7,fr270,fr278,fr373,fr195,fr380,fr381,fr6,fr328,fr384,fr85,fr196,fr67],[4,20354056,330284,14869656,17808224,4239976,9849200,14106124,274126,8570752,31460244,49262680,(-10007749),1626928,1641520,494396,(-60066196),3626792,34094580]⟩,⟨[fr447,fr8,fr276,fr37,fr2,fr24,fr5,fr7,fr282,fr324,fr373,fr381,fr6,fr328,fr284,fr424,fr66,fr228,fr229],[14,71239196,1155994,224081394,241655078,76468874,14839916,34472200,59665515,75121352,(-93772734),6389574,5694248,5745320,10294081,1730386,264819450,268488940,102822158]⟩,⟨[fr447,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr373,fr380,fr381,fr6,fr328,fr284,fr424,fr66,fr228,fr231,fr300],[4,20354056,330284,20326756,69044308,4239976,9849200,17047290,(-4943960),22233256,7287655,1626928,1641520,2941166,494396,75662700,54862876,14318740,76468874]⟩,⟨[fr447,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr379,fr425,fr380,fr381,fr6,fr328,fr284,fr424,fr66,fr235,fr236],[38,193363532,3137698,912274080,134723604,40279772,93567400,161949255,95293654,47063272,112229644,(-35345280),15455816,15594440,27941077,4696762,718795650,238913342,294735382]⟩,⟨[fr447,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr424,fr66,fr238,fr239],[12,61062168,990852,6117392,42544296,12719928,29547600,51141870,54862876,135849197,148610418,(-30023247),4880784,4924560,8823498,1483188,226988100,15141118,13907551]⟩,⟨[fr447,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr424,fr66,fr422,fr248],[12,61062168,990852,6117392,42544296,12719928,29547600,51141870,54862876,128278638,133469300,(-30023247),4880784,4924560,8823498,1483188,226988100,15141118,21478110]⟩]
private theorem frk14:FQ.allOk 18 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr447,fr8,fr276,fr37,fr2,fr5,fr7,fr282,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr424,fr66,fr210,fr426],[12,61062168,990852,6117392,42544296,12719928,29547600,51141870,54862876,135849197,148610418,(-30023247),4880784,4924560,8823498,1483188,226988100,15141118,1233567]⟩,⟨[fr447,fr8,fr276,fr22,fr3,fr5,fr7,fr282,fr278,fr171,fr379,fr373,fr380,fr381,fr6,fr328,fr284,fr262,fr427],[12,61062168,990852,48367384,24026364,12719928,29547600,51141870,10710298,221350704,123052036,311368008,226891400,(-44855127),4880784,4924560,8823498,72619980,2966376]⟩,⟨[fr447,fr8,fr275,fr276,fr37,fr3,fr5,fr7,fr270,fr277,fr282,fr93,fr278,fr379,fr373,fr195,fr380,fr428,fr328],[4,20354056,1626928,330284,5960560,4952444,4239976,9849200,9431854,988792,4674270,8248680,3710987,7920304,16501024,15619636,33442008,7041373,1641520]⟩,⟨[fr447,fr8,fr275,fr276,fr37,fr3,fr5,fr7,fr270,fr277,fr282,fr93,fr278,fr379,fr373,fr195,fr380,fr328,fr429],[4,20354056,1626928,330284,5960560,4952444,4239976,9849200,9431854,988792,4674270,8248680,10752360,7920304,16501024,15619636,33442008,1641520,7041373]⟩,⟨[fr447,fr275,fr276,fr37,fr2,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr379,fr148,fr373,fr195,fr430,fr431,fr280],[6,2440392,495426,3967288,35514816,24022770,14773800,1483188,18282246,2876940,15129330,60117748,3145829,15191367,(-20883210),5691843,(-36699056),(-30531084),2462280]⟩,⟨[fr447,fr275,fr276,fr37,fr2,fr55,fr7,fr1,fr270,fr282,fr93,fr333,fr278,fr379,fr148,fr373,fr195,fr432,fr280],[6,2440392,495426,3967288,35514816,24022770,14773800,1483188,18282246,2876940,15129330,30531084,66285720,3145829,15191367,(-20883210),5691843,(-36699056),2462280]⟩,⟨[fr447,fr275,fr276,fr37,fr2,fr55,fr7,fr1,fr270,fr282,fr93,fr278,fr379,fr148,fr373,fr195,fr368,fr433,fr280],[6,2440392,495426,3967288,35514816,24022770,14773800,1483188,18282246,2876940,15129330,133515860,3145829,15191367,(-20883210),5691843,6167972,30531084,2462280]⟩]
private theorem frk15:FQ.allOk 18 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr89,fr1,fr20,fr21,fr37,fr2,fr90,fr55,fr70,fr6,fr7,fr8,fr41,fr80,fr10,fr17,fr91,fr88,fr92],[1,13373600,3488550,5381365,124447676,71775200,66978440,19266243,20755365,14958004,652645,853880,5695610,26895505,1500000,40746744,62708858,1285139,56042090]⟩,⟨[fr89,fr1,fr20,fr21,fr37,fr2,fr3,fr24,fr55,fr70,fr6,fr7,fr8,fr93,fr10,fr17,fr91,fr94,fr88,fr95],[12,160483200,41862600,64576380,1493372112,262013940,403803380,314905360,494794356,512663820,179496048,7831740,78593880,153146900,18000000,80055288,343600656,51113205,15421668,468052260]⟩,⟨[fr89,fr1,fr20,fr21,fr37,fr2,fr90,fr55,fr70,fr6,fr7,fr41,fr30,fr10,fr17,fr91,fr96,fr19,fr92],[12,160483200,41862600,64576380,1493372112,21139360,71160260,338776936,356646400,179496048,7831740,78593880,302252940,18000000,704124968,967670336,26895505,15421668,780087100]⟩,⟨[fr89,fr1,fr20,fr21,fr37,fr2,fr3,fr24,fr55,fr70,fr6,fr7,fr8,fr93,fr10,fr17,fr91,fr97,fr19,fr95],[12,160483200,41862600,64576380,1493372112,262013940,403803380,314905360,494794356,512663820,179496048,7831740,78593880,153146900,18000000,28942083,343600656,51113205,15421668,468052260]⟩,⟨[fr89,fr1,fr21,fr37,fr2,fr90,fr55,fr70,fr6,fr7,fr41,fr30,fr10,fr17,fr91,fr98,fr14,fr19,fr92],[12,160483200,64576380,1493372112,21139360,71160260,338776936,356646400,179496048,7831740,78593880,302252940,18000000,799778578,967670336,(-26895505),41862600,15421668,780087100]⟩,⟨[fr89,fr21,fr37,fr2,fr55,fr70,fr6,fr7,fr8,fr9,fr93,fr10,fr99,fr17,fr100,fr101,fr98,fr14,fr19,fr95],[8,43050920,671997852,342703912,252085102,198692624,119664032,5221160,52395920,125726864,144006888,12000000,106988800,13127652,65305454,258278102,(-4813431),27908400,10281112,144006888]⟩,⟨[fr89,fr20,fr21,fr37,fr2,fr90,fr5,fr6,fr7,fr41,fr30,fr10,fr99,fr17,fr100,fr102,fr103,fr104,fr19],[4,13954200,21525460,494930716,1073274016,487808668,3096500,59832016,2610580,26197960,100750980,6000000,53494400,59585867,2859988,144006888,345206448,66976241,5140556]⟩,⟨[fr89,fr1,fr3,fr55,fr70,fr6,fr7,fr8,fr9,fr118,fr10,fr17,fr105,fr119,fr120,fr121,fr122,fr76,fr59],[1,13373600,206643904,87671829,89160951,14958004,652645,6549490,86160951,124447676,1500000,58,(-68405586),49375322,3488550,5381365,1285139,178321253,241930079]⟩,⟨[fr89,fr1,fr37,fr55,fr70,fr6,fr7,fr8,fr46,fr10,fr17,fr105,fr119,fr120,fr121,fr122,fr66,fr67,fr123],[3,40120800,178321253,84694234,89161600,44874012,1957935,19648470,195021775,4500000,174,(-26895505),148125966,10465650,16144095,3855417,93353300,114860175,182516550]⟩,⟨[fr89,fr1,fr37,fr5,fr6,fr7,fr80,fr31,fr17,fr105,fr119,fr120,fr121,fr122,fr66,fr76,fr81,fr124,fr82,fr125],[1,13373600,124447676,1489122,14958004,652645,113224603,1500000,58,20755365,49375322,3488550,5381365,1285139,149999900,24063003,74937878,6549490,1500000,35286725]⟩,⟨[fr89,fr1,fr37,fr2,fr5,fr6,fr7,fr46,fr41,fr118,fr10,fr17,fr105,fr119,fr120,fr121,fr122,fr66,fr77],[1,13373600,89160951,123323583,1489122,14958004,652645,10098980,6549490,25187745,1500000,58,20755365,49375322,3488550,5381365,1285139,149999900,89161600]⟩,⟨[fr89,fr1,fr37,fr2,fr55,fr70,fr6,fr7,fr8,fr10,fr17,fr105,fr119,fr120,fr121,fr122,fr85,fr67,fr128],[3,40120800,178321253,182516550,84694234,89161600,44874012,1957935,19648470,4500000,174,(-26895505),148125966,10465650,16144095,3855417,93353300,114860175,195021775]⟩,⟨[fr89,fr1,fr21,fr37,fr3,fr90,fr55,fr70,fr6,fr7,fr41,fr93,fr10,fr17,fr91,fr148,fr149,fr98,fr14,fr19],[4,53494400,21525460,375356944,152231600,35095780,287365212,48454180,59832016,2610580,26197960,33583660,6000000,6563826,114533552,122433760,(-156017420),17037735,13954200,5140556]⟩,⟨[fr89,fr1,fr20,fr21,fr37,fr3,fr90,fr55,fr70,fr6,fr7,fr41,fr93,fr10,fr17,fr91,fr148,fr149,fr150,fr115],[4,53494400,13954200,21525460,375356944,152231600,35095780,287365212,48454180,59832016,2610580,26197960,33583660,6000000,6415227,114533552,122433760,(-156017420),17037735,5140556]⟩,⟨[fr89,fr1,fr37,fr3,fr90,fr55,fr70,fr6,fr7,fr41,fr93,fr10,fr17,fr91,fr148,fr149,fr151,fr14,fr64,fr152],[4,53494400,375356944,152231600,35095780,287365212,48454180,59832016,2610580,26197960,33583660,6000000,40278820,114533552,122433760,(-156017420),17037735,13954200,21525460,5140556]⟩,⟨[fr89,fr1,fr20,fr37,fr3,fr55,fr6,fr7,fr8,fr10,fr17,fr91,fr148,fr149,fr161,fr15,fr110,fr162,fr67,fr59],[4,53494400,13954200,356643804,113293200,350689912,59832016,2610580,26197960,6000000,31132975,159145112,178323200,(-178323200),20755365,21525460,5140556,37176300,153146900,113291000]⟩,⟨[fr89,fr1,fr20,fr37,fr90,fr55,fr70,fr6,fr7,fr8,fr31,fr91,fr149,fr161,fr15,fr110,fr163,fr162,fr67,fr123],[9,120362400,31396950,2719392859,298059900,249582702,262984800,134622036,5873805,58945410,13500000,632086652,(-538232275),115511440,48432285,11566251,551732275,495899225,344580525,859109550]⟩,⟨[fr89,fr1,fr20,fr3,fr24,fr55,fr6,fr7,fr8,fr10,fr91,fr148,fr149,fr161,fr15,fr110,fr167,fr67,fr59,fr168],[44,588438400,153496200,1818029012,285901906,4143490938,658152176,28716380,288177560,66000000,360859122,2104506153,(-1266686645),18854138,236780060,56546116,1123748763,1684615900,1818004812,1123721414]⟩,⟨[fr89,fr1,fr20,fr37,fr2,fr55,fr70,fr6,fr7,fr8,fr10,fr91,fr148,fr149,fr161,fr15,fr110,fr169,fr67,fr170],[13,173856800,45351150,1769186213,184108600,771539314,184101450,194454052,8484385,85143370,19500000,362014914,303398225,(-501947050),56650030,69957745,16706807,57667000,497727425,198548825]⟩,⟨[fr89,fr1,fr20,fr37,fr90,fr55,fr70,fr6,fr7,fr8,fr10,fr119,fr161,fr15,fr110,fr167,fr169,fr67,fr123],[3,40120800,10465650,178321253,93353300,84694234,89161600,44874012,1957935,19648470,4500000,148125966,(-33260490),16144095,3855417,301168230,106146455,114860175,275869850]⟩,⟨[fr89,fr1,fr20,fr37,fr2,fr3,fr55,fr70,fr6,fr7,fr164,fr31,fr91,fr149,fr161,fr15,fr110,fr167,fr124,fr82],[14,187230400,48839700,1716719639,321011625,271994300,572150517,592998225,209412056,9137030,536014150,21000000,370210042,(-530732275),57077290,75339110,17991946,25547825,91692860,551732275]⟩,⟨[fr89,fr1,fr20,fr3,fr55,fr6,fr7,fr9,fr41,fr93,fr10,fr91,fr171,fr148,fr149,fr161,fr15,fr110,fr172,fr168],[52,695427200,181404600,15114341730,6992718282,777816208,33937540,5991485538,340573480,2433749426,78000000,1448059656,6340281852,3535076313,(-2007788200),226600120,279830980,66827228,1354409613,3961037539]⟩,⟨[fr89,fr1,fr20,fr37,fr3,fr55,fr70,fr6,fr7,fr8,fr10,fr91,fr148,fr149,fr161,fr15,fr110,fr175,fr176,fr67],[12,160483200,41862600,1090316962,113297600,825487736,113291000,179496048,7831740,78593880,18000000,242422661,365033100,(-365033100),33943345,64576380,15421668,28816225,66838275,459440700]⟩,⟨[fr89,fr1,fr20,fr37,fr2,fr3,fr55,fr70,fr6,fr7,fr164,fr31,fr91,fr149,fr161,fr15,fr110,fr175,fr124,fr82],[6,80241600,20931300,772233881,115678275,145766500,252506743,261441475,89748024,3915870,229720350,9000000,176909893,(-249354825),28111385,32288190,7710834,25547825,39296940,258354825]⟩,⟨[fr89,fr1,fr20,fr37,fr3,fr55,fr70,fr6,fr7,fr8,fr10,fr91,fr148,fr149,fr161,fr15,fr110,fr170,fr67,fr59],[13,173856800,45351150,1192516213,230668000,1002207314,68767450,194454052,8484385,85143370,19500000,362014914,476399225,(-501947050),56650030,69957745,16706807,25547825,497727425,161893400]⟩,⟨[fr89,fr1,fr20,fr37,fr90,fr55,fr70,fr6,fr7,fr8,fr31,fr91,fr149,fr161,fr15,fr110,fr170,fr177,fr67,fr123],[3,40120800,10465650,377505113,99353300,83194234,87661600,44874012,1957935,19648470,4500000,45395809,(-47170965),5443865,16144095,3855417,51670965,99179845,114860175,286369850]⟩,⟨[fr89,fr1,fr20,fr37,fr2,fr3,fr55,fr70,fr6,fr7,fr164,fr31,fr91,fr149,fr161,fr15,fr110,fr172,fr124,fr82],[39,521570400,136053450,4827911539,866874000,794195300,1602972092,1661047850,583362156,25453155,1493182275,58500000,1086044742,(-1505841150),169950090,209873235,50120421,25547825,255430110,1564341150]⟩,⟨[fr89,fr1,fr21,fr37,fr2,fr24,fr5,fr6,fr25,fr93,fr10,fr17,fr178,fr149,fr119,fr179,fr14,fr19,fr28,fr66],[108,1444348800,581187420,8608785538,1260702954,430477430,160825176,1615464432,31188720,1247332300,162000000,178703942,4603890050,12361533840,11640042256,(-2302315185),376763400,138795012,39296940,14952656900]⟩,⟨[fr89,fr1,fr21,fr2,fr5,fr6,fr41,fr10,fr149,fr119,fr179,fr14,fr19,fr44,fr188,fr189,fr190,fr191,fr66,fr45],[4,53494400,21525460,539223132,5956488,59832016,76573450,6000000,54483625,306468538,(-63393799),13954200,5140556,50375490,197902550,1305290,72261344,84210481,599999600,671794980]⟩,⟨[fr89,fr1,fr21,fr24,fr6,fr41,fr10,fr149,fr119,fr179,fr14,fr19,fr44,fr192,fr189,fr190,fr191,fr66,fr47,fr193],[12,160483200,64576380,448123560,179496048,229720350,18000000,275481765,1143467394,(-227525027),41862600,15421668,151126470,817769430,3915870,67409512,65913293,982229370,139174310,17869464]⟩,⟨[fr89,fr1,fr21,fr37,fr5,fr6,fr41,fr10,fr149,fr119,fr179,fr14,fr19,fr44,fr188,fr189,fr190,fr191,fr66,fr194],[4,53494400,21525460,671794980,545179620,59832016,76573450,6000000,54483625,306468538,(-63393799),13954200,5140556,50375490,197902550,1305290,72261344,84210481,599999600,539223132]⟩,⟨[fr89,fr1,fr21,fr37,fr2,fr5,fr6,fr8,fr10,fr149,fr195,fr119,fr179,fr14,fr19,fr189,fr175,fr85,fr196,fr67],[4,53494400,21525460,510023102,232928566,5956488,59832016,26197960,6000000,102563434,306294566,414860554,(-81459135),13954200,5140556,1305290,12232398,(-625178664),89510534,153146900]⟩]
private theorem frk16:FQ.allOk 19 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr89,fr1,fr21,fr3,fr90,fr5,fr6,fr41,fr10,fr149,fr119,fr179,fr14,fr19,fr44,fr188,fr192,fr189,fr52,fr209],[12,160483200,64576380,9372084396,9537558992,17869464,179496048,229720350,18000000,5327021100,11246546064,(-2122039305),41862600,15421668,151126470,1775676296,1634524204,191682060,1264006998,375532380]⟩,⟨[fr89,fr1,fr21,fr24,fr5,fr6,fr41,fr10,fr178,fr149,fr119,fr179,fr14,fr19,fr44,fr192,fr189,fr52,fr66,fr210],[28,374460800,150678220,1003926224,41695416,418824112,536014150,42000000,278498060,1303482420,2875481616,(-570213945),97679400,35983892,352628430,1469533872,9137030,28542262,2730463328,88989708]⟩,⟨[fr89,fr1,fr21,fr37,fr24,fr5,fr6,fr41,fr10,fr178,fr149,fr119,fr179,fr14,fr19,fr44,fr211,fr66,fr212,fr213],[12,160483200,64576380,1900279572,712196736,17869464,179496048,229720350,18000000,594045312,1403590124,1023502864,(-205218705),41862600,15421668,151126470,7831740,1799998800,333650924,13873402]⟩,⟨[fr89,fr1,fr21,fr37,fr24,fr5,fr6,fr41,fr10,fr149,fr195,fr119,fr179,fr14,fr19,fr44,fr192,fr189,fr66,fr214],[4,53494400,21525460,23778640,143418032,5956488,59832016,76573450,6000000,106640900,65211068,410783088,(-81459135),13954200,5140556,50375490,237006032,1305290,102149296,4077466]⟩,⟨[fr89,fr1,fr21,fr37,fr2,fr5,fr6,fr8,fr31,fr149,fr195,fr119,fr179,fr14,fr19,fr189,fr215,fr85,fr196,fr67],[4,53494400,21525460,510023102,232928566,5956488,59832016,26197960,6000000,108679633,306294566,414860554,(-81459135),13954200,5140556,1305290,6116199,(-625178664),83510534,153146900]⟩,⟨[fr89,fr1,fr21,fr2,fr24,fr5,fr6,fr41,fr10,fr17,fr149,fr119,fr179,fr14,fr19,fr44,fr188,fr189,fr66,fr45],[4,53494400,21525460,539223132,208629100,5956488,59832016,76573450,6000000,4077466,106640900,410783088,(-81459135),13954200,5140556,50375490,302217100,1305290,599999600,800007804]⟩,⟨[fr89,fr1,fr21,fr5,fr6,fr41,fr10,fr17,fr149,fr119,fr179,fr14,fr19,fr44,fr192,fr189,fr177,fr66,fr47,fr216],[36,481449600,193729140,53608392,538488144,689161050,54000000,1065164414,2346780400,3744215812,(-912404755),125587800,46265004,453379410,2050031760,29674864,2726856580,3349964640,2346803764,35854508]⟩,⟨[fr89,fr1,fr21,fr2,fr5,fr6,fr41,fr10,fr17,fr149,fr119,fr179,fr14,fr19,fr44,fr192,fr177,fr66,fr47,fr217],[4,53494400,21525460,237398912,5956488,59832016,76573450,6000000,101865566,178323200,234677588,(-68406235),13954200,5140556,50375490,178323200,319470100,421676400,178325796,2610580]⟩,⟨[fr89,fr1,fr21,fr37,fr2,fr5,fr6,fr8,fr31,fr17,fr149,fr195,fr119,fr179,fr14,fr19,fr189,fr85,fr196,fr67],[4,53494400,21525460,497790704,237006032,5956488,59832016,26197960,6000000,4077466,106640900,302217100,410783088,(-81459135),13954200,5140556,1305290,(-608868800),87588000,153146900]⟩,⟨[fr89,fr1,fr21,fr37,fr2,fr24,fr5,fr6,fr41,fr10,fr91,fr149,fr179,fr14,fr19,fr44,fr66,fr228,fr229,fr217],[14,187230400,75339110,2463549482,2079158592,607648084,20847708,209412056,268007075,21000000,524041660,(-607648084),44235294,48839700,17991946,176314215,2099998600,1855910484,721282018,9137030]⟩,⟨[fr89,fr1,fr21,fr37,fr2,fr5,fr6,fr41,fr31,fr149,fr119,fr179,fr14,fr19,fr44,fr230,fr66,fr228,fr231,fr50],[4,53494400,21525460,449067004,591434732,5956488,59832016,76573450,6000000,(-7052900),183395488,54278865,13954200,5140556,50375490,1305290,626105400,442016700,100935300,582962934]⟩,⟨[fr89,fr1,fr21,fr37,fr2,fr5,fr6,fr41,fr31,fr178,fr234,fr119,fr179,fr14,fr19,fr44,fr230,fr66,fr235,fr236],[38,508196800,204491870,9521814764,1419471304,56586636,568404152,727447775,57000000,628373720,462807498,1213997348,(-319332130),132564900,48835282,478567155,12400255,5948001300,1818118610,2214544372]⟩,⟨[fr89,fr1,fr21,fr2,fr5,fr6,fr41,fr10,fr149,fr119,fr179,fr14,fr19,fr44,fr237,fr230,fr66,fr238,fr239,fr240],[12,160483200,64576380,2644236988,17869464,179496048,229720350,18000000,326038899,1244581662,(-244377405),41862600,15421668,151126470,434966396,3915870,2313282596,997201098,978852501,1344050100]⟩,⟨[fr89,fr1,fr21,fr2,fr5,fr6,fr41,fr31,fr149,fr119,fr179,fr14,fr19,fr44,fr237,fr66,fr238,fr241,fr192,fr242],[12,160483200,64576380,33963652,17869464,179496048,229720350,18000000,326038899,1244581662,(-244377405),41862600,15421668,151126470,108682229,1008145928,18348597,631654902,900535101,3915870]⟩,⟨[fr89,fr1,fr21,fr37,fr2,fr5,fr6,fr41,fr31,fr178,fr149,fr119,fr179,fr14,fr19,fr44,fr66,fr238,fr241,fr243],[8,106988800,43050920,761488043,204016963,11912976,119664032,153146900,12000000,326284167,869927600,829721108,(-162918270),27908400,10281112,100750980,1252210800,12232398,94819101,2610580]⟩,⟨[fr89,fr1,fr21,fr37,fr2,fr5,fr6,fr41,fr31,fr178,fr149,fr119,fr179,fr14,fr19,fr44,fr230,fr66,fr214,fr248],[4,53494400,21525460,301728104,149418032,5956488,59832016,76573450,6000000,147338900,384496150,377137988,(-81459135),13954200,5140556,50375490,1305290,626105400,37722566,50467650]⟩,⟨[fr89,fr1,fr21,fr37,fr2,fr5,fr6,fr41,fr10,fr178,fr149,fr119,fr179,fr14,fr19,fr44,fr230,fr66,fr210,fr252],[10,133736000,53813650,828249852,358545080,14891220,149580040,191433625,15000000,373347250,1009219284,1018802788,(-200589738),34885500,12851390,125938725,3263225,1565263500,65957818,12232398]⟩,⟨[fr89,fr1,fr21,fr90,fr5,fr6,fr41,fr31,fr17,fr171,fr178,fr149,fr119,fr179,fr14,fr19,fr44,fr262,fr263,fr264],[12,160483200,64576380,287018584,17869464,179496048,229720350,18000000,38338198,1122067984,748310500,1920966900,1441195664,(-283536105),41862600,15421668,151126470,381123300,390912232,7831740]⟩,⟨[fr89,fr1,fr21,fr37,fr5,fr6,fr41,fr31,fr17,fr171,fr178,fr149,fr119,fr179,fr14,fr19,fr44,fr262,fr263,fr264],[12,160483200,64576380,287018584,17869464,179496048,229720350,18000000,38338198,1409086568,748310500,1920966900,1441195664,(-283536105),41862600,15421668,151126470,381123300,390912232,7831740]⟩,⟨[fr89,fr1,fr20,fr21,fr37,fr2,fr5,fr6,fr25,fr41,fr30,fr93,fr31,fr17,fr178,fr149,fr195,fr119,fr265,fr19],[4,53494400,13954200,21525460,408789010,124509118,5956488,59832016,2610580,26197960,73014678,9245434,6000000,58529501,86391114,258538488,129434872,369013808,73627395,5140556]⟩,⟨[fr89,fr1,fr20,fr21,fr37,fr2,fr5,fr6,fr25,fr41,fr30,fr93,fr31,fr17,fr178,fr149,fr195,fr119,fr19,fr266],[4,53494400,13954200,21525460,408789010,124509118,5956488,59832016,2610580,26197960,73014678,9245434,6000000,132156896,86391114,258538488,129434872,369013808,5140556,73627395]⟩,⟨[fr89,fr20,fr21,fr37,fr55,fr70,fr6,fr7,fr41,fr93,fr10,fr31,fr17,fr178,fr148,fr149,fr195,fr267,fr138,fr27],[8,27908400,43050920,730037528,475254909,60081995,119664032,5221160,52395920,67167320,4457590,7542410,153505440,52000935,213542945,(-117165050),9583030,(-154320064),(-106988800),10281112]⟩,⟨[fr89,fr20,fr21,fr37,fr55,fr70,fr6,fr7,fr41,fr93,fr10,fr31,fr99,fr17,fr178,fr148,fr149,fr195,fr139,fr27],[8,27908400,43050920,730037528,475254909,60081995,119664032,5221160,52395920,67167320,4457590,7542410,106988800,200836704,52000935,213542945,(-117165050),9583030,(-154320064),10281112]⟩,⟨[fr89,fr20,fr21,fr37,fr55,fr70,fr6,fr7,fr41,fr93,fr10,fr31,fr17,fr178,fr148,fr149,fr195,fr268,fr140,fr27],[8,27908400,43050920,730037528,475254909,60081995,119664032,5221160,52395920,67167320,4457590,7542410,462145568,52000935,213542945,(-117165050),9583030,47331264,106988800,10281112]⟩,⟨[fr323,fr8,fr37,fr2,fr3,fr24,fr55,fr70,fr7,fr1,fr270,fr93,fr278,fr324,fr105,fr337,fr338,fr339,fr340,fr341],[60,327549120,224063160,438248856,80637652,197062064,163744728,224595228,157384440,14841660,208355940,169528900,106740927,251521128,141995736,21547920,671340,69428481,26230560,91647741]⟩,⟨[fr323,fr8,fr37,fr2,fr24,fr55,fr70,fr7,fr1,fr270,fr282,fr93,fr278,fr324,fr106,fr347,fr348,fr14,fr349,fr341],[20,109183040,74687720,146082952,92566572,30915620,51199120,52461480,4947220,29133154,40318826,29630416,37107162,83840376,23665956,30549247,7182640,223780,8743520,30549247]⟩,⟨[fr323,fr8,fr37,fr2,fr3,fr24,fr55,fr70,fr7,fr1,fr270,fr93,fr278,fr324,fr105,fr337,fr338,fr353,fr354,fr341],[60,327549120,224063160,438248856,80637652,197062064,163744728,224595228,157384440,14841660,208355940,169528900,203959005,251521128,141995736,21547920,671340,69428481,26230560,91647741]⟩,⟨[fr323,fr37,fr2,fr24,fr55,fr70,fr7,fr1,fr270,fr9,fr93,fr118,fr333,fr278,fr105,fr337,fr338,fr362,fr363,fr341],[3,5547371,19650128,5966884,7056079,10098604,7869222,742083,10417797,7134028,8969192,5655787,16377456,21565038,4837472,1077396,33567,22166568,1311528,3734019]⟩,⟨[fr447,fr8,fr37,fr2,fr3,fr24,fr55,fr70,fr7,fr1,fr270,fr93,fr278,fr324,fr105,fr315,fr337,fr339,fr340,fr341],[5,25442570,18587070,36887676,6592492,16428649,13351253,18651223,12311500,1235990,17632655,14206075,8942642,21117978,11983501,412855,2033660,5625021,2051900,7658681]⟩,⟨[fr447,fr8,fr37,fr2,fr3,fr24,fr55,fr70,fr7,fr1,fr270,fr93,fr278,fr324,fr105,fr347,fr348,fr14,fr349,fr341],[5,25442570,18587070,36887676,6592492,16428649,13351253,18651223,12311500,1235990,17632655,14206075,9867936,21117978,11983501,7658681,2033660,412855,2051900,7658681]⟩,⟨[fr447,fr8,fr37,fr2,fr3,fr24,fr55,fr70,fr7,fr1,fr270,fr93,fr278,fr324,fr105,fr353,fr348,fr448,fr354,fr341],[5,25442570,18587070,36887676,6592492,16428649,13351253,18651223,12311500,1235990,17632655,14206075,16985410,21117978,11983501,7658681,2033660,412855,2051900,7658681]⟩,⟨[fr447,fr37,fr2,fr24,fr55,fr70,fr7,fr1,fr270,fr9,fr93,fr118,fr333,fr278,fr105,fr337,fr338,fr362,fr363,fr341],[3,6718778,20359220,7605835,7124059,10304041,7386900,741594,10579593,3207292,8114921,4433464,15265542,23326620,5416715,1220196,247713,22616172,1231140,3930189]⟩]
private theorem frk17:FQ.allOk 19 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr89,fr1,fr37,fr2,fr3,fr24,fr5,fr6,fr7,fr8,fr93,fr10,fr17,fr91,fr105,fr106,fr107,fr108,fr109,fr110,fr111],[12,160483200,1493372112,244144476,403803380,314905360,17869464,179496048,7831740,78593880,153146900,18000000,131167875,343600656,(-820874820),512663820,41862600,64576380,10574085,15421668,117013065]⟩,⟨[fr89,fr1,fr37,fr2,fr90,fr5,fr6,fr7,fr41,fr30,fr10,fr17,fr91,fr105,fr106,fr107,fr108,fr109,fr110,fr112],[6,80241600,746686056,1634948,35580130,8934732,89748024,3915870,39296940,151126470,9000000,241103535,483835168,(-410437410),178323200,20931300,32288190,141802285,7710834,195021775]⟩,⟨[fr89,fr1,fr37,fr2,fr3,fr24,fr5,fr6,fr7,fr8,fr93,fr10,fr17,fr91,fr105,fr106,fr108,fr113,fr114,fr115,fr111],[12,160483200,1493372112,244144476,403803380,314905360,17869464,179496048,7831740,78593880,153146900,18000000,193299726,343600656,(-820874820),512663820,64576380,52436685,41862600,15421668,117013065]⟩,⟨[fr89,fr1,fr37,fr2,fr90,fr5,fr6,fr7,fr41,fr30,fr10,fr17,fr91,fr105,fr106,fr113,fr114,fr15,fr115,fr112],[6,80241600,746686056,1634948,35580130,8934732,89748024,3915870,39296940,151126470,9000000,135654218,483835168,(-410437410),178323200,195021775,20931300,32288190,7710834,195021775]⟩,⟨[fr89,fr1,fr37,fr2,fr3,fr24,fr5,fr6,fr7,fr8,fr93,fr10,fr17,fr91,fr105,fr106,fr107,fr108,fr116,fr117,fr111],[12,160483200,1493372112,244144476,403803380,314905360,17869464,179496048,7831740,78593880,153146900,18000000,248814717,343600656,(-820874820),512663820,41862600,64576380,10574085,15421668,117013065]⟩,⟨[fr89,fr1,fr37,fr2,fr90,fr5,fr6,fr7,fr41,fr30,fr10,fr17,fr91,fr105,fr106,fr107,fr108,fr116,fr117,fr112],[6,80241600,746686056,1634948,35580130,8934732,89748024,3915870,39296940,151126470,9000000,26896471,483835168,(-410437410),178323200,20931300,32288190,141802285,7710834,195021775]⟩,⟨[fr89,fr37,fr2,fr3,fr24,fr5,fr6,fr7,fr8,fr93,fr10,fr99,fr17,fr105,fr106,fr64,fr107,fr108,fr129,fr130,fr111],[12,1493372112,244144476,403803380,314905360,17869464,179496048,7831740,78593880,153146900,18000000,160483200,635251731,(-820874820),512663820,20269251,41862600,44307129,504083856,15421668,117013065]⟩,⟨[fr89,fr37,fr2,fr90,fr5,fr6,fr7,fr41,fr30,fr10,fr99,fr17,fr105,fr106,fr107,fr108,fr129,fr130,fr112,fr131],[6,746686056,1634948,35580130,8934732,89748024,3915870,39296940,151126470,9000000,80241600,46896601,(-410437410),178323200,20931300,32288190,58554300,7710834,195021775,126380617]⟩,⟨[fr89,fr37,fr2,fr5,fr6,fr7,fr8,fr46,fr118,fr10,fr17,fr105,fr106,fr135,fr108,fr129,fr130,fr136,fr137,fr138],[3,224997903,63189009,4467366,44874012,1957935,19648470,33484950,114860175,4500000,10844442,(-205218705),89161600,46676650,16144095,29277150,3855417,10465650,23854929,(-40120800)]⟩,⟨[fr89,fr3,fr55,fr70,fr6,fr7,fr8,fr9,fr118,fr10,fr99,fr17,fr105,fr108,fr130,fr112,fr136,fr139,fr76,fr59],[1,270257048,103575115,105064237,14958004,652645,6549490,86160951,124447676,1500000,13373600,264,(-84308872),5381365,1285139,7951643,3488550,(-9759050),226031111,305543223]⟩,⟨[fr89,fr37,fr55,fr70,fr6,fr7,fr8,fr46,fr10,fr99,fr17,fr105,fr108,fr130,fr136,fr137,fr139,fr66,fr67,fr123],[3,178321253,84694234,89161600,44874012,1957935,19648470,195021775,4500000,40120800,792,(-26895505),16144095,3855417,10465650,23854929,(-29277150),93353300,114860175,182516550]⟩,⟨[fr89,fr37,fr5,fr6,fr7,fr80,fr31,fr99,fr17,fr105,fr108,fr130,fr136,fr137,fr139,fr66,fr76,fr81,fr124,fr82,fr125],[1,124447676,1489122,14958004,652645,113224603,1500000,13373600,264,20755365,5381365,1285139,3488550,7951643,(-9759050),149999900,24063003,74937878,6549490,1500000,35286725]⟩,⟨[fr89,fr37,fr2,fr5,fr6,fr7,fr8,fr41,fr118,fr10,fr99,fr17,fr105,fr108,fr130,fr136,fr137,fr139,fr66,fr77],[1,89160951,113224603,1489122,14958004,652645,5049490,1500000,35286725,1500000,13373600,264,20755365,5381365,1285139,3488550,7951643,(-9759050),149999900,89161600]⟩,⟨[fr89,fr37,fr2,fr55,fr70,fr6,fr7,fr8,fr10,fr99,fr17,fr105,fr108,fr130,fr136,fr137,fr139,fr85,fr67,fr128],[3,178321253,182516550,84694234,89161600,44874012,1957935,19648470,4500000,40120800,792,(-26895505),16144095,3855417,10465650,23854929,(-29277150),93353300,114860175,195021775]⟩,⟨[fr89,fr37,fr2,fr5,fr6,fr7,fr8,fr9,fr118,fr10,fr99,fr17,fr105,fr106,fr135,fr108,fr130,fr136,fr137,fr140],[3,224997903,29704059,4467366,44874012,1957935,19648470,33484950,148345125,4500000,10843650,58555092,(-205218705),89161600,46676650,16144095,3855417,10465650,23854929,29277150]⟩]
private theorem frk18:FQ.allOk 20 frc18=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem freshA64_0_64 {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨150000450,148511328,-149999900,68406235,56042090,-124447726,-20755365,1500000,13373600,50,652645,3549490,-49375322,14958004,3488550,5381365,1285139⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un yn ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.pay.pos h.pay.pole.1 un yn hmin ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor yn hmin ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ay rb hmin ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un yn hmin ezr erz hz.hw z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ay hmin ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 un yn hmin ezr erz z0x0 z0x1 d0x2 d0x3
   ·rcases step53 p (219) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut ay hmin ez ezr erz z0x0 z0x1 d0x3 d1x0
    ·rcases splitMultiple53 h.hd (by decide) (4) with d2x0|d2x0
     ·rcases step53 e (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit ut yn hmin ezr erz z0x0 z0x1 d0x0 d0x3 d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz re ut ay hmin ez erz z0x0 z0x1 d0x0 d0x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz re ut ay erz z0x0 z0x1 d0x0 d1x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ay ezr erz z0x0 z0x1 d0x3 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ay hmin ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.pay.pole.1 un yn rb hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un yn rb hmin ezr erz z0x0 z0x1
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.hv.1 ez kwz d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d2x0 d3x0 d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 14 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos yn hmin kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ay hmin ez az z0x0 z0x1 z0x2 d2x0 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 16 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 yn hmin kwz z0x0 z0x1 z0x2 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 18 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d4x0 d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 19 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin ez z0x0 z0x1 z0x2 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d4x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x1 d3x0
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk ay hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x2 d3x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk ay hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x2 d4x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 27 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 yn hmin kz kwz z0x0 z0x1 z0x2 d1x0 d1x5 ve
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk yn hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk yn hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk yn hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av yn hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv yn hmin hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av yn hmin hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv yn hmin hg z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 5 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av yn cm hmin ef her z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv yn cm hmin ef gr hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av yn hmin hg hk hs lmu xmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv yn hmin hg hk hs lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av yn hmin hg hk hs xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv yn hmin hg hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av yn hmin hg hk hs lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv yn hmin hg hk hs lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 7 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue yn hmin hk g0x0 wax0 wax1 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 8 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re yn hmin hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 9 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pos uk ay hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d2x1 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos re ut ue yn hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hmin hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 6 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av yn cm hmin hk hs hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 7 ζ h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv yn cm hmin hk hs lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hmin g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 8 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 re ue yn hmin hk hs rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (0) with d4x0|d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 9 ζ h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue yn cm hmin hk xmu y d0x0 d1x0 d2x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 10 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re yn cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 11 ζ h.q.he.2 h.bi h.cz h.pay.pos uk ay cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d4x0 d5x0 d5x1 d5x2 d5x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 12 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ue yn cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk18 14 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue yn cm hmin hk hs rv xmu y d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut av yn hmin hg la high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut av yn hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut av yn hmin hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitMultiple53 hkpe (by decide) (10) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 0 h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so hmin hg ie high.eq wax0 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 yn hmin hg la high.eq wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin hg high.eq wax0 d1x0 d2x2
     ·rcases splitMultiple53 hwke (by decide) (65) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 i (0) with d4x0|d4x0
        ·rcases splitMultiple53 hkpe (by decide) (11) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 17 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 yn hg la high.eq wax0 wax1 wax2 d1x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hg la high.eq wax0 wax1 wax2 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ay hg high.eq wax0 wax1 wax2 d1x0 d3x1 d3x2
      ·rcases splitMultiple53 hkpe (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 21 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos un ut av yn hg ie la high.eq wax0 wax1 wax2 d2x0 d3x0
       ·rcases splitMultiple53 hrp (by decide) (-12) with d4x0|d4x0
        ·rcases splitMultiple53 htri (by decide) (2) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d4x0 d5x0
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hg la high.eq wax0 wax1 wax2 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ay hg high.eq wax0 wax1 wax2 d4x0 d6x1 d6x2
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 i (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hg la high.eq wax0 wax1 wax2 d3x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay hg high.eq wax0 wax1 wax2 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ay hg high.eq wax0 wax1 wax2 d2x0 d5x1 d5x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.floor av yn hmin lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x4
    ·rcases splitMultiple53 hrp (by decide) (-12) with d1x0|d1x0
     ·rcases splitMultiple53 hkpe (by decide) (14) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 wax0 d0x1 d1x0 d2x0
      ·rcases splitMultiple53 hgap (by decide) (12) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 28 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d2x0 d3x0 d4x0 d5x0
         ·rcases step53 b (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 29 ζ h.q.hc h.q.hX h.q.ha h.cz ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 30 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d2x0 d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x0 d4x0 d4x1 d4x5
       ·rcases splitMultiple53 hwke (by decide) (79) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.he.2 h.q.ha high.eq g0x0 wax0 d0x1 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 g0x0 wax0 d1x0 d4x0 d5x0
         ·rcases step53 p (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 0 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d5x0 d6x0
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases splitMultiple53 hgre (by decide) (1) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 1 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d5x0 d7x0 d8x0
            ·rcases splitMultiple53 h.hd (by decide) (5) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ay high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d7x0 d7x1 d7x5
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 5 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut yn hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d2x0 d3x0
       ·rcases step53 p (194) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 6 ζ h.q.hc h.q.hX h.bi h.cz ut yn hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 7 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut yn hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ay hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
      ·rcases step53 k (53) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 3 h.q.he.2 hmin lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
       ·rcases splitMultiple53 hwke (by decide) (69) with d4x0|d4x0
        ·rcases step53 p (194) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 3 h.q.he.2 hmin hg high.eq wax0 d0x2 d0x3 d1x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut yn hg high.eq wax0 wax1 wax2 d0x0 d1x0 d3x0 d4x0 d5x0
        ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut ay high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 hkpe (by decide) (17) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 4 h.q.hi h.q.ha lm high.eq g0x0 wax0 d0x1 d1x0 d5x0 d6x0
          ·rcases splitGap53 h.q.hp (by decide) (27) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut ay lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d6x0 d7x0
           ·rcases splitMultiple53 hgap (by decide) (14) with d8x0|d8x0
            ·rcases h.highCash64 high with ⟨d9x0,d9x1⟩|d9x0|⟨d9x0,d9x1,d9x2,d9x3⟩|⟨d9x0,d9x1,d9x2,d9x3⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 12 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 13 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut ay high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d7x0 d9x1 d9x2 d9x3
             ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut ay lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d7x0 d9x1 d9x3
            ·rcases splitMultiple53 h.hd (by decide) (5) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 high.eq g0x0 d7x0 d8x0 d9x0
             ·rcases splitMultiple53 hgap (by decide) (16) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut ay lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d9x0 d10x0
              ·rcases splitMultiple53 hkpe (by decide) (21) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 5 h.q.ha lm high.eq g0x0 wax0 d0x1 d1x0 d2x0 d10x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d11x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 17 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz ut ay hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 18 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut ay hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.floor ut uv av ay hmin lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.floor ut uv av ay hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 21 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ut av yn ay hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 22 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ut av yn ay cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 23 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ut av yn ay hmin lm la high.eq high.w2 g0x0 g0x1 y
theorem freshA64_1_64 {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨18533909,17519734,-16454536,5119912,8476445,-13595756,0,0,5459152,9861370,247361,3472599,-8027680,2623074,359132,11189,437176⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 0 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue hmin ezr erz kz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor re av hmin ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb hmin ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut hmin erz z0x0 z0x1 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un hmin ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 re ut ue hmin erz z0x0 z0x1 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut hmin erz hz.hw z0x0 z0x1 d0x0 d0x3 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases step53 p (219) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 7 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut hmin ez z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut hmin z0x0 z0x1 d0x0 d0x3 d1x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 6 h.q.he.1 h.q.hv.2 hmin z0x0 d0x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases splitMultiple53 h.hd (by decide) (4) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d0x3 d2x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue hmin ezr z0x0 z0x1 d0x3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un hmin ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi ut rb hmin ez ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut rb hmin ez ezr erz z0x0 z0x1
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.hv.1 ez kwz d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 hmin kwz z0x0 z0x1 z0x2 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 30 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ay hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin ez z0x0 z0x1 z0x2 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk hmin z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x2 d3x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d1x0 d1x5 ve d2x0 d2x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut uk hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hmin hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 20 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hmin ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 1 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm hmin ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk lmu xmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hmin hg hk lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 25 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hmin hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hmin hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hmin hg hk lmu xmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 21 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re ut ur hmin hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 27 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hmin hk lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hmin hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hmin g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hmin hk rv xmu g0x0 y d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 7 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hmin hk rv xmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 8 ζ h.q.hi h.b0 h.so h.cz h.pay.pos re ut ue cm hmin hk rv xmu y d0x0 d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 9 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 13 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av hmin ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hkpe (by decide) (13) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.he.1 h.q.ha hmin high.eq g0x0 wax0 d0x1 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d3x0|d3x0
       ·rcases splitMultiple53 hgre (by decide) (0) with d4x0|d4x0
        ·rcases splitMultiple53 hwke (by decide) (71) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 14 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 hg high.eq wax0 d3x0 d4x0 d5x0
        ·rcases splitMultiple53 hwke (by decide) (70) with d5x0|d5x0
         ·rcases splitMultiple53 h.hd (by decide) (4) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm wax0 d5x0 d6x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 h.q.ha d0x1 d4x0 d6x0
          ·rcases splitMultiple53 hgap (by decide) (11) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 hg high.eq wax0 d4x0 d5x0 d7x0
           ·rcases splitMultiple53 hkpe (by decide) (14) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.he.2 h.q.ha high.eq g0x0 wax0 d0x1 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 6 h.q.he.2 hg high.eq wax0 d3x0 d7x0 d8x0
       ·rcases splitMultiple53 hgap (by decide) (11) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 16 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 high.eq g0x0 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 hkpe (by decide) (16) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 7 h.q.he.1 h.q.ha high.eq g0x0 wax0 d0x1 d5x0 d6x0
          ·rcases splitMultiple53 hgap (by decide) (13) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 17 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d5x0 d7x0
           ·rcases splitMultiple53 hkpe (by decide) (17) with d8x0|d8x0
            ·rcases step53 p (213) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d5x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 18 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d7x0 d8x0 d9x0
            ·rcases splitMultiple53 hrp (by decide) (-15) with d9x0|d9x0
             ·rcases splitMultiple53 hwke (by decide) (97) with d10x0|d10x0
              ·rcases splitMultiple53 h4 (by decide) (33) with d11x0|d11x0
               ·rcases step53 e (0) with d12x0|d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 8 h.q.ha high.eq g0x0 wax0 d0x1 d9x0 d11x0 d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 19 ζ h.q.hc h.q.hX h.q.hv.2 h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d9x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 8 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm wax0 d10x0 d11x0
              ·rcases splitMultiple53 h.hd (by decide) (5) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 g0x0 wax0 d9x0 d10x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 20 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 21 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d8x0 d9x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
      ·rcases step53 k (53) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 3 h.q.he.2 hmin lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
       ·rcases splitMultiple53 hwke (by decide) (69) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 24 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 hkpe (by decide) (17) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 4 h.q.hi h.q.ha lm high.eq g0x0 wax0 d0x1 d1x0 d5x0 d6x0
          ·rcases splitGap53 h.q.hp (by decide) (27) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d6x0 d7x0
           ·rcases splitMultiple53 hgap (by decide) (14) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d7x0 d8x0
            ·rcases splitMultiple53 h.hd (by decide) (5) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 high.eq g0x0 d7x0 d8x0 d9x0
             ·rcases splitMultiple53 hgap (by decide) (16) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d10x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 29 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 29 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
theorem freshA64_2_64 {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨18568269,17508275,-16443695,5063789,8523645,-7329507,0,0,5088514,3612093,247198,3526531,-8030294,2462300,406732,82571,410380⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk8 1 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ue ezr z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 11 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur ue hmin ezr z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av hmin ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit h.pay.pole.1 un uv rb hmin ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz hz.hw z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un hmin ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz ut hmin erz az z0x0 z0x1 d0x0 d0x2 d0x3
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut hmin erz z0x0 z0x1 d0x0 d0x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d2x0
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases step53 p (219) with d4x0|d4x0
       ·rcases step53 a (3) with d5x0|d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 28 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut hmin z0x0 z0x1 d0x0 d0x3 d1x0 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 9 h.q.hv.1 h.limit hmin ez z0x0 d0x3 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut hmin z0x0 z0x1 d0x0 d0x3 d1x0 d2x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit ut hmin z0x0 z0x1 d0x0 d0x3 d1x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz re ut erz z0x0 z0x1 d0x0 d1x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d0x3 d1x0 d3x0 d5x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·rcases step53 k (17) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit ut hmin z0x0 z0x1 d0x0 d0x3 d1x0 d4x0 d5x0
        ·rcases splitMultiple53 h.hd (by decide) (4) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut z0x0 z0x1 d0x0 d0x3 d1x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit ut z0x0 z0x1 d0x0 d0x3 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit re ut z0x0 z0x1 d0x0 d0x3 d1x0 d2x0 d3x0 d4x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb hmin z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv hmin ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi ut rb hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 ut rb hmin ez ezr erz hz.hw z0x0 z0x1
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.hv.1 ez kwz d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 15 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uk hmin kwz z0x0 z0x1 z0x2 d0x0 d1x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 16 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin z0x0 z0x1 z0x2 d0x0 d0x5 ve d1x0 d1x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 19 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut uk hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hmin hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hmin hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 8 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hmin ie gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 5 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm hmin ie gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 28 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk hX lmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk lmu xmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 9 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re ut ur hmin hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 31 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hmin hk lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hmin hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hmin g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 10 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hmin hk rv xmu g0x0 y d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 11 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hmin hk rv xmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 12 ζ h.q.hi h.b0 h.so h.cz h.pay.pos re ut ue cm hmin hk rv xmu y d0x0 d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 13 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 15 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 17 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av hmin ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hkpe (by decide) (13) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.he.1 h.q.ha hmin high.eq g0x0 wax0 d0x1 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d3x0|d3x0
       ·rcases splitMultiple53 hgre (by decide) (0) with d4x0|d4x0
        ·rcases splitMultiple53 hwke (by decide) (71) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 18 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 hg high.eq wax0 d3x0 d4x0 d5x0
        ·rcases splitMultiple53 hwke (by decide) (70) with d5x0|d5x0
         ·rcases splitMultiple53 h.hd (by decide) (4) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm wax0 d5x0 d6x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 h.q.ha d0x1 d4x0 d6x0
          ·rcases splitMultiple53 hgap (by decide) (11) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 hg high.eq wax0 d4x0 d5x0 d7x0
           ·rcases splitMultiple53 hkpe (by decide) (14) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.he.2 h.q.ha high.eq g0x0 wax0 d0x1 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 6 h.q.he.2 hg high.eq wax0 d3x0 d7x0 d8x0
       ·rcases splitMultiple53 hgap (by decide) (11) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 20 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 high.eq g0x0 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 hrp (by decide) (-14) with d6x0|d6x0
          ·rcases splitMultiple53 hkpe (by decide) (17) with d7x0|d7x0
           ·rcases step53 p (213) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 5 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d5x0 d6x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d6x0 d7x0 d8x0
           ·rcases splitMultiple53 hrp (by decide) (-15) with d8x0|d8x0
            ·rcases splitMultiple53 hwke (by decide) (97) with d9x0|d9x0
             ·rcases splitMultiple53 h4 (by decide) (33) with d10x0|d10x0
              ·rcases step53 e (0) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 8 h.q.ha high.eq g0x0 wax0 d0x1 d8x0 d10x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 22 ζ h.q.hc h.q.hX h.q.hv.2 h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 8 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm wax0 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (5) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 g0x0 wax0 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 23 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 24 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 25 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d5x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with d2x0|d2x0
      ·rcases step53 k (53) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 3 h.q.he.2 hmin lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
       ·rcases splitMultiple53 hwke (by decide) (69) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (4) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 hkpe (by decide) (17) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 4 h.q.hi h.q.ha lm high.eq g0x0 wax0 d0x1 d1x0 d5x0 d6x0
          ·rcases splitGap53 h.q.hp (by decide) (27) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 29 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d6x0 d7x0
           ·rcases splitMultiple53 hgap (by decide) (14) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 30 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d7x0 d8x0
            ·rcases splitMultiple53 h.hd (by decide) (5) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 high.eq g0x0 d7x0 d8x0 d9x0
             ·rcases splitMultiple53 hgap (by decide) (16) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d10x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 1 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 1 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
