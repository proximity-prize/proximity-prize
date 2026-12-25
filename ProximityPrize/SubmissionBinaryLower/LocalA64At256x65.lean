import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18615896 (.sub (.v 0) (.v 1))) (.mul 15706420 (.v 1))) (.mul (-16428668) (.v 2))) (.mul 4985999 (.v 3))) (.mul 8589070 (.sub (.v 4) (.v 5)))) (.mul (-13574469) (.v 6))) (.mul 4640071 (.v 7))) (.mul 246974 (.v 8))) (.mul 3601286 (.v 9))) (.mul 2269730 (.v 10))) (.mul 456859 (.v 11))) (.mul 177168 (.v 12))) (.mul 378288 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr16:FQ.R:=.le (.k 256) (.v 10)
private noncomputable def fr17:FQ.R:=.le (.mul (-6) (.k 256)) (.v 13)
private noncomputable def fr18:FQ.R:=.le (.neg (.k 256)) (.v 11)
private noncomputable def fr19:FQ.R:=.le (.mul (-2) (.k 256)) (.v 12)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr22:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def fr23:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr24:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr25:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def fr26:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 256)
private noncomputable def fr27:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def fr28:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def fr29:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr30:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr31:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr32:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def fr33:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 256)
private noncomputable def fr34:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 15)))
private noncomputable def fr35:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr36:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def fr37:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr39:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 15))))) (.mul 2 (.v 8))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr41:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 15))) (.mul 2 (.v 14))
private noncomputable def fr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr44:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr45:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr46:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr47:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr48:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 15))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr50:FQ.R:=.le (.v 3) (.k 71)
private noncomputable def fr51:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 14))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr52:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr53:FQ.R:=.le (.add (.k 71) (.k 1)) (.v 3)
private noncomputable def fr54:FQ.R:=.le (.v 8) (.k 974)
private noncomputable def fr55:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr56:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr57:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr58:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr59:FQ.R:=.le (.v 15) (.k 2)
private noncomputable def fr60:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 15)
private noncomputable def fr61:FQ.R:=.le (.v 8) (.k 975)
private noncomputable def fr62:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr63:FQ.R:=.le (.add (.k 974) (.k 1)) (.v 8)
private noncomputable def fr64:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def fr65:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def fr66:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr67:FQ.R:=.le (.add (.k 975) (.k 1)) (.v 8)
private noncomputable def fr68:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 15))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def fr69:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def fr70:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def fr72:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.neg (.k 256))
private noncomputable def fr73:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 31))
private noncomputable def fr74:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def fr75:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr76:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr77:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fr78:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr79:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 14)))
private noncomputable def fr80:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr81:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def fr82:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 14))) (.k 1)) (.v 3)
private noncomputable def fr83:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 14))) (.mul 2 (.v 15))
private noncomputable def fr84:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 14))))) (.mul 2 (.v 8))
private noncomputable def fr85:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 14))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def fr86:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr87:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr88:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr89:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def fr90:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr91:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr92:FQ.R:=.le (.v 14) (.neg (.k 1))
private noncomputable def fr93:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr94:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def fr95:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 256))
private noncomputable def fr96:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def fr97:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18615896 (.sub (.v 0) (.v 1))) (.mul 15706420 (.v 1))) (.mul (-16428668) (.v 2))) (.mul 4985999 (.v 3))) (.mul 8589070 (.sub (.v 4) (.v 5)))) (.mul (-13574469) (.v 6))) (.mul 4640071 (.v 7))) (.mul 50 (.v 6))) (.mul 246974 (.v 8))) (.mul 3601286 (.v 9))) (.mul (-8033214) (.v 10))) (.mul 2269730 (.v 11))) (.mul 456859 (.v 12))) (.mul 177168 (.v 13))) (.mul 378288 (.v 14))) (.k 0)
private noncomputable def fr98:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def fr99:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr100:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr101:FQ.R:=.le (.sub (.v 10) (.k 256)) (.v 7)
private noncomputable def fr102:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def fr103:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def fr104:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr105:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 16))
private noncomputable def fr106:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def fr107:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def fr108:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def fr109:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 15))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr111:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def fr112:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 256)
private noncomputable def fr113:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fr114:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fr115:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 256))
private noncomputable def fr116:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def fr117:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr118:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr119:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr120:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def fr121:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def fr122:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fr123:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def fr124:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def fr125:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def fr126:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def fr127:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr128:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def fr129:FQ.R:=.le (.mul 2 (.k 256)) (.v 12)
private noncomputable def fr130:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def fr131:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def fr132:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def fr133:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def fr134:FQ.R:=.le (.mul 7 (.k 256)) (.v 14)
private noncomputable def fr135:FQ.R:=.le (.v 16) (.mul 3 (.k 256))
private noncomputable def fr136:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr137:FQ.R:=.eq (.v 10) (.k 256)
private noncomputable def fr138:FQ.R:=.le (.mul 4 (.k 256)) (.v 12)
private noncomputable def fr139:FQ.R:=.le (.mul 3 (.k 256)) (.v 13)
private noncomputable def fr140:FQ.R:=.le (.mul 15 (.k 256)) (.v 14)
private noncomputable def fr141:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr142:FQ.R:=.le (.mul 3 (.v 15)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr143:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr144:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr145:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr146:FQ.R:=.le (.mul 3 (.v 16)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr147:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 12)
private noncomputable def fr148:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 256))) (.v 13)
private noncomputable def fr149:FQ.R:=.le (.mul 2 (.k 256)) (.v 10)
private noncomputable def fr150:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr151:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 12)
private noncomputable def fr152:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 13)
private noncomputable def fr153:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr154:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 256))
private noncomputable def fr155:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr156:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def fr157:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def fr158:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def fr159:FQ.R:=.eq (.v 10) (.mul 3 (.k 256))
private noncomputable def fr160:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 7))
private noncomputable def fr161:FQ.R:=.le (.mul 4 (.k 256)) (.v 7)
private noncomputable def fr162:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 16)
private noncomputable def fr163:FQ.R:=.eq (.v 16) (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.v 4))
private noncomputable def fr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 0 (.k 256))
private noncomputable def fr165:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 1 (.k 256))
private noncomputable def fr166:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 16)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 2 (.k 256))
private noncomputable def fr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 3 (.k 256))
private noncomputable def fr169:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 4 (.k 256))
private noncomputable def fr170:FQ.R:=.le (.mul 3 (.k 256)) (.v 14)
private noncomputable def fr171:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 5 (.k 256))
private noncomputable def fr172:FQ.R:=.le (.v 4) (.k 179)
private noncomputable def fr173:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr174:FQ.R:=.le (.v 4) (.k 178)
private noncomputable def fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 5 (.k 256))
private noncomputable def fr176:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr177:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def fr178:FQ.R:=.le (.v 15) (.k 333)
private noncomputable def fr179:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 15)
private noncomputable def fr180:FQ.R:=.eq (.v 15) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def fr181:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr182:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 4)
private noncomputable def fr183:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def fr184:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr185:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr186:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr187:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr188:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr189:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 15))
private noncomputable def fr190:FQ.R:=.le (.v 4) (.k 180)
private noncomputable def fr191:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def fr192:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def fr193:FQ.R:=.le (.v 15) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr194:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 256))
private noncomputable def fr195:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def fr196:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def fr197:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 84))
private noncomputable def fr198:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 256))
private noncomputable def fr199:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr200:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 8))
private noncomputable def fr201:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr202:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def fr203:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr204:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def fr205:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def fr206:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr207:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fr208:FQ.R:=.le (.v 8) (.k 834)
private noncomputable def fr209:FQ.R:=.le (.add (.k 834) (.k 1)) (.v 8)
private noncomputable def fr210:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr211:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr212:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr213:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr214:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def fr215:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr216:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr217:FQ.R:=.le (.v 16) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr218:FQ.R:=.eq (.v 10) (.mul 2 (.k 256))
private noncomputable def fr219:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def fr220:FQ.R:=.le (.mul 4 (.k 256)) (.v 10)
private noncomputable def fr221:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1863886124 (.sub (.v 0) (.v 1))) (.mul 1748463145 (.v 1))) (.mul (-2590243897) (.v 2))) (.mul 494809442 (.v 3))) (.mul 862049356 (.sub (.v 4) (.v 5)))) (.mul (-1356851778) (.v 6))) (.mul 15000000020 (.v 7))) (.mul 24685990 (.v 8))) (.mul 363746832 (.v 9))) (.mul 15000010000 (.v 10))) (.mul 43702798 (.v 11))) (.mul 15834226 (.v 12))) (.mul 38993704 (.v 13))) (.k 0)
private noncomputable def fr222:FQ.R:=.le (.v 15) (.add (.v 4) (.v 0))
private noncomputable def fr223:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 32))
private noncomputable def fr224:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr225:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr226:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 15)) (.v 0))
private noncomputable def fr227:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.neg (.k 256))
private noncomputable def fr228:FQ.R:=.le (.v 15) (.neg (.k 1))
private noncomputable def fr229:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def fr230:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1863886124 (.sub (.v 0) (.v 1))) (.mul 1748463145 (.v 1))) (.mul (-2590243897) (.v 2))) (.mul 494809442 (.v 3))) (.mul 862049356 (.sub (.v 4) (.v 5)))) (.mul (-1356851778) (.v 6))) (.mul 15000000020 (.v 7))) (.mul 2095469465 (.v 6))) (.mul 24685990 (.v 8))) (.mul 363746832 (.v 9))) (.mul (-807211427) (.v 10))) (.mul 15000010000 (.v 11))) (.mul 43702798 (.v 12))) (.mul 15834226 (.v 13))) (.mul 38993704 (.v 14))) (.k 0)
private noncomputable def fr231:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 10))) (.v 15)) (.v 4))) (.v 17)
private noncomputable def fr232:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 15)
private noncomputable def fr233:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 3 (.k 256))
private noncomputable def fr234:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 4 (.k 256))
private noncomputable def fr235:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.v 6)) (.v 15))
private noncomputable def fr236:FQ.R:=.le (.v 4) (.k 170)
private noncomputable def fr237:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr238:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def fr239:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fr240:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr241:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr242:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def fr243:FQ.R:=.le (.v 8) (.k 829)
private noncomputable def fr244:FQ.R:=.le (.add (.k 829) (.k 1)) (.v 8)
private noncomputable def fr245:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr246:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr37,fr48],[0,1,1]⟩,⟨[fr0,fr1,fr18,fr19,fr29,fr2,fr3,fr5,fr31,fr27,fr37,fr53,fr63,fr55,fr64],[1,4640071,456859,177168,13574469,15706420,2909476,2269730,4294535,378288,693249,4985999,246974,16428668,8589070]⟩,⟨[fr0,fr48,fr37],[0,1,1]⟩,⟨[fr221,fr37,fr48],[0,1,1]⟩,⟨[fr221,fr1,fr18,fr19,fr29,fr2,fr3,fr5,fr31,fr27,fr37,fr55,fr53,fr63,fr64],[1,15000000020,43702798,15834226,1356851778,1748463145,115422979,15000010000,431024678,38993704,67277846,2590243897,494809442,24685990,862049356]⟩,⟨[fr221,fr48,fr37],[0,1,1]⟩]
private theorem frk0:FQ.allOk 14 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[1,4640071,5359986,2909176,300,2269730,246974,3601286,3228935,5360735,3228635,4985099,(-4985399),456859,177168,378288]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[1,4640071,5359986,2909176,300,246974,3601286,3228935,5360735,3228635,4985099,(-4985399),456859,177168,2269730,378288]⟩,⟨[fr0,fr65,fr66],[0,1,1]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr5,fr30,fr7,fr31,fr24,fr10,fr27,fr53,fr65,fr67],[2,9280142,913718,354336,47118509,5818952,4539460,5734871,4321900,2880672,21440540,5708398,756576,9971998,5734871,493948]⟩,⟨[fr0,fr1,fr18,fr19,fr43,fr20,fr3,fr7,fr31,fr69,fr24,fr10,fr11,fr26,fr16,fr17],[12,55680852,5482308,2126016,83759788,212410228,34913712,5839212,13666716,987896,83752588,43795080,119105748,(-24836957),27236760,4539456]⟩,⟨[fr0,fr1,fr18,fr19,fr43,fr20,fr3,fr5,fr7,fr31,fr69,fr24,fr10,fr11,fr70,fr17],[12,55680852,5482308,2126016,83759788,212410228,34913712,27236760,5839212,13666716,987896,83752588,43795080,119105748,24836957,4539456]⟩,⟨[fr0,fr20,fr24,fr71,fr72,fr73],[0,4,4,4,1,4]⟩,⟨[fr0,fr1,fr18,fr29,fr2,fr3,fr4,fr5,fr6,fr72,fr74,fr27,fr75,fr55,fr76,fr48],[12,55680852,5482308,39880792,148589048,14969716,19943996,27236760,2963688,(-4985999),2126016,4539456,123012836,117368032,103068840,43215432]⟩,⟨[fr0,fr1,fr18,fr43,fr2,fr3,fr5,fr6,fr7,fr72,fr74,fr27,fr75,fr55,fr76,fr77],[4,18560284,1827436,2400,62825680,11637904,9078920,987896,14405144,(-4985999),708672,1513152,54300276,65714672,34356280,19943996]⟩,⟨[fr0,fr1,fr18,fr43,fr2,fr3,fr5,fr6,fr7,fr72,fr74,fr27,fr75,fr55,fr76,fr77],[4,18560284,1827436,2400,62825680,11637904,9078920,987896,14405144,(-4985999),708672,1513152,54300276,65714672,34356280,19943996]⟩,⟨[fr0,fr1,fr18,fr29,fr20,fr45,fr4,fr5,fr6,fr7,fr24,fr72,fr74,fr27,fr76,fr81],[2,9280142,913718,23655523,24936355,7756117,13575069,4539460,493948,7202572,3493415,4294535,354336,756576,17178140,30753209]⟩,⟨[fr0,fr1,fr18,fr2,fr3,fr5,fr6,fr7,fr72,fr74,fr27,fr40,fr56,fr89,fr76,fr90],[2,9280142,913718,31412840,5818952,4539460,493948,7202572,4294535,354336,756576,30753209,32857336,13575069,17178140,27148938]⟩,⟨[fr0,fr1,fr18,fr2,fr3,fr5,fr6,fr91,fr31,fr71,fr72,fr74,fr27,fr75,fr92,fr55],[4,18560284,1827436,62823280,11637904,9078920,987896,5545992,14405144,2400,(-4985399),708672,1513152,54297876,19943996,65714672]⟩,⟨[fr0,fr1,fr18,fr2,fr3,fr5,fr6,fr7,fr93,fr72,fr74,fr27,fr94,fr56,fr76,fr90],[2,9280142,913718,21440842,5818952,4539460,493948,7202572,9971998,4294535,354336,756576,17178140,(-4264800),17178140,27148938]⟩,⟨[fr0,fr1,fr18,fr19,fr29,fr2,fr3,fr4,fr6,fr31,fr86,fr24,fr71,fr72,fr16,fr17],[6,27840426,2741154,1063008,11670814,82564106,10257854,7199002,1481844,21607716,8318988,69776000,58733422,12883605,13618380,2269728]⟩,⟨[fr0,fr1,fr18,fr19,fr29,fr2,fr3,fr4,fr5,fr6,fr31,fr86,fr24,fr71,fr95,fr96],[6,27840426,2741154,1063008,11670814,82564106,10257854,7199002,13618380,1481844,21607716,8318988,69776000,58733422,12883605,2269728]⟩,⟨[fr97,fr29,fr58,fr144],[0,1,1,1]⟩,⟨[fr97,fr149,fr137],[0,1,1]⟩,⟨[fr97,fr29,fr58,fr144],[0,1,1,1]⟩,⟨[fr97,fr29,fr182,fr183],[0,1,1,1]⟩,⟨[fr221,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[2,30000000040,2383840727,230838938,7020,30000020000,49371980,727493664,1600639053,123473699,1600632033,989597824,(-989604844),87405596,31668452,77987408]⟩,⟨[fr221,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[2,30000000040,2383840727,230838938,7020,49371980,727493664,1600639053,123473699,1600632033,989597824,(-989604844),87405596,31668452,30000020000,77987408]⟩,⟨[fr221,fr1,fr18,fr19,fr29,fr2,fr3,fr5,fr30,fr31,fr27,fr37,fr55,fr53,fr65,fr67],[1,15000000020,43702798,15834226,1356851778,1317438467,115422979,15000010000,431024678,431024678,38993704,67277846,2590243897,494809442,431024678,24685990]⟩,⟨[fr221,fr1,fr18,fr19,fr43,fr20,fr44,fr3,fr7,fr31,fr69,fr10,fr11,fr26,fr16,fr17],[6,90000000120,262216788,95005356,42120,3833895676,3093053482,692537874,325150860,672402612,49371980,2209977336,5931175452,(-1235933963),90000060000,233962224]⟩,⟨[fr221,fr1,fr18,fr19,fr43,fr20,fr44,fr3,fr5,fr7,fr31,fr69,fr10,fr11,fr70,fr17],[6,90000000120,262216788,95005356,42120,3833895676,3093053482,692537874,90000060000,325150860,672402612,49371980,2209977336,5931175452,1235933963,233962224]⟩,⟨[fr221,fr20,fr24,fr71,fr72,fr73],[0,4,4,4,1,4]⟩,⟨[fr221,fr1,fr18,fr29,fr2,fr45,fr4,fr5,fr6,fr72,fr74,fr27,fr75,fr55,fr76,fr48],[6,90000000120,262216788,1979195648,8214460092,297081010,989618884,90000060000,148115940,(-247404721),95005356,233962224,6161915020,11582987846,5172296136,2182480992]⟩,⟨[fr221,fr1,fr18,fr43,fr2,fr3,fr5,fr6,fr7,fr72,fr74,fr27,fr75,fr55,fr76,fr77],[2,30000000040,87405596,14040,3496926290,230845958,30000020000,49371980,727493664,(-247404721),31668452,77987408,2713717596,5180487794,1724098712,989618884]⟩,⟨[fr221,fr1,fr18,fr43,fr2,fr3,fr5,fr6,fr7,fr72,fr74,fr27,fr75,fr55,fr76,fr77],[2,30000000040,87405596,14040,3496926290,230845958,30000020000,49371980,727493664,(-247404721),31668452,77987408,2713717596,5180487794,1724098712,989618884]⟩,⟨[fr221,fr1,fr18,fr29,fr20,fr45,fr4,fr5,fr6,fr7,fr24,fr72,fr74,fr27,fr76,fr81],[1,15000000020,43702798,1185449705,294875772,563006420,678429399,15000010000,24685990,363746832,171402073,215512339,15834226,38993704,862049356,1540478755]⟩,⟨[fr221,fr1,fr18,fr2,fr3,fr5,fr6,fr7,fr72,fr74,fr27,fr40,fr56,fr89,fr76,fr90],[1,15000000020,43702798,1748463145,115422979,15000010000,24685990,363746832,215512339,15834226,38993704,1540478755,2590243897,678429399,862049356,1356851778]⟩,⟨[fr221,fr29,fr20,fr72,fr94,fr73],[0,4,4,1,4,4]⟩,⟨[fr221,fr1,fr18,fr2,fr3,fr5,fr6,fr31,fr71,fr72,fr74,fr27,fr92,fr37,fr75,fr55],[2,30000000040,87405596,3496912250,230845958,30000020000,49371980,862049356,14040,(-247401211),31668452,77987408,989618884,134555692,2713703556,5180487794]⟩,⟨[fr221,fr72,fr94,fr56,fr90,fr223],[0,1,4,(-4),4,4]⟩,⟨[fr221,fr1,fr18,fr43,fr2,fr3,fr5,fr6,fr7,fr72,fr74,fr27,fr92,fr56,fr76,fr224],[2,30000000040,87405596,14040,3496926290,230845958,30000020000,49371980,727493664,(-247404721),31668452,77987408,989618884,5180487794,1724098712,2713717596]⟩,⟨[fr221,fr1,fr18,fr19,fr2,fr44,fr3,fr6,fr31,fr100,fr24,fr93,fr71,fr72,fr16,fr17],[1,15000000020,43702798,15834226,1857673668,109217543,115422979,24685990,363746832,134555692,1356851778,494809442,862049356,215512339,15000010000,38993704]⟩]
private theorem frk1:FQ.allOk 15 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr221,fr1,fr18,fr19,fr2,fr44,fr3,fr5,fr6,fr31,fr100,fr24,fr93,fr71,fr95,fr96],[1,15000000020,43702798,15834226,1857673668,109217543,115422979,15000010000,24685990,363746832,134555692,1356851778,494809442,862049356,215512339,38993704]⟩,⟨[fr230,fr37,fr48],[0,1,1]⟩]
private theorem frk2:FQ.allOk 15 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr0,fr1,fr18,fr19,fr20,fr21,fr3,fr5,fr22,fr23,fr24,fr10,fr11,fr25,fr26,fr27,fr28],[36,167042556,16446924,6378048,229404048,96362740,104741136,81710280,1688492,37701352,118824320,62038372,270116840,361795348,(-120276695),13618368,7202572]⟩,⟨[fr0,fr1,fr18,fr19,fr29,fr2,fr3,fr5,fr30,fr7,fr31,fr32,fr24,fr10,fr33,fr27,fr34],[6,27840426,2741154,1063008,4772346,12900634,17456856,13618380,59552874,2919606,6833358,493948,54776928,21897540,(-27306697),2269728,59552874]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr3,fr5,fr30,fr35,fr31,fr36,fr33,fr27,fr37,fr38],[4,18560284,1827436,708672,7317428,23568120,12351100,11637904,9078920,4939480,2247260,17178140,49580876,(-9925479),1513152,2772996,493948]⟩,⟨[fr0,fr1,fr18,fr19,fr29,fr2,fr20,fr3,fr5,fr30,fr7,fr8,fr10,fr36,fr33,fr27,fr39],[4,18560284,1827436,708672,7406820,17196388,23127960,11637904,9078920,14818440,14405144,34356280,34356280,10065036,(-9925479),1513152,493948]⟩,⟨[fr0,fr1,fr18,fr19,fr20,fr40,fr3,fr5,fr7,fr35,fr31,fr9,fr36,fr33,fr27,fr41,fr42],[4,18560284,1827436,708672,3819800,4800,11637904,9078920,883318,9748272,13521826,7312628,34767236,(-9925479),1513152,7406820,493948]⟩,⟨[fr0,fr43,fr20,fr44,fr45,fr4,fr46,fr25,fr26,fr47],[0,1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr0,fr1,fr18,fr19,fr29,fr2,fr3,fr5,fr30,fr7,fr8,fr24,fr10,fr33,fr27,fr49,fr50],[1,4640071,456859,177168,2647696,4831014,2909476,2269730,9878960,3601286,3649590,4190008,6119330,(-3087175),378288,123487,2423221]⟩,⟨[fr0,fr1,fr18,fr19,fr29,fr3,fr5,fr31,fr24,fr26,fr27,fr37,fr51,fr52,fr53,fr54,fr55],[54,250563834,24670386,9567072,113295943,157111704,122565420,231904890,538129218,4294535,20427552,37435446,2576721,13742512,939191406,33044382,349018854]⟩,⟨[fr0,fr43,fr44,fr26,fr51,fr52,fr54,fr56,fr57,fr58],[0,10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr3,fr5,fr7,fr8,fr10,fr26,fr27,fr51,fr52,fr53,fr59],[545,2528838695,248988155,96556560,4958168510,5298745160,1585664420,1237002850,1962700870,9571326070,7126184610,(-584292015),206166960,28539767,25840432,2555409355,1895574880]⟩,⟨[fr0,fr1,fr18,fr19,fr3,fr5,fr31,fr24,fr26,fr27,fr37,fr52,fr53,fr60,fr61,fr55,fr62],[98,454726958,44772182,17362464,285128648,222433540,420864430,1183893517,146404445,37072224,67938402,29280889,2245481242,439213335,63639215,426115947,915124480]⟩,⟨[fr0,fr1,fr18,fr19,fr29,fr2,fr3,fr5,fr30,fr7,fr8,fr24,fr10,fr36,fr33,fr27,fr68],[4,18560284,1827436,708672,10776860,23705308,11637904,9078920,34576360,14405144,14598360,16387880,24477320,186076,(-9925479),1513152,493948]⟩,⟨[fr0,fr1,fr18,fr29,fr2,fr3,fr4,fr5,fr7,fr22,fr72,fr74,fr27,fr55,fr76,fr82,fr83],[4,18560284,1827436,53309980,11660336,1367620,10270284,9078920,14405144,987896,19251763,708672,1513152,24633536,34356280,84313648,42650772]⟩,⟨[fr0,fr1,fr18,fr29,fr2,fr3,fr4,fr5,fr7,fr72,fr74,fr27,fr55,fr76,fr82,fr83,fr84],[4,18560284,1827436,51828136,25490880,3343412,8294492,9078920,14405144,19251763,708672,1513152,32536704,34356280,100119984,42650772,493948]⟩,⟨[fr0,fr1,fr18,fr29,fr2,fr3,fr4,fr5,fr7,fr22,fr72,fr74,fr27,fr55,fr76,fr82,fr83],[4,18560284,1827436,53309980,11660336,1367620,10270284,9078920,14405144,987896,19251763,708672,1513152,24633536,34356280,84313648,42650772]⟩,⟨[fr0,fr1,fr18,fr29,fr2,fr3,fr4,fr5,fr7,fr72,fr74,fr27,fr55,fr76,fr82,fr83,fr51],[12,55680852,5482308,155484408,66593680,5090756,29822956,27236760,43215432,66399379,2126016,4539456,77852192,103068840,325057352,103254916,1481844]⟩,⟨[fr0,fr1,fr18,fr29,fr2,fr3,fr4,fr5,fr7,fr72,fr74,fr27,fr55,fr76,fr82,fr83,fr85],[12,55680852,5482308,155484408,56714720,151276,34762436,27236760,43215432,67634249,2126016,4539456,58094272,103068840,320117872,108194396,1481844]⟩,⟨[fr0,fr1,fr18,fr29,fr3,fr5,fr6,fr86,fr24,fr72,fr74,fr27,fr40,fr55,fr87,fr88,fr28],[18,83521278,8223462,120646890,52370568,40855140,844246,388402682,105687122,38650815,3189024,6809184,82577540,190028902,269812282,18006430,3601286]⟩,⟨[fr97,fr74,fr98,fr29,fr2,fr99,fr3,fr13,fr6,fr7,fr8,fr100,fr101,fr16,fr102,fr103],[1,456859,177168,13574419,2131351,4985999,2909476,2269730,246974,3601286,7839598,16428668,4640071,13784997,378288,8589070]⟩,⟨[fr97,fr74,fr98,fr29,fr2,fr3,fr109,fr13,fr6,fr7,fr8,fr100,fr101,fr16,fr110,fr111,fr103],[12,5482308,2126016,162893028,25576212,14969716,19943996,27236760,2963688,43215432,14299192,117368032,55680852,205307956,4985999,4539456,123012836]⟩,⟨[fr97,fr98,fr29,fr2,fr3,fr109,fr13,fr6,fr7,fr8,fr100,fr101,fr113,fr114,fr115,fr14,fr111],[12,2126016,80597908,148589048,14969716,19943996,27236760,2963688,43215432,14299192,117368032,55680852,40717716,82295120,(-4985999),5482308,4539456]⟩,⟨[fr97,fr1,fr2,fr3,fr13,fr6,fr35,fr31,fr136,fr9,fr125,fr137,fr138,fr139,fr140,fr55,fr141],[1,4640071,14320572,2909476,2269730,246974,12189221,3601286,650,1385198,(-4985999),8033214,456859,177168,378288,16428668,4985999]⟩,⟨[fr97,fr1,fr29,fr20,fr109,fr13,fr6,fr35,fr31,fr86,fr125,fr142,fr137,fr138,fr139,fr140,fr143],[3,13920213,38616340,19631588,8728428,6809190,740922,2106917,10803858,4159494,6658353,8500970,24099642,1370577,531504,1134864,40889691]⟩,⟨[fr97,fr1,fr29,fr2,fr3,fr109,fr13,fr6,fr7,fr125,fr137,fr138,fr139,fr140,fr56,fr76,fr145],[3,13920213,9970048,37147262,3742429,4985999,6809190,740922,10803858,(-4985999),24099642,1370577,531504,1134864,29342008,25767210,30753209]⟩,⟨[fr97,fr1,fr74,fr29,fr44,fr3,fr13,fr6,fr7,fr137,fr175,fr15,fr123,fr176,fr177,fr76,fr178],[4,18560284,1827436,54297676,65714672,11637904,9078920,987896,14405144,32132856,(-4985999),708672,1513152,128540352,54300276,34356280,19943996]⟩,⟨[fr97,fr20,fr44,fr45,fr109,fr175,fr172,fr179],[0,14,6,2,2,1,4,6]⟩,⟨[fr97,fr1,fr74,fr29,fr2,fr3,fr109,fr13,fr6,fr137,fr175,fr15,fr123,fr182,fr55,fr76,fr48],[12,55680852,5482308,162893028,148589048,14969716,19943996,27236760,2963688,96398568,(-4985999),2126016,4539456,123012836,117368032,103068840,43215432]⟩,⟨[fr97,fr29,fr20,fr44,fr104,fr16,fr196,fr197],[0,5,3,3,3,4,1,6]⟩,⟨[fr221,fr1,fr18,fr19,fr44,fr21,fr3,fr5,fr22,fr23,fr24,fr10,fr11,fr25,fr26,fr27,fr28],[6,90000000120,262216788,95005356,400324506,1609613498,692537874,90000060000,26866996,633111716,507970744,1030235774,5969792434,4596404810,(-2008437595),233962224,121248944]⟩,⟨[fr221,fr1,fr18,fr19,fr2,fr3,fr5,fr30,fr7,fr8,fr100,fr32,fr24,fr10,fr33,fr27,fr34],[3,45000000060,131108394,47502678,1419039925,346268937,45000030000,2965587726,498776736,1922785077,2595187689,24685990,2965566666,1104988668,(-1359363913),116981112,2965587726]⟩,⟨[fr221,fr1,fr18,fr19,fr43,fr2,fr3,fr5,fr30,fr7,fr31,fr10,fr36,fr222,fr33,fr27,fr38],[2,30000000040,87405596,31668452,246830191,729916126,230845958,30000020000,246859900,602103420,125390244,736659112,2100444685,370333599,(-494264621),77987408,24685990]⟩,⟨[fr221,fr1,fr18,fr19,fr2,fr3,fr5,fr30,fr7,fr8,fr100,fr24,fr10,fr36,fr33,fr27,fr39],[2,30000000040,87405596,31668452,1593911736,230845958,30000020000,740579700,727493664,2094315104,370216392,370275810,1724098712,495899084,(-494264621),77987408,24685990]⟩,⟨[fr221,fr1,fr18,fr19,fr2,fr40,fr3,fr5,fr7,fr31,fr9,fr10,fr36,fr33,fr27,fr41,fr42],[4,60000000080,174811192,63336904,1459716674,56160,461691916,60000040000,1450952791,4034537,59418,1720034466,3460453328,(-988529242),155974816,740551620,49371980]⟩,⟨[fr221,fr43,fr20,fr44,fr45,fr4,fr46,fr25,fr26,fr47],[0,1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr221,fr1,fr18,fr19,fr29,fr3,fr5,fr30,fr7,fr31,fr9,fr24,fr33,fr27,fr49,fr55,fr50],[1,15000000020,43702798,15834226,307375646,115422979,15000010000,987439600,240316882,123429950,615189456,372571701,(-308574875),38993704,12342995,2217672196,245770258]⟩,⟨[fr221,fr1,fr18,fr19,fr29,fr3,fr5,fr31,fr24,fr26,fr27,fr37,fr51,fr55,fr52,fr53,fr54],[135,2025000002700,5899877730,2137620510,50906927254,15582102165,2025001350000,58188331530,111794390571,1077561695,5264150040,9082509210,646537017,237888535524,3448197424,234898899090,8305057656]⟩]
private theorem frk3:FQ.allOk 16 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr221,fr1,fr18,fr19,fr3,fr5,fr7,fr35,fr8,fr9,fr26,fr27,fr51,fr55,fr52,fr53,fr59],[545,8175000010900,23818024910,8629653170,62905523555,8175005450000,198242023440,119638869605,122868448275,592685347295,(-58104099370),21251568680,2842136716,1411682923865,2589863706,254534765290,188522981690]⟩,⟨[fr221,fr1,fr18,fr19,fr3,fr5,fr31,fr24,fr26,fr27,fr37,fr55,fr52,fr53,fr60,fr61,fr62],[98,1470000001960,4282874204,1551754148,11311451942,1470000980000,42240418444,117444899629,15526574615,3821382992,6593228908,136399002277,3105314923,234810220696,46579723845,6896717749,101838058492]⟩,⟨[fr221,fr1,fr18,fr19,fr2,fr3,fr5,fr7,fr69,fr26,fr27,fr51,fr56,fr57,fr76,fr90,fr58],[150,2250000003000,6555419700,2375133900,161897739514,17313446850,2250001500000,48663538608,245770258,(-35840995285),5849055600,1482793863,388536584550,118623509040,132256646496,196113797385,322152328740]⟩,⟨[fr221,fr1,fr18,fr19,fr2,fr3,fr5,fr30,fr7,fr8,fr100,fr24,fr10,fr36,fr33,fr27,fr68],[2,30000000040,87405596,31668452,2087631536,230845958,30000020000,1728019300,727493664,2094315104,1357655992,1357715410,1230378912,2179284,(-494264621),77987408,24685990]⟩,⟨[fr221,fr1,fr18,fr29,fr2,fr45,fr4,fr5,fr7,fr22,fr72,fr74,fr27,fr55,fr76,fr82,fr83],[3,45000000060,131108394,3996497364,996795306,420086395,766355332,45000030000,1091240496,74057970,1447633882,47502678,116981112,4705310363,2586148068,6334716950,3204387460]⟩,⟨[fr221,fr1,fr18,fr29,fr2,fr45,fr4,fr5,fr7,fr72,fr74,fr27,fr55,fr76,fr82,fr83,fr84],[3,45000000060,131108394,3885410409,2181722826,271970455,618239392,45000030000,1091240496,1447633882,47502678,116981112,5297774123,2586148068,7519644470,3204387460,37028985]⟩,⟨[fr221,fr1,fr18,fr29,fr2,fr45,fr4,fr5,fr7,fr22,fr72,fr74,fr27,fr55,fr76,fr82,fr83],[3,45000000060,131108394,3996497364,996795306,420086395,766355332,45000030000,1091240496,74057970,1447633882,47502678,116981112,4705310363,2586148068,6334716950,3204387460]⟩,⟨[fr221,fr1,fr18,fr29,fr2,fr45,fr4,fr5,fr7,fr72,fr74,fr27,fr55,fr76,fr82,fr83,fr51],[2,30000000040,87405596,2590273606,1207621984,263600270,494446228,30000020000,727493664,1109090863,31668452,77987408,3202702882,1724098712,5424529480,1724825140,24685990]⟩,⟨[fr221,fr1,fr18,fr29,fr2,fr45,fr4,fr5,fr7,fr72,fr74,fr27,fr55,fr76,fr82,fr83,fr85],[3,45000000060,131108394,3885410409,1441143126,518830355,865099292,45000030000,1091240496,1694493782,47502678,116981112,4310334523,2586148068,8013364270,2710667660,37028985]⟩,⟨[fr221,fr1,fr18,fr29,fr3,fr5,fr6,fr86,fr24,fr72,fr74,fr27,fr40,fr55,fr87,fr88,fr28],[3,45000000060,131108394,2517267135,346268937,45000030000,13433498,6495555274,1250165839,646537017,47502678,116981112,1373658628,6520565852,4515651926,303122360,60624472]⟩,⟨[fr221,fr1,fr18,fr29,fr3,fr5,fr6,fr91,fr225,fr24,fr226,fr227,fr74,fr27,fr228,fr55,fr229],[3,45000000060,131108394,2517267135,346268937,45000030000,13433498,1070536268,303122360,1250165839,6495555274,646537017,47502678,116981112,5121896646,6217443492,60624472]⟩,⟨[fr230,fr74,fr98,fr2,fr99,fr3,fr13,fr6,fr7,fr8,fr100,fr101,fr16,fr212,fr102,fr103],[1,43702798,15834226,1130222034,494809442,115422979,15000010000,24685990,363746832,989576854,1851626210,15000000020,15916887305,738617687,38993704,862049356]⟩,⟨[fr230,fr74,fr98,fr2,fr45,fr109,fr13,fr6,fr7,fr8,fr100,fr101,fr16,fr212,fr110,fr111,fr103],[6,262216788,95005356,6484251194,297081010,989618884,90000060000,148115940,2182480992,1978985588,7151281724,90000000120,97480561598,4431706122,247404721,233962224,6161915020]⟩,⟨[fr230,fr98,fr2,fr45,fr109,fr13,fr6,fr7,fr31,fr100,fr101,fr16,fr212,fr114,fr115,fr14,fr111],[6,95005356,18808081234,297081010,989618884,90000060000,148115940,91016276,2091464716,989366704,90000000120,85156731558,10593621142,6161915020,(-247404721),262216788,233962224]⟩,⟨[fr230,fr1,fr2,fr21,fr3,fr13,fr6,fr7,fr136,fr212,fr125,fr142,fr155,fr137,fr138,fr139,fr140],[3,45000000060,4683740136,63045,346268937,45000030000,74057970,1091240496,1293074034,2215853061,(-1484428326),494809442,1787820431,2421634281,131108394,47502678,116981112]⟩,⟨[fr230,fr1,fr74,fr43,fr2,fr45,fr109,fr13,fr6,fr137,fr175,fr15,fr123,fr185,fr55,fr76,fr48],[6,90000000120,262216788,10593621142,8214460092,297081010,989618884,90000060000,148115940,4843268562,(-247404721),95005356,233962224,6161915020,11582987846,5172296136,2182480992]⟩]
private theorem frk4:FQ.allOk 16 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr1,fr18,fr20,fr45,fr4,fr5,fr6,fr7,fr78,fr24,fr74,fr27,fr75,fr76,fr79,fr80,fr81],[3,13920213,1370577,60075373,14872867,23601295,6809190,740922,10803858,32244593,14956197,531504,1134864,25767210,25767210,32244593,32244593,88090481]⟩,⟨[fr97,fr74,fr98,fr29,fr2,fr104,fr45,fr105,fr13,fr6,fr7,fr31,fr23,fr101,fr16,fr106,fr107,fr108],[20,9137180,3543360,271488380,149585104,91416564,16054752,74244272,45394600,4939480,33529428,38496292,31596272,92801420,178162812,12192141,7565760,123012836]⟩,⟨[fr97,fr74,fr98,fr29,fr2,fr104,fr45,fr105,fr13,fr6,fr7,fr31,fr23,fr101,fr16,fr112,fr111,fr108],[20,9137180,3543360,271488380,149585104,91416564,16054752,74244272,45394600,4939480,33529428,38496292,31596272,92801420,178162812,12192141,7565760,123012836]⟩,⟨[fr97,fr74,fr98,fr29,fr2,fr3,fr13,fr7,fr116,fr8,fr100,fr117,fr101,fr113,fr114,fr118,fr119,fr111],[4,1827436,708672,36477656,32200904,11637904,9078920,14405144,987896,33334184,64726776,987896,18560284,13572572,16832124,31798748,6961791,1513152]⟩,⟨[fr97,fr1,fr29,fr2,fr3,fr109,fr13,fr6,fr7,fr8,fr100,fr16,fr125,fr14,fr121,fr126,fr123,fr127],[6,27840426,81446514,12788106,7484858,9971998,13618380,1481844,21607716,7149596,58684016,74813552,(-9971998),2741154,1063008,30753209,2269728,30753209]⟩,⟨[fr97,fr1,fr29,fr2,fr3,fr109,fr13,fr6,fr7,fr8,fr100,fr16,fr125,fr131,fr129,fr15,fr130,fr127],[6,27840426,81446514,12788106,7484858,9971998,13618380,1481844,21607716,7149596,58684016,74813552,(-9971998),30753209,2741154,1063008,2269728,30753209]⟩,⟨[fr97,fr1,fr29,fr2,fr3,fr109,fr13,fr6,fr7,fr8,fr100,fr16,fr125,fr135,fr129,fr133,fr134,fr127],[6,27840426,81446514,12788106,7484858,9971998,13618380,1481844,21607716,7149596,58684016,74813552,(-9971998),30753209,2741154,1063008,2269728,30753209]⟩,⟨[fr97,fr29,fr2,fr44,fr3,fr109,fr13,fr6,fr31,fr100,fr101,fr125,fr151,fr152,fr149,fr153,fr127,fr154],[6,81446514,63153134,50365028,7484858,9971998,13618380,1481844,21607716,8318988,27840426,(-9971998),2741154,1063008,13015614,2269728,30753209,22409591]⟩,⟨[fr97,fr29,fr2,fr3,fr109,fr13,fr6,fr7,fr31,fr9,fr125,fr155,fr152,fr149,fr153,fr156,fr157,fr158],[6,49282104,42130114,7484858,9971998,13618380,1481844,11922711,9685005,32164410,(-9971998),29342008,1063008,13015614,2269728,2741154,5602464,(-27840426)]⟩,⟨[fr97,fr2,fr3,fr13,fr6,fr35,fr31,fr136,fr9,fr125,fr152,fr153,fr156,fr157,fr159,fr160,fr55,fr141],[3,42961716,8728428,6809190,740922,36567663,10803858,1950,4155594,(-14957997),531504,1134864,1370577,2801232,(-1867736),4640071,49286004,14957997]⟩,⟨[fr97,fr29,fr20,fr109,fr13,fr6,fr35,fr31,fr86,fr125,fr142,fr152,fr153,fr156,fr157,fr159,fr160,fr143],[3,38616340,19631588,8728428,6809190,740922,2106917,10803858,4159494,6658353,8500970,531504,1134864,1370577,2801232,(-1867736),4640071,40889691]⟩,⟨[fr97,fr29,fr2,fr3,fr109,fr13,fr6,fr7,fr125,fr152,fr153,fr156,fr157,fr159,fr160,fr56,fr76,fr145],[3,9970048,37147262,3742429,4985999,6809190,740922,10803858,(-4985999),531504,1134864,1370577,2801232,(-1867736),4640071,29342008,25767210,30753209]⟩,⟨[fr97,fr29,fr2,fr3,fr109,fr13,fr6,fr7,fr31,fr9,fr101,fr125,fr155,fr152,fr153,fr156,fr157,fr161],[6,49282104,42130114,7484858,9971998,13618380,1481844,11922711,9685005,32164410,14824812,(-9971998),29342008,1063008,2269728,2741154,5602464,13015614]⟩,⟨[fr97,fr20,fr44,fr104,fr45,fr105,fr16,fr162,fr163,fr164],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr97,fr20,fr44,fr104,fr45,fr105,fr16,fr162,fr163,fr165],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr97,fr1,fr98,fr29,fr20,fr45,fr13,fr6,fr7,fr31,fr23,fr16,fr166,fr162,fr163,fr167,fr14,fr111],[4,18560284,708672,35681780,16619104,25593888,9078920,987896,9032292,5372852,7870192,20839320,18615896,9417604,(-26486088),4321949,1827436,1513152]⟩,⟨[fr97,fr1,fr74,fr98,fr29,fr2,fr20,fr45,fr13,fr6,fr7,fr31,fr23,fr16,fr166,fr163,fr168,fr130],[20,92801420,9137180,3543360,197244108,75340832,17172292,90299024,45394600,4939480,59287866,12737854,48768564,85361392,74244272,(-123012836),12192141,7565760]⟩,⟨[fr97,fr1,fr29,fr2,fr20,fr45,fr13,fr6,fr7,fr31,fr23,fr16,fr166,fr163,fr169,fr14,fr121,fr170],[20,92801420,197244108,75340832,17172292,90299024,45394600,4939480,59287866,12737854,48768564,85361392,74244272,(-123012836),12192141,9137180,3543360,7565760]⟩,⟨[fr97,fr20,fr104,fr45,fr105,fr16,fr163,fr171,fr172,fr173],[0,8,6,2,2,12,(-6),1,10,6]⟩,⟨[fr97,fr20,fr44,fr104,fr45,fr105,fr16,fr163,fr171,fr174],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr97,fr20,fr44,fr45,fr109,fr16,fr180,fr175,fr172,fr181],[0,14,6,2,2,12,(-6),1,10,6]⟩,⟨[fr97,fr1,fr74,fr2,fr3,fr13,fr6,fr7,fr180,fr137,fr175,fr15,fr123,fr182,fr55,fr76,fr184,fr185],[4,18560284,1827436,62825680,11637904,9078920,987896,14405144,19943996,72020848,(-4985999),708672,1513152,19946596,65714672,34356280,19943996,54297676]⟩,⟨[fr97,fr1,fr74,fr29,fr2,fr45,fr109,fr13,fr6,fr7,fr16,fr180,fr175,fr15,fr123,fr55,fr76,fr186],[20,92801420,9137180,271488380,149585104,16054752,74244272,45394600,4939480,72025720,85361392,(-123012836),12192141,3543360,7565760,31596272,171781400,123012836]⟩,⟨[fr97,fr1,fr74,fr29,fr2,fr20,fr45,fr109,fr13,fr7,fr116,fr16,fr180,fr175,fr15,fr123,fr76,fr187],[4,18560284,1827436,309214412,13027956,188620324,83933924,95571828,9078920,14405144,987896,221795984,(-126964420),40824123,708672,1513152,34356280,127952316]⟩,⟨[fr97,fr1,fr74,fr29,fr2,fr45,fr109,fr13,fr6,fr91,fr16,fr180,fr175,fr15,fr123,fr55,fr48,fr181],[20,92801420,9137180,271488380,149585104,16054752,74244272,45394600,4939480,171781400,85361392,(-123012836),12192141,3543360,7565760,31596272,72025720,123012836]⟩,⟨[fr97,fr16,fr180,fr175,fr188,fr189,fr190],[0,12,(-6),1,(-6),2,10]⟩,⟨[fr97,fr1,fr74,fr29,fr2,fr3,fr13,fr6,fr7,fr180,fr137,fr175,fr15,fr123,fr56,fr188,fr76,fr191],[4,18560284,1827436,54297676,62825680,11637904,9078920,987896,14405144,19943996,72020848,(-4985999),708672,1513152,65714672,19943996,34356280,74244272]⟩,⟨[fr97,fr1,fr98,fr29,fr44,fr3,fr13,fr116,fr100,fr117,fr192,fr180,fr193,fr137,fr194,fr14,fr111,fr195],[324,1503383004,57402432,2315491544,1392193696,942670224,735392520,15196428,148366248,662086984,1743308044,4907149316,780060376,5443827792,(-1082490255),148022316,122565312,64823148]⟩,⟨[fr97,fr1,fr98,fr13,fr31,fr196,fr163,fr137,fr198,fr14,fr111,fr37,fr199,fr200,fr201,fr55,fr202,fr203],[7,32480497,1240176,15888110,30061745,25378148,93714359,142148624,(-25662546),3198013,2648016,4852743,8935825,864409,51771135,106064851,33171831,20366332]⟩,⟨[fr97,fr1,fr98,fr29,fr3,fr13,fr31,fr180,fr137,fr194,fr14,fr111,fr37,fr204,fr205,fr201,fr55,fr206],[4,18560284,708672,29820356,53717768,9078920,17178140,22320698,76774252,(-9925479),1827436,1513152,2772996,17381218,493948,41858538,65714672,42079864]⟩,⟨[fr97,fr1,fr98,fr29,fr104,fr3,fr13,fr31,fr163,fr137,fr198,fr14,fr111,fr37,fr200,fr55,fr207,fr208],[84,389765964,14882112,1140251196,46612540,244395984,190657320,360740940,267515860,1209821696,(-66878965),38376156,31776192,58232916,31412840,1380008112,1407821656,42079864]⟩,⟨[fr97,fr1,fr98,fr29,fr2,fr104,fr3,fr13,fr31,fr16,fr163,fr198,fr14,fr111,fr37,fr55,fr207,fr209],[4,18560284,708672,54297676,62825680,17178140,11637904,9078920,17178140,2223424,(-17178140),4294535,1827436,1513152,2772996,65714672,37122136,987896]⟩,⟨[fr97,fr1,fr98,fr29,fr2,fr3,fr13,fr7,fr180,fr193,fr137,fr194,fr14,fr111,fr205,fr56,fr188,fr76],[4,18560284,708672,54297676,10745800,11637904,9078920,14405144,8367852,31334064,48868560,(-9925479),1827436,1513152,493948,(-59621584),3428372,34356280]⟩,⟨[fr97,fr29,fr196,fr163,fr137,fr198,fr210,fr55,fr202],[0,14,4,12,8,(-3),6,6,12]⟩,⟨[fr97,fr1,fr98,fr29,fr2,fr3,fr13,fr31,fr180,fr137,fr194,fr14,fr111,fr37,fr211,fr55,fr207,fr208],[8,37120568,1417344,177307912,122215732,23275808,18157840,34356280,(-17178140),29909432,12883605,3654872,3026304,5545992,1717814,165785624,160134972,1459836]⟩,⟨[fr97,fr1,fr98,fr29,fr2,fr104,fr3,fr13,fr31,fr16,fr163,fr198,fr14,fr111,fr37,fr55,fr207,fr209],[4,18560284,708672,54297676,62825680,17178140,11637904,9078920,17178140,2223424,(-17178140),4294535,1827436,1513152,2772996,65714672,37122136,987896]⟩]
private theorem frk5:FQ.allOk 17 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr97,fr29,fr2,fr193,fr187,fr56,fr188],[0,2,1,1,1,(-3),1]⟩,⟨[fr97,fr1,fr98,fr29,fr20,fr3,fr13,fr31,fr212,fr196,fr163,fr137,fr198,fr14,fr111,fr37,fr213,fr214],[12,55680852,2126016,91139788,46315140,34913712,27236760,51534420,243459156,123232916,311085228,225637360,(-44594877),5482308,4539456,8318988,73431960,2963688]⟩,⟨[fr97,fr1,fr98,fr20,fr44,fr3,fr13,fr31,fr212,fr196,fr163,fr137,fr198,fr14,fr111,fr37,fr213,fr214],[12,55680852,2126016,46315140,91139788,34913712,27236760,51534420,152319368,123232916,311085228,225637360,(-44594877),5482308,4539456,8318988,73431960,2963688]⟩,⟨[fr97,fr1,fr74,fr98,fr29,fr20,fr44,fr3,fr13,fr116,fr31,fr117,fr192,fr180,fr193,fr137,fr215,fr111],[4,18560284,1827436,708672,51984328,51325244,458612,11637904,9078920,987896,14405144,1848664,1325452,3115588,28683160,33062224,6961791,1513152]⟩,⟨[fr97,fr1,fr74,fr98,fr29,fr20,fr44,fr3,fr13,fr116,fr31,fr117,fr192,fr180,fr193,fr137,fr111,fr216],[4,18560284,1827436,708672,51984328,51325244,458612,11637904,9078920,987896,14405144,1848664,1325452,3115588,28683160,33062224,1513152,6961791]⟩,⟨[fr97,fr74,fr98,fr29,fr2,fr45,fr13,fr6,fr7,fr31,fr23,fr196,fr166,fr163,fr217,fr218,fr158,fr219],[14,6396026,2480352,147732978,85159348,29071322,31776220,3457636,44077350,6340654,35855224,7406895,34901993,(-48536532),13634539,(-79196642),(-64960994),5296032]⟩,⟨[fr97,fr74,fr98,fr29,fr2,fr45,fr13,fr6,fr7,fr31,fr23,fr196,fr166,fr163,fr217,fr159,fr160,fr219],[42,19188078,7441056,443198934,255478044,87213966,95328660,10372908,132232050,19021962,107565672,22220685,104705979,(-145609596),40903617,(-172628932),64960994,15888096]⟩,⟨[fr97,fr74,fr98,fr29,fr2,fr45,fr13,fr6,fr7,fr31,fr23,fr196,fr166,fr163,fr217,fr220,fr161,fr219],[14,6396026,2480352,147732978,85159348,29071322,31776220,3457636,44077350,6340654,35855224,7406895,34901993,(-48536532),13634539,14235648,64960994,5296032]⟩,⟨[fr221,fr1,fr18,fr99,fr4,fr5,fr6,fr7,fr78,fr24,fr74,fr27,fr75,fr55,fr76,fr79,fr80,fr81],[1,15000000020,43702798,2012419609,115422979,15000010000,24685990,363746832,1748456125,494802422,15834226,38993704,862049356,1633749559,862049356,1748456125,1748456125,3612335229]⟩,⟨[fr230,fr74,fr98,fr2,fr104,fr45,fr105,fr13,fr6,fr7,fr8,fr23,fr101,fr16,fr212,fr106,fr107,fr108],[2,87405596,31668452,2983005734,491799768,509821338,740667296,30000020000,49371980,727493664,497650996,740583236,30000000040,30850343194,1477235374,122928927,77987408,1232383004]⟩,⟨[fr230,fr74,fr98,fr2,fr104,fr45,fr105,fr13,fr6,fr7,fr8,fr23,fr101,fr16,fr212,fr112,fr111,fr108],[2,87405596,31668452,2983005734,491799768,509821338,740667296,30000020000,49371980,727493664,497650996,740583236,30000000040,30850343194,1477235374,122928927,77987408,1232383004]⟩,⟨[fr230,fr74,fr98,fr2,fr3,fr13,fr7,fr116,fr8,fr100,fr117,fr101,fr16,fr212,fr114,fr118,fr119,fr111],[2,87405596,31668452,5019613056,230845958,30000020000,727493664,49371980,501914896,2077897668,49371980,30000000040,28385577186,3053218146,1526610792,1582082644,346148681,77987408]⟩,⟨[fr230,fr1,fr29,fr2,fr3,fr13,fr6,fr31,fr100,fr16,fr212,fr125,fr142,fr14,fr121,fr126,fr123,fr127],[3,45000000060,3171973786,6067830446,346268937,45000030000,74057970,1091240496,403667076,3740280739,5387826847,(-1484428326),494809442,131108394,47502678,1540478755,116981112,1540478755]⟩,⟨[fr230,fr1,fr29,fr2,fr3,fr13,fr6,fr31,fr100,fr16,fr212,fr125,fr142,fr131,fr129,fr15,fr130,fr127],[3,45000000060,3171973786,6067830446,346268937,45000030000,74057970,1091240496,403667076,3740280739,5387826847,(-1484428326),494809442,1540478755,131108394,47502678,116981112,1540478755]⟩,⟨[fr230,fr1,fr29,fr2,fr3,fr13,fr6,fr31,fr100,fr16,fr212,fr125,fr142,fr135,fr129,fr133,fr134,fr127],[3,45000000060,3171973786,6067830446,346268937,45000030000,74057970,1091240496,403667076,3740280739,5387826847,(-1484428326),494809442,1540478755,131108394,47502678,116981112,1540478755]⟩,⟨[fr230,fr43,fr2,fr3,fr13,fr6,fr31,fr136,fr101,fr212,fr125,fr142,fr155,fr151,fr152,fr149,fr153,fr127],[3,532313898,4417520142,346268937,45000030000,74057970,1091240496,201833538,45000000060,1683539163,(-1484428326),494809442,2053977380,131108394,47502678,44228658963,116981112,412573296]⟩,⟨[fr230,fr20,fr44,fr104,fr45,fr105,fr16,fr162,fr163,fr164],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr230,fr20,fr44,fr104,fr45,fr105,fr16,fr162,fr163,fr165],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr230,fr1,fr98,fr20,fr45,fr109,fr13,fr6,fr7,fr8,fr117,fr16,fr212,fr232,fr180,fr115,fr14,fr111],[6,90000000120,95005356,14898925107,4512469748,5205007622,90000060000,148115940,2182480992,10393659501,5188651879,5534035196,4431706122,7457514335,(-5188651879),1860289648,262216788,233962224]⟩,⟨[fr230,fr1,fr74,fr98,fr43,fr2,fr45,fr109,fr13,fr6,fr7,fr8,fr117,fr16,fr212,fr180,fr233,fr130],[2,30000000040,87405596,31668452,491799768,2491205966,509821338,740667296,30000020000,49371980,727493664,1973050300,1232383004,850343154,985435606,(-1232383004),122928927,77987408]⟩,⟨[fr230,fr1,fr43,fr2,fr45,fr109,fr13,fr6,fr7,fr8,fr117,fr16,fr212,fr180,fr234,fr14,fr121,fr170],[2,30000000040,491799768,2491205966,509821338,740667296,30000020000,49371980,727493664,1973050300,1232383004,850343154,985435606,(-1232383004),122928927,87405596,31668452,77987408]⟩,⟨[fr230,fr1,fr74,fr104,fr45,fr105,fr13,fr6,fr7,fr8,fr23,fr16,fr166,fr163,fr171,fr15,fr123,fr183],[16,240000000320,699244768,9900409612,10158722116,5811198424,240000160000,394975840,5819949312,3638788136,5810525944,24700779636,3097145678,(-18808081234),2474934283,253347616,623899264,14915028670]⟩,⟨[fr230,fr1,fr74,fr43,fr2,fr3,fr13,fr6,fr7,fr180,fr137,fr175,fr15,fr123,fr185,fr55,fr76,fr184],[2,30000000040,87405596,5180571854,3496926290,230845958,30000020000,49371980,727493664,989618884,3593660622,(-247404721),31668452,77987408,3703336480,5180487794,1724098712,989618884]⟩,⟨[fr230,fr1,fr74,fr43,fr2,fr45,fr109,fr13,fr6,fr7,fr16,fr180,fr175,fr15,fr123,fr55,fr76,fr186],[2,30000000040,87405596,1477235374,1505770360,509821338,740667296,30000020000,49371980,727493664,850343154,(-1232383004),122928927,31668452,77987408,2217818610,1724098712,1232383004]⟩,⟨[fr230,fr1,fr74,fr29,fr2,fr20,fr45,fr109,fr13,fr7,fr116,fr16,fr180,fr175,fr15,fr123,fr76,fr187],[2,30000000040,87405596,11290942486,664530204,7544417958,4552574210,4783420168,30000020000,727493664,49371980,11104383026,(-6359402940),2045561403,31668452,77987408,1724098712,6408774920]⟩,⟨[fr230,fr1,fr74,fr43,fr2,fr45,fr109,fr13,fr6,fr91,fr16,fr180,fr175,fr15,fr123,fr55,fr48,fr181],[2,30000000040,87405596,1477235374,1505770360,509821338,740667296,30000020000,49371980,1724098712,850343154,(-1232383004),122928927,31668452,77987408,2217818610,727493664,1232383004]⟩,⟨[fr230,fr1,fr74,fr2,fr3,fr13,fr6,fr7,fr212,fr180,fr137,fr175,fr15,fr123,fr185,fr56,fr188,fr76],[2,30000000040,87405596,8677498144,230845958,30000020000,49371980,727493664,5180571854,989618884,3593660622,(-247404721),31668452,77987408,3703336480,(-84060),989618884,1724098712]⟩,⟨[fr230,fr1,fr98,fr2,fr3,fr13,fr116,fr100,fr117,fr212,fr192,fr180,fr193,fr137,fr194,fr14,fr111,fr195],[162,2430000003240,2565144612,183563241624,18698522598,2430001620000,725408892,6866674608,33349368728,224342565770,87592484144,246522100036,38765225552,273442514670,(-54227815065),7079853276,6316980048,3273721488]⟩,⟨[fr230,fr20,fr44,fr104,fr16,fr196,fr163,fr235,fr236],[0,3,3,5,6,1,(-1),1,9]⟩,⟨[fr230,fr1,fr98,fr3,fr13,fr31,fr180,fr137,fr194,fr14,fr111,fr37,fr237,fr205,fr238,fr239,fr55,fr202],[4,60000000080,63336904,461691916,60000040000,1724098712,2953834510,9136514728,(-1353487305),174811192,155974816,269111384,2460114710,49371980,7874700168,12795572702,7900860878,1459832252]⟩,⟨[fr230,fr1,fr98,fr29,fr104,fr3,fr13,fr31,fr137,fr14,fr111,fr37,fr200,fr238,fr55,fr208,fr207],[42,630000000840,665037492,2710509994,17484631450,4847765118,630000420000,18103036476,33902879934,1835517516,1637735568,2825669532,1748463145,33732452848,108790243674,2460114710,90720522364]⟩,⟨[fr230,fr1,fr98,fr104,fr3,fr13,fr31,fr163,fr137,fr198,fr14,fr111,fr37,fr199,fr238,fr239,fr55,fr209],[2,30000000040,31668452,2507307406,230845958,30000020000,862049356,(-758844261),96734332,(-247404721),87405596,77987408,134555692,1748463145,4974161664,3432108709,3432024649,49371980]⟩,⟨[fr230,fr29,fr44,fr16,fr180,fr193,fr238,fr56,fr188],[0,3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[fr230,fr1,fr98,fr43,fr2,fr3,fr13,fr31,fr180,fr137,fr194,fr14,fr111,fr37,fr205,fr240,fr55,fr184],[2,30000000040,31668452,6168011454,2460114710,230845958,30000020000,862049356,1977058484,5568539822,(-494264621),87405596,77987408,134555692,24685990,4690776080,5180487794,1730198584]⟩,⟨[fr230,fr78,fr241,fr80],[0,1,1,1]⟩,⟨[fr230,fr1,fr98,fr3,fr13,fr31,fr212,fr180,fr137,fr194,fr14,fr111,fr37,fr204,fr240,fr55,fr242,fr243],[62,930000001240,981722012,7156224698,930000620000,26723530036,32258752906,99067347402,248181803278,(-41160848231),2709573476,2417609648,4171226452,65576045522,52040501834,128336368708,3349130188,5167728996]⟩]
private theorem frk6:FQ.allOk 17 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr230,fr1,fr98,fr43,fr2,fr3,fr13,fr31,fr180,fr137,fr194,fr14,fr111,fr37,fr204,fr55,fr186,fr244],[6,90000000120,95005356,728369642,10490778870,692537874,90000060000,2586148068,(-734479828),3374308906,(-742214163),262216788,233962224,403667076,3703336480,15541463382,4437816308,148115940]⟩,⟨[fr230,fr1,fr98,fr2,fr3,fr13,fr31,fr180,fr137,fr194,fr14,fr111,fr37,fr204,fr240,fr55,fr187,fr245],[6,90000000120,95005356,12795572702,692537874,90000060000,2586148068,3335877576,11515023714,(-1482793863),262216788,233962224,403667076,5302912162,6286434612,18249077668,1226454886,74057970]⟩,⟨[fr230,fr1,fr98,fr2,fr3,fr13,fr7,fr212,fr180,fr137,fr194,fr14,fr111,fr205,fr240,fr56,fr188,fr76],[2,30000000040,31668452,8628126164,230845958,30000020000,727493664,6168011454,1977058484,5568539822,(-494264621),87405596,77987408,24685990,4690776080,(-987523660),1730198584,1724098712]⟩,⟨[fr230,fr29,fr196,fr163,fr137,fr198,fr210,fr55,fr202],[0,14,4,12,8,(-3),6,6,12]⟩,⟨[fr230,fr1,fr98,fr29,fr2,fr3,fr13,fr31,fr180,fr137,fr194,fr14,fr111,fr37,fr211,fr55,fr207,fr208],[20,300000000400,316684520,2468633380,34107213544,2308459580,300000200000,8620493560,(-4310246780),7523734980,3232685085,874055960,779874080,1345556920,431024678,60425371500,40067916300,368329556]⟩,⟨[fr230,fr1,fr98,fr2,fr104,fr3,fr13,fr31,fr16,fr163,fr198,fr14,fr111,fr37,fr246,fr55,fr207,fr209],[16,240000000320,253347616,39793293312,3941924100,1846767664,240000160000,6896394848,6786348360,(-9850865596),3939951773,699244768,623899264,1076445536,5908941496,47352843848,23676758164,394975840]⟩,⟨[fr230,fr29,fr2,fr193,fr187,fr56,fr188],[0,2,1,1,1,(-3),1]⟩,⟨[fr230,fr1,fr98,fr43,fr2,fr3,fr13,fr31,fr212,fr196,fr163,fr137,fr198,fr14,fr111,fr37,fr213,fr214],[2,30000000040,31668452,1557284228,1474766896,230845958,30000020000,862049356,5180487794,2055278536,5182316596,3757941902,(-741124521),87405596,77987408,134555692,1230378912,49371980]⟩,⟨[fr230,fr1,fr98,fr43,fr2,fr3,fr13,fr31,fr212,fr196,fr163,fr137,fr198,fr14,fr111,fr37,fr213,fr214],[2,30000000040,31668452,1557284228,1474766896,230845958,30000020000,862049356,5180487794,2055278536,5182316596,3757941902,(-741124521),87405596,77987408,134555692,1230378912,49371980]⟩,⟨[fr230,fr1,fr74,fr98,fr43,fr2,fr3,fr13,fr7,fr116,fr31,fr117,fr192,fr180,fr193,fr137,fr215,fr111],[42,630000000840,1835517516,665037492,35373039460,5144575524,4847765118,630000420000,3118520931,1036811580,12158846013,3962793642,3314285026,7016873016,26206862508,34679485862,7269122301,1637735568]⟩,⟨[fr230,fr1,fr74,fr98,fr43,fr2,fr3,fr13,fr7,fr116,fr31,fr117,fr192,fr180,fr193,fr137,fr111,fr216],[42,630000000840,1835517516,665037492,35373039460,5144575524,4847765118,630000420000,3118520931,1036811580,12158846013,3962793642,3314285026,7016873016,26206862508,34679485862,1637735568,7269122301]⟩,⟨[fr230,fr74,fr98,fr43,fr2,fr45,fr13,fr6,fr7,fr31,fr23,fr212,fr166,fr163,fr217,fr218,fr158,fr219],[2,87405596,31668452,819610240,2491205966,758772926,30000020000,49371980,480088943,247404721,409763090,1152434576,494809442,(-904572532),409763090,(-30194722250),(-30000000040),77987408]⟩,⟨[fr230,fr74,fr98,fr43,fr2,fr45,fr13,fr6,fr7,fr31,fr23,fr212,fr166,fr163,fr217,fr159,fr160,fr219],[6,262216788,95005356,2458830720,7473617898,2276318778,90000060000,148115940,1440266829,742214163,1229289270,3457303728,1484428326,(-2713717596),1229289270,(-60584166710),30000000040,233962224]⟩,⟨[fr230,fr74,fr98,fr43,fr2,fr45,fr13,fr6,fr7,fr31,fr23,fr212,fr166,fr163,fr217,fr220,fr161,fr219],[2,87405596,31668452,819610240,2491205966,758772926,30000020000,49371980,480088943,247404721,409763090,1152434576,494809442,(-904572532),409763090,194722210,30000000040,77987408]⟩]
private theorem frk7:FQ.allOk 17 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr97,fr1,fr29,fr2,fr104,fr45,fr105,fr13,fr6,fr7,fr31,fr23,fr16,fr120,fr14,fr121,fr122,fr123,fr124],[20,92801420,271488380,149585104,91416564,16054752,74244272,45394600,4939480,33529428,38496292,31596272,85361392,48768564,9137180,3543360,30753209,7565760,30753209]⟩,⟨[fr97,fr1,fr29,fr2,fr104,fr45,fr105,fr13,fr6,fr7,fr31,fr23,fr16,fr120,fr128,fr129,fr15,fr130,fr124],[20,92801420,271488380,149585104,91416564,16054752,74244272,45394600,4939480,33529428,38496292,31596272,85361392,48768564,30753209,9137180,3543360,7565760,30753209]⟩,⟨[fr97,fr1,fr29,fr2,fr104,fr45,fr105,fr13,fr6,fr7,fr31,fr23,fr16,fr120,fr132,fr129,fr133,fr134,fr124],[20,92801420,271488380,149585104,91416564,16054752,74244272,45394600,4939480,33529428,38496292,31596272,85361392,48768564,30753209,9137180,3543360,7565760,30753209]⟩,⟨[fr97,fr29,fr2,fr20,fr104,fr3,fr105,fr13,fr6,fr7,fr23,fr9,fr101,fr146,fr147,fr148,fr149,fr150,fr124],[2,25188072,13341251,344218,6052366,832953,4985999,4539460,493948,7202572,5072458,1960766,9280142,2046275,913718,354336,15463362,756576,2781206]⟩,⟨[fr230,fr1,fr2,fr104,fr3,fr13,fr6,fr7,fr8,fr23,fr16,fr212,fr120,fr146,fr14,fr121,fr122,fr123,fr124],[2,30000000040,2752159776,491799768,230845958,30000020000,49371980,727493664,497650996,740583236,850343154,1477235374,(-989618884),740667296,87405596,31668452,308095751,77987408,308095751]⟩,⟨[fr230,fr1,fr2,fr104,fr3,fr13,fr6,fr7,fr8,fr23,fr16,fr212,fr120,fr146,fr128,fr129,fr15,fr130,fr124],[2,30000000040,2752159776,491799768,230845958,30000020000,49371980,727493664,497650996,740583236,850343154,1477235374,(-989618884),740667296,308095751,87405596,31668452,77987408,308095751]⟩,⟨[fr230,fr1,fr2,fr104,fr3,fr13,fr6,fr7,fr8,fr23,fr16,fr212,fr120,fr146,fr132,fr129,fr133,fr134,fr124],[2,30000000040,2752159776,491799768,230845958,30000020000,49371980,727493664,497650996,740583236,850343154,1477235374,(-989618884),740667296,308095751,87405596,31668452,77987408,308095751]⟩,⟨[fr230,fr43,fr2,fr45,fr109,fr13,fr6,fr7,fr8,fr117,fr101,fr212,fr142,fr155,fr147,fr148,fr149,fr150,fr231],[1,311993658,1245602983,131981742,247404721,15000010000,24685990,363746832,788243828,550097728,15000000020,426624029,100897669,110156290,43702798,15834226,15292984049,38993704,137524432]⟩]
private theorem frk8:FQ.allOk 18 frc8=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At256x65_0:Rules53 .a 256 ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 0 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 1 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4,trivial⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,ez,ezr,z0x0,z0x1,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d0x0,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,z0x0,z0x1,d0x2,d0x3,trivial⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 5 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk0 0 ⟨ζ,d0x0,d1x0,trivial⟩
    ·rcases step53 k (71) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d2x0,trivial⟩
     ·rcases step53 p (974) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ez,z0x0,z0x1,d0x0,d0x3,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 8 ⟨ζ,h.q.he.1,h.q.hv.2,z0x0,d0x3,d1x0,d3x0,d4x0,d4x1,vr,trivial⟩
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x3,d1x0,d2x0,d4x0,trivial⟩
       ·rcases step53 p (975) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases step53 r (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,ez,z0x0,z0x1,d0x0,d1x0,d2x0,d4x0,d5x0,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk0 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,z0x1,d0x0,d2x0,d3x0,d6x0,d7x0,trivial⟩
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 2 ⟨ζ,d4x0,d6x1,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,z0x1,d2x0,d4x0,d5x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,rb,ez,ezr,erz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,rb,ez,ezr,erz,z0x0,z0x1,trivial⟩
  ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 6 ⟨ζ,h.q.hv.1,ez,kwz,z0x0,d0x0,trivial⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 7 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x0,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ez,z0x1,z0x2,d0x0,d3x0,d4x1,d5x0,d6x0,trivial⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 9 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 10 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,z0x0,z0x1,z0x2,d3x0,d6x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 12 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,h.pay.floor,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 13 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 14 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,h.pay.floor,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 15 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 16 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk0 2 ⟨ζ,d3x1,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 17 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d3x2,d4x2,trivial⟩
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d2x0,d2x3,d2x5,ve,trivial⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,kwz,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,trivial⟩
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,z0x0,z0x1,z0x2,d1x1,d2x0,d2x5,ve,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 18 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 1 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,z0x0,z0x1,d0x0,trivial⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 19 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x2,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 2 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,z0x1,z0x2,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 20 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,gr,her,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 3 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,gr,her,hw,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 0 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,hL,hX,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 4 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hL,hX,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 1 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 5 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 2 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 6 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 21 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 22 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,re,ut,uk,hk,hs,g0x0,wax0,wax1,wax2,d1x0,trivial⟩
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 16 ⟨ζ,h.q.he.2,vr,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 23 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 3 ⟨ζ,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ue,cm,hs,lmu,xmu,g0x0,y,d0x0,trivial⟩
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 7 ⟨ζ,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,ut,uv,cm,hk,lmu,xmu,g0x0,y,d0x0,d1x0,trivial⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 17 ⟨ζ,g0x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 8 ⟨ζ,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1,trivial⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 9 ⟨ζ,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 10 ⟨ζ,h.q.he.2,h.q.hv.1,h.so,h.cz,h.pay.pos,re,ut,uk,hk,hs,xmu,y,d1x0,d1x1,d2x0,d2x1,d4x0,trivial⟩
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 18 ⟨ζ,h.q.he.2,vr,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 11 ⟨ζ,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 12 ⟨ζ,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hk,rv,xmu,y,d1x0,d1x1,d2x1,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 13 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 14 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 15 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 17 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,trivial⟩
   ·rcases step53 r (179) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 18 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0,d1x0,trivial⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 19 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0,trivial⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 w (333) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 24 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 25 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d0x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 20 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d3x2,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 26 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,trivial⟩
       ·rcases splitGap53 h.q.hp (by decide) (89) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 19 ⟨ζ,h.q.he.2,d0x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 22 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,d1x0,d2x0,d3x1,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 23 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,d2x0,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 24 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x0,d2x1,d2x2,trivial⟩
     ·rcases step53 r (180) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 25 ⟨ζ,hg,high.eq,wax0,d1x1,d1x3,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 26 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5,d2x0,trivial⟩
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 27 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 27 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0,trivial⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (213) with d3x0|d3x0
       ·rcases step53 b (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 28 ⟨ζ,h.q.hc,h.q.hX,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 29 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,d1x0,d2x0,d4x0,trivial⟩
       ·rcases step53 p (834) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 30 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 31 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d2x0,d3x0,d4x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 32 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1,d2x5,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 33 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,trivial⟩
      ·rcases step53 p (834) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 34 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 35 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 0 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 1 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 2 ⟨ζ,h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,wax1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 5 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 6 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 7 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
theorem cLocalA64At256x65_1:Rules53 .a 256 ⟨1863886124,1748463145,-2590243897,494809442,862049356,-1356851778,0,0,15000000020,2095469465,24685990,363746832,-807211427,15000010000,43702798,15834226,38993704⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 20 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 21 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4,trivial⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 29 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,rb,ez,ezr,z0x0,z0x1,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,hz.hw,z0x0,z0x1,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 31 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,erz,z0x0,z0x1,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 32 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,ezr,erz,z0x0,z0x1,d0x2,d0x3,trivial⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 33 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk0 3 ⟨ζ,d0x0,d2x0,trivial⟩
     ·rcases step53 k (71) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 34 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,z0x0,z0x1,d0x3,d1x0,d3x0,trivial⟩
      ·rcases step53 p (974) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 35 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ez,z0x0,z0x1,d0x0,d0x3,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,re,un,ue,z0x0,z0x1,d0x3,d1x0,d2x0,d3x0,d5x0,trivial⟩
        ·rcases step53 p (975) with d6x0|d6x0
         ·rcases step53 r (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,ez,z0x0,z0x1,d0x0,d1x0,d2x0,d3x0,d5x0,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk0 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,z0x1,d0x0,d1x0,d3x0,d4x0,d7x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 22 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,z0x1,d0x0,d1x0,d3x0,d5x0,d6x0,trivial⟩
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,z0x0,z0x1,d0x3,d1x0,d1x1,d1x5,ve,vr,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,erz,z0x0,z0x1,d0x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 23 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.pole.1,ut,rb,ezr,erz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 24 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,rb,ezr,erz,z0x0,z0x1,trivial⟩
  ·rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 25 ⟨ζ,h.q.hv.1,ez,kwz,z0x0,d1x0,trivial⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 26 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 27 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hK,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ez,z0x1,z0x2,d1x0,d2x0,d3x0,d4x1,d5x0,d6x0,trivial⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 28 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 29 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,z0x0,z0x1,z0x2,d3x0,d6x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 4 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 5 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 6 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 7 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk0 5 ⟨ζ,d3x1,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 9 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d3x2,d4x2,trivial⟩
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d2x0,d2x3,d2x5,ve,trivial⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 31 ⟨ζ,h.q.he.2,h.q.hv.1,z0x0,d0x1,d2x0,trivial⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 32 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,ut,kwz,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0,d3x0,trivial⟩
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (32) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 33 ⟨ζ,z0x0,d0x1,d3x0,ve,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 34 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d3x0,d3x5,d4x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 10 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,um,av,ez,kwz,z0x0,z0x1,z0x2,d0x0,d1x1,d1x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 35 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.pay.pos,ut,uv,ez,kz,kwz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,ez,kz,kwz,z0x0,z0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 11 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,ie,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 9 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x0,z0x1,d0x0,trivial⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 12 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,ie,z0x0,z0x2,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 10 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x1,z0x2,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 13 ⟨ζ,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,ie,her,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 11 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,hg,ie,her,hw,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 4 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,hL,hX,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 12 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,hL,hX,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 5 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 13 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 6 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 14 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 14 ⟨ζ,h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hk,hs,rv,g0x0,wax0,wax1,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 7 ⟨ζ,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,hs,rv,lmu,xmu,g0x0,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 15 ⟨ζ,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,ur,cm,ie,hk,hs,rv,lmu,xmu,g0x0,y,d0x0,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 16 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 17 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 18 ⟨ζ,h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 20 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,high.eq,wax0,wax1,wax2,wax3,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 21 ⟨ζ,h.q.hc,h.q.hL,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2,d0x0,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 15 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 22 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 23 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,d1x0,d2x0,d3x1,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 24 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,d2x0,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 25 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x0,d2x1,d2x2,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x5,trivial⟩
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 27 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 28 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0,trivial⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (834) with d4x0|d4x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 29 ⟨ζ,h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0,d3x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 30 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,g0x0,wax1,wax2,d0x0,d0x3,d1x0,d3x0,d4x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 31 ⟨ζ,h.q.hc,h.q.hX,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 32 ⟨ζ,h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d3x0,d3x1,trivial⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 1 ⟨ζ,d0x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 33 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d3x0,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 34 ⟨ζ,ay,d3x1,d4x0,trivial⟩
        ·rcases step53 p (829) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 35 ⟨ζ,h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,d3x3,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 0 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d2x0,d3x1,d5x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 1 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,d3x2,d3x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 2 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x0,d2x1,d2x5,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 3 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,trivial⟩
      ·rcases step53 p (834) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 4 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 5 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d3x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 6 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 7 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 8 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,wax1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 11 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 12 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 13 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,ie,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
