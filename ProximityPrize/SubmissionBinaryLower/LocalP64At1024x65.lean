import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17952226 (.sub (.v 0) (.v 1))) (.mul 17713731 (.v 1))) (.mul (-16638065) (.v 2))) (.mul 4236130 (.v 3))) (.mul 9511250 (.sub (.v 4) (.v 5)))) (.mul (-13746780) (.v 6))) (.mul (-3593074) (.sub (.v 7) (.v 5)))) (.mul 912448 (.v 8))) (.mul 250106 (.v 9))) (.mul 1679983 (.v 10))) (.mul 1075819 (.v 11))) (.mul 176268 (.v 12))) (.mul 368158 (.v 13))) (.mul 457494 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 1024)) (.v 14)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr20:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr22:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr23:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def fr25:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr26:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def fr27:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr29:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr30:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 14)
private noncomputable def fr32:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr33:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr34:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr36:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr37:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr38:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr39:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr42:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr43:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr46:FQ.R:=.le (.v 9) (.k 5019)
private noncomputable def fr47:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr48:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr49:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def fr50:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def fr51:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr52:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr53:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr54:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr55:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr56:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr57:FQ.R:=.le (.add (.k 5019) (.k 1)) (.v 9)
private noncomputable def fr58:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr59:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr60:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr61:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr62:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr63:FQ.R:=.le (.mul 2 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr64:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 14)
private noncomputable def fr65:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr67:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def fr68:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def fr69:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def fr70:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 1024))
private noncomputable def fr71:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr72:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17952226 (.sub (.v 0) (.v 1))) (.mul 17713731 (.v 1))) (.mul (-16638065) (.v 2))) (.mul 4236130 (.v 3))) (.mul 9511250 (.sub (.v 4) (.v 5)))) (.mul (-13746780) (.v 6))) (.mul (-3593074) (.sub (.v 7) (.v 5)))) (.mul 912448 (.v 8))) (.mul 50 (.v 6))) (.mul 250106 (.v 9))) (.mul 1679983 (.v 10))) (.mul (-4554459) (.v 11))) (.mul 1075819 (.v 12))) (.mul 176268 (.v 13))) (.mul 368158 (.v 14))) (.mul 457494 (.v 15))) (.k 0)
private noncomputable def fr73:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr74:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def fr75:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr76:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr77:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr78:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr79:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr80:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr81:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr82:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr83:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def fr84:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def fr85:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)
private noncomputable def fr86:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 1024))
private noncomputable def fr87:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr88:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def fr89:FQ.R:=.le (.v 3) (.k 512)
private noncomputable def fr90:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 3)
private noncomputable def fr91:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr92:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr93:FQ.R:=.eq (.v 11) (.mul 2 (.k 1024))
private noncomputable def fr94:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr95:FQ.R:=.eq (.v 11) (.mul 3 (.k 1024))
private noncomputable def fr96:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr97:FQ.R:=.le (.mul 4 (.k 1024)) (.v 11)
private noncomputable def fr98:FQ.R:=.le (.mul 4 (.k 1024)) (.v 8)
private noncomputable def fr99:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr100:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr101:FQ.R:=.le (.v 4) (.k 1025)
private noncomputable def fr102:FQ.R:=.le (.add (.k 1025) (.k 1)) (.v 4)
private noncomputable def fr103:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 512))
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.add (.k 512) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr105:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr106:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr107:FQ.R:=.le (.mul 3 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr108:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr109:FQ.R:=.le (.neg (.k 1024)) (.v 14)
private noncomputable def fr110:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def fr111:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 15)
private noncomputable def fr112:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr113:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def fr114:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr115:FQ.R:=.le (.v 17) (.mul 2 (.k 1024))
private noncomputable def fr116:FQ.R:=.le (.mul 2 (.k 1024)) (.v 13)
private noncomputable def fr117:FQ.R:=.le (.mul 1 (.k 1024)) (.v 15)
private noncomputable def fr118:FQ.R:=.le (.v 16) (.mul 2 (.k 1024))
private noncomputable def fr119:FQ.R:=.le (.v 17) (.mul 3 (.k 1024))
private noncomputable def fr120:FQ.R:=.le (.k 1024) (.v 14)
private noncomputable def fr121:FQ.R:=.le (.mul 6 (.k 1024)) (.v 15)
private noncomputable def fr122:FQ.R:=.le (.v 16) (.mul 3 (.k 1024))
private noncomputable def fr123:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr124:FQ.R:=.le (.mul 4 (.k 1024)) (.v 13)
private noncomputable def fr125:FQ.R:=.le (.mul 3 (.k 1024)) (.v 14)
private noncomputable def fr126:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr127:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr128:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr129:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr130:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fr131:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr132:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr133:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr134:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 1024))) (.v 14)
private noncomputable def fr135:FQ.R:=.le (.mul 2 (.k 1024)) (.v 11)
private noncomputable def fr136:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr137:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr138:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 13)
private noncomputable def fr139:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 1024))) (.v 14)
private noncomputable def fr140:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr141:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr142:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 1024))
private noncomputable def fr144:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 1024))
private noncomputable def fr145:FQ.R:=.le (.v 4) (.k 1023)
private noncomputable def fr146:FQ.R:=.le (.add (.k 1023) (.k 1)) (.v 4)
private noncomputable def fr147:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 511))
private noncomputable def fr148:FQ.R:=.le (.mul 2 (.add (.k 511) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr149:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr150:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 1024))
private noncomputable def fr151:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def fr152:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 1024))
private noncomputable def fr153:FQ.R:=.le (.v 4) (.k 819)
private noncomputable def fr154:FQ.R:=.le (.v 4) (.k 818)
private noncomputable def fr155:FQ.R:=.le (.add (.k 818) (.k 1)) (.v 4)
private noncomputable def fr156:FQ.R:=.le (.v 3) (.k 613)
private noncomputable def fr157:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 15)
private noncomputable def fr158:FQ.R:=.le (.add (.k 613) (.k 1)) (.v 3)
private noncomputable def fr159:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr160:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr161:FQ.R:=.le (.add (.k 819) (.k 1)) (.v 4)
private noncomputable def fr162:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 409))
private noncomputable def fr163:FQ.R:=.le (.mul 2 (.add (.k 409) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr164:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr165:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr166:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr167:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr168:FQ.R:=.le (.v 4) (.k 820)
private noncomputable def fr169:FQ.R:=.le (.add (.k 820) (.k 1)) (.v 4)
private noncomputable def fr170:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr171:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 1024))
private noncomputable def fr172:FQ.R:=.le (.mul 0 (.k 1024)) (.v 15)
private noncomputable def fr173:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr174:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 1024))
private noncomputable def fr176:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 340))
private noncomputable def fr177:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr178:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr179:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr180:FQ.R:=.le (.v 10) (.k 760)
private noncomputable def fr181:FQ.R:=.le (.v 9) (.k 3351)
private noncomputable def fr182:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 16)
private noncomputable def fr183:FQ.R:=.le (.v 3) (.k 1108)
private noncomputable def fr184:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr185:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 1024))
private noncomputable def fr186:FQ.R:=.le (.add (.k 1108) (.k 1)) (.v 3)
private noncomputable def fr187:FQ.R:=.le (.v 7) (.k 1366)
private noncomputable def fr188:FQ.R:=.le (.v 3) (.k 1109)
private noncomputable def fr189:FQ.R:=.le (.v 9) (.k 3406)
private noncomputable def fr190:FQ.R:=.le (.add (.k 1109) (.k 1)) (.v 3)
private noncomputable def fr191:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr192:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr193:FQ.R:=.le (.add (.k 1366) (.k 1)) (.v 7)
private noncomputable def fr194:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 341))
private noncomputable def fr195:FQ.R:=.le (.add (.k 3351) (.k 1)) (.v 9)
private noncomputable def fr196:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr197:FQ.R:=.le (.v 9) (.k 3355)
private noncomputable def fr198:FQ.R:=.le (.add (.k 760) (.k 1)) (.v 10)
private noncomputable def fr199:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 190))
private noncomputable def fr200:FQ.R:=.le (.mul 4 (.add (.k 190) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr201:FQ.R:=.le (.add (.k 3355) (.k 1)) (.v 9)
private noncomputable def fr202:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 189))
private noncomputable def fr203:FQ.R:=.le (.mul 4 (.add (.k 189) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr204:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr205:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr206:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr207:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr208:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr209:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr210:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr211:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr212:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr213:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr214:FQ.R:=.le (.mul 8 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr215:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 1024))
private noncomputable def fr216:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 1024))
private noncomputable def fr217:FQ.R:=.le (.mul 11 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr218:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 1024))
private noncomputable def fr219:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1023))
private noncomputable def fr220:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 1024))
private noncomputable def fr222:FQ.R:=.le (.mul 2 (.add (.k 1023) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr223:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr224:FQ.R:=.le (.v 4) (.k 2048)
private noncomputable def fr225:FQ.R:=.le (.add (.k 2048) (.k 1)) (.v 4)
private noncomputable def fr226:FQ.R:=.le (.v 7) (.k 4096)
private noncomputable def fr227:FQ.R:=.le (.add (.k 4096) (.k 1)) (.v 7)
private noncomputable def fr228:FQ.R:=.le (.v 3) (.k 2048)
private noncomputable def fr229:FQ.R:=.le (.add (.k 2048) (.k 1)) (.v 3)
private noncomputable def fr230:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1024))
private noncomputable def fr231:FQ.R:=.le (.mul 2 (.add (.k 1024) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr232:FQ.R:=.le (.mul 17 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[2,1824896,8912959,476390,600,2151638,500212,3359966,980857,10856695,980257,15656608,(-8471060),352536,736316,914988]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[2,1824896,8912959,476390,600,500212,3359966,980857,10856695,980257,15656608,(-8471060),352536,736316,2151638,914988]⟩,⟨[fr0,fr1,fr26,fr34,fr2,fr21,fr4,fr5,fr6,fr37,fr65,fr30,fr66,fr67,fr68,fr69],[2,1824896,352536,8273414,24115842,3037006,3513996,2151638,500212,3359966,5116420,19220146,15350348,4755625,736316,914988]⟩,⟨[fr0,fr1,fr26,fr27,fr34,fr2,fr21,fr4,fr6,fr37,fr65,fr30,fr66,fr67,fr16,fr17],[2,1824896,352536,736316,8273414,24115842,3037006,3513996,500212,3359966,5116420,19220146,15350348,4755625,2151638,914988]⟩,⟨[fr0,fr1,fr26,fr27,fr34,fr2,fr21,fr4,fr5,fr6,fr37,fr65,fr30,fr66,fr70,fr71],[2,1824896,352536,736316,8273414,24115842,3037006,3513996,2151638,500212,3359966,5116420,19220146,15350348,3840637,914988]⟩]
private theorem frk0:FQ.allOk 15 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr18,fr19,fr20,fr21,fr4,fr22,fr23,fr24,fr25],[0,1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr0,fr1,fr26,fr27,fr19,fr28,fr3,fr5,fr29,fr30,fr10,fr11,fr22,fr23,fr24,fr31,fr32],[18,16424064,3172824,6626844,128734961,39219819,4292910,19364742,2821925,44220269,44863669,147136262,11221840,106007810,(-41506265),8234892,1679983]⟩,⟨[fr0,fr1,fr26,fr27,fr19,fr3,fr5,fr8,fr30,fr10,fr11,fr22,fr23,fr24,fr31,fr33,fr32],[54,49272192,9518472,19880532,307190983,12878730,58094226,99866514,200387007,184524264,318105479,67528620,441326737,(-135806495),24704676,2821925,5039949]⟩,⟨[fr0,fr1,fr26,fr27,fr34,fr2,fr3,fr5,fr35,fr7,fr8,fr30,fr10,fr24,fr31,fr33,fr36],[6,5474688,1057608,2208948,653926,49100904,1430970,6454914,69484764,10079898,5496336,58822998,20502696,(-30603301),2744964,500212,76987944]⟩,⟨[fr0,fr1,fr26,fr27,fr18,fr2,fr19,fr28,fr3,fr5,fr35,fr37,fr11,fr24,fr31,fr38,fr39],[2,1824896,352536,736316,4421738,1761422,23051286,1832112,476990,2151638,2501060,5918176,30664768,(-4619125),914988,2558210,250106]⟩,⟨[fr0,fr1,fr26,fr27,fr34,fr2,fr19,fr3,fr5,fr35,fr7,fr8,fr10,fr11,fr24,fr31,fr40],[2,1824896,352536,736316,3750390,6763542,11709150,476990,2151638,7503180,3359966,11836352,11836352,10656288,(-4619125),914988,250106]⟩,⟨[fr0,fr1,fr26,fr27,fr19,fr41,fr3,fr5,fr42,fr37,fr9,fr11,fr24,fr31,fr38,fr43,fr44],[2,1824896,352536,736316,13051846,2400,476990,2151638,1320020,5038665,1759022,23163988,(-4619125),914988,1678699,3750390,250106]⟩,⟨[fr0,fr1,fr26,fr27,fr3,fr5,fr35,fr37,fr30,fr24,fr31,fr38,fr45,fr46,fr47,fr48,fr49],[58,52921984,10223544,21353164,13832710,62397502,1054322580,171627104,715357170,(-225336025),26534652,74188090,16391214,18276280,249650600,529379008,256974540]⟩,⟨[fr0,fr1,fr26,fr27,fr34,fr2,fr3,fr5,fr35,fr37,fr11,fr24,fr31,fr38,fr45,fr47,fr50],[2,1824896,352536,736316,25590982,845366,476990,2151638,23425596,5918176,652048,(-4619125),914988,2558210,250106,31972034,3417116]⟩,⟨[fr0,fr1,fr26,fr27,fr34,fr3,fr5,fr35,fr7,fr37,fr9,fr30,fr24,fr31,fr45,fr47,fr51],[2,1824896,352536,736316,16185000,476990,2151638,20008480,1184930,2175036,7486280,2571750,(-4619125),914988,250106,30704380,652048]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr3,fr5,fr7,fr24,fr31,fr45,fr46,fr52,fr53,fr54,fr55,fr56],[30,27373440,5288040,11044740,366998646,7154850,32274570,50399490,(-70916995),13724820,3914602,326024,499141950,313168160,177545280,392830390,725589560]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr19,fr3,fr5,fr35,fr7,fr8,fr10,fr11,fr24,fr31,fr45,fr57],[2,1824896,352536,736316,19768062,21710830,476990,2151638,1280,3359966,11835712,11836032,15657448,(-2118225),914988,16,500180]⟩,⟨[fr0,fr1,fr26,fr27,fr19,fr3,fr29,fr61,fr62,fr30,fr10,fr11,fr22,fr23,fr24,fr16,fr17],[24,21898752,4230432,8835792,93247408,5723880,962595,83571912,1679983,165359282,39312054,124288789,962595,174037037,(-44141800),25819656,10979856]⟩,⟨[fr0,fr18,fr19,fr20,fr21,fr4,fr22,fr23,fr63,fr25],[0,1,51,43,2,2,1,4,1,1]⟩,⟨[fr0,fr1,fr26,fr27,fr19,fr28,fr3,fr5,fr29,fr30,fr10,fr11,fr22,fr23,fr63,fr64,fr32],[18,16424064,3172824,6626844,128734961,39219819,4292910,19364742,2821925,44220269,44863669,147136262,11221840,106007810,41506265,8234892,1679983]⟩,⟨[fr0,fr1,fr26,fr27,fr19,fr3,fr5,fr7,fr8,fr30,fr10,fr11,fr22,fr23,fr63,fr64,fr33],[6,5474688,1057608,2208948,42905576,1430970,6454914,10079898,5496336,17225274,20502696,42251650,7503180,19729934,11356315,2744964,500212]⟩,⟨[fr72,fr68,fr69,fr34,fr2,fr21,fr4,fr13,fr6,fr7,fr8,fr73,fr65,fr74,fr16,fr75,fr76],[1,176268,368158,13746730,2441748,1524603,1763098,1075819,250106,1679983,6207407,9585673,2539910,912448,11720537,457494,7681274]⟩,⟨[fr72,fr68,fr69,fr34,fr2,fr21,fr4,fr13,fr6,fr37,fr73,fr74,fr81,fr82,fr83,fr84,fr85],[6,1057608,2208948,75010480,82583630,14227438,15658408,6454914,1500636,10079898,15349260,5474688,21845498,21852066,29315398,1475009,2744964]⟩,⟨[fr72,fr69,fr34,fr2,fr21,fr4,fr13,fr6,fr7,fr8,fr73,fr74,fr16,fr86,fr14,fr85,fr76],[6,2208948,82480380,9570668,14227438,15658408,6454914,1500636,10079898,1685702,37194758,5474688,80482862,1475009,1057608,2744964,51167464]⟩,⟨[fr72,fr1,fr69,fr19,fr21,fr4,fr13,fr6,fr7,fr87,fr83,fr86,fr14,fr85,fr88,fr54,fr89],[1,912448,368158,3609279,4823341,2295118,1075819,250106,1679983,2766718,10980012,(-1058870),176268,457494,4554459,5918176,10123022]⟩,⟨[fr72,fr1,fr69,fr34,fr2,fr3,fr13,fr6,fr7,fr83,fr86,fr14,fr85,fr47,fr88,fr54,fr90],[2,1824896,736316,15657108,35427462,476990,2151638,500212,3359966,11836352,1796537,352536,914988,33276130,9108918,11836352,15658408]⟩,⟨[fr72,fr34,fr102,fr103],[0,1,1,1]⟩,⟨[fr72,fr1,fr69,fr34,fr2,fr21,fr4,fr13,fr6,fr7,fr86,fr14,fr85,fr52,fr54,fr88,fr104],[6,5474688,2208948,31312916,60738132,14227438,15658408,6454914,1500636,10079898,1475009,1057608,2744964,37194758,35509056,27326754,51167464]⟩,⟨[fr72,fr1,fr19,fr21,fr4,fr13,fr6,fr7,fr8,fr9,fr123,fr88,fr124,fr125,fr121,fr126,fr127],[1,912448,14676151,7590059,7828554,1075819,250106,1679983,7828554,13746730,(-4235480),4554459,176268,368158,457494,15656458,19280166]⟩,⟨[fr72,fr1,fr34,fr21,fr4,fr13,fr6,fr7,fr42,fr123,fr88,fr124,fr125,fr121,fr47,fr54,fr128],[3,2737344,15656458,7113719,7829204,3227457,750318,5039949,25583732,2950018,13663377,528804,1104474,1372482,18597379,17754528,30369066]⟩,⟨[fr72,fr1,fr34,fr3,fr13,fr6,fr65,fr123,fr88,fr124,fr125,fr121,fr47,fr126,fr129,fr91,fr130],[1,912448,13746730,238495,1075819,250106,11795555,3593074,4554459,176268,368158,457494,16638065,3966351,5877379,1679983,5918176]⟩,⟨[fr72,fr1,fr34,fr2,fr3,fr13,fr6,fr7,fr9,fr123,fr88,fr124,fr125,fr121,fr47,fr131],[1,912448,7828554,11795555,238495,1075819,250106,1679983,5918176,3593074,4554459,176268,368158,457494,16638065,7829204]⟩,⟨[fr72,fr34,fr56,fr132],[0,1,1,1]⟩,⟨[fr72,fr1,fr34,fr2,fr21,fr4,fr13,fr6,fr7,fr108,fr88,fr124,fr125,fr121,fr52,fr54,fr133],[3,2737344,15656458,30369066,5638710,6354195,3227457,750318,5039949,1475009,13663377,528804,1104474,1372482,18597379,17754528,25583732]⟩,⟨[fr72,fr34,fr146,fr147],[0,1,1,1]⟩,⟨[fr72,fr19,fr20,fr21,fr4,fr81,fr141,fr86,fr148],[0,14,4,2,2,2,6,1,2]⟩,⟨[fr72,fr19,fr20,fr21,fr4,fr152,fr155,fr156],[0,28,12,4,4,(-1),4,12]⟩,⟨[fr72,fr1,fr34,fr20,fr3,fr13,fr6,fr7,fr88,fr152,fr14,fr109,fr157,fr54,fr128,fr155,fr158],[2,1824896,27493460,33276130,476990,2151638,500212,3359966,9108918,1796537,352536,736316,914988,11836352,68703592,11836352,15658408]⟩,⟨[fr72,fr34,fr161,fr162],[0,1,1,1]⟩,⟨[fr72,fr1,fr34,fr2,fr21,fr4,fr13,fr6,fr88,fr152,fr14,fr109,fr157,fr54,fr47,fr91,fr163],[6,5474688,31312916,60738132,14227438,15658408,6454914,1500636,27326754,1475009,1057608,2208948,2744964,35509056,37194758,10079898,51167464]⟩,⟨[fr72,fr34,fr161,fr162],[0,1,1,1]⟩]
private theorem frk1:FQ.allOk 16 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr72,fr1,fr34,fr2,fr21,fr4,fr13,fr6,fr7,fr88,fr152,fr14,fr109,fr157,fr54,fr47,fr169],[6,5474688,82480380,60738132,14227438,15658408,6454914,1500636,10079898,27326754,1475009,1057608,2208948,2744964,35509056,37194758,51167464]⟩,⟨[fr72,fr54,fr198,fr199],[0,2,1,1]⟩,⟨[fr72,fr54,fr198,fr199],[0,2,1,1]⟩,⟨[fr72,fr54,fr198,fr199],[0,2,1,1]⟩,⟨[fr72,fr54,fr198,fr199],[0,2,1,1]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr13,fr88,fr85,fr185,fr47,fr179,fr54,fr186,fr201,fr191,fr128,fr200],[2,1824896,352536,736316,15657108,2151638,9108918,914988,1796537,33276130,11836352,5116420,15658408,500212,476990,35904452,3359966]⟩,⟨[fr72,fr54,fr198,fr199],[0,2,1,1]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr3,fr13,fr88,fr85,fr185,fr47,fr179,fr54,fr186,fr201,fr192,fr200],[2,1824896,352536,736316,15657108,35904452,2151638,9108918,914988,1796537,33276130,11836352,5116420,15658408,500212,35427462,3359966]⟩,⟨[fr72,fr129,fr180,fr203],[0,2,1,1]⟩,⟨[fr72,fr61,fr198,fr202],[0,2,1,1]⟩,⟨[fr72,fr91,fr38],[0,1,1]⟩,⟨[fr72,fr54,fr91,fr220],[0,2,1,1]⟩,⟨[fr72,fr34,fr2,fr21,fr4,fr13,fr6,fr95,fr96,fr157,fr221,fr14,fr109,fr54,fr222,fr47,fr223],[6,31312916,60738132,14227438,15658408,6454914,1500636,23676962,1824896,2744964,1475009,1057608,2208948,15349260,51167464,37194758,10079898]⟩,⟨[fr72,fr2,fr19,fr3,fr13,fr6,fr7,fr174,fr95,fr96,fr157,fr221,fr14,fr109,fr54,fr222,fr224],[6,59307162,88072506,1430970,6454914,1500636,10079898,46975224,23676962,1824896,2744964,(-6354195),1057608,2208948,35509056,82480380,93946548]⟩,⟨[fr72,fr34,fr21,fr4,fr13,fr6,fr7,fr95,fr96,fr157,fr221,fr14,fr109,fr54,fr222,fr47,fr128],[6,31312916,14227438,15658408,6454914,1500636,10079898,23676962,1824896,2744964,1475009,1057608,2208948,35509056,51167464,37194758,60738132]⟩,⟨[fr72,fr34,fr2,fr21,fr4,fr13,fr6,fr73,fr95,fr96,fr157,fr221,fr14,fr109,fr129,fr91,fr231],[6,31312916,60738132,14227438,15658408,6454914,1500636,37194758,23676962,1824896,2744964,1475009,1057608,2208948,1685702,10079898,51167464]⟩]
private theorem frk2:FQ.allOk 16 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr0,fr1,fr26,fr27,fr34,fr3,fr5,fr35,fr7,fr58,fr8,fr59,fr30,fr10,fr11,fr24,fr31,fr60],[2,1824896,352536,736316,5455300,476990,2151638,7446668,3359966,10060752,1832112,10060752,8299330,6834232,5654168,(-4619125),914988,250106]⟩,⟨[fr72,fr68,fr69,fr34,fr2,fr19,fr77,fr21,fr4,fr13,fr6,fr7,fr78,fr74,fr16,fr79,fr75,fr80],[30,5288040,11044740,412401900,150188268,77877826,94320632,122304654,129459504,32274570,7503180,50399490,59181760,27373440,197744454,19233957,13724820,153502392]⟩,⟨[fr72,fr1,fr69,fr34,fr2,fr21,fr13,fr6,fr61,fr16,fr87,fr86,fr14,fr85,fr80,fr47,fr91,fr92],[14,12774272,5154212,149301052,78718492,39814238,15061466,3501484,82854464,62245206,43153168,6750129,2467752,6404916,63003816,60320238,23519762,63003816]⟩,⟨[fr72,fr69,fr34,fr2,fr19,fr77,fr21,fr4,fr13,fr6,fr37,fr78,fr86,fr14,fr85,fr80,fr93,fr94],[30,11044740,412401900,150188268,44278166,127920292,122304654,129459504,32274570,7503180,50399490,25582100,32958777,5288040,13724820,153502392,(-197744454),(-27373440)]⟩,⟨[fr72,fr69,fr34,fr2,fr19,fr77,fr21,fr4,fr13,fr6,fr37,fr78,fr86,fr14,fr85,fr80,fr95,fr96],[30,11044740,412401900,150188268,44278166,127920292,122304654,129459504,32274570,7503180,50399490,25582100,32958777,5288040,13724820,153502392,(-188619974),9124480]⟩,⟨[fr72,fr69,fr34,fr2,fr19,fr77,fr21,fr4,fr13,fr6,fr37,fr78,fr86,fr14,fr85,fr80,fr97,fr98],[30,11044740,412401900,150188268,44278166,127920292,122304654,129459504,32274570,7503180,50399490,25582100,32958777,5288040,13724820,153502392,170371014,27373440]⟩,⟨[fr72,fr16,fr86,fr80,fr99,fr100,fr101],[0,12,1,6,(-6),2,10]⟩,⟨[fr72,fr69,fr34,fr2,fr21,fr4,fr13,fr6,fr7,fr86,fr14,fr85,fr80,fr52,fr99,fr54,fr93,fr94],[10,3681580,137467300,50062756,40768218,43153168,10758190,2501060,16799830,10986259,1762680,4574940,51167464,(-6232022),(-51167464),59181760,(-65914818),(-9124480)]⟩,⟨[fr72,fr69,fr34,fr2,fr21,fr4,fr13,fr6,fr7,fr86,fr14,fr85,fr80,fr52,fr99,fr54,fr95,fr96],[30,11044740,412401900,150188268,122304654,129459504,32274570,7503180,50399490,32958777,5288040,13724820,153502392,(-18696066),(-153502392),177545280,(-188619974),9124480]⟩,⟨[fr72,fr69,fr34,fr2,fr21,fr4,fr13,fr6,fr7,fr86,fr14,fr85,fr80,fr52,fr99,fr54,fr97,fr98],[10,3681580,137467300,50062756,40768218,43153168,10758190,2501060,16799830,10986259,1762680,4574940,51167464,(-6232022),(-51167464),59181760,56790338,9124480]⟩,⟨[fr72,fr68,fr69,fr34,fr2,fr3,fr13,fr105,fr37,fr73,fr78,fr74,fr81,fr82,fr83,fr106,fr107,fr85],[2,352536,736316,53601900,49081024,476990,2151638,500212,3359966,3615784,500212,1824896,29160134,7284022,2551482,21660952,3118489,914988]⟩,⟨[fr72,fr1,fr34,fr2,fr21,fr4,fr13,fr6,fr7,fr8,fr73,fr16,fr108,fr14,fr109,fr113,fr111,fr114],[3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,1475009,528804,1104474,12791866,1372482,12791866]⟩,⟨[fr72,fr1,fr34,fr2,fr21,fr4,fr13,fr6,fr7,fr8,fr73,fr16,fr108,fr118,fr116,fr15,fr117,fr114],[3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,1475009,12791866,528804,1104474,1372482,12791866]⟩,⟨[fr72,fr1,fr34,fr2,fr21,fr4,fr13,fr6,fr7,fr8,fr73,fr16,fr108,fr122,fr116,fr120,fr121,fr114],[3,2737344,41240190,4785334,5638710,6354195,3227457,750318,5039949,842851,18597379,37504087,1475009,12791866,528804,1104474,1372482,12791866]⟩,⟨[fr72,fr34,fr2,fr21,fr4,fr13,fr6,fr37,fr73,fr9,fr74,fr108,fr137,fr138,fr139,fr135,fr140,fr114],[3,33662941,14035333,5638710,6354195,3227457,750318,5039949,97381,7577249,2737344,1475009,9249999,528804,1104474,6586935,1372482,4378242]⟩,⟨[fr72,fr19,fr20,fr77,fr21,fr4,fr16,fr141,fr142,fr143],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr72,fr19,fr20,fr77,fr21,fr4,fr16,fr141,fr142,fr144],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr72,fr19,fr20,fr77,fr21,fr4,fr16,fr142,fr86,fr145],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr72,fr19,fr20,fr21,fr4,fr16,fr141,fr142,fr86,fr92],[0,14,6,2,2,2,5,(-1),1,1]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr2,fr19,fr21,fr4,fr13,fr6,fr37,fr78,fr16,fr149,fr142,fr150,fr151],[30,27373440,5288040,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,170371014,127920292,(-153502392),32958777,13724820]⟩,⟨[fr72,fr19,fr77,fr21,fr4,fr16,fr142,fr152,fr153,fr127],[0,8,6,2,2,12,(-6),1,10,6]⟩,⟨[fr72,fr19,fr20,fr77,fr21,fr4,fr16,fr142,fr152,fr154],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr72,fr1,fr18,fr2,fr3,fr13,fr6,fr7,fr142,fr88,fr152,fr14,fr109,fr157,fr54,fr47,fr164,fr163],[2,1824896,15659708,35427462,476990,2151638,500212,3359966,15658408,40425734,(-2118065),352536,736316,914988,11836352,33276130,15658408,43153168]⟩,⟨[fr72,fr1,fr34,fr19,fr20,fr21,fr4,fr13,fr7,fr105,fr16,fr142,fr152,fr14,fr109,fr157,fr54,fr170],[2,1824896,134330296,85148590,762860,42355606,42832596,2151638,3359966,500212,97227706,(-53168312),18297809,352536,736316,914988,11836352,53668524]⟩,⟨[fr72,fr16,fr142,fr152,fr99,fr100,fr168],[0,12,(-6),1,(-6),2,10]⟩,⟨[fr72,fr1,fr34,fr2,fr3,fr13,fr6,fr7,fr142,fr88,fr152,fr14,fr109,fr157,fr54,fr52,fr99,fr169],[2,1824896,27493460,35427462,476990,2151638,500212,3359966,15658408,40425734,(-2118065),352536,736316,914988,11836352,33276130,15658408,43153168]⟩,⟨[fr72,fr1,fr34,fr2,fr19,fr21,fr4,fr13,fr6,fr61,fr16,fr142,fr152,fr14,fr109,fr157,fr91,fr92],[10,9124480,137467300,50062756,6232022,40768218,43153168,10758190,2501060,59181760,56790338,(-51167464),10986259,1762680,3681580,4574940,16799830,51167464]⟩,⟨[fr72,fr1,fr68,fr34,fr2,fr19,fr21,fr4,fr13,fr6,fr37,fr78,fr16,fr149,fr142,fr171,fr15,fr172],[30,27373440,5288040,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,170371014,127920292,(-153502392),32958777,11044740,13724820]⟩,⟨[fr72,fr1,fr69,fr34,fr3,fr13,fr7,fr105,fr37,fr78,fr81,fr173,fr142,fr174,fr88,fr175,fr14,fr172],[2,1824896,736316,24791494,476990,2151638,268648,500212,3091318,1884572,3124422,5326176,14594168,7066784,16992550,(-3118489),352536,914988]⟩,⟨[fr72,fr34,fr19,fr20,fr77,fr16,fr173,fr176],[0,5,3,3,3,4,1,6]⟩,⟨[fr72,fr19,fr8,fr81,fr173,fr142,fr88,fr177,fr178,fr179,fr180,fr181,fr164],[0,315,80,315,105,480,540,80,8,170,144,8,125]⟩,⟨[fr72,fr19,fr20,fr81,fr173,fr142,fr88,fr177,fr183],[0,12,8,4,4,12,8,3,12]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr3,fr13,fr8,fr142,fr184,fr88,fr85,fr185,fr178,fr47,fr180,fr181,fr186],[200,182489600,35253600,73631600,386155300,47699000,215163800,708549240,946092220,708549240,5637273200,91498800,3536315,189218444,3327613000,3069935392,139197244,8430109020]⟩,⟨[fr72,fr19,fr81,fr173,fr142,fr88,fr177,fr179,fr187,fr183],[0,12,12,4,12,8,5,8,8,20]⟩,⟨[fr72,fr18,fr173,fr142,fr88,fr177,fr127,fr188],[0,4,4,12,8,3,12,12]⟩,⟨[fr72,fr18,fr8,fr142,fr88,fr185,fr178,fr180,fr187,fr189,fr190],[0,20,40,20,40,5,4,72,40,4,180]⟩]
private theorem frk3:FQ.allOk 17 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr72,fr18,fr173,fr142,fr88,fr177,fr127,fr188],[0,4,4,12,8,3,12,12]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr2,fr77,fr13,fr88,fr85,fr185,fr178,fr47,fr179,fr54,fr180,fr191,fr190],[2,1824896,352536,736316,23160288,35904452,2501060,2151638,9108918,914988,4297597,500212,33276130,1832112,6834232,5643850,476990,45671128]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr13,fr142,fr88,fr85,fr178,fr47,fr179,fr54,fr180,fr187,fr186,fr191,fr128],[1,912448,176268,368158,1734420,1075819,1250530,7055519,457494,250106,16638065,10761780,3417116,2821925,7344664,14240370,238495,17952226]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr3,fr13,fr142,fr88,fr85,fr178,fr47,fr179,fr54,fr180,fr187,fr186,fr192],[1,912448,176268,368158,1734420,17952226,1075819,1250530,7055519,457494,250106,16638065,10761780,3417116,2821925,7344664,14240370,17713731]⟩,⟨[fr72,fr34,fr19,fr20,fr173,fr142,fr88,fr193,fr194],[0,2,3,3,1,3,2,3,3]⟩,⟨[fr72,fr1,fr68,fr69,fr3,fr13,fr105,fr81,fr142,fr184,fr88,fr177,fr85,fr178,fr47,fr54,fr195,fr196],[468,427025664,82493424,172297944,111615660,503483292,54430983,62518340,272828773,1333036795,8009291538,1041284756,214107192,43679558,7724096080,2332910788,18939067,3557085617]⟩,⟨[fr72,fr19,fr20,fr81,fr173,fr142,fr88,fr177,fr183],[0,12,8,4,4,12,8,3,12]⟩,⟨[fr72,fr18,fr105,fr142,fr184,fr88,fr177,fr186,fr197,fr127],[0,20,4,4,8,40,7,4,4,164]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr13,fr105,fr142,fr88,fr85,fr185,fr47,fr179,fr54,fr186,fr191,fr128,fr200],[1,912448,176268,368158,8078660,1075819,250106,250106,5054671,457494,1085848,16638065,5417964,2558210,10580370,238495,10198940,1679983]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr3,fr13,fr105,fr142,fr88,fr85,fr185,fr47,fr179,fr54,fr186,fr192,fr200],[1,912448,176268,368158,8078660,10198940,1075819,250106,250106,5054671,457494,1085848,16638065,5417964,2558210,10580370,9960445,1679983]⟩,⟨[fr72,fr18,fr173,fr142,fr88,fr177,fr127,fr188],[0,4,4,12,8,3,12,12]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr2,fr77,fr13,fr105,fr16,fr142,fr85,fr185,fr47,fr54,fr191,fr200,fr190],[2,1824896,352536,736316,26993248,20397880,5417964,2151638,500212,726586,(-4917752),914988,3526187,33276130,5116420,476990,3359966,26578704]⟩,⟨[fr72,fr34,fr19,fr20,fr16,fr173,fr92,fr194],[0,5,3,3,4,1,3,6]⟩,⟨[fr72,fr1,fr68,fr69,fr3,fr13,fr61,fr81,fr173,fr142,fr184,fr88,fr177,fr85,fr178,fr47,fr196,fr202],[4,3649792,705072,1472632,953980,4303276,36243864,15485212,3167,5011621,17266127,97292918,14240370,1829976,1000424,51067048,30934591,11287700]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr20,fr3,fr13,fr105,fr61,fr142,fr184,fr88,fr177,fr85,fr47,fr196,fr203],[2,1824896,352536,736316,3460876,1239850,476990,2151638,500212,5116420,500212,4232148,27037934,3118489,914988,32036280,15068076,3359966]⟩,⟨[fr72,fr34,fr19,fr20,fr77,fr16,fr173,fr176],[0,5,3,3,3,4,1,6]⟩,⟨[fr72,fr1,fr68,fr69,fr3,fr13,fr37,fr173,fr142,fr88,fr177,fr85,fr38,fr204,fr179,fr47,fr188,fr205],[8,7299584,1410144,2945264,1907960,8606552,23672704,33230680,134399396,172311744,26413701,3659952,10232840,1000424,76743160,133104520,31748804,24703116]⟩,⟨[fr72,fr1,fr68,fr69,fr20,fr3,fr13,fr37,fr142,fr88,fr177,fr85,fr38,fr206,fr207,fr204,fr47,fr208],[6,5474688,1057608,2208948,15656162,1430970,6454914,17754528,23830536,74987826,13857375,2744964,7674630,7944812,45212596,750318,38959632,36830052]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr2,fr77,fr3,fr13,fr37,fr142,fr88,fr85,fr185,fr38,fr204,fr47,fr190],[2,1824896,352536,736316,27493460,24923010,3417116,476990,2151638,5918176,(-916056),7276806,914988,2025551,2558210,250106,33276130,26578704]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr2,fr3,fr13,fr7,fr142,fr174,fr88,fr177,fr85,fr204,fr52,fr99,fr54],[2,1824896,352536,736316,27493460,7203874,476990,2151638,3359966,7943512,17719136,24995942,4619125,914988,250106,(-37600414),5442452,11836352]⟩,⟨[fr72,fr34,fr173,fr142,fr88,fr177,fr209,fr47,fr188],[0,14,4,12,8,3,6,6,12]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr2,fr77,fr3,fr13,fr37,fr142,fr88,fr85,fr185,fr38,fr210,fr47,fr190],[1,912448,176268,368158,18748850,17463625,458028,238495,1075819,2959088,(-1708558),1137343,457494,1950673,1279105,125053,19139125,17040942]⟩,⟨[fr72,fr34,fr2,fr174,fr170,fr52,fr99],[0,2,1,1,1,(-3),1]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr3,fr13,fr37,fr81,fr173,fr142,fr88,fr177,fr85,fr38,fr211,fr212,fr213],[6,5474688,1057608,2208948,39499670,1430970,6454914,17754528,98467782,56838532,157516080,115004786,21360555,2744964,7674630,20502696,1360608,1500636]⟩,⟨[fr72,fr1,fr68,fr69,fr20,fr3,fr13,fr37,fr81,fr173,fr142,fr88,fr177,fr85,fr38,fr211,fr212,fr213],[6,5474688,1057608,2208948,39499670,1430970,6454914,17754528,58968112,56838532,157516080,115004786,21360555,2744964,7674630,20502696,1360608,1500636]⟩,⟨[fr72,fr1,fr68,fr69,fr34,fr20,fr3,fr13,fr7,fr105,fr37,fr78,fr173,fr142,fr174,fr88,fr85,fr214],[2,1824896,352536,736316,21667072,3124422,476990,2151638,268648,500212,3091318,1884572,5326176,14594168,7066784,16992550,914988,3118489]⟩,⟨[fr72,fr68,fr69,fr34,fr2,fr19,fr21,fr4,fr13,fr6,fr37,fr78,fr149,fr142,fr93,fr94,fr157,fr215],[30,5288040,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,127920292,(-153502392),(-197744454),(-27373440),13724820,32958777]⟩,⟨[fr72,fr69,fr34,fr2,fr19,fr21,fr4,fr13,fr6,fr37,fr78,fr149,fr142,fr93,fr94,fr157,fr216,fr14],[30,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,127920292,(-153502392),(-197744454),(-27373440),13724820,32958777,5288040]⟩,⟨[fr72,fr68,fr69,fr34,fr20,fr3,fr13,fr7,fr105,fr37,fr78,fr173,fr142,fr174,fr93,fr94,fr157,fr217],[2,352536,736316,21667072,3124422,476990,2151638,268648,500212,3091318,1884572,5326176,14594168,7066784,15167654,(-1824896),914988,3118489]⟩,⟨[fr72,fr68,fr69,fr34,fr2,fr19,fr21,fr4,fr13,fr6,fr37,fr78,fr149,fr142,fr95,fr96,fr157,fr218],[30,5288040,11044740,284481608,22267976,44278166,250224946,1539212,32274570,7503180,50399490,25582100,127920292,(-153502392),(-188619974),9124480,13724820,32958777]⟩,⟨[fr72,fr34,fr19,fr20,fr77,fr173,fr95,fr219],[0,5,3,3,3,1,(-4),6]⟩,⟨[fr72,fr2,fr21,fr4,fr13,fr6,fr142,fr95,fr96,fr157,fr221,fr14,fr109,fr54,fr222,fr47,fr164,fr91],[30,397629408,39824274,46979124,32274570,7503180,93938748,306262306,9124480,13724820,(-8281413),5288040,11044740,177545280,412401900,311225454,93938748,50399490]⟩,⟨[fr72,fr34,fr2,fr3,fr13,fr6,fr7,fr142,fr95,fr96,fr157,fr221,fr14,fr109,fr54,fr47,fr164,fr225],[6,82480380,106282386,1430970,6454914,1500636,10079898,46975224,117627410,1824896,2744964,(-6354195),1057608,2208948,35509056,99828390,46975224,129459504]⟩,⟨[fr72,fr2,fr3,fr13,fr6,fr7,fr142,fr95,fr96,fr157,fr221,fr14,fr109,fr54,fr222,fr47,fr170,fr226],[6,106290186,1430970,6454914,1500636,10079898,(-3900),23669162,1824896,2744964,(-6354195),1057608,2208948,35509056,82488180,99832290,3900,46983024]⟩,⟨[fr72,fr19,fr21,fr4,fr142,fr95,fr221,fr222,fr164,fr209,fr227],[0,5,2,2,13,26,1,9,13,3,19]⟩,⟨[fr72,fr19,fr81,fr173,fr142,fr164,fr211],[0,3,3,1,2,1,2]⟩]
private theorem frk4:FQ.allOk 17 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr72,fr19,fr81,fr173,fr142,fr164,fr211],[0,3,3,1,2,1,2]⟩,⟨[fr72,fr2,fr3,fr4,fr13,fr6,fr7,fr142,fr95,fr96,fr157,fr221,fr14,fr109,fr54,fr47,fr166,fr207],[15,53766081,707958,2869467,16137285,3751590,25199745,5729184,70650773,4562240,6862410,(-14450754),2644020,5522370,88772640,134992632,97371291,103100475]⟩,⟨[fr72,fr19,fr21,fr4,fr142,fr95,fr221,fr166,fr228,fr127],[0,32,8,8,(-4),(-8),(-1),4,20,24]⟩,⟨[fr72,fr34,fr2,fr3,fr13,fr6,fr7,fr142,fr95,fr96,fr157,fr221,fr14,fr109,fr54,fr47,fr166,fr229],[6,82480380,106282386,1430970,6454914,1500636,10079898,(-17754528),(-11832094),1824896,2744964,9828243,1057608,2208948,35509056,99828390,17754528,64729752]⟩,⟨[fr72,fr34,fr20,fr142,fr174,fr95,fr52,fr99,fr230],[0,3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[fr72,fr2,fr3,fr13,fr7,fr105,fr81,fr142,fr95,fr96,fr157,fr221,fr14,fr109,fr54,fr52,fr99,fr231],[6,138255150,1430970,6454914,10079898,1500636,78492480,64982856,153642674,1824896,2744964,(-9355467),1057608,2208948,35509056,21335910,63482220,159472224]⟩,⟨[fr72,fr34,fr19,fr20,fr173,fr95,fr92,fr230],[0,5,3,3,1,(-4),3,6]⟩,⟨[fr72,fr68,fr69,fr34,fr20,fr3,fr13,fr7,fr105,fr37,fr78,fr173,fr142,fr174,fr95,fr96,fr157,fr232],[6,1057608,2208948,65001216,9373266,1430970,6454914,805944,1500636,9273954,5653716,15978528,43782504,21200352,47327858,1824896,2744964,9355467]⟩,⟨[fr72,fr68,fr69,fr34,fr2,fr21,fr13,fr6,fr7,fr37,fr78,fr74,fr173,fr149,fr142,fr174,fr98,fr157],[42,7403256,15462636,449094614,205041630,167900670,45184398,10504452,9589341,60969945,42207834,7572782,39309316,88958730,(-13238616),75188994,30750034,19214748]⟩]
private theorem frk5:FQ.allOk 17 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr72,fr1,fr34,fr2,fr19,fr77,fr21,fr4,fr13,fr6,fr7,fr78,fr16,fr108,fr14,fr109,fr110,fr111,fr112],[15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,32958777,2644020,5522370,19187799,6862410,19187799]⟩,⟨[fr72,fr1,fr34,fr2,fr19,fr77,fr21,fr4,fr13,fr6,fr7,fr78,fr16,fr108,fr115,fr116,fr15,fr117,fr112],[15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,32958777,19187799,2644020,5522370,6862410,19187799]⟩,⟨[fr72,fr1,fr34,fr2,fr19,fr77,fr21,fr4,fr13,fr6,fr7,fr78,fr16,fr108,fr119,fr116,fr120,fr121,fr112],[15,13686720,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,85185507,32958777,19187799,2644020,5522370,6862410,19187799]⟩,⟨[fr72,fr34,fr2,fr19,fr77,fr21,fr4,fr13,fr6,fr7,fr78,fr74,fr108,fr14,fr109,fr134,fr135,fr136,fr112],[15,206200950,75094134,38938913,47160316,28193550,31770975,16137285,3751590,25199745,29590880,13686720,32958777,2644020,59391,5462979,98872227,6862410,19187799]⟩,⟨[fr72,fr19,fr20,fr21,fr4,fr159,fr16,fr142,fr152,fr153,fr160],[0,14,6,2,2,6,12,(-6),1,10,6]⟩,⟨[fr72,fr165,fr166,fr167],[0,1,1,1]⟩,⟨[fr72,fr1,fr34,fr19,fr21,fr4,fr13,fr6,fr7,fr159,fr16,fr142,fr152,fr14,fr109,fr157,fr54,fr160,fr168],[6,5474688,82480380,43789418,34473482,35904452,6454914,1500636,10079898,60738132,94149510,(-60738132),11598031,1057608,2208948,2744964,35509056,60738132,50062756]⟩,⟨[fr72,fr165,fr182,fr167],[0,1,1,1]⟩,⟨[fr72,fr165,fr166,fr167],[0,1,1,1]⟩]
private theorem frk6:FQ.allOk 18 frc6=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At1024x65_0:Rules53 .p 1024 ⟨17952226,17713731,-16638065,4236130,9511250,-13746780,-3593074,0,912448,50,250106,1679983,-4554459,1075819,176268,368158,457494⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 0 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 1 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4,trivial⟩
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 0 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1,trivial⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,ue,erz,z0x0,z0x1,d1x0,d1x2,d1x3,trivial⟩
    ·rcases step53 p (5019) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d3x0,d5x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,z0x0,z0x1,d1x3,d3x0,d4x0,trivial⟩
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d3x0,d3x1,d3x5,ve,vr,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,h.oddLimit,un,ay,ez,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1,z0x2,trivial⟩
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 13 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 2 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 16 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,uk,cm,hg,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 1 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 17 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,gr,her,z0x1,z0x2,trivial⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 18 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x1,z0x2,d0x0,trivial⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (512) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 19 ⟨ζ,h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ef,her,z0x0,z0x1,z0x2,d2x0,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 20 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d4x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 2 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,hg,ef,z0x0,z0x1,z0x2,d0x0,d1x0,d3x1,d3x2,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 3 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 4 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 5 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1,trivial⟩
    ·rcases step53 r (1025) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 6 ⟨ζ,hg,z0x0,d0x0,d1x1,d1x3,d2x0,trivial⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (512) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 21 ⟨ζ,h.q.he.2,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 22 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d1x5,d3x0,d4x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 7 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 8 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 9 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 10 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 0 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 11 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,hX,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 1 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 12 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 2 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 13 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 23 ⟨ζ,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hk,g0x0,wax0,wax1,wax2,d1x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 24 ⟨ζ,h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 25 ⟨ζ,h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d2x1,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 26 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ue,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,trivial⟩
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 27 ⟨ζ,h.q.he.2,vr,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 28 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 3 ⟨ζ,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,hX,xmu,g0x0,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 14 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hs,rv,lmu,xmu,g0x0,y,d0x0,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 15 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 16 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (1023) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 17 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (511) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 29 ⟨ζ,h.q.he.2,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 30 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,d2x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 18 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,trivial⟩
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (819) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 20 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,d2x0,trivial⟩
      ·rcases step53 r (818) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 21 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 k (613) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 31 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d3x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 32 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,wax3,d0x0,d2x0,d3x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 4 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,d1x0,d4x0,trivial⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (409) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 33 ⟨ζ,h.q.he.2,d1x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 34 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,wax2,wax3,d0x0,d2x0,d3x0,d4x0,trivial⟩
       ·rcases splitGap53 h.q.hp (by decide) (409) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 35 ⟨ζ,h.q.he.2,d1x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 22 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0,d2x0,d3x0,d4x0,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 5 ⟨ζ,ay,d3x1,d4x0,trivial⟩
        ·rcases step53 r (820) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 6 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ya,hg,high.eq,wax0,wax1,wax2,wax3,d0x0,d4x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 0 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,wax3,d0x0,d2x0,d5x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 23 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,wax3,d0x0,d3x2,trivial⟩
      ·rcases step53 r (820) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 24 ⟨ζ,hg,high.eq,wax0,d2x1,d2x3,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 25 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0,d2x0,d2x1,d3x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 26 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,d0x1,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 27 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 28 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 29 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0,trivial⟩
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 T (760) with d4x0|d4x0
         ·rcases step53 p (3351) with d5x0|d5x0
          ·rcases step53 a (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 30 ⟨ζ,h.q.hv.1,un,ie,lm,high.eq,g0x0,wax0,d0x1,d2x0,d4x0,d5x0,d6x0,trivial⟩
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 7 ⟨ζ,ay,d6x0,d7x0,trivial⟩
            ·rcases step53 k (1108) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 31 ⟨ζ,h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d8x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 32 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,un,high.eq,high.w5,g0x0,wax1,eq7,d0x1,d1x0,d4x0,d5x0,d8x0,trivial⟩
          ·rcases step53 w (1366) with d6x0|d6x0
           ·rcases step53 k (1108) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 33 ⟨ζ,h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d2x0,d6x0,d7x0,trivial⟩
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 p (3406) with d10x0|d10x0
               ·rcases step53 k (1109) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 34 ⟨ζ,h.q.he.1,lm,high.eq,g0x0,wax0,d9x0,d11x0,trivial⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 35 ⟨ζ,h.q.he.1,un,high.eq,g0x0,eq7,d0x1,d4x0,d6x0,d10x0,d11x0,trivial⟩
               ·rcases step53 k (1109) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 0 ⟨ζ,h.q.he.1,lm,high.eq,g0x0,wax0,d9x0,d11x0,trivial⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d8x0,d11x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,high.eq,g0x0,wax1,d0x1,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d8x0,d9x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,high.eq,g0x0,wax1,d0x1,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d8x0,trivial⟩
           ·rcases splitGap53 h.q.hp (by decide) (341) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 4 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,lm,high.eq,g0x0,d6x0,d7x0,trivial⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d3x0,d5x0,d7x0,trivial⟩
         ·rcases step53 k (1108) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 6 ⟨ζ,h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d5x0,trivial⟩
          ·rcases step53 p (3355) with d6x0|d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 7 ⟨ζ,h.q.he.1,h.pay.floor,high.eq,high.w5,g0x0,wax0,d5x0,d6x0,d8x0,trivial⟩
             ·rcases splitGap53 h.modT (by decide) (190) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 1 ⟨ζ,d3x0,d4x0,d9x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.floor,high.eq,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d5x0,d7x0,d8x0,d9x0,trivial⟩
            ·rcases splitGap53 h.modT (by decide) (190) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 2 ⟨ζ,d3x0,d4x0,d8x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d5x0,d7x0,d8x0,trivial⟩
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (190) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 3 ⟨ζ,d3x0,d4x0,d9x0,trivial⟩
              ·rcases step53 k (1109) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 10 ⟨ζ,h.q.he.1,lm,high.eq,g0x0,wax0,d8x0,d10x0,trivial⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.floor,hg,high.eq,wax1,eq7,d1x0,d3x0,d7x0,d9x0,d10x0,trivial⟩
             ·rcases splitGap53 h.modT (by decide) (190) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 4 ⟨ζ,d3x0,d4x0,d9x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d5x0,d6x0,d7x0,d8x0,d9x0,trivial⟩
            ·rcases splitGap53 h.modT (by decide) (190) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 6 ⟨ζ,d3x0,d4x0,d8x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d5x0,d6x0,d7x0,d8x0,trivial⟩
        ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 12 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x2,d4x0,trivial⟩
         ·rcases step53 T (760) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (189) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,um,ie,lm,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d4x0,d6x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 8 ⟨ζ,d3x0,d5x0,d6x0,trivial⟩
          ·rcases splitGap53 h.modT (by decide) (189) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 9 ⟨ζ,um,d5x0,d6x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,wax1,d1x0,d4x0,d6x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 10 ⟨ζ,d0x0,d1x4,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 15 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0,trivial⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 k (1109) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d2x0,d3x0,d4x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d2x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax1,eq7,d0x0,d0x3,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,d0x3,d2x0,d2x1,d2x5,trivial⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (1109) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 20 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax1,eq7,d0x0,d0x3,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 22 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 23 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 24 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 25 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 26 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 27 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 28 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 29 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d0x0,trivial⟩
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (1023) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 30 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d2x0,trivial⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 11 ⟨ζ,d1x0,d4x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 12 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d5x0,trivial⟩
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 31 ⟨ζ,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0,trivial⟩
        ·rcases step53 r (2048) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 13 ⟨ζ,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 32 ⟨ζ,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d4x0,d6x0,trivial⟩
        ·rcases step53 w (4096) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 33 ⟨ζ,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d5x2,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 34 ⟨ζ,h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d2x0,d4x0,d5x1,d6x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 35 ⟨ζ,h.q.hv.1,ie,lm,high.eq,d4x0,d5x1,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 0 ⟨ζ,h.q.hv.1,ie,lm,high.eq,d4x0,d5x1,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 1 ⟨ζ,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d4x1,d4x2,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 8 ⟨ζ,ay,d4x1,d5x0,trivial⟩
        ·rcases step53 k (2048) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 2 ⟨ζ,h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d4x1,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 14 ⟨ζ,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d7x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 3 ⟨ζ,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d4x1,d6x0,trivial⟩
      ·rcases splitGap53 h.q.hp (by decide) (1024) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 4 ⟨ζ,h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d3x0,d3x1,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 5 ⟨ζ,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d3x1,d4x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (1024) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 6 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,d1x2,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 15 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,uv,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d1x1,d2x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 7 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 8 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
