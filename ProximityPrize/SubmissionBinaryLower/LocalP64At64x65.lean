import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18197858 (.sub (.v 0) (.v 1))) (.mul 17631811 (.v 1))) (.mul (-16560565) (.v 2))) (.mul 4208066 (.v 3))) (.mul 9475540 (.sub (.v 4) (.v 5)))) (.mul 5264852 (.v 6))) (.mul (-4210387) (.sub (.v 7) (.v 5)))) (.mul 1308050 (.v 8))) (.mul 248947 (.v 9))) (.mul 1570304 (.v 10))) (.mul 212862 (.v 11))) (.mul 73859 (.v 12))) (.mul 279253 (.v 13))) (.mul 473086 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def fr18:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fr19:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr21:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr22:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr23:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr24:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr25:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr26:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def fr27:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr29:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr30:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr31:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr32:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr33:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr35:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr36:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr37:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr39:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr40:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr43:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr44:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr45:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr46:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr47:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr48:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr50:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr51:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr52:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr53:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fr54:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr55:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr56:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr57:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def fr58:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr59:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr60:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr61:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18197858 (.sub (.v 0) (.v 1))) (.mul 17631811 (.v 1))) (.mul (-16560565) (.v 2))) (.mul 4208066 (.v 3))) (.mul 9475540 (.sub (.v 4) (.v 5)))) (.mul 5264852 (.v 6))) (.mul (-4210387) (.sub (.v 7) (.v 5)))) (.mul 1308050 (.v 8))) (.mul 50 (.v 6))) (.mul 248947 (.v 9))) (.mul 1570304 (.v 10))) (.mul (-3971663) (.v 15))) (.mul 212862 (.v 11))) (.mul 73859 (.v 12))) (.mul 279253 (.v 13))) (.mul 473086 (.v 14))) (.k 0)
private noncomputable def fr62:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr63:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr64:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 8)
private noncomputable def fr65:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def fr66:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr67:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr68:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr69:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr70:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr71:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr72:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18197858 (.sub (.v 0) (.v 1))) (.mul 17631811 (.v 1))) (.mul (-16560565) (.v 2))) (.mul 4208066 (.v 3))) (.mul 9475540 (.sub (.v 4) (.v 5)))) (.mul 5264852 (.v 6))) (.mul (-4210387) (.sub (.v 7) (.v 5)))) (.mul 1308050 (.v 8))) (.mul 50 (.v 6))) (.mul 248947 (.v 9))) (.mul 1570304 (.v 10))) (.mul (-3971663) (.v 16))) (.mul 212862 (.v 11))) (.mul 73859 (.v 12))) (.mul 279253 (.v 13))) (.mul 473086 (.v 14))) (.k 0)
private noncomputable def fr73:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 8)
private noncomputable def fr74:FQ.R:=.le (.k 64) (.v 16)
private noncomputable def fr75:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr76:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr77:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr78:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr79:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr80:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr81:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr82:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr83:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr84:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr85:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr86:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr87:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def fr88:FQ.R:=.le (.mul 1 (.k 64)) (.v 14)
private noncomputable def fr89:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr90:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def fr91:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr92:FQ.R:=.le (.mul 6 (.k 64)) (.v 14)
private noncomputable def fr93:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def fr94:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr95:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr96:FQ.R:=.eq (.v 15) (.k 64)
private noncomputable def fr97:FQ.R:=.le (.mul 4 (.k 64)) (.v 12)
private noncomputable def fr98:FQ.R:=.le (.mul 3 (.k 64)) (.v 13)
private noncomputable def fr99:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 13)
private noncomputable def fr100:FQ.R:=.le (.mul 2 (.k 64)) (.v 16)
private noncomputable def fr101:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr102:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 12)
private noncomputable def fr103:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 13)
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.k 64)) (.v 15)
private noncomputable def fr105:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr106:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr107:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr108:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 64))
private noncomputable def fr109:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 64))
private noncomputable def fr110:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr111:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr112:FQ.R:=.le (.v 3) (.k 37)
private noncomputable def fr113:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr114:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr115:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 3)
private noncomputable def fr116:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr117:FQ.R:=.eq (.v 16) (.k 64)
private noncomputable def fr118:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr119:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr120:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr121:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr122:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr123:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr124:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr125:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr126:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr127:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr128:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr129:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr130:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr131:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr132:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr133:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr134:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr135:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr136:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr137:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def fr138:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr139:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr140:FQ.R:=.le (.v 10) (.k 49)
private noncomputable def fr141:FQ.R:=.le (.v 9) (.k 149)
private noncomputable def fr142:FQ.R:=.le (.v 3) (.k 68)
private noncomputable def fr143:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr144:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr145:FQ.R:=.le (.v 9) (.k 204)
private noncomputable def fr146:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fr147:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 64))
private noncomputable def fr148:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr149:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fr150:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 3)
private noncomputable def fr151:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr152:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr153:FQ.R:=.le (.add (.k 49) (.k 1)) (.v 10)
private noncomputable def fr154:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 12))
private noncomputable def fr155:FQ.R:=.le (.v 9) (.k 155)
private noncomputable def fr156:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr157:FQ.R:=.le (.add (.k 155) (.k 1)) (.v 9)
private noncomputable def fr158:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 17)))
private noncomputable def fr159:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr160:FQ.R:=.le (.sub (.v 15) (.v 17)) (.mul 2 (.k 1))
private noncomputable def fr161:FQ.R:=.le (.sub (.v 15) (.v 17)) (.v 15)
private noncomputable def fr162:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 15) (.v 17))
private noncomputable def fr163:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr164:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr165:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr166:FQ.R:=.le (.v 9) (.k 176)
private noncomputable def fr167:FQ.R:=.le (.add (.k 176) (.k 1)) (.v 9)
private noncomputable def fr168:FQ.R:=.le (.sub (.v 15) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr169:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 17))
private noncomputable def fr170:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 11))
private noncomputable def fr171:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr172:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr173:FQ.R:=.le (.v 9) (.k 138)
private noncomputable def fr174:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr175:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr176:FQ.R:=.le (.v 9) (.k 509)
private noncomputable def fr177:FQ.R:=.le (.add (.k 509) (.k 1)) (.v 9)
private noncomputable def fr178:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr179:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr180:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr181:FQ.R:=.eq (.v 16) (.mul 2 (.k 64))
private noncomputable def fr182:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr183:FQ.R:=.eq (.v 16) (.mul 3 (.k 64))
private noncomputable def fr184:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr185:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr186:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def fr187:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr188:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr189:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17575578 (.sub (.v 0) (.v 1))) (.mul 17575478 (.v 1))) (.mul (-27278303) (.v 2))) (.mul 4233488 (.v 3))) (.mul 9406263 (.sub (.v 4) (.v 5)))) (.mul (-13639151) (.v 6))) (.mul (-4438593) (.sub (.v 7) (.v 5)))) (.mul 1366065 (.v 8))) (.mul 248150 (.v 9))) (.mul 1570668 (.v 10))) (.mul 25803 (.v 11))) (.mul 187104 (.v 12))) (.mul 503770 (.v 13))) (.k 0)
private noncomputable def fr190:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr191:FQ.R:=.le (.mul 0 (.k 64)) (.v 13)
private noncomputable def fr192:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fr193:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fr194:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr195:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr196:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr197:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fr198:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr199:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr200:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr201:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr202:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr203:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr204:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr205:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr206:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr207:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr208:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr209:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr210:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr211:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr212:FQ.R:=.le (.v 9) (.k 219)
private noncomputable def fr213:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr214:FQ.R:=.le (.v 14) (.k 3)
private noncomputable def fr215:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 14)
private noncomputable def fr216:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr217:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr218:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr219:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 9)
private noncomputable def fr220:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr221:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr222:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr223:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fr224:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr225:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17575578 (.sub (.v 0) (.v 1))) (.mul 17575478 (.v 1))) (.mul (-27278303) (.v 2))) (.mul 4233488 (.v 3))) (.mul 9406263 (.sub (.v 4) (.v 5)))) (.mul (-13639151) (.v 6))) (.mul (-4438593) (.sub (.v 7) (.v 5)))) (.mul 1366065 (.v 8))) (.mul 18606572 (.v 6))) (.mul 248150 (.v 9))) (.mul 1570668 (.v 10))) (.mul (-3687090) (.v 14))) (.mul 25803 (.v 11))) (.mul 187104 (.v 12))) (.mul 503770 (.v 13))) (.k 0)
private noncomputable def fr226:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr227:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 8)
private noncomputable def fr228:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr229:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr230:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr231:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17575578 (.sub (.v 0) (.v 1))) (.mul 17575478 (.v 1))) (.mul (-27278303) (.v 2))) (.mul 4233488 (.v 3))) (.mul 9406263 (.sub (.v 4) (.v 5)))) (.mul (-13639151) (.v 6))) (.mul (-4438593) (.sub (.v 7) (.v 5)))) (.mul 1366065 (.v 8))) (.mul 18606572 (.v 6))) (.mul 248150 (.v 9))) (.mul 1570668 (.v 10))) (.mul (-3687090) (.v 15))) (.mul 25803 (.v 11))) (.mul 187104 (.v 12))) (.mul 503770 (.v 13))) (.k 0)
private noncomputable def fr232:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr233:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr234:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fr235:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr236:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fr237:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr238:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr239:FQ.R:=.le (.mul 1 (.k 64)) (.v 13)
private noncomputable def fr240:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def fr241:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def fr242:FQ.R:=.le (.mul 6 (.k 64)) (.v 13)
private noncomputable def fr243:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def fr244:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def fr245:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr246:FQ.R:=.le (.mul 3 (.k 64)) (.v 12)
private noncomputable def fr247:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 11)
private noncomputable def fr248:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 12)
private noncomputable def fr249:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr250:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 11)
private noncomputable def fr251:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 64))) (.v 12)
private noncomputable def fr252:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def fr253:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 15))) (.v 13)
private noncomputable def fr254:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr255:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr256:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def fr257:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def fr258:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr259:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def fr260:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr261:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr262:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 16)))
private noncomputable def fr263:FQ.R:=.le (.sub (.v 14) (.v 16)) (.mul 2 (.k 1))
private noncomputable def fr264:FQ.R:=.le (.sub (.v 14) (.v 16)) (.v 14)
private noncomputable def fr265:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 14) (.v 16))
private noncomputable def fr266:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr267:FQ.R:=.le (.sub (.v 14) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr268:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fr269:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fr270:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 9))
private noncomputable def fr271:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 9))
private noncomputable def fr272:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr273:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr274:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fr275:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr276:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr277:FQ.R:=.eq (.v 15) (.mul 2 (.k 64))
private noncomputable def fr278:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr279:FQ.R:=.eq (.v 15) (.mul 3 (.k 64))
private noncomputable def fr280:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[6,7848300,81270807,29162165,3396282,1277172,1493682,9421824,6301958,7171545,5472935,44208760,18946438,443154,1675518,2838516]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[6,7848300,81270807,29162165,3396282,1493682,9421824,6301958,7171545,5472935,44208760,18946438,443154,1675518,1277172,2838516]⟩,⟨[fr0,fr37,fr51],[0,1,1]⟩,⟨[fr0,fr1,fr18,fr2,fr3,fr4,fr5,fr6,fr23,fr35,fr8,fr55,fr12,fr56,fr57,fr58],[3,3924150,221577,15794556,11844615,1698141,638586,746841,4710912,3972749,2400886,22854473,15795459,7106655,837759,1419258]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr6,fr23,fr35,fr8,fr55,fr12,fr56,fr16,fr17],[3,3924150,221577,837759,15794556,11844615,1698141,746841,4710912,3972749,2400886,22854473,15795459,7106655,638586,1419258]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr6,fr23,fr35,fr8,fr55,fr12,fr59,fr60],[3,3924150,221577,837759,15794556,11844615,1698141,638586,746841,4710912,3972749,2400886,22854473,15795459,5687397,1419258]⟩,⟨[fr189,fr1,fr192,fr193,fr2,fr20,fr4,fr6,fr22,fr23,fr194,fr195,fr196,fr25,fr197,fr198],[1,1366065,25803,187104,86746192,70623205,100,248150,1826334,1570668,97901508,2483835,33510431,(-6026042),503770,2483835]⟩,⟨[fr189,fr1,fr192,fr193,fr21,fr15,fr4,fr199,fr34,fr194,fr10,fr11,fr196,fr25,fr197,fr200],[3,4098195,77409,561312,6667256,1791562,300,482672,3188294,3084129,7736762,28305000,19209987,(-6758240),1511310,261778]⟩,⟨[fr189,fr1,fr192,fr193,fr21,fr4,fr201,fr194,fr10,fr11,fr195,fr196,fr25,fr197,fr202,fr200],[9,12294585,232227,1683936,22811491,900,7895370,18026792,6584790,91800747,3271380,55785582,(-22205408),4533930,482672,785334]⟩,⟨[fr189,fr1,fr192,fr193,fr3,fr4,fr203,fr7,fr34,fr35,fr194,fr10,fr25,fr197,fr202,fr204],[12,16392780,309636,2245248,98734736,1200,148731972,18848016,138854824,138798784,128872772,29834040,(-63531707),6045240,992600,163620972]⟩,⟨[fr189,fr1,fr192,fr193,fr2,fr20,fr28,fr4,fr203,fr23,fr194,fr11,fr25,fr197,fr37,fr205],[1,1366065,25803,187104,3127808,2503362,4670,100,1240750,2483835,30003,16116581,(-2299122),503770,913167,124075]⟩,⟨[fr189,fr1,fr192,fr193,fr2,fr4,fr7,fr23,fr35,fr194,fr10,fr11,fr25,fr197,fr209,fr210],[1,1366065,25803,187104,30603,100,316652,1254016,1209548,30003,625045,12394331,(-2299122),503770,1861125,124075]⟩,⟨[fr189,fr1,fr192,fr193,fr4,fr203,fr23,fr194,fr25,fr197,fr37,fr211,fr43,fr212,fr213,fr214],[58,79231770,1496574,10852032,5800,1046079539,144062430,709754913,(-224017266),29218660,52963686,16263169,872386661,18133638,472809442,254973981]⟩,⟨[fr189,fr1,fr192,fr193,fr120,fr4,fr203,fr23,fr194,fr11,fr25,fr197,fr37,fr211,fr43,fr215],[1,1366065,25803,187104,11758857,100,11169085,2483835,32338,1227581,(-2299122),503770,913167,124075,24790803,1243085]⟩,⟨[fr189,fr1,fr192,fr193,fr4,fr203,fr7,fr216,fr34,fr217,fr25,fr197,fr202,fr211,fr43,fr218],[59,80597835,1522377,11039136,5900,83162650,92669412,242740407,241579872,534672402,(-117038148),29722430,3722010,1737410,1609419877,630728779]⟩,⟨[fr189,fr1,fr192,fr193,fr3,fr4,fr7,fr25,fr197,fr211,fr44,fr220,fr46,fr221,fr47,fr48],[1,1366065,25803,187104,12364328,100,1570668,(-2299122),503770,124075,27278303,9926000,4967670,13018776,23565751,1227581]⟩,⟨[fr189,fr1,fr192,fr193,fr3,fr4,fr7,fr25,fr197,fr222,fr44,fr220,fr46,fr221,fr47,fr48],[1,1366065,25803,187104,12364328,100,1570668,(-2299122),503770,124075,27278303,8685250,4967670,13018776,23565751,3709081]⟩,⟨[fr189,fr1,fr192,fr193,fr2,fr4,fr199,fr23,fr50,fr194,fr10,fr11,fr195,fr196,fr25,fr191],[84,114749460,2167452,15716736,237388988,8400,10169991,46539240,3558203,454437910,183452118,735017653,10169991,308629241,(-144825260),42316680]⟩,⟨[fr189,fr1,fr192,fr193,fr3,fr4,fr203,fr34,fr35,fr50,fr194,fr10,fr52,fr223,fr37,fr204],[12,16392780,309636,2245248,57045536,1200,163620972,92202624,163613784,992600,163613772,56040,63531707,6045240,4974384,163620972]⟩,⟨[fr189,fr1,fr192,fr193,fr2,fr28,fr4,fr203,fr23,fr194,fr11,fr196,fr52,fr223,fr37,fr205],[1,1366065,25803,187104,1876127,4670,100,1240750,2483835,30003,14864900,1251681,2299122,503770,913167,124075]⟩,⟨[fr189,fr1,fr192,fr193,fr2,fr4,fr7,fr23,fr35,fr194,fr10,fr11,fr52,fr223,fr209,fr210],[1,1366065,25803,187104,30603,100,316652,1254016,1209548,30003,625045,12394331,2299122,503770,1861125,124075]⟩,⟨[fr189,fr1,fr192,fr193,fr2,fr20,fr21,fr28,fr15,fr4,fr199,fr10,fr11,fr52,fr223,fr200],[3,4098195,77409,561312,14531711,35231680,9751385,1594147,1791562,300,482672,6142615,47514987,6758240,1511310,261778]⟩,⟨[fr225,fr192,fr193,fr3,fr21,fr226,fr62,fr63,fr6,fr23,fr35,fr227,fr66,fr228,fr68,fr224],[1,25803,187104,24661414,5720338,1401542,2423413,2423513,248150,1570668,1826334,1366065,10037579,2321025,5070158,503770]⟩,⟨[fr225,fr192,fr193,fr3,fr21,fr62,fr63,fr6,fr23,fr35,fr227,fr66,fr228,fr68,fr69,fr223],[6,154818,1122624,136756148,20306608,17343562,17344162,1488900,9424008,10958004,8196390,63028558,13926150,33224032,2321849,3022620]⟩,⟨[fr225,fr193,fr3,fr62,fr63,fr6,fr7,fr34,fr35,fr227,fr229,fr66,fr70,fr5,fr223,fr230],[6,1122624,36075326,17343562,17344162,1488900,9424008,34682624,64488644,8196390,80374214,29804526,2321849,154818,3022620,47150182]⟩,⟨[fr225,fr1,fr3,fr94,fr4,fr6,fr23,fr9,fr66,fr233,fr80,fr95,fr244,fr245,fr246,fr242],[15,20490975,194364765,4713429,1500,3722250,23560020,13697505,74511315,(-44648604),33933547,99464521,55306350,387045,2806560,7556550]⟩,⟨[fr225,fr1,fr2,fr3,fr62,fr63,fr6,fr244,fr111,fr5,fr18,fr19,fr116,fr43,fr46,fr51],[6,8196390,76954708,53420982,17343562,17344162,1488900,22122540,2321849,154818,1122624,3022620,47150182,94293170,29806020,9424008]⟩,⟨[fr225,fr1,fr192,fr2,fr3,fr62,fr63,fr6,fr7,fr244,fr123,fr13,fr191,fr127,fr43,fr46],[6,8196390,154818,76954708,53420982,17343562,17344162,1488900,9424008,22122540,2321849,1122624,3022620,47150182,94293170,29806020]⟩,⟨[fr225,fr46,fr153,fr154],[0,2,1,1]⟩,⟨[fr225,fr1,fr192,fr193,fr66,fr244,fr223,fr147,fr43,fr143,fr46,fr156,fr150,fr157,fr148,fr151],[4,5464260,103212,748416,19869684,14748360,2015080,4438593,89243528,19870680,7305336,6282672,34688324,992600,400,90171996]⟩,⟨[fr225,fr1,fr192,fr193,fr4,fr244,fr223,fr147,fr43,fr139,fr143,fr46,fr156,fr150,fr157,fr152],[4,5464260,103212,748416,70302312,14748360,2015080,4438593,109113212,19869684,39740364,7305336,6282672,34688324,992600,70301912]⟩,⟨[fr225,fr20,fr66,fr266,fr244,fr138,fr146,fr126,fr164],[0,20,20,4,16,5,20,4,12]⟩]
private theorem frk0:FQ.allOk 15 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr4,fr5,fr6,fr22,fr23,fr11,fr24,fr25,fr26,fr27],[2,2616100,147718,558506,85283293,313830605,207974863,1132094,425724,497894,4249090,3140608,69488436,5265153,(-12634339),946172,5265153]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr28,fr4,fr5,fr29,fr30,fr10,fr11,fr25,fr26,fr31],[18,23544900,1329462,5026554,409600360,374353318,53539702,28332242,10188846,3831516,2910742,10762262,23391464,280679298,(-40460821),8515548,1570304]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr4,fr5,fr30,fr10,fr11,fr24,fr25,fr26,fr32,fr31],[54,70634700,3988386,15079662,1249761482,1253473434,230476914,30566538,11494548,62564622,24757638,902593566,4651068,(-133025431),25546644,2910742,4710912]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr21,fr4,fr5,fr33,fr7,fr34,fr35,fr10,fr25,fr26,fr32,fr36],[12,15696600,886308,3351036,101465360,26858448,6792564,2554344,145831896,18843648,108686496,105251940,33308196,(-62774257),5677032,995788,160768716]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr20,fr28,fr4,fr5,fr33,fr23,fr11,fr25,fr26,fr37,fr38],[2,2616100,147718,558506,43548165,502532,25447382,572426,1132094,425724,2489470,5265153,31773726,(-4593503),946172,2124545,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr28,fr4,fr5,fr33,fr7,fr23,fr10,fr11,fr25,fr26,fr39],[2,2616100,147718,558506,28335004,5481472,5827707,1132094,425724,7468410,2578054,562554,4702599,11857966,(-4593503),946172,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr28,fr4,fr5,fr23,fr11,fr24,fr25,fr26,fr37,fr40,fr41],[2,2616100,147718,558506,35577223,14484438,2068427,1132094,425724,5265153,23802784,502532,(-4593503),946172,2124545,3482939,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr28,fr4,fr5,fr33,fr23,fr11,fr25,fr26,fr37,fr42,fr43],[2,2616100,147718,558506,13674525,2992002,5551366,1132094,425724,19915760,5265153,1900086,(-4593503),946172,2124545,248947,29320958]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr7,fr25,fr26,fr42,fr44,fr45,fr46,fr47,fr48],[2,2616100,147718,558506,11774439,24807848,1132094,425724,3140608,(-4593503),946172,248947,33121130,19915760,10530306,47282972,1900086]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr28,fr4,fr5,fr33,fr23,fr11,fr25,fr26,fr37,fr49,fr43],[2,2616100,147718,558506,18653465,502532,5551366,1132094,425724,17426290,5265153,6879026,(-4593503),946172,2124545,248947,19363078]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr7,fr25,fr26,fr49,fr44,fr45,fr46,fr47,fr48],[2,2616100,147718,558506,11774439,24807848,1132094,425724,3140608,(-4593503),946172,248947,33121130,17426290,10530306,47282972,6879026]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr4,fr29,fr23,fr50,fr10,fr11,fr24,fr25,fr16,fr17],[56,73250800,4136104,15638168,1119893179,1005604730,295935554,31698632,6531059,28657240,2469991,133586990,684943418,6531059,(-96674952),11920272,26492816]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr21,fr4,fr5,fr33,fr34,fr35,fr50,fr10,fr52,fr53,fr37,fr36],[12,15696600,886308,3351036,66612780,103534124,6792564,2554344,160768716,20061364,88323544,995788,3434556,62774257,5677032,5055264,160768716]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr20,fr28,fr4,fr5,fr33,fr23,fr11,fr52,fr53,fr37,fr38],[2,2616100,147718,558506,43548165,502532,25447382,572426,1132094,425724,2489470,5265153,31773726,4593503,946172,2124545,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr28,fr4,fr5,fr33,fr7,fr23,fr10,fr11,fr52,fr53,fr39],[2,2616100,147718,558506,28335004,5481472,5827707,1132094,425724,7468410,2578054,562554,4702599,11857966,4593503,946172,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr28,fr54,fr4,fr5,fr23,fr11,fr52,fr53,fr37,fr40,fr41],[2,2616100,147718,558506,36582287,16494566,1063363,502532,1132094,425724,5265153,24807848,4593503,946172,2124545,3482939,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr33,fr7,fr34,fr35,fr10,fr11,fr52,fr53,fr42],[2,2616100,147718,558506,19225891,2992002,1132094,425724,19915760,3140608,18790652,18218226,5551366,1900086,4593503,946172,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr33,fr7,fr34,fr35,fr10,fr11,fr52,fr53,fr49],[2,2616100,147718,558506,24204831,502532,1132094,425724,17426290,3140608,8832772,8260346,5551366,6879026,4593503,946172,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr28,fr54,fr4,fr5,fr29,fr10,fr11,fr52,fr53,fr31],[18,23544900,1329462,5026554,425743753,395877842,53539702,12188849,10762262,10188846,3831516,2910742,39534857,280679298,40460821,8515548,1570304]⟩,⟨[fr61,fr18,fr19,fr3,fr62,fr63,fr5,fr6,fr23,fr35,fr8,fr64,fr65,fr66,fr67,fr68,fr60],[1,73859,279253,16407577,1751996,2318043,212862,248947,1570304,660221,1464324,1308050,3556313,6628172,6219926,1363270,473086]⟩,⟨[fr61,fr18,fr19,fr2,fr3,fr62,fr63,fr5,fr6,fr23,fr35,fr64,fr65,fr66,fr67,fr69,fr53],[1,73859,279253,2053486,12990821,2240104,2806151,212862,248947,1570304,2124545,1308050,5407691,3211416,8071304,351059,473086]⟩,⟨[fr61,fr19,fr3,fr62,fr63,fr5,fr6,fr22,fr23,fr35,fr64,fr65,fr66,fr70,fr13,fr53,fr71],[1,279253,6973003,2240104,2806151,212862,248947,2053486,1570304,71059,1308050,13478995,5264902,351059,73859,473086,8071304]⟩,⟨[fr61,fr1,fr2,fr3,fr94,fr4,fr5,fr6,fr7,fr8,fr9,fr80,fr95,fr96,fr97,fr98,fr92],[6,7848300,31589412,49442031,1333428,3396282,1277172,1493682,9421824,19914684,5838117,7531822,34618051,23829978,443154,1675518,2838516]⟩,⟨[fr61,fr1,fr2,fr3,fr62,fr63,fr5,fr6,fr66,fr96,fr111,fr13,fr57,fr58,fr116,fr46,fr51],[1,1308050,8000245,15115366,2240104,2806151,212862,248947,5335961,3971663,351059,73859,279253,473086,8071304,5265153,1570304]⟩,⟨[fr61,fr1,fr18,fr2,fr3,fr62,fr63,fr5,fr6,fr7,fr66,fr96,fr123,fr14,fr17,fr127,fr46],[1,1308050,73859,8000245,15115366,2240104,2806151,212862,248947,1570304,5335961,3971663,351059,279253,473086,8071304,5265153]⟩,⟨[fr61,fr46,fr153,fr154],[0,2,1,1]⟩,⟨[fr61,fr1,fr18,fr19,fr5,fr66,fr96,fr53,fr147,fr143,fr43,fr46,fr156,fr150,fr157,fr148,fr151],[4,5232200,295436,1117012,851448,21059608,15886652,1892344,4210387,21060612,45182652,8498180,6281216,33673812,995788,2264188,93851040]⟩,⟨[fr61,fr1,fr18,fr19,fr4,fr5,fr96,fr53,fr147,fr139,fr143,fr43,fr46,fr156,fr150,fr157,fr152],[4,5232200,295436,1117012,72791432,851448,15886652,1892344,4210387,21059608,42120220,66242260,8498180,6281216,33673812,995788,70527244]⟩,⟨[fr61,fr51,fr37],[0,1,1]⟩,⟨[fr61,fr20,fr66,fr163,fr96,fr138,fr146,fr126,fr164],[0,20,20,4,16,5,20,4,12]⟩,⟨[fr61,fr20,fr66,fr163,fr96,fr138,fr146,fr126,fr164],[0,20,20,4,16,5,20,4,12]⟩,⟨[fr61,fr171,fr140,fr172],[0,2,1,1]⟩]
private theorem frk1:FQ.allOk 16 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr72,fr19,fr2,fr3,fr54,fr62,fr5,fr6,fr7,fr34,fr30,fr73,fr74,fr75,fr70,fr13,fr53,fr76],[1,279253,8422339,5568110,280478,2591390,212862,248947,1570304,6527298,3930817,1308050,5758977,3157437,526702,73859,473086,4211295]⟩,⟨[fr72,fr18,fr19,fr3,fr21,fr4,fr5,fr29,fr23,fr35,fr30,fr73,fr66,fr77,fr68,fr78,fr79,fr53],[2,147718,558506,49696736,15628626,1132094,425724,497894,3140608,2755408,497894,2616100,14239202,5327226,3211504,22811634,3099821,946172]⟩,⟨[fr61,fr1,fr2,fr3,fr62,fr63,fr5,fr6,fr23,fr35,fr65,fr66,fr80,fr13,fr57,fr84,fr82,fr85],[1,1308050,2053486,4919517,1537986,2104033,212862,248947,1570304,2124545,12170945,3211416,702118,73859,279253,4035652,473086,4035652]⟩,⟨[fr61,fr1,fr2,fr3,fr62,fr63,fr5,fr6,fr23,fr35,fr65,fr66,fr80,fr89,fr87,fr14,fr88,fr85],[1,1308050,2053486,4919517,1537986,2104033,212862,248947,1570304,2124545,12170945,3211416,702118,4035652,73859,279253,473086,4035652]⟩,⟨[fr61,fr1,fr2,fr3,fr62,fr63,fr5,fr6,fr23,fr35,fr65,fr66,fr80,fr93,fr87,fr91,fr92,fr85],[1,1308050,2053486,4919517,1537986,2104033,212862,248947,1570304,2124545,12170945,3211416,702118,4035652,73859,279253,473086,4035652]⟩,⟨[fr61,fr2,fr3,fr94,fr62,fr63,fr5,fr6,fr7,fr9,fr64,fr80,fr95,fr102,fr103,fr104,fr105,fr85],[10,52649020,45482605,344358,14691144,20351614,2128620,2489470,15703040,26325765,13080500,7021180,28057237,738590,2792530,25335230,4730860,12992840]⟩,⟨[fr72,fr20,fr21,fr54,fr62,fr63,fr74,fr106,fr107,fr108],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr72,fr20,fr21,fr54,fr62,fr63,fr74,fr106,fr107,fr109],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr72,fr1,fr19,fr20,fr54,fr62,fr63,fr5,fr6,fr7,fr30,fr74,fr66,fr106,fr107,fr70,fr13,fr53],[2,2616100,558506,43486136,9575971,14509746,15641840,425724,497894,3140608,3510102,18228820,10529804,17002541,(-13086073),5716887,147718,946172]⟩,⟨[fr72,fr1,fr18,fr19,fr2,fr3,fr20,fr54,fr62,fr63,fr5,fr6,fr7,fr30,fr74,fr107,fr110,fr26],[5,6540250,369295,1396265,26324510,24683113,14380666,15438657,19271824,22102059,1064310,1244735,7851520,8775255,28569509,(-24213912),5790947,2365430]⟩,⟨[fr72,fr20,fr21,fr54,fr62,fr63,fr74,fr107,fr111,fr112],[0,56,24,4,8,8,8,(-4),(-1),20]⟩,⟨[fr72,fr1,fr20,fr54,fr62,fr5,fr6,fr7,fr30,fr74,fr113,fr107,fr111,fr13,fr57,fr58,fr114,fr115],[8,10464400,27138752,28079812,68263056,1702896,1991576,12562432,14040408,125258568,36395716,(-78515936),18950829,590872,2234024,3784688,78514932,36676412]⟩,⟨[fr72,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr66,fr107,fr117,fr111,fr13,fr57,fr58,fr116,fr46,fr118],[2,2616100,21612792,68384752,1132094,425724,497894,3140608,33121130,16836906,41617138,(-2104033),147718,558506,946172,44204118,10530306,16836906]⟩,⟨[fr72,fr1,fr2,fr3,fr20,fr62,fr63,fr5,fr6,fr7,fr74,fr107,fr111,fr13,fr57,fr58,fr46,fr119],[5,6540250,26324510,24683113,5605411,19271824,22102059,1064310,1244735,7851520,28569509,(-24213912),5790947,369295,1396265,2365430,26325765,24213912]⟩,⟨[fr72,fr1,fr120,fr20,fr21,fr62,fr63,fr5,fr7,fr29,fr74,fr107,fr111,fr13,fr57,fr58,fr46,fr121],[2,2616100,90806890,82845418,1352738,40250682,41382776,425724,3140608,497894,92895474,(-50419400),17591567,147718,558506,946172,10530306,50917294]⟩,⟨[fr72,fr1,fr2,fr3,fr20,fr62,fr63,fr5,fr6,fr22,fr74,fr107,fr111,fr13,fr57,fr58,fr51,fr122],[5,6540250,26324510,24683113,5605411,19271824,22102059,1064310,1244735,26325765,28569509,(-24213912),5790947,369295,1396265,2365430,7851520,24213912]⟩,⟨[fr72,fr20,fr21,fr54,fr62,fr63,fr74,fr107,fr123,fr124],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr72,fr1,fr18,fr20,fr62,fr63,fr5,fr6,fr23,fr30,fr74,fr113,fr107,fr123,fr14,fr17,fr125,fr126],[9,11772450,664731,21275506,76712821,166234,1915758,2240523,14132736,6373635,58643313,40820505,(-47194140),11025221,2513277,4257774,88204623,82189459]⟩,⟨[fr72,fr1,fr18,fr2,fr3,fr20,fr62,fr63,fr5,fr6,fr22,fr74,fr107,fr123,fr14,fr17,fr51,fr122],[5,6540250,369295,26324510,24683113,5605411,19271824,22102059,1064310,1244735,26325765,28569509,(-24213912),5790947,1396265,2365430,7851520,24213912]⟩,⟨[fr72,fr1,fr19,fr2,fr3,fr4,fr5,fr29,fr30,fr66,fr128,fr107,fr129,fr117,fr130,fr13,fr17,fr31],[54,70634700,15079662,23550266,361377714,30566538,11494548,8732226,79069714,568779748,275738520,780432632,61605262,672380986,(-121382463),3988386,25546644,4710912]⟩,⟨[fr72,fr1,fr19,fr2,fr3,fr20,fr4,fr5,fr23,fr107,fr129,fr117,fr130,fr13,fr17,fr37,fr131,fr132],[6,7848300,1675518,12835462,39015496,42268802,3396282,1277172,15795459,26222360,35408048,76274698,(-13780509),443154,2838516,6373635,18753950,746841]⟩,⟨[fr72,fr1,fr19,fr3,fr4,fr5,fr23,fr35,fr66,fr107,fr129,fr133,fr117,fr130,fr13,fr17,fr37,fr134],[6,7848300,1675518,36914138,3396282,1277172,13473951,4643016,35406542,(-7468410),18562663,16845385,76274698,(-13780509),443154,2838516,4052127,746841]⟩,⟨[fr72,fr1,fr19,fr2,fr3,fr4,fr5,fr23,fr66,fr128,fr107,fr117,fr130,fr13,fr17,fr37,fr135,fr136],[6,7848300,1675518,63951208,7815510,3396282,1277172,15795459,99363390,55323808,156785736,116106218,(-21248919),443154,2838516,6373635,16654098,1493682]⟩,⟨[fr72,fr1,fr19,fr2,fr3,fr4,fr5,fr23,fr66,fr128,fr107,fr117,fr130,fr13,fr17,fr37,fr135,fr136],[6,7848300,1675518,63951208,7815510,3396282,1277172,15795459,99363390,55323808,156785736,116106218,(-21248919),443154,2838516,6373635,16654098,1493682]⟩,⟨[fr72,fr20,fr21,fr54,fr74,fr66,fr128,fr137],[0,3,2,3,4,1,1,6]⟩,⟨[fr72,fr20,fr21,fr34,fr66,fr128,fr107,fr117,fr138,fr31,fr139,fr140,fr141],[0,165,125,30,40,55,180,140,30,3,30,54,3]⟩,⟨[fr72,fr20,fr21,fr66,fr128,fr107,fr117,fr138,fr142],[0,12,8,4,4,12,8,3,12]⟩,⟨[fr72,fr34,fr128,fr107,fr117,fr138,fr31,fr139,fr143,fr140,fr144,fr145],[0,30,55,180,140,30,3,70,40,54,165,3]⟩,⟨[fr72,fr128,fr107,fr117,fr138,fr139,fr143,fr144,fr146],[0,4,12,8,3,4,4,12,12]⟩,⟨[fr72,fr1,fr18,fr19,fr3,fr54,fr5,fr117,fr53,fr147,fr31,fr139,fr143,fr43,fr46,fr140,fr148,fr149],[4,5232200,295436,1117012,72791432,4978940,851448,15886652,1892344,9189327,995788,26038548,27183400,66242260,11102732,11642968,2264188,93421092]⟩,⟨[fr72,fr1,fr18,fr19,fr5,fr66,fr107,fr117,fr53,fr147,fr31,fr143,fr43,fr46,fr140,fr150,fr148,fr151],[1,1308050,73859,279253,212862,6509637,1244735,6461133,473086,1986148,248947,2775683,10050928,2775683,2910742,22110538,566047,24707495]⟩,⟨[fr72,fr1,fr18,fr19,fr4,fr5,fr107,fr117,fr53,fr147,fr31,fr139,fr143,fr43,fr46,fr140,fr150,fr152],[1,1308050,73859,279253,18197858,212862,1244735,6461133,473086,1986148,248947,6509637,9285320,16560565,2775683,2910742,22110538,17631811]⟩]
private theorem frk2:FQ.allOk 17 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr72,fr1,fr2,fr3,fr20,fr54,fr62,fr63,fr5,fr6,fr7,fr30,fr74,fr80,fr13,fr57,fr81,fr82,fr83],[5,6540250,26324510,24683113,14380666,15438657,7689930,10520165,1064310,1244735,7851520,8775255,28569509,11581894,369295,1396265,6053478,2365430,6053478]⟩,⟨[fr72,fr1,fr2,fr3,fr20,fr54,fr62,fr63,fr5,fr6,fr7,fr30,fr74,fr80,fr86,fr87,fr14,fr88,fr83],[5,6540250,26324510,24683113,14380666,15438657,7689930,10520165,1064310,1244735,7851520,8775255,28569509,11581894,6053478,369295,1396265,2365430,6053478]⟩,⟨[fr72,fr1,fr2,fr3,fr20,fr54,fr62,fr63,fr5,fr6,fr7,fr30,fr74,fr80,fr90,fr87,fr91,fr92,fr83],[5,6540250,26324510,24683113,14380666,15438657,7689930,10520165,1064310,1244735,7851520,8775255,28569509,11581894,6053478,369295,1396265,2365430,6053478]⟩,⟨[fr72,fr2,fr3,fr20,fr54,fr62,fr63,fr5,fr6,fr7,fr30,fr73,fr80,fr13,fr57,fr99,fr100,fr101,fr83],[5,26324510,24683113,14380666,15438657,7689930,10520165,1064310,1244735,7851520,8775255,6540250,11581894,369295,73647,1322618,35109759,2365430,6053478]⟩,⟨[fr72,fr20,fr158,fr66,fr128,fr107,fr117,fr138,fr159,fr146,fr160],[0,3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr72,fr20,fr161,fr74,fr66,fr128,fr159,fr162,fr124],[0,3,3,4,3,1,2,3,8]⟩,⟨[fr72,fr20,fr158,fr66,fr128,fr107,fr117,fr138,fr159,fr146,fr160],[0,3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr72,fr20,fr161,fr74,fr66,fr128,fr159,fr162,fr124],[0,3,3,4,3,1,2,3,8]⟩,⟨[fr72,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr29,fr158,fr107,fr117,fr138,fr53,fr31,fr159,fr43,fr46,fr168],[18,23544900,1329462,5026554,718612800,227139596,10188846,3831516,2910742,269917036,280679298,632848530,40460821,8515548,1570304,613082302,298090170,79069714,269917036]⟩,⟨[fr72,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr161,fr117,fr53,fr147,fr31,fr159,fr43,fr46,fr149,fr169,fr154],[4,5232200,295436,1117012,27183400,70527244,2264188,851448,4978940,15886652,1892344,9189327,995788,1144852,66242260,34388668,93421092,4978940,11642968]⟩,⟨[fr72,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr29,fr161,fr117,fr53,fr147,fr159,fr43,fr46,fr149,fr169,fr156],[4,5232200,295436,1117012,39132856,39657816,2264188,851448,995788,995788,15886652,1892344,5206175,17077460,66242260,8498180,45623268,995788,6281216]⟩,⟨[fr72,fr20,fr158,fr66,fr128,fr107,fr117,fr138,fr159,fr146,fr160],[0,3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr72,fr20,fr161,fr74,fr66,fr128,fr159,fr162,fr124],[0,3,3,4,3,1,2,3,8]⟩,⟨[fr72,fr158,fr119,fr168],[0,1,1,1]⟩]
private theorem frk3:FQ.allOk 18 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr72,fr20,fr21,fr66,fr128,fr107,fr117,fr138,fr142],[0,12,8,4,4,12,8,3,12]⟩,⟨[fr72,fr29,fr107,fr133,fr117,fr147,fr139,fr150,fr155,fr144],[0,3,3,1,10,1,5,28,3,98]⟩,⟨[fr72,fr1,fr18,fr19,fr5,fr29,fr66,fr107,fr117,fr53,fr147,fr143,fr43,fr46,fr156,fr150,fr148,fr151],[1,1308050,73859,279253,212862,248947,5513849,248947,4469557,473086,1239307,4767259,11046716,2124545,1570304,11156870,566047,15994350]⟩,⟨[fr72,fr1,fr18,fr19,fr4,fr5,fr29,fr107,fr117,fr53,fr147,fr139,fr143,fr43,fr46,fr156,fr150,fr152],[1,1308050,73859,279253,10480501,212862,248947,248947,4469557,473086,1239307,5513849,10281108,16560565,2124545,1570304,11156870,9914454]⟩,⟨[fr72,fr128,fr107,fr117,fr138,fr139,fr143,fr144,fr146],[0,4,12,8,3,4,4,12,12]⟩,⟨[fr72,fr1,fr18,fr19,fr3,fr54,fr5,fr29,fr117,fr53,fr147,fr139,fr143,fr43,fr46,fr156,fr148,fr149],[4,5232200,295436,1117012,41922004,995788,851448,995788,15886652,1892344,5206175,22055396,39132856,66242260,8498180,6281216,2264188,45623268]⟩,⟨[fr72,fr120,fr20,fr21,fr74,fr128,fr139,fr122],[0,5,3,3,4,1,6,3]⟩,⟨[fr72,fr1,fr18,fr19,fr21,fr4,fr5,fr29,fr107,fr133,fr117,fr138,fr53,fr31,fr43,fr46,fr126,fr165],[90,117724500,6647310,25132770,213887200,50944230,19157580,14553710,53811310,269917036,1544740434,202304105,42577740,7851520,1276563650,395348570,636158186,1067486562]⟩,⟨[fr72,fr1,fr18,fr19,fr4,fr5,fr29,fr66,fr107,fr117,fr53,fr147,fr31,fr159,fr43,fr46,fr166,fr149],[576,753436800,42542784,160849728,326043072,122608512,499062068,5315000972,750310708,3788299304,272497536,1169028759,50249728,1532106712,4223884468,2530230848,405918324,13102446716]⟩,⟨[fr72,fr1,fr18,fr19,fr20,fr4,fr5,fr66,fr107,fr133,fr117,fr138,fr53,fr31,fr46,fr167,fr146,fr126],[27,35317350,1994193,7539831,126786733,15283269,5747274,573921988,11777280,209996177,970774169,225242149,12773322,2355456,118604571,4366113,693132574,328600748]⟩,⟨[fr72,fr1,fr18,fr19,fr21,fr4,fr5,fr22,fr107,fr133,fr117,fr138,fr53,fr31,fr43,fr126,fr165,fr170],[10,13080500,738590,2792530,44787270,5660470,2128620,85971670,12447350,44221076,241495634,35414865,4730860,2489470,120818380,71977906,153538522,29107420]⟩,⟨[fr72,fr20,fr21,fr29,fr66,fr107,fr133,fr117,fr138,fr126,fr173],[0,210,183,5,27,5,11,54,10,1,5]⟩,⟨[fr72,fr1,fr18,fr19,fr5,fr29,fr22,fr107,fr117,fr53,fr147,fr43,fr126,fr165,fr153,fr150,fr148,fr151],[1,1308050,73859,279253,212862,248947,5265153,248947,4469557,473086,1239307,16560565,4767259,5513849,1570304,11156870,566047,10480501]⟩,⟨[fr72,fr1,fr18,fr19,fr4,fr5,fr29,fr22,fr107,fr117,fr53,fr147,fr43,fr126,fr165,fr153,fr150,fr152],[1,1308050,73859,279253,10480501,212862,248947,5265153,248947,4469557,473086,1239307,16560565,4767259,5513849,1570304,11156870,9914454]⟩,⟨[fr72,fr74,fr107,fr147,fr122,fr149,fr124],[0,8,(-4),1,4,4,8]⟩,⟨[fr72,fr1,fr18,fr19,fr3,fr4,fr5,fr29,fr22,fr107,fr117,fr53,fr147,fr31,fr43,fr149,fr126,fr125],[9,11772450,664731,2513277,113569798,5094423,1915758,1455371,39534857,5381131,46507229,4257774,13509219,785152,149045085,134958518,89389364,52765249]⟩,⟨[fr72,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr29,fr22,fr107,fr117,fr53,fr147,fr31,fr43,fr149,fr127],[9,11772450,664731,2513277,89389364,113569798,5094423,1915758,1455371,39534857,5381131,46507229,4257774,13509219,785152,149045085,134958518,36624115]⟩,⟨[fr72,fr20,fr21,fr54,fr74,fr128,fr107,fr131,fr137],[0,3,3,5,6,1,(-1),1,9]⟩,⟨[fr72,fr1,fr18,fr19,fr54,fr4,fr5,fr23,fr107,fr117,fr138,fr53,fr37,fr174,fr132,fr139,fr143,fr43],[2,2616100,147718,558506,502532,1132094,425724,5265153,14390862,36725050,4593503,946172,2124545,12403924,248947,35337652,52287878,20717206]⟩,⟨[fr72,fr120,fr21,fr74,fr107,fr129,fr139,fr44,fr45],[0,3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[fr72,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr23,fr107,fr117,fr138,fr53,fr37,fr132,fr159,fr43,fr118],[2,2616100,147718,558506,64691802,24807848,1132094,425724,5265153,26794786,61532898,4593503,946172,2124545,248947,54161998,33121130,24305316]⟩,⟨[fr72,fr1,fr18,fr19,fr4,fr5,fr23,fr66,fr107,fr117,fr138,fr53,fr37,fr131,fr159,fr43,fr175,fr176],[62,81099100,4579258,17313686,35094914,13197444,163219743,89626090,965018693,2176280492,346843683,29331332,65860895,683400033,446602199,937128940,28161866,40889018]⟩,⟨[fr72,fr1,fr18,fr19,fr3,fr4,fr5,fr23,fr107,fr117,fr138,fr53,fr37,fr131,fr159,fr43,fr119,fr177],[4,5232200,295436,1117012,70527244,2264188,851448,10530306,6306851,28500354,4208066,1892344,4249090,27366961,6307353,66242260,21060110,995788]⟩,⟨[fr72,fr1,fr18,fr19,fr3,fr4,fr5,fr23,fr107,fr117,fr138,fr53,fr37,fr131,fr159,fr43,fr121,fr178],[2,2616100,147718,558506,35528628,1132094,425724,5265153,14642128,37227582,4593503,946172,2124545,17513048,17704024,38481520,381450,248947]⟩,⟨[fr72,fr1,fr18,fr19,fr3,fr4,fr5,fr7,fr66,fr107,fr117,fr138,fr53,fr132,fr159,fr44,fr45,fr46],[2,2616100,147718,558506,89499650,1132094,425724,3140608,64691802,26794786,61532898,4593503,946172,248947,54161998,(-31570672),24305316,10530306]⟩,⟨[fr72,fr120,fr128,fr107,fr117,fr138,fr179,fr43,fr146],[0,14,4,12,8,3,6,6,12]⟩,⟨[fr72,fr1,fr18,fr19,fr3,fr54,fr4,fr5,fr23,fr107,fr117,fr53,fr147,fr37,fr121,fr134,fr43,fr149],[2,2616100,147718,558506,35337652,143232,1132094,425724,5265153,(-2918664),2105998,946172,4151085,2124545,285962,248947,38386032,34978352]⟩,⟨[fr72,fr120,fr3,fr129,fr121,fr44,fr45],[0,2,1,1,1,(-3),1]⟩,⟨[fr72,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr23,fr66,fr128,fr107,fr117,fr138,fr53,fr37,fr135,fr136],[6,7848300,443154,1675518,63951208,7815510,3396282,1277172,15795459,99363390,55323808,156785736,116106218,21248919,2838516,6373635,16654098,1493682]⟩,⟨[fr72,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr23,fr66,fr128,fr107,fr117,fr138,fr53,fr37,fr135,fr136],[6,7848300,443154,1675518,63951208,7815510,3396282,1277172,15795459,99363390,55323808,156785736,116106218,21248919,2838516,6373635,16654098,1493682]⟩,⟨[fr72,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr29,fr23,fr30,fr66,fr128,fr107,fr129,fr117,fr53,fr180],[6,7848300,443154,1675518,35418602,2989218,3396282,1277172,1493682,9421824,4249090,14692804,17028312,48329528,20105374,52375786,2838516,9299463]⟩,⟨[fr72,fr18,fr19,fr2,fr3,fr20,fr62,fr63,fr5,fr6,fr7,fr23,fr30,fr107,fr129,fr181,fr182,fr58],[6,443154,1675518,31589412,48150766,54314218,9227916,12624198,1277172,1493682,9414861,6963,10525664,(-10525664),23163788,(-5069650),(-7848300),2838516]⟩]
private theorem frk4:FQ.allOk 17 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr61,fr20,fr21,fr66,fr163,fr96,fr138,fr126,fr142],[0,20,12,8,4,16,5,4,20]⟩,⟨[fr61,fr163,fr96,fr138,fr146,fr126,fr165,fr144],[0,4,16,5,20,4,8,20]⟩,⟨[fr61,fr51,fr37],[0,1,1]⟩,⟨[fr61,fr37,fr51],[0,1,1]⟩,⟨[fr189,fr1,fr192,fr193,fr3,fr4,fr7,fr206,fr34,fr35,fr207,fr194,fr10,fr11,fr25,fr197,fr208],[1,1366065,25803,187104,589772,100,1570668,3722250,8068946,3101276,3722250,1860525,4967670,6190581,(-2299122),503770,124075]⟩,⟨[fr189,fr1,fr192,fr193,fr3,fr4,fr206,fr216,fr23,fr207,fr11,fr25,fr197,fr37,fr211,fr43,fr219],[1,1366065,25803,187104,8902261,100,640,4967510,2483835,640,8671601,(-1058452),503770,913167,8,9935101,248134]⟩,⟨[fr189,fr1,fr192,fr193,fr4,fr203,fr206,fr216,fr23,fr207,fr194,fr11,fr25,fr197,fr37,fr222,fr43],[1,1366065,25803,187104,100,1891728,6793522,2486170,2483835,6793522,6823525,3709081,(-2299122),503770,913167,124075,13036616]⟩,⟨[fr189,fr1,fr192,fr193,fr3,fr4,fr7,fr206,fr34,fr35,fr207,fr194,fr10,fr11,fr52,fr223,fr208],[1,1366065,25803,187104,589772,100,1570668,3722250,8068946,3101276,3722250,1860525,4967670,6190581,2299122,503770,124075]⟩,⟨[fr189,fr1,fr192,fr193,fr3,fr4,fr7,fr206,fr34,fr35,fr207,fr194,fr10,fr11,fr52,fr223,fr211],[1,1366065,25803,187104,589772,100,1570668,9926000,10550446,10545776,9926000,9305025,2486170,1227581,2299122,503770,124075]⟩,⟨[fr189,fr1,fr192,fr193,fr2,fr4,fr7,fr206,fr34,fr35,fr207,fr194,fr10,fr11,fr52,fr223,fr222],[1,1366065,25803,187104,1891728,100,1570668,8685250,6177218,6172548,8685250,8715253,2486170,3709081,2299122,503770,124075]⟩,⟨[fr231,fr193,fr3,fr62,fr63,fr6,fr34,fr23,fr201,fr64,fr65,fr66,fr75,fr70,fr5,fr223,fr232],[4,748416,38145210,17341862,16074253,992600,48514077,6282672,18606471,5464260,27928842,21137693,1268009,4437643,103212,2015080,18606471]⟩,⟨[fr231,fr192,fr193,fr3,fr21,fr4,fr199,fr23,fr35,fr201,fr64,fr66,fr67,fr68,fr78,fr79,fr223],[1,25803,187104,35831097,19078653,100,248150,1570668,1081884,248150,1366065,6869616,2321025,1654045,11649881,1554672,503770]⟩,⟨[fr225,fr1,fr3,fr4,fr6,fr7,fr34,fr35,fr229,fr66,fr233,fr80,fr5,fr18,fr236,fr234,fr237],[6,8196390,36074726,600,1488900,9424008,34682624,64488644,72177824,29804526,(-25400928),17344162,154818,1122624,23575091,3022620,23575091]⟩,⟨[fr225,fr1,fr3,fr4,fr6,fr7,fr34,fr35,fr229,fr66,fr233,fr80,fr240,fr238,fr13,fr239,fr237],[6,8196390,36074726,600,1488900,9424008,34682624,64488644,72177824,29804526,(-25400928),17344162,23575091,154818,1122624,3022620,23575091]⟩,⟨[fr225,fr1,fr3,fr4,fr6,fr7,fr34,fr35,fr229,fr66,fr233,fr80,fr243,fr238,fr241,fr242,fr237],[6,8196390,36074726,600,1488900,9424008,34682624,64488644,72177824,29804526,(-25400928),17344162,23575091,154818,1122624,3022620,23575091]⟩,⟨[fr225,fr3,fr4,fr6,fr23,fr35,fr9,fr227,fr66,fr233,fr80,fr95,fr250,fr251,fr252,fr253,fr237],[6,65709795,600,1488900,9424008,5218506,2869749,8196390,29804526,(-25400928),17344162,29635069,154818,1122624,15364578,3022620,7322682]⟩,⟨[fr231,fr20,fr21,fr15,fr62,fr63,fr65,fr106,fr254,fr108],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr231,fr20,fr21,fr15,fr62,fr63,fr65,fr106,fr254,fr109],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr231,fr1,fr193,fr20,fr62,fr63,fr6,fr23,fr201,fr65,fr66,fr255,fr106,fr254,fr70,fr5,fr223],[2,2732130,374208,27974903,26292913,3764219,496300,3141336,1217556,17589826,21199289,11264447,15259833,(-12482003),5397589,51606,1007540]⟩,⟨[fr231,fr1,fr192,fr193,fr2,fr3,fr62,fr63,fr6,fr23,fr201,fr65,fr66,fr255,fr254,fr110,fr197],[5,6830325,129015,935520,1268009,44511490,42842533,1780631,1240750,7853340,3043890,28714732,44100297,20531201,(-23575091),5864056,2518850]⟩,⟨[fr231,fr20,fr21,fr15,fr62,fr63,fr65,fr254,fr111,fr112],[0,56,24,4,8,8,8,(-4),(-1),20]⟩,⟨[fr231,fr1,fr120,fr62,fr6,fr7,fr34,fr201,fr65,fr255,fr254,fr111,fr5,fr18,fr19,fr114,fr115],[2,2732130,18940718,17575378,496300,3141336,48281010,19405450,49012298,8787789,(-28193239),7070659,51606,374208,1007540,37663349,19174034]⟩,⟨[fr231,fr1,fr2,fr3,fr4,fr6,fr7,fr254,fr96,fr111,fr5,fr18,fr19,fr116,fr43,fr46,fr256],[1,1366065,27279253,17575478,100,248150,1570668,8672081,21031252,(-1058372),25803,187104,503770,22311832,27278303,4967670,8672081]⟩,⟨[fr231,fr1,fr2,fr3,fr62,fr63,fr6,fr7,fr65,fr254,fr111,fr5,fr18,fr19,fr43,fr46,fr257],[5,6830325,24837105,20942394,22311332,22311832,1240750,7853340,28714732,(-23575091),5864056,129015,935520,2518850,47144187,24838350,23575091]⟩,⟨[fr231,fr1,fr120,fr20,fr21,fr62,fr63,fr7,fr199,fr65,fr254,fr111,fr5,fr18,fr19,fr46,fr258],[2,2732130,88832222,61605086,3037606,40688742,40688942,3141336,496300,90896584,(-49135382),17235127,51606,374208,1007540,9935340,49631682]⟩,⟨[fr231,fr1,fr2,fr3,fr62,fr63,fr6,fr22,fr65,fr254,fr111,fr5,fr18,fr19,fr43,fr51,fr259],[5,6830325,24837105,20942394,22311332,22311832,1240750,24838350,28714732,(-23575091),5864056,129015,935520,2518850,47144187,7853340,23575091]⟩,⟨[fr231,fr1,fr3,fr4,fr6,fr7,fr66,fr254,fr96,fr111,fr5,fr18,fr19,fr116,fr44,fr220,fr46],[1,1366065,44854731,100,248150,1570668,27279253,8672081,21031252,(-1058372),25803,187104,503770,22311832,(-950),8672081,4967670]⟩,⟨[fr231,fr20,fr21,fr15,fr62,fr63,fr65,fr254,fr123,fr124],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr231,fr1,fr192,fr3,fr62,fr6,fr7,fr65,fr255,fr254,fr123,fr13,fr191,fr125,fr126,fr43,fr46],[4,5464260,103212,925664,34687924,992600,6282672,19939964,17344162,(-17344162),4438593,748416,2015080,37213846,39740364,39736564,19870680]⟩,⟨[fr231,fr120,fr20,fr21,fr62,fr63,fr65,fr254,fr123,fr125,fr259],[0,10,14,6,2,2,12,(-6),1,10,6]⟩,⟨[fr231,fr120,fr65,fr254,fr123,fr125,fr220,fr260],[0,10,12,(-6),1,10,(-6),2]⟩,⟨[fr231,fr1,fr192,fr2,fr3,fr62,fr63,fr6,fr22,fr65,fr254,fr123,fr13,fr191,fr43,fr51,fr259],[5,6830325,129015,24837105,20942394,22311332,22311832,1240750,24838350,28714732,(-23575091),5864056,935520,2518850,47144187,7853340,23575091]⟩]
private theorem frk5:FQ.allOk 16 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr72,fr18,fr19,fr2,fr3,fr20,fr54,fr62,fr63,fr5,fr6,fr7,fr30,fr107,fr183,fr184,fr58,fr185],[15,1107885,4188795,78973530,74049339,43141998,46315971,57815472,66306177,3192930,3734205,23554560,26325765,(-72641736),(-98789027),6540250,7096290,17372841]⟩,⟨[fr72,fr2,fr3,fr4,fr63,fr5,fr6,fr23,fr30,fr128,fr107,fr129,fr183,fr184,fr58,fr186,fr13,fr57],[72,500254528,616487718,36640362,4115022,15326064,17924184,113061888,50989080,121181584,312555672,281227878,363558344,31393200,34062192,(-73687677),5317848,20106216]⟩,⟨[fr72,fr18,fr19,fr2,fr3,fr4,fr5,fr29,fr23,fr30,fr66,fr128,fr107,fr129,fr183,fr184,fr58,fr187],[6,443154,1675518,35418602,2989218,3396282,1277172,1493682,9421824,4249090,14692804,17028312,48329528,20105374,47143586,2616100,2838516,9299463]⟩,⟨[fr72,fr18,fr19,fr2,fr3,fr20,fr62,fr63,fr5,fr6,fr7,fr23,fr30,fr73,fr107,fr129,fr188,fr58],[6,443154,1675518,31589412,48150766,54314218,9227916,12624198,1277172,1493682,9414861,6963,10525664,2778650,(-10525664),23163788,5069650,2838516]⟩,⟨[fr231,fr1,fr3,fr15,fr4,fr6,fr7,fr34,fr201,fr65,fr66,fr233,fr80,fr5,fr18,fr84,fr234,fr235],[20,27321300,183115996,5072036,2000,4963000,31413360,168331584,89228328,114858928,99348420,(-84669760),89247328,516060,3742080,23575091,10075400,23575091]⟩,⟨[fr231,fr1,fr3,fr15,fr4,fr6,fr7,fr34,fr201,fr65,fr66,fr233,fr80,fr89,fr238,fr13,fr239,fr235],[20,27321300,183115996,5072036,2000,4963000,31413360,168331584,89228328,114858928,99348420,(-84669760),89247328,23575091,516060,3742080,10075400,23575091]⟩,⟨[fr231,fr1,fr3,fr15,fr4,fr6,fr7,fr34,fr201,fr65,fr66,fr233,fr80,fr93,fr238,fr241,fr242,fr235],[20,27321300,183115996,5072036,2000,4963000,31413360,168331584,89228328,114858928,99348420,(-84669760),89247328,23575091,516060,3742080,10075400,23575091]⟩,⟨[fr231,fr3,fr15,fr63,fr6,fr7,fr34,fr201,fr64,fr66,fr233,fr80,fr18,fr247,fr248,fr104,fr249,fr235],[20,183117996,5072036,2000,4963000,31413360,168331584,89228328,27321300,99348420,(-84665760),89245328,833849,516060,2908231,142180228,10075400,23575091]⟩,⟨[fr231,fr20,fr262,fr66,fr261,fr254,fr96,fr138,fr159,fr146,fr263],[0,3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr231,fr20,fr264,fr65,fr66,fr261,fr159,fr265,fr124],[0,3,3,4,3,1,2,3,8]⟩,⟨[fr231,fr20,fr262,fr66,fr261,fr254,fr96,fr138,fr159,fr146,fr263],[0,3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr231,fr20,fr264,fr65,fr66,fr261,fr159,fr265,fr124],[0,3,3,4,3,1,2,3,8]⟩,⟨[fr231,fr1,fr192,fr193,fr2,fr3,fr4,fr199,fr262,fr254,fr96,fr138,fr223,fr200,fr43,fr159,fr46,fr267],[3,4098195,77409,561312,119460561,37763602,300,482672,45723425,47514987,106091244,6758240,1511310,261778,81834909,102766736,12285230,45723425]⟩,⟨[fr231,fr20,fr262,fr66,fr261,fr254,fr96,fr138,fr159,fr146,fr263],[0,3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr231,fr20,fr264,fr65,fr66,fr261,fr159,fr265,fr124],[0,3,3,4,3,1,2,3,8]⟩,⟨[fr231,fr262,fr257,fr267],[0,1,1,1]⟩]
private theorem frk6:FQ.allOk 17 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr189,fr1,fr2,fr3,fr94,fr4,fr6,fr7,fr34,fr10,fr11,fr190,fr5,fr13,fr14],[10,13660650,5,89033970,1199,1000,2481500,15706680,49679098,49677899,86713616,(-42330084),258030,1871040,5037700]⟩,⟨[fr189,fr1,fr2,fr3,fr94,fr4,fr6,fr7,fr34,fr10,fr11,fr190,fr5,fr13,fr191],[10,13660650,5,89033970,1199,1000,2481500,15706680,49679098,49677899,86713616,(-42330084),258030,1871040,5037700]⟩,⟨[fr189,fr37,fr51],[0,1,1]⟩,⟨[fr189,fr1,fr192,fr120,fr3,fr4,fr6,fr23,fr8,fr194,fr55,fr12,fr56,fr18,fr19],[4,5464260,103212,209368,70090144,400,992600,6282672,7305336,54347236,27382988,19870680,9406263,748416,2015080]⟩,⟨[fr189,fr1,fr192,fr193,fr120,fr3,fr4,fr6,fr23,fr8,fr194,fr55,fr12,fr56,fr191],[4,5464260,103212,748416,209368,70090144,400,992600,6282672,7305336,54347236,27382988,19870680,9406263,2015080]⟩,⟨[fr189,fr1,fr192,fr193,fr120,fr3,fr4,fr6,fr23,fr8,fr194,fr55,fr12,fr59,fr224],[4,5464260,103212,748416,209368,70090144,400,992600,6282672,7305336,54347236,27382988,19870680,7391183,2015080]⟩]
private theorem frk7:FQ.allOk 14 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr231,fr1,fr192,fr3,fr4,fr6,fr7,fr66,fr254,fr96,fr123,fr13,fr191,fr127,fr44,fr220,fr46],[1,1366065,25803,44854731,100,248150,1570668,27279253,8672081,21031252,(-1058372),187104,503770,22311832,(-950),8672081,4967670]⟩,⟨[fr231,fr1,fr193,fr2,fr4,fr199,fr23,fr201,fr66,fr261,fr254,fr129,fr96,fr130,fr5,fr191,fr43],[3,4098195,561312,18020365,300,744450,4712004,1826334,6383043,8756695,25188201,9761442,26410892,(-4664016),77409,1511310,34579764]⟩,⟨[fr231,fr1,fr193,fr3,fr4,fr7,fr199,fr66,fr254,fr129,fr96,fr130,fr5,fr191,fr44,fr220,fr46],[3,4098195,561312,18020365,300,4712004,744450,15646713,7674811,27274832,26410892,(-4664016),77409,1511310,(-42911132),6930361,14903010]⟩,⟨[fr231,fr20,fr21,fr15,fr65,fr66,fr261,fr137],[0,3,2,3,4,1,1,6]⟩,⟨[fr231,fr20,fr21,fr34,fr66,fr261,fr254,fr96,fr138,fr200,fr139,fr140,fr141],[0,165,125,30,40,55,180,140,30,3,30,54,3]⟩,⟨[fr231,fr20,fr21,fr66,fr261,fr254,fr96,fr138,fr142],[0,12,8,4,4,12,8,3,12]⟩,⟨[fr231,fr34,fr261,fr254,fr96,fr138,fr200,fr139,fr143,fr140,fr144,fr145],[0,30,55,180,140,30,3,70,40,54,165,3]⟩,⟨[fr231,fr261,fr254,fr96,fr138,fr139,fr143,fr144,fr146],[0,4,12,8,3,4,4,12,12]⟩,⟨[fr231,fr1,fr192,fr193,fr3,fr15,fr96,fr223,fr147,fr200,fr43,fr139,fr143,fr46,fr140,fr148,fr149],[4,5464260,103212,748416,70302312,4963000,14748360,2015080,9401593,992600,109113212,24832684,24851364,9944680,11584128,400,94244324]⟩,⟨[fr231,fr1,fr192,fr193,fr66,fr254,fr96,fr223,fr147,fr200,fr43,fr143,fr46,fr140,fr150,fr148,fr151],[4,5464260,103212,748416,24832684,4963000,24674360,2015080,8160843,992600,84280528,9944680,9944680,11584128,89281324,400,95134996]⟩,⟨[fr231,fr1,fr192,fr193,fr4,fr254,fr96,fr223,fr147,fr200,fr43,fr139,fr143,fr46,fr140,fr150,fr152],[4,5464260,103212,748416,70302312,4963000,24674360,2015080,8160843,992600,109113212,24832684,34777364,9944680,11584128,89281324,70301912]⟩,⟨[fr231,fr20,fr21,fr66,fr261,fr254,fr96,fr138,fr142],[0,12,8,4,4,12,8,3,12]⟩,⟨[fr231,fr199,fr254,fr163,fr96,fr147,fr139,fr150,fr155,fr144],[0,3,3,1,10,1,5,28,3,98]⟩,⟨[fr231,fr1,fr192,fr193,fr199,fr66,fr254,fr96,fr223,fr147,fr43,fr143,fr46,fr156,fr150,fr148,fr151],[4,5464260,103212,748416,992600,20862284,992600,16733560,2015080,5183043,88250928,17885480,7305336,6282672,45606924,400,60393996]⟩,⟨[fr231,fr1,fr192,fr193,fr4,fr199,fr254,fr96,fr223,fr147,fr43,fr139,fr143,fr46,fr156,fr150,fr152],[4,5464260,103212,748416,39531712,992600,992600,16733560,2015080,5183043,109113212,20862284,38747764,7305336,6282672,45606924,39531312]⟩,⟨[fr231,fr261,fr254,fr96,fr138,fr139,fr143,fr144,fr146],[0,4,12,8,3,4,4,12,12]⟩,⟨[fr231,fr1,fr192,fr193,fr3,fr15,fr199,fr96,fr223,fr147,fr43,fr139,fr143,fr46,fr156,fr148,fr149],[4,5464260,103212,748416,39531712,992600,992600,14748360,2015080,5431193,109113212,20862284,36762564,7305336,6282672,400,46599524]⟩,⟨[fr231,fr120,fr20,fr21,fr65,fr261,fr139,fr259],[0,5,3,3,4,1,6,3]⟩,⟨[fr231,fr1,fr192,fr193,fr21,fr4,fr199,fr254,fr163,fr96,fr138,fr223,fr200,fr43,fr46,fr126,fr165],[3,4098195,77409,561312,7959823,300,482672,1791562,9144685,51223134,6758240,1511310,261778,73875086,12285230,20464571,34983195]⟩,⟨[fr231,fr1,fr192,fr193,fr4,fr199,fr66,fr254,fr96,fr223,fr147,fr200,fr43,fr159,fr46,fr166,fr149],[384,524568960,9908352,71847936,38400,324891268,3322645756,492429188,2400700936,193447680,795426819,33507584,7152222596,922726904,1572509440,263109252,8746800172]⟩,⟨[fr231,fr1,fr192,fr193,fr4,fr66,fr254,fr163,fr96,fr138,fr223,fr200,fr43,fr46,fr167,fr146,fr126],[9,12294585,232227,1683936,900,186508633,3926670,68937587,316787498,73240147,4533930,785334,58996094,36855690,1448016,223445836,105793277]⟩,⟨[fr231,fr1,fr192,fr193,fr2,fr3,fr4,fr254,fr96,fr223,fr147,fr200,fr43,fr159,fr46,fr149,fr154],[4,5464260,103212,748416,34777364,70301912,400,4963000,24674360,2015080,8160843,992600,109113212,9944680,33112936,89281324,11584128]⟩,⟨[fr231,fr1,fr192,fr193,fr2,fr3,fr4,fr199,fr254,fr96,fr223,fr147,fr43,fr159,fr46,fr149,fr156],[4,5464260,103212,748416,38747764,39531312,400,992600,992600,16733560,2015080,5183043,109113212,17885480,7305336,45606924,6282672]⟩,⟨[fr231,fr1,fr192,fr193,fr21,fr4,fr22,fr254,fr163,fr96,fr138,fr223,fr200,fr43,fr126,fr165,fr170],[5,6830325,129015,935520,23724265,500,41391170,6203750,22320331,120124274,17699360,2518850,1240750,112667250,34751181,75681517,14480160]⟩,⟨[fr231,fr20,fr21,fr199,fr66,fr254,fr163,fr96,fr138,fr126,fr173],[0,210,183,5,27,5,11,54,10,1,5]⟩,⟨[fr231,fr1,fr192,fr193,fr199,fr22,fr254,fr96,fr223,fr147,fr43,fr126,fr165,fr153,fr150,fr148,fr151],[4,5464260,103212,748416,992600,19870680,992600,16733560,2015080,5183043,109113212,17885480,20862284,6282672,45606924,400,39531712]⟩,⟨[fr231,fr1,fr192,fr193,fr4,fr199,fr22,fr254,fr96,fr223,fr147,fr43,fr126,fr165,fr153,fr150,fr152],[4,5464260,103212,748416,39531712,992600,19870680,992600,16733560,2015080,5183043,109113212,17885480,20862284,6282672,45606924,39531312]⟩,⟨[fr231,fr65,fr254,fr147,fr259,fr149,fr124],[0,8,(-4),1,4,4,8]⟩,⟨[fr231,fr1,fr192,fr193,fr3,fr4,fr199,fr22,fr254,fr96,fr223,fr147,fr200,fr43,fr149,fr126,fr125],[12,16392780,309636,2245248,151054408,1200,1930688,49140920,7166248,58577576,6045240,18690465,1047112,327339636,182893700,112054844,66775300]⟩,⟨[fr231,fr1,fr192,fr193,fr2,fr3,fr4,fr199,fr22,fr254,fr96,fr223,fr147,fr200,fr43,fr149,fr127],[12,16392780,309636,2245248,112054844,151054408,1200,1930688,49140920,7166248,58577576,6045240,18690465,1047112,327339636,182893700,45279544]⟩,⟨[fr231,fr20,fr21,fr15,fr65,fr261,fr254,fr268,fr137],[0,3,3,5,6,1,(-1),1,9]⟩,⟨[fr231,fr1,fr192,fr193,fr4,fr23,fr254,fr96,fr138,fr223,fr37,fr268,fr269,fr270,fr43,fr139,fr143],[2,2732130,51606,374208,200,4967670,14875831,37125842,4598244,1007540,1826334,30003,12364328,248150,42192278,34633495,52000166]⟩]
private theorem frk8:FQ.allOk 16 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr225,fr20,fr66,fr266,fr244,fr138,fr146,fr126,fr164],[0,20,20,4,16,5,20,4,12]⟩,⟨[fr225,fr171,fr140,fr172],[0,2,1,1]⟩,⟨[fr225,fr20,fr21,fr66,fr266,fr244,fr138,fr126,fr142],[0,20,12,8,4,16,5,4,20]⟩,⟨[fr225,fr266,fr244,fr138,fr146,fr126,fr165,fr144],[0,4,16,5,20,4,8,20]⟩,⟨[fr225,fr51,fr37],[0,1,1]⟩,⟨[fr225,fr37,fr51],[0,1,1]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr231,fr1,fr192,fr193,fr2,fr3,fr4,fr23,fr254,fr96,fr138,fr223,fr37,fr270,fr43,fr159,fr256],[1,1366065,25803,187104,32242253,12364328,100,2483835,13635081,30957252,2299122,503770,913167,124075,27278303,27274832,12394331]⟩,⟨[fr231,fr1,fr192,fr193,fr4,fr23,fr66,fr254,fr96,fr138,fr223,fr37,fr268,fr43,fr159,fr271,fr176],[62,84696030,1599786,11600448,6200,153997770,65764262,956598736,2141797052,340724754,31233740,56616354,681493046,1625490524,439277206,27510569,39635838]⟩,⟨[fr231,fr1,fr192,fr193,fr3,fr4,fr23,fr254,fr96,fr138,fr223,fr37,fr268,fr43,fr159,fr257,fr177],[4,5464260,103212,748416,70301912,400,9935340,7409071,29566502,4233488,2015080,3652668,27279253,109113212,7409569,19870182,992600]⟩,⟨[fr231,fr1,fr192,fr193,fr3,fr4,fr23,fr254,fr96,fr138,fr223,fr37,fr268,fr43,fr159,fr258,fr272],[6,8196390,154818,1122624,104000332,600,14903010,44627493,111377526,13794732,3022620,5479002,52090175,178577000,52100013,18182,744450]⟩,⟨[fr231,fr120,fr21,fr65,fr254,fr129,fr44,fr220,fr139],[0,3,1,2,(-1),1,(-5),(-1),3]⟩,⟨[fr231,fr1,fr192,fr193,fr3,fr4,fr7,fr66,fr254,fr96,fr138,fr223,fr270,fr44,fr220,fr46,fr159],[1,1366065,25803,187104,44606581,100,1570668,32242253,13635081,30957252,2299122,503770,124075,(-4963950),12394331,4967670,27274832]⟩,⟨[fr231,fr120,fr261,fr254,fr96,fr138,fr179,fr43,fr146],[0,14,4,12,8,3,6,6,12]⟩,⟨[fr231,fr1,fr192,fr193,fr3,fr15,fr4,fr23,fr254,fr96,fr223,fr147,fr37,fr258,fr273,fr43,fr149],[16,21857040,412848,2993664,277307984,19676,1600,39741360,(-19907044),19179352,8060320,32665975,14610672,35368,1985200,476192216,277807708]⟩,⟨[fr231,fr120,fr3,fr129,fr258,fr44,fr220],[0,2,1,1,1,(-3),1]⟩,⟨[fr231,fr1,fr192,fr193,fr3,fr4,fr23,fr66,fr261,fr254,fr96,fr138,fr223,fr37,fr274,fr275,fr276],[4,5464260,103212,748416,46996375,400,9935340,108312057,36390228,104189004,77565456,14159488,2015080,3652668,9944680,801155,992600]⟩,⟨[fr231,fr1,fr192,fr193,fr3,fr4,fr23,fr66,fr261,fr254,fr96,fr138,fr223,fr37,fr274,fr275,fr276],[4,5464260,103212,748416,46996375,400,9935340,108312057,36390228,104189004,77565456,14159488,2015080,3652668,9944680,801155,992600]⟩,⟨[fr231,fr1,fr192,fr193,fr3,fr4,fr199,fr23,fr35,fr66,fr261,fr254,fr129,fr163,fr96,fr223,fr180],[12,16392780,309636,2245248,72081460,1200,2977800,18848016,21916008,90308296,27476658,85407774,53778833,122393,105643568,6045240,18656064]⟩,⟨[fr231,fr192,fr193,fr2,fr3,fr62,fr63,fr6,fr23,fr201,fr66,fr255,fr254,fr129,fr277,fr278,fr19],[3,77409,561312,10143295,26706894,9286163,3414001,744450,4712004,1826334,7695199,2936231,(-4762565),11728112,(-2562055),(-4098195),1511310]⟩,⟨[fr231,fr192,fr193,fr2,fr3,fr62,fr63,fr6,fr23,fr201,fr66,fr255,fr254,fr279,fr280,fr19,fr185],[5,129015,935520,1268009,44511490,42842533,1780631,1240750,7853340,3043890,44100297,20531201,(-23575091),(-33268282),2276775,2518850,5864056]⟩,⟨[fr231,fr3,fr62,fr63,fr6,fr23,fr201,fr66,fr261,fr254,fr129,fr279,fr280,fr19,fr186,fr5,fr18],[40,565364336,29144398,29148398,9926000,62826720,24351120,233575576,34878736,80285088,179152958,132110432,18214200,20150800,(-27760681),1032120,7484160]⟩,⟨[fr231,fr192,fr193,fr3,fr4,fr199,fr23,fr35,fr66,fr261,fr254,fr129,fr163,fr279,fr280,fr19,fr187],[12,309636,2245248,72081460,1200,2977800,18848016,21916008,90308296,27476658,85407774,53778833,122393,94715048,5464260,6045240,18656064]⟩,⟨[fr231,fr192,fr193,fr2,fr3,fr62,fr63,fr6,fr23,fr201,fr64,fr66,fr255,fr254,fr129,fr188,fr19],[3,77409,561312,10143295,26706894,9286163,3414001,744450,4712004,1826334,1536140,7695199,2936231,(-4762565),11728112,2562055,1511310]⟩]
private theorem frk10:FQ.allOk 16 frc10=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At64x65_0:Rules53 .p 64 ⟨18197858,17631811,-16560565,4208066,9475540,5264852,-4210387,0,1308050,50,248947,1570304,-3971663,212862,73859,279253,473086⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ur,ezr,erz,kwz,z0x1,z0x2,z0x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 1 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,uk,ur,ezr,erz,kwz,z0x1,z0x2,z0x3,z0x4,trivial⟩
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pos,um,ut,erz,az,z0x0,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,av,ezr,erz,z0x0,z0x1,d0x1,trivial⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,ezr,erz,az,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,erz,az,z0x0,z0x1,d1x0,d1x2,d1x3,trivial⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,trivial⟩
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,vr,vw,trivial⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,trivial⟩
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,vr,vw,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.pay.floor,ut,rb,ezr,erz,az,z0x0,z0x1,z0x2,trivial⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 2 ⟨ζ,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,un,uv,rb,ezr,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,ut,erz,z0x0,z0x1,d0x0,d1x2,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,z0x0,z0x1,d0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 3 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,kz,kwz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.pos,ut,uv,uk,kz,kwz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,uk,kz,kwz,z0x0,z0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 19 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,uk,cm,hg,ie,gr,her,z0x1,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 20 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,z0x1,z0x2,trivial⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 21 ⟨ζ,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,ut,uv,cm,hg,ie,z0x0,z0x1,z0x2,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 0 ⟨ζ,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ef,z0x0,z0x1,z0x2,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 1 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 2 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 1 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 3 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 2 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 4 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 22 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ur,hs,rv,g0x0,wax0,wax1,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 3 ⟨ζ,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,hX,xmu,g0x0,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 5 ⟨ζ,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ur,cm,hs,rv,lmu,xmu,g0x0,y,d0x0,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 6 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 7 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 8 ⟨ζ,h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·rcases step53 k (37) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 10 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 11 ⟨ζ,h.q.hc,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0,d1x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 23 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 12 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 13 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,wax3,d1x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 14 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,wax3,d1x0,d2x2,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 15 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,d1x1,d1x2,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 16 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 24 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 18 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x1,d1x2,trivial⟩
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 19 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 20 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 21 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,uv,ie,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x0,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 22 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 23 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
      ·rcases step53 r (42) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 24 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d2x0,trivial⟩
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 T (49) with d5x0|d5x0
          ·rcases step53 p (149) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 25 ⟨ζ,h.q.hv.1,h.q.hv.2,un,ie,lm,high.eq,g0x0,wax0,d0x1,d1x0,d5x0,d6x0,trivial⟩
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 26 ⟨ζ,h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d7x0,trivial⟩
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 p (204) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 27 ⟨ζ,un,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,d5x0,d9x0,d10x0,trivial⟩
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 28 ⟨ζ,lm,high.eq,g0x0,wax0,d1x0,d2x0,d9x0,d11x0,trivial⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 29 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.cz,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,d8x0,d11x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.cz,ie,high.eq,g0x0,wax1,eq7,d0x1,d2x0,d3x0,d4x0,d5x0,d7x0,d8x0,d9x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk2 31 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0,d8x0,trivial⟩
          ·rcases splitGap53 h.modT (by decide) (12) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 25 ⟨ζ,d4x0,d5x0,d6x0,trivial⟩
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 0 ⟨ζ,h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d7x0,trivial⟩
            ·rcases step53 p (155) with d8x0|d8x0
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 1 ⟨ζ,h.pay.floor,high.eq,high.w5,g0x0,eq7,d1x0,d7x0,d8x0,d10x0,trivial⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.floor,ie,high.eq,g0x0,wax1,eq7,d2x0,d3x0,d4x0,d6x0,d7x0,d9x0,d10x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d9x0,trivial⟩
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 4 ⟨ζ,lm,high.eq,g0x0,wax0,d1x0,d2x0,d10x0,d11x0,trivial⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.cz,h.pay.floor,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d4x0,d6x0,d9x0,d11x0,trivial⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.cz,ie,g0x0,wax1,eq7,d2x0,d3x0,d4x0,d6x0,d7x0,d8x0,d9x0,d10x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 27 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d8x0,d9x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 6 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d1x0,d4x2,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 28 ⟨ζ,d0x0,d3x4,trivial⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 p (176) with d4x0|d4x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 4 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d1x0,d5x0,d6x0,trivial⟩
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 5 ⟨ζ,h.q.hv.1,ya,hg,ie,lm,d1x0,d6x0,d7x0,trivial⟩
            ·rcases step53 e (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 29 ⟨ζ,h.q.hv.1,ie,high.w5,g0x0,wax0,d5x0,d7x0,d8x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,h.pay.floor,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d2x0,d3x0,d7x0,d8x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,trivial⟩
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 6 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d1x0,d5x0,d6x0,trivial⟩
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 7 ⟨ζ,h.q.hv.1,ya,hg,ie,lm,d1x0,d6x0,d7x0,trivial⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d3x0,d4x0,d5x0,d7x0,trivial⟩
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ay,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0,d6x0,trivial⟩
           ·rcases splitGap53 h.modT (by decide) (12) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ya,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d5x0,d6x0,d7x0,trivial⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ya,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d5x0,d6x0,d7x0,trivial⟩
        ·rcases step53 k (69) with d4x0|d4x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 11 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d1x0,d4x0,d5x0,trivial⟩
          ·rcases step53 r (44) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 12 ⟨ζ,h.q.hv.1,ya,hg,ie,lm,d1x0,d5x0,d6x0,trivial⟩
           ·rcases step53 e (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 30 ⟨ζ,h.q.hv.1,ie,high.w5,g0x0,wax0,d4x0,d6x0,d7x0,trivial⟩
            ·rcases step53 T (49) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,um,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d2x0,d6x0,d7x0,d9x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 31 ⟨ζ,d3x0,d8x0,d9x0,trivial⟩
             ·rcases step53 p (138) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 11 ⟨ζ,h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,d6x0,d9x0,trivial⟩
              ·rcases step53 k (68) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 0 ⟨ζ,h.q.hv.1,h.q.hv.2,ie,high.w5,g0x0,wax0,d6x0,d10x0,trivial⟩
               ·rcases step53 b (0) with d11x0|d11x0
                ·rcases step53 i (0) with d12x0|d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 1 ⟨ζ,high.w5,g0x0,wax0,d4x0,d6x0,d7x0,d12x0,trivial⟩
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.floor,um,high.eq,g0x0,wax1,eq7,d2x0,d6x0,d7x0,d8x0,d10x0,d11x0,d12x0,trivial⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,wax1,eq7,d2x0,d6x0,d7x0,d8x0,d10x0,d11x0,trivial⟩
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 14 ⟨ζ,hg,high.eq,eq7,d3x2,d4x0,d5x0,trivial⟩
          ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,wax1,eq7,d0x1,d2x0,d4x0,d5x0,d6x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,wax1,eq7,d0x1,d2x0,d4x0,d6x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 2 ⟨ζ,d0x0,d2x4,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
      ·rcases step53 r (42) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 17 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0,trivial⟩
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x0,d2x0,d3x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 19 ⟨ζ,h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d3x0,d3x1,trivial⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 3 ⟨ζ,d0x0,d3x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d2x0,d3x0,trivial⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk3 13 ⟨ζ,ay,d3x1,d4x0,trivial⟩
         ·rcases step53 p (509) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x0,d3x3,d5x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 22 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x0,d3x1,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 23 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x0,d3x2,d3x3,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 24 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x3,d1x0,d2x0,d2x1,d2x5,trivial⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 25 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax1,eq7,d0x0,d0x2,d0x3,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 27 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 29 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 31 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 0 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,high.eq,g0x0,g0x1,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 1 ⟨ζ,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 2 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 3 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,high.eq,high.w2,g0x1,y,trivial⟩
theorem cLocalP64At64x65_1:Rules53 .p 64 ⟨17575578,17575478,-27278303,4233488,9406263,-13639151,-4438593,0,1366065,18606572,248150,1570668,-3687090,0,25803,187104,503770⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 1 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.bi,h.pay.pos,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,z0x2,z0x4,trivial⟩
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pos,um,ut,ez,az,hz.hw,z0x0,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.bi,h.pay.floor,un,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x1,trivial⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,av,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,h.oddLimit,un,uv,ay,ez,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.pole.1,ut,uv,ez,ezr,erz,z0x0,z0x1,d1x2,d1x3,trivial⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 p (219) with d3x0|d3x0
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.limit,ut,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d5x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.limit,h.pay.pole.1,re,un,ue,z0x0,z0x1,d0x0,d1x3,d2x0,d4x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.oddLimit,re,ut,ay,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,trivial⟩
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw,trivial⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.limit,h.oddLimit,re,ut,ay,ez,erz,z0x0,z0x1,d1x0,d1x3,d2x0,trivial⟩
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.floor,ut,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x2,trivial⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 2 ⟨ζ,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.limit,un,uv,rb,ez,ezr,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.bi,h.limit,ut,ez,erz,hz.hw,z0x0,z0x1,d0x0,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,h.oddLimit,un,uv,ay,ez,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.pole.1,ut,uv,ez,ezr,erz,z0x0,z0x1,d1x2,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,h.oddLimit,un,uv,ay,ez,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.pay.pole.1,h.oddLimit,un,uv,ay,ez,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.pay.floor,ezr,erz,z0x0,z0x1,d0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 3 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,ez,kz,kwz,z0x0,z0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 22 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.pay.pos,ut,uv,cm,ie,gr,her,z0x1,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 23 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.pay.pos,ut,uv,cm,ie,gr,her,z0x1,z0x2,trivial⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 24 ⟨ζ,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,ie,z0x0,z0x1,z0x2,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 10 ⟨ζ,h.q.hX,h.q.hi,h.b0,h.so,h.pay.pos,un,ut,av,cm,hg,ie,ef,z0x0,z0x1,z0x2,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 11 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 4 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,hL,hX,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 12 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hk,hs,hL,hX,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 5 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 13 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 6 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.bi,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 14 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hk,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 25 ⟨ζ,h.q.hc,h.q.hi,h.q.hs,h.bi,h.pay.pos,ut,ur,ie,hk,hs,rv,g0x0,wax0,wax1,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 7 ⟨ζ,h.q.hi,h.q.ha,h.so,h.pay.pos,h.pay.pole.1,un,av,cm,ie,hk,hs,hX,lmu,xmu,g0x0,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 15 ⟨ζ,h.q.hi,h.bi,h.pay.pos,ut,uv,ur,cm,ie,hk,hs,rv,lmu,xmu,g0x0,y,d0x0,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 16 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 17 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 18 ⟨ζ,h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,hg,ie,la,high.eq,wax0,wax1,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·rcases step53 k (37) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 20 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 21 ⟨ζ,h.q.hc,h.q.he.2,h.b0,h.pay.pos,h.pay.pole.1,un,av,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0,d1x0,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 26 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 22 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 23 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,wax3,d1x0,d2x0,d3x1,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 24 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,wax3,d2x0,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 25 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,d1x0,d2x1,d2x2,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 26 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d1x1,d1x5,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 27 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 29 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 30 ⟨ζ,h.q.he.2,hg,high.eq,wax0,d0x0,d2x1,d2x3,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 27 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 31 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x0,d2x1,d2x2,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x5,trivial⟩
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 1 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.bi,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 2 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,h.pay.floor,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 3 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d3x0,trivial⟩
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 T (49) with d5x0|d5x0
          ·rcases step53 p (149) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 4 ⟨ζ,h.q.hv.1,h.q.hv.2,un,ie,lm,high.eq,g0x0,wax0,d0x1,d2x0,d5x0,d6x0,trivial⟩
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 5 ⟨ζ,h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d7x0,trivial⟩
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 p (204) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 6 ⟨ζ,un,lm,high.eq,g0x0,wax0,d0x1,d2x0,d3x0,d5x0,d9x0,d10x0,trivial⟩
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 7 ⟨ζ,lm,high.eq,g0x0,wax0,d2x0,d3x0,d9x0,d11x0,trivial⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,d8x0,d11x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,ie,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d3x0,d4x0,d5x0,d7x0,d8x0,d9x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0,d8x0,trivial⟩
          ·rcases splitGap53 h.modT (by decide) (12) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 28 ⟨ζ,d4x0,d5x0,d6x0,trivial⟩
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 11 ⟨ζ,h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d7x0,trivial⟩
            ·rcases step53 p (155) with d8x0|d8x0
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 12 ⟨ζ,h.pay.floor,high.eq,high.w5,g0x0,eq7,d2x0,d7x0,d8x0,d10x0,trivial⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.pay.floor,ie,high.eq,g0x0,wax1,eq7,d1x0,d3x0,d4x0,d6x0,d7x0,d9x0,d10x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.pay.floor,high.eq,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d9x0,trivial⟩
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 15 ⟨ζ,lm,high.eq,g0x0,wax0,d2x0,d3x0,d10x0,d11x0,trivial⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.pay.floor,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d4x0,d6x0,d9x0,d11x0,trivial⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 29 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,ie,g0x0,wax1,eq7,d1x0,d3x0,d4x0,d6x0,d7x0,d8x0,d9x0,d10x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d8x0,d9x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 17 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d4x2,trivial⟩
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 p (176) with d4x0|d4x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 8 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d5x0,d6x0,trivial⟩
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 9 ⟨ζ,h.q.hv.1,ya,hg,ie,lm,d2x0,d6x0,d7x0,trivial⟩
            ·rcases step53 e (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 31 ⟨ζ,h.q.hv.1,ie,high.w5,g0x0,wax0,d5x0,d7x0,d8x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.pay.floor,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d3x0,d7x0,d8x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.pay.floor,ie,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,trivial⟩
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 10 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d5x0,d6x0,trivial⟩
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 11 ⟨ζ,h.q.hv.1,ya,hg,ie,lm,d2x0,d6x0,d7x0,trivial⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d3x0,d4x0,d5x0,d7x0,trivial⟩
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.floor,ay,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0,d6x0,trivial⟩
           ·rcases splitGap53 h.modT (by decide) (12) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d5x0,d7x0,trivial⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 22 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.floor,high.eq,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d5x0,d7x0,trivial⟩
        ·rcases step53 k (69) with d4x0|d4x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 13 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d4x0,d5x0,trivial⟩
          ·rcases step53 r (44) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 14 ⟨ζ,h.q.hv.1,ya,hg,ie,lm,d2x0,d5x0,d6x0,trivial⟩
           ·rcases step53 e (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 0 ⟨ζ,h.q.hv.1,ie,high.w5,g0x0,wax0,d4x0,d6x0,d7x0,trivial⟩
            ·rcases step53 T (49) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 23 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,um,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d6x0,d7x0,d9x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 1 ⟨ζ,d3x0,d8x0,d9x0,trivial⟩
             ·rcases step53 p (138) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 24 ⟨ζ,h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,d6x0,d9x0,trivial⟩
              ·rcases step53 k (68) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 2 ⟨ζ,h.q.hv.1,h.q.hv.2,ie,high.w5,g0x0,wax0,d6x0,d10x0,trivial⟩
               ·rcases step53 b (0) with d11x0|d11x0
                ·rcases step53 i (0) with d12x0|d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 3 ⟨ζ,high.w5,g0x0,wax0,d4x0,d6x0,d7x0,d12x0,trivial⟩
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 25 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.pay.floor,um,high.eq,g0x0,wax1,eq7,d1x0,d6x0,d7x0,d8x0,d10x0,d11x0,d12x0,trivial⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.pay.floor,um,high.eq,g0x0,wax1,eq7,d1x0,d6x0,d7x0,d8x0,d10x0,d11x0,trivial⟩
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 27 ⟨ζ,hg,high.eq,eq7,d3x2,d4x0,d5x0,trivial⟩
          ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.floor,um,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d4x0,d5x0,d6x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 29 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.pay.floor,um,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d4x0,d6x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ⟨ζ,d0x0,d1x4,trivial⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 30 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d3x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 31 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,d1x0,d2x0,d3x0,trivial⟩
       ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 5 ⟨ζ,d0x0,d3x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d2x0,d3x0,trivial⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 15 ⟨ζ,ay,d3x1,d4x0,trivial⟩
         ·rcases step53 p (509) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x0,d3x3,d5x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x0,d3x1,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x0,d3x2,d3x3,trivial⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 4 ⟨ζ,h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d1x1,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x3,d1x0,d1x1,d1x5,d2x0,trivial⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 6 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,ut,high.eq,g0x0,wax1,eq7,d0x0,d0x2,d0x3,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 8 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.floor,ut,uv,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 12 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 13 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,la,high.eq,g0x0,g0x1,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 14 ⟨ζ,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 15 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.bi,h.pay.floor,ut,uv,ie,lm,high.eq,high.w2,high.w5,g0x0,g0x1,y,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 16 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.pay.pos,ut,av,cm,ie,la,high.eq,high.w2,g0x1,y,trivial⟩
theorem cLocalP64At64x65_2:Rules53 .p 64 ⟨1836658619,1757543800,-1650708149,441769508,922158448,-1363920936,-420823663,0,96446820,10,24814520,159354409,-371224258,27307286,0,20249477,51747305⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,erz,z0x0,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,erz,z0x0,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,um,ut,ez,az,hz.hw,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,ue,ezr,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases step53 p (219) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,ut,ez,erz,z0x0,z0x1,d1x0,d1x3,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,h.limit,h.pay.pole.1,re,un,ue,z0x0,z0x1,d0x0,d1x3,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.he.1,h.q.hv.2,z0x0,d0x0,d1x3,d2x0,d3x0,d3x1,vr]
     ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,erz,z0x0,z0x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3]
  ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.bi,h.pay.floor,ut,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1,z0x2]
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,ut,uv,rb,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,ue,erz,z0x0,z0x1,d0x0,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,ezr,erz,az,z0x0,z0x1,d0x2]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uk,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,h.pay.pole.1,uk,ez,kwz,z0x0,z0x1,z0x2]
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,kwz,z0x1,d1x0,d2x0]
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,z0x1,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,z0x1,d0x0,d1x0,d2x0,d3x0,d4x1,d5x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kwz,z0x1,d0x0,d1x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,z0x0,z0x1,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ez,z0x0,z0x1,d1x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,d1x0,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,ez,z0x0,z0x1,d1x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,d1x0,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,d1x0,d3x0,d4x1,d4x2,d4x3]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,z0x0,z0x1,d0x0,d1x0,d3x0,d3x1]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,z0x0,z0x1,d0x0,d1x0,d1x5,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,hg,z0x0,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (32) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ef,her,z0x0,z0x2,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,z0x0,z0x2,d1x0,d2x0,d3x0,d4x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,hg,ef,z0x0,z0x2,d0x0,d1x0,d3x1,d3x2]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x2,d0x0,d2x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x2,d0x0,d2x0,d2x1]
     ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x2,d0x0,d2x0,d2x1]
    ·rcases step53 r (65) with d2x0|d2x0
     ·linarith only[hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (32) with d4x0|d4x0
       ·linarith only[h.q.he.2,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x2,d1x0,d1x5,d3x0,d4x0]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
      ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,hs,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,hs,wax0,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,hg,hs,wax0,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hk,g0x0,wax1,wax2,d1x0,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hs,g0x0,wax1,wax2,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,hk,g0x0,wax1,wax2,d0x0,d1x0,d2x0,d2x1,d2x3]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ue,hk,g0x0,wax1,wax2,d0x0,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hX,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hk,rv,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (63) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
      ·linarith only[h.q.he.2,d1x0,d2x0]
      ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,d2x0]
    ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d0x2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (51) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,d2x0]
      ·rcases step53 r (50) with d3x0|d3x0
       ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d3x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 k (37) with d5x0|d5x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d3x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,wax3,d0x0,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,d1x0,d4x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
        ·linarith only[h.q.he.2,d1x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax2,wax3,d0x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
        ·linarith only[h.q.he.2,d1x0,d4x0]
        ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,wax3,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·linarith only[ay,d3x1,d4x0]
        ·rcases step53 r (52) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ya,hg,high.eq,wax0,wax2,wax3,d0x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,wax3,d0x0,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax2,wax3,d0x0,d3x2]
      ·rcases step53 r (52) with d3x0|d3x0
       ·linarith only[hg,high.eq,wax0,d2x1,d2x3,d3x0]
       ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,wax3,d0x0,d2x0,d2x1,d3x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,wax3,d0x1,d0x2]
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d0x1,d0x2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (12) with d2x0|d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d4x0]
         ·rcases step53 p (167) with d5x0|d5x0
          ·rcases step53 a (1) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d0x1,d2x0,d3x0,d4x0,d5x0,d6x0]
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·linarith only[ay,d6x0,d7x0]
            ·rcases step53 k (68) with d8x0|d8x0
             ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d8x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0,d5x0,d8x0]
          ·rcases step53 k (68) with d6x0|d6x0
           ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d6x0]
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d3x0,d4x0,d7x0,d8x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0]
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x2,d4x0]
         ·rcases step53 T (49) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (11) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d4x0,d6x0]
           ·linarith only[d3x0,d5x0,d6x0]
          ·rcases step53 p (138) with d6x0|d6x0
           ·linarith only[h.q.hv.1,h.q.hv.2,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,d4x0,d6x0]
           ·rcases step53 k (68) with d7x0|d7x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,high.w5,g0x0,wax0,d4x0,d7x0]
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·linarith only[h.q.hc,h.q.hX,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d2x0,d4x0,d8x0,d9x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,um,high.eq,g0x0,wax1,eq7,d1x0,d4x0,d5x0,d7x0,d8x0,d9x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,wax1,eq7,d1x0,d4x0,d5x0,d7x0,d8x0]
       ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d3x0]
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 k (68) with d5x0|d5x0
          ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d5x0]
          ·rcases step53 p (155) with d6x0|d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·linarith only[h.q.he.1,h.pay.floor,high.eq,high.w5,g0x0,wax0,d5x0,d6x0,d8x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,high.eq,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0]
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·rcases step53 k (69) with d9x0|d9x0
              ·linarith only[h.q.he.1,lm,high.eq,g0x0,wax0,d8x0,d9x0]
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,h.pay.floor,hg,high.eq,wax1,eq7,d1x0,d2x0,d4x0,d7x0,d9x0]
             ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0]
         ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d4x2,d5x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,high.eq,high.w5,g0x0,wax0,wax1,d1x0,d2x0,d5x0]
      ·linarith only[d0x0,d1x4]
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0]
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 k (69) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·rcases step53 r (42) with d5x0|d5x0
          ·linarith only[h.q.ha,hg,high.eq,d0x1,d1x0,d5x0]
          ·linarith only[high.eq,g0x0,wax0,d3x0,d4x0,d5x0]
         ·rcases step53 p (478) with d5x0|d5x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,high.eq,g0x0,wax0,d0x1,d0x3,d3x0,d5x0]
          ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d2x0,d3x0,d4x0,d5x0]
        ·rcases step53 p (514) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax1,d0x0,d0x2,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,d0x3,d2x0,d2x1,d2x5]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 b (0) with d2x0|d2x0
       ·rcases step53 k (69) with d3x0|d3x0
        ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d3x0]
        ·rcases step53 p (514) with d4x0|d4x0
         ·rcases step53 a (0) with d5x0|d5x0
          ·linarith only[h.q.he.2,high.eq,g0x0,eq7,d0x2,d0x3,d1x0,d3x0,d4x0,d5x0]
          ·rcases step53 r (43) with d6x0|d6x0
           ·linarith only[hg,high.eq,eq7,d3x0,d5x0,d6x0]
           ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
            ·linarith only[h.q.hv.1,h.q.hv.2,un,high.eq,high.w5,g0x0,wax0,d0x0,d0x1,d3x0,d4x0,d7x1]
            ·linarith only[h.q.he.2,h.q.hi,high.eq,g0x0,d0x2,d1x0,d6x0,d7x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0,d7x1,d7x2,d7x3]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.cz,ut,high.eq,g0x0,wax1,eq7,d0x0,d1x0,d2x0,d3x0,d6x0,d7x3]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.cz,ut,hg,high.eq,wax1,eq7,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.bi,d0x1,d1x0,d2x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,av,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0]
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d3x0]
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[d2x0,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x0,d3x0,d5x0]
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·linarith only[d2x0,d5x0,d6x0]
         ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,high.eq,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x0,d3x0,d4x0,d6x0]
        ·rcases step53 r (128) with d6x0|d6x0
         ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,g0x0,g0x1,y,d0x0,d0x2,d2x0,d3x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x0,d4x0,d6x0]
        ·rcases step53 w (256) with d6x0|d6x0
         ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x0,d3x0,d5x2,d6x0]
         ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d3x0,d4x0,d5x1,d6x0]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
       ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x0,d4x1,d4x2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[ay,d4x1,d5x0]
        ·rcases step53 k (128) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d4x1,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x0,d3x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x0,d4x1,d6x0]
     ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,d2x2,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,g0x0,g0x1,y,d0x0,d0x2,d1x0,d2x1,d3x0]
    ·rcases splitGap53 h.q.hp (by decide) (64) with d2x0|d2x0
     ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d1x0,d1x1,d2x0]
     ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,g0x1,y,d0x0,d0x2,d1x0,d1x1,d1x5,d2x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
