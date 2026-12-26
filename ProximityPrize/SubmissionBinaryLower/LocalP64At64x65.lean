import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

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
private noncomputable def fr51:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr52:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr53:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr54:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fr55:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr56:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr57:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr58:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def fr59:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr60:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr61:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr62:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18197858 (.sub (.v 0) (.v 1))) (.mul 17631811 (.v 1))) (.mul (-16560565) (.v 2))) (.mul 4208066 (.v 3))) (.mul 9475540 (.sub (.v 4) (.v 5)))) (.mul 5264852 (.v 6))) (.mul (-4210387) (.sub (.v 7) (.v 5)))) (.mul 1308050 (.v 8))) (.mul 50 (.v 6))) (.mul 248947 (.v 9))) (.mul 1570304 (.v 10))) (.mul (-3971663) (.v 11))) (.mul 212862 (.v 12))) (.mul 73859 (.v 13))) (.mul 279253 (.v 14))) (.mul 473086 (.v 15))) (.k 0)
private noncomputable def fr63:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr64:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr65:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fr66:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr67:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr68:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr69:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr70:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr71:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fr72:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr73:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr74:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr75:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr76:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr77:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr78:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr79:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr80:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr81:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr82:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def fr83:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr84:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def fr85:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr86:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr87:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr88:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr89:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr90:FQ.R:=.le (.mul 1 (.k 64)) (.v 15)
private noncomputable def fr91:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr92:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def fr93:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr94:FQ.R:=.le (.mul 6 (.k 64)) (.v 15)
private noncomputable def fr95:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def fr96:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr97:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr98:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fr99:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def fr100:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def fr101:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr102:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr103:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr104:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def fr105:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr106:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr107:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr108:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr109:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr110:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr111:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr112:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr113:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr114:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr115:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr116:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr117:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def fr118:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 4 (.k 64))
private noncomputable def fr119:FQ.R:=.le (.v 3) (.k 37)
private noncomputable def fr120:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr121:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr122:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fr123:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr124:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 3)
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr126:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr127:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr128:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr129:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr130:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr131:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr132:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr133:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr134:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr135:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def fr136:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr137:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr138:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr139:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr140:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr141:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr142:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr143:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr144:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr145:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr146:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr147:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr148:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr149:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr150:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr151:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr152:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def fr153:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr154:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr155:FQ.R:=.le (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9))))
private noncomputable def fr156:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def fr157:FQ.R:=.eq (.v 9) (.k 64)
private noncomputable def fr158:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def fr159:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 18 (.v 8))) (.mul 10 (.v 4))) (.v 7)
private noncomputable def fr160:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 21))
private noncomputable def fr161:FQ.R:=.le (.v 8) (.k 49)
private noncomputable def fr162:FQ.R:=.le (.v 7) (.k 149)
private noncomputable def fr163:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr164:FQ.R:=.le (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6))))
private noncomputable def fr165:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr166:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr167:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr168:FQ.R:=.le (.v 2) (.k 68)
private noncomputable def fr169:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr170:FQ.R:=.le (.add (.mul 3 (.sub (.v 9) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 8))))
private noncomputable def fr171:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 2))
private noncomputable def fr172:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr173:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 5)))
private noncomputable def fr174:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 9)) (.v 4))) (.mul 18 (.v 7))) (.mul 10 (.v 3))) (.v 6)
private noncomputable def fr175:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul 2 (.k 21))
private noncomputable def fr176:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 2)
private noncomputable def fr177:FQ.R:=.le (.v 7) (.k 49)
private noncomputable def fr178:FQ.R:=.le (.v 6) (.k 204)
private noncomputable def fr179:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5))))
private noncomputable def fr180:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr181:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr182:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr183:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr184:FQ.R:=.le (.v 1) (.k 69)
private noncomputable def fr185:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 64))
private noncomputable def fr186:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr187:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr188:FQ.R:=.le (.v 10) (.k 49)
private noncomputable def fr189:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr190:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fr191:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 3)
private noncomputable def fr192:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr193:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr194:FQ.R:=.le (.add (.k 49) (.k 1)) (.v 1)
private noncomputable def fr195:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 12))
private noncomputable def fr196:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 3)) (.v 5)
private noncomputable def fr197:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def fr198:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr199:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul 7 (.k 64))
private noncomputable def fr200:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 1)
private noncomputable def fr201:FQ.R:=.le (.v 5) (.k 155)
private noncomputable def fr202:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr203:FQ.R:=.le (.add (.k 155) (.k 1)) (.v 9)
private noncomputable def fr204:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr205:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr206:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr207:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr208:FQ.R:=.le (.v 2) (.k 69)
private noncomputable def fr209:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr210:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr211:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr212:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr213:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr214:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr215:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fr216:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr217:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr218:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr219:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr220:FQ.R:=.le (.v 9) (.k 176)
private noncomputable def fr221:FQ.R:=.le (.add (.k 176) (.k 1)) (.v 9)
private noncomputable def fr222:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fr223:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr224:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr225:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr226:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr227:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 12))
private noncomputable def fr228:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 11))
private noncomputable def fr229:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr230:FQ.R:=.le (.v 1) (.k 49)
private noncomputable def fr231:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr232:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 4)) (.v 6)
private noncomputable def fr233:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr234:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr235:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr236:FQ.R:=.le (.v 6) (.k 138)
private noncomputable def fr237:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr238:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 2)
private noncomputable def fr239:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr240:FQ.R:=.le (.add (.k 49) (.k 1)) (.v 10)
private noncomputable def fr241:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr242:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr243:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 7 (.k 64))
private noncomputable def fr244:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr245:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 0)
private noncomputable def fr246:FQ.R:=.le (.v 1) (.k 44)
private noncomputable def fr247:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr248:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr249:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr250:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr251:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr252:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr253:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr254:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr255:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr256:FQ.R:=.le (.v 9) (.k 509)
private noncomputable def fr257:FQ.R:=.le (.add (.k 509) (.k 1)) (.v 9)
private noncomputable def fr258:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr259:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr260:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr261:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr262:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr263:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr264:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr265:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def fr266:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr267:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def fr268:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr269:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr270:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def fr271:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr272:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr273:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17575578 (.sub (.v 0) (.v 1))) (.mul 17575478 (.v 1))) (.mul (-27278303) (.v 2))) (.mul 4233488 (.v 3))) (.mul 9406263 (.sub (.v 4) (.v 5)))) (.mul (-13639151) (.v 6))) (.mul (-4438593) (.sub (.v 7) (.v 5)))) (.mul 1366065 (.v 8))) (.mul 248150 (.v 9))) (.mul 1570668 (.v 10))) (.mul 25803 (.v 11))) (.mul 187104 (.v 12))) (.mul 503770 (.v 13))) (.k 0)
private noncomputable def fr274:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr275:FQ.R:=.le (.mul 0 (.k 64)) (.v 13)
private noncomputable def fr276:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fr277:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fr278:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr279:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr280:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr281:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fr282:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr283:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr284:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr285:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr286:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr287:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr288:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr289:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr290:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr291:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr292:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr293:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr294:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr295:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr296:FQ.R:=.le (.v 9) (.k 219)
private noncomputable def fr297:FQ.R:=.le (.v 14) (.k 3)
private noncomputable def fr298:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 14)
private noncomputable def fr299:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr300:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr301:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr302:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 9)
private noncomputable def fr303:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr304:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr305:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr306:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fr307:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr308:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17575578 (.sub (.v 0) (.v 1))) (.mul 17575478 (.v 1))) (.mul (-27278303) (.v 2))) (.mul 4233488 (.v 3))) (.mul 9406263 (.sub (.v 4) (.v 5)))) (.mul (-13639151) (.v 6))) (.mul (-4438593) (.sub (.v 7) (.v 5)))) (.mul 1366065 (.v 8))) (.mul 18606572 (.v 6))) (.mul 248150 (.v 9))) (.mul 1570668 (.v 10))) (.mul (-3687090) (.v 11))) (.mul 25803 (.v 12))) (.mul 187104 (.v 13))) (.mul 503770 (.v 14))) (.k 0)
private noncomputable def fr309:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr310:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr311:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr312:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr313:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr314:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fr315:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr316:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def fr317:FQ.R:=.le (.mul 1 (.k 64)) (.v 14)
private noncomputable def fr318:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def fr319:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr320:FQ.R:=.le (.mul 6 (.k 64)) (.v 14)
private noncomputable def fr321:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def fr322:FQ.R:=.le (.mul 4 (.k 64)) (.v 12)
private noncomputable def fr323:FQ.R:=.le (.mul 3 (.k 64)) (.v 13)
private noncomputable def fr324:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 12)
private noncomputable def fr325:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 13)
private noncomputable def fr326:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr327:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 12)
private noncomputable def fr328:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 64))) (.v 13)
private noncomputable def fr329:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 15))) (.v 14)
private noncomputable def fr330:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr331:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 15)) (.v 4))
private noncomputable def fr332:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr333:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr334:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr335:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr336:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr337:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr338:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr339:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 64))
private noncomputable def fr340:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 22))
private noncomputable def fr341:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr342:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr343:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 1))
private noncomputable def fr344:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 64))
private noncomputable def fr345:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr346:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr347:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr348:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr349:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr350:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr351:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr352:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr353:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr354:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr355:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr356:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr357:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr358:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr359:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1836658619 (.sub (.v 0) (.v 1))) (.mul 1757543800 (.v 1))) (.mul (-1650708149) (.v 2))) (.mul 441769508 (.v 3))) (.mul 922158448 (.sub (.v 4) (.v 5)))) (.mul (-1363920936) (.v 6))) (.mul (-420823663) (.sub (.v 7) (.v 5)))) (.mul 96446820 (.v 8))) (.mul 24814520 (.v 9))) (.mul 159354409 (.v 10))) (.mul 27307286 (.v 11))) (.mul 20249477 (.v 12))) (.mul 51747305 (.v 13))) (.k 0)
private noncomputable def fr360:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 64)
private noncomputable def fr361:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr362:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr363:FQ.R:=.le (.v 6) (.k 219)
private noncomputable def fr364:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr365:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr366:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr367:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr368:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 64))
private noncomputable def fr369:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 15))
private noncomputable def fr370:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 3)))
private noncomputable def fr371:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr372:FQ.R:=.le (.mul 64 (.add (.neg (.k 3)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr373:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr374:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr375:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr376:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr377:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1836658619 (.sub (.v 0) (.v 1))) (.mul 1757543800 (.v 1))) (.mul (-1650708149) (.v 2))) (.mul 441769508 (.v 3))) (.mul 922158448 (.sub (.v 4) (.v 5)))) (.mul (-1363920936) (.v 6))) (.mul (-420823663) (.sub (.v 7) (.v 5)))) (.mul 96446820 (.v 8))) (.mul 10 (.v 6))) (.mul 24814520 (.v 9))) (.mul 159354409 (.v 10))) (.mul (-371224258) (.v 11))) (.mul 27307286 (.v 12))) (.mul 20249477 (.v 13))) (.mul 51747305 (.v 14))) (.k 0)
private noncomputable def fr378:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr379:FQ.R:=.le (.v 3) (.k 32)
private noncomputable def fr380:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 3)
private noncomputable def fr381:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr382:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def fr383:FQ.R:=.le (.add (.mul 2 (.v 3)) (.v 4)) (.add (.v 2) (.v 1))
private noncomputable def fr384:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr385:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr386:FQ.R:=.le (.v 1) (.k 65)
private noncomputable def fr387:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr388:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 0)
private noncomputable def fr389:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 32))
private noncomputable def fr390:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr391:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr392:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fr393:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr394:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 64))
private noncomputable def fr395:FQ.R:=.le (.v 4) (.k 63)
private noncomputable def fr396:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 0)
private noncomputable def fr397:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 31))
private noncomputable def fr398:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr399:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr400:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 64))
private noncomputable def fr401:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr402:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fr403:FQ.R:=.le (.v 4) (.k 51)
private noncomputable def fr404:FQ.R:=.le (.v 4) (.k 50)
private noncomputable def fr405:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def fr406:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def fr407:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def fr408:FQ.R:=.le (.add (.k 51) (.k 1)) (.v 0)
private noncomputable def fr409:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 25))
private noncomputable def fr410:FQ.R:=.le (.add (.k 51) (.k 1)) (.v 4)
private noncomputable def fr411:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr412:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr413:FQ.R:=.le (.v 4) (.k 52)
private noncomputable def fr414:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def fr415:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 4 (.k 64))
private noncomputable def fr416:FQ.R:=.le (.v 1) (.k 52)
private noncomputable def fr417:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr418:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 12))
private noncomputable def fr419:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 5))
private noncomputable def fr420:FQ.R:=.le (.v 7) (.k 167)
private noncomputable def fr421:FQ.R:=.le (.v 10) (.k 1)
private noncomputable def fr422:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr423:FQ.R:=.le (.v 9) (.k 167)
private noncomputable def fr424:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr425:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr426:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 4))
private noncomputable def fr427:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr428:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr429:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def fr430:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr431:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fr432:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 1)
private noncomputable def fr433:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 8))
private noncomputable def fr434:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 6))
private noncomputable def fr435:FQ.R:=.le (.v 6) (.k 478)
private noncomputable def fr436:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr437:FQ.R:=.le (.add (.k 478) (.k 1)) (.v 9)
private noncomputable def fr438:FQ.R:=.le (.v 9) (.k 514)
private noncomputable def fr439:FQ.R:=.le (.add (.k 514) (.k 1)) (.v 9)
private noncomputable def fr440:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 7 (.k 64))
private noncomputable def fr441:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr442:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr443:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 2)
private noncomputable def fr444:FQ.R:=.le (.v 6) (.k 514)
private noncomputable def fr445:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fr446:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr447:FQ.R:=.le (.v 1) (.k 43)
private noncomputable def fr448:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr449:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr450:FQ.R:=.le (.v 7) (.k 514)
private noncomputable def fr451:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr452:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 2)
private noncomputable def fr453:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 4)
private noncomputable def fr454:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr455:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def fr456:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def fr457:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr458:FQ.R:=.eq (.v 4) (.mul 3 (.k 64))
private noncomputable def fr459:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def fr460:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr461:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr462:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr463:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr464:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def fr465:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def fr466:FQ.R:=.le (.v 7) (.k 256)
private noncomputable def fr467:FQ.R:=.eq (.v 7) (.mul 3 (.k 64))
private noncomputable def fr468:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 64))
private noncomputable def fr469:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr470:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr471:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr472:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 6)
private noncomputable def fr473:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def fr474:FQ.R:=.eq (.v 6) (.mul 3 (.k 64))
private noncomputable def fr475:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 16 (.k 64))
private noncomputable def fr476:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fr477:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def fr478:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def fr479:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 64))
private noncomputable def fr480:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr481:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr51,fr52],[1,1]⟩,⟨[fr52,fr51],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr51,fr194,fr195],[2,1,1]⟩,⟨[fr229,fr230,fr231],[2,1,1]⟩,⟨[fr253,fr52,fr254],[1,1,1]⟩,⟨[fr387,fr388,fr389],[1,1,1]⟩,⟨[fr387,fr52,fr254],[1,1,1]⟩,⟨[fr387,fr396,fr397],[1,1,1]⟩,⟨[fr387,fr408,fr409],[1,1,1]⟩,⟨[fr253,fr422,fr254],[1,1,1]⟩,⟨[fr51,fr460,fr461],[2,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr204,fr4,fr454,fr43,fr193],[3,2,1,1,2]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr241,fr242,fr243,fr244,fr245,fr246],[8,(-4),1,4,4,8]⟩,⟨[fr241,fr382,fr383,fr384,fr385,fr386],[12,1,6,(-6),2,10]⟩,⟨[fr241,fr242,fr415,fr384,fr385,fr416],[12,(-6),1,(-6),2,10]⟩,⟨[fr28,fr241,fr425,fr426,fr427,fr428],[2,2,(-1),1,1,4]⟩,⟨[fr242,fr429,fr430,fr431,fr216,fr432],[4,8,1,4,4,8]⟩,⟨[fr241,fr242,fr243,fr245,fr446,fr447],[8,(-4),1,4,4,8]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr63,fr149,fr34,fr150,fr151,fr152,fr153],[3,2,3,4,1,1,6]⟩,⟨[fr204,fr63,fr149,fr150,fr152,fr183,fr205],[5,3,3,4,1,6,3]⟩,⟨[fr237,fr181,fr182,fr184,fr238,fr239,fr51],[4,16,5,20,4,8,20]⟩,⟨[fr204,fr3,fr250,fr262,fr251,fr263],[2,1,1,1,(-3),1]⟩,⟨[fr342,fr150,fr343,fr344,fr345,fr263,fr346],[10,12,(-6),1,10,(-6),2]⟩,⟨[fr63,fr366,fr367,fr368,fr369],[4,4,4,1,4]⟩,⟨[fr20,fr21,fr63,fr108,fr118,fr405,fr119],[28,12,4,4,(-1),4,12]⟩,⟨[fr204,fr63,fr149,fr34,fr150,fr152,fr417],[5,3,3,3,4,1,6]⟩,⟨[fr204,fr63,fr149,fr150,fr152,fr205,fr183],[5,3,3,4,1,3,6]⟩,⟨[fr204,fr63,fr149,fr34,fr152,fr458,fr459],[5,3,3,3,1,(-4),6]⟩,⟨[fr204,fr63,fr149,fr152,fr458,fr205,fr479],[5,3,3,1,(-4),3,6]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr179,fr180,fr181,fr182,fr183,fr176,fr51,fr184],[4,12,8,3,4,4,12,12]⟩,⟨[fr63,fr210,fr150,fr151,fr152,fr211,fr212,fr213],[3,3,4,3,1,2,3,8]⟩,⟨[fr63,fr163,fr214,fr166,fr167,fr208,fr215,fr216],[20,20,4,16,5,20,4,12]⟩,⟨[fr63,fr149,fr163,fr214,fr166,fr167,fr215,fr168],[20,12,8,4,16,5,4,20]⟩,⟨[fr63,fr149,fr2,fr247,fr179,fr180,fr248,fr153],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr204,fr149,fr247,fr180,fr250,fr183,fr251,fr252],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[fr204,fr149,fr247,fr180,fr250,fr251,fr252,fr183],[3,1,2,(-1),1,(-5),(-1),3]⟩,⟨[fr20,fr21,fr63,fr336,fr398,fr399,fr400,fr401],[14,4,2,2,2,6,1,2]⟩,⟨[fr63,fr149,fr163,fr214,fr166,fr167,fr207,fr168],[20,8,12,4,16,5,4,20]⟩,⟨[fr169,fr179,fr180,fr181,fr182,fr51,fr184],[4,4,12,8,3,12,12]⟩,⟨[fr204,fr3,fr180,fr181,fr451,fr189,fr452,fr129],[2,2,1,2,1,1,3,2]⟩,⟨[fr63,fr151,fr179,fr180,fr129,fr473],[3,3,1,2,1,2]⟩,⟨[fr204,fr149,fr180,fr250,fr481,fr251,fr252,fr479],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr20,fr21,fr107,fr63,fr108,fr109,fr110,fr111,fr112],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr20,fr21,fr107,fr63,fr108,fr109,fr110,fr111,fr113],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr20,fr21,fr107,fr63,fr108,fr109,fr111,fr118,fr119],[56,24,4,8,8,8,(-4),(-1),20]⟩,⟨[fr20,fr21,fr107,fr63,fr108,fr109,fr111,fr132,fr133],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr63,fr149,fr163,fr164,fr165,fr166,fr167,fr168],[12,8,4,4,12,8,3,12]⟩,⟨[fr196,fr197,fr198,fr166,fr199,fr183,fr200,fr201,fr51],[3,3,1,10,1,5,28,3,98]⟩,⟨[fr260,fr164,fr165,fr166,fr167,fr261,fr189,fr208],[14,4,12,8,3,6,6,12]⟩,⟨[fr28,fr149,fr360,fr361,fr362,fr363,fr251,fr364,fr365],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[fr20,fr21,fr107,fr63,fr108,fr109,fr111,fr394,fr395],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr20,fr21,fr63,fr108,fr109,fr110,fr111,fr394,fr402],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[fr20,fr107,fr63,fr108,fr109,fr111,fr118,fr403,fr51],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[fr20,fr21,fr107,fr63,fr108,fr109,fr111,fr118,fr404],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr169,fr196,fr197,fr198,fr166,fr182,fr200,fr201,fr51],[20,4,4,8,40,7,4,4,164]⟩,⟨[fr20,fr63,fr108,fr111,fr474,fr475,fr476,fr477,fr51],[32,8,8,(-4),(-8),(-1),4,20,24]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr63,fr206,fr163,fr164,fr165,fr166,fr167,fr207,fr208,fr209],[3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr63,fr149,fr232,fr163,fr233,fr234,fr235,fr167,fr215,fr236],[210,183,5,27,5,11,54,10,1,5]⟩,⟨[fr22,fr20,fr21,fr63,fr336,fr337,fr338,fr339,fr340,fr341],[10,14,6,2,2,12,(-6),1,10,6]⟩,⟨[fr20,fr21,fr63,fr108,fr406,fr109,fr111,fr118,fr403,fr407],[14,6,2,2,6,12,(-6),1,10,6]⟩,⟨[fr63,fr149,fr232,fr163,fr233,fr234,fr235,fr167,fr207,fr236],[210,182,5,28,5,11,54,10,1,5]⟩,⟨[fr260,fr63,fr149,fr233,fr235,fr167,fr433,fr434,fr208,fr435],[40,84,84,60,120,25,40,2,20,4]⟩,⟨[fr260,fr233,fr235,fr440,fr441,fr442,fr189,fr443,fr444,fr445],[336,76,152,23,8,8,168,412,16,164]⟩,⟨[fr20,fr63,fr336,fr338,fr467,fr468,fr469,fr470,fr471,fr472],[5,2,2,13,26,1,9,13,3,19]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr169,fr170,fr171,fr172,fr173,fr174,fr175,fr176,fr177,fr51,fr178],[30,55,180,140,30,3,70,40,54,165,3]⟩]
private theorem frk8:FQ.allOk 10 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr63,fr149,fr28,fr154,fr155,fr156,fr157,fr158,fr159,fr160,fr161,fr162],[165,125,30,40,55,180,140,30,3,30,54,3]⟩,⟨[fr63,fr154,fr155,fr156,fr157,fr158,fr159,fr418,fr216,fr419,fr420,fr421],[315,315,105,480,540,80,8,144,208,170,8,125]⟩,⟨[fr63,fr149,fr28,fr156,fr448,fr157,fr158,fr445,fr449,fr443,fr450,fr159],[300,400,120,60,120,600,105,216,100,60,12,12]⟩]
private theorem frk9:FQ.allOk 11 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr273,fr1,fr2,fr3,fr96,fr4,fr6,fr7,fr34,fr10,fr11,fr274,fr5,fr13,fr14],[10,13660650,5,89033970,1199,1000,2481500,15706680,49679098,49677899,86713616,(-42330084),258030,1871040,5037700]⟩,⟨[fr273,fr1,fr2,fr3,fr96,fr4,fr6,fr7,fr34,fr10,fr11,fr274,fr5,fr13,fr275],[10,13660650,5,89033970,1199,1000,2481500,15706680,49679098,49677899,86713616,(-42330084),258030,1871040,5037700]⟩,⟨[fr273,fr1,fr276,fr129,fr3,fr4,fr6,fr23,fr8,fr278,fr56,fr12,fr57,fr18,fr19],[4,5464260,103212,209368,70090144,400,992600,6282672,7305336,54347236,27382988,19870680,9406263,748416,2015080]⟩,⟨[fr273,fr1,fr276,fr277,fr129,fr3,fr4,fr6,fr23,fr8,fr278,fr56,fr12,fr57,fr275],[4,5464260,103212,748416,209368,70090144,400,992600,6282672,7305336,54347236,27382988,19870680,9406263,2015080]⟩,⟨[fr273,fr1,fr276,fr277,fr129,fr3,fr4,fr6,fr23,fr8,fr278,fr56,fr12,fr60,fr307],[4,5464260,103212,748416,209368,70090144,400,992600,6282672,7305336,54347236,27382988,19870680,7391183,2015080]⟩,⟨[fr359,fr1,fr3,fr20,fr4,fr64,fr5,fr6,fr7,fr34,fr300,fr11,fr274,fr13,fr14],[1,96446820,393615844,74471173,79111309,3510,27307286,24814520,159354409,3510,501338295,862582641,(-441762488),20249477,51747305]⟩,⟨[fr359,fr1,fr3,fr20,fr4,fr64,fr6,fr7,fr34,fr300,fr11,fr274,fr13,fr16,fr275],[1,96446820,393615844,74471173,79111309,3510,24814520,159354409,3510,501338295,862582641,(-441762488),20249477,27307286,51747305]⟩,⟨[fr359,fr1,fr129,fr3,fr63,fr64,fr5,fr6,fr7,fr8,fr278,fr12,fr57,fr18,fr19],[1,96446820,194890635,1521341502,41304643,120419462,27307286,24814520,159354409,501334785,1169030301,621754247,230539612,20249477,51747305]⟩,⟨[fr359,fr1,fr277,fr129,fr3,fr63,fr64,fr6,fr7,fr8,fr278,fr12,fr57,fr16,fr275],[1,96446820,20249477,194890635,1521341502,41304643,120419462,24814520,159354409,501334785,1169030301,621754247,230539612,27307286,51747305]⟩,⟨[fr359,fr1,fr277,fr129,fr3,fr309,fr4,fr5,fr6,fr7,fr8,fr12,fr307,fr43,fr370],[1,96446820,20249477,1363920936,393615844,361258386,79114819,27307286,24814520,159354409,501334785,501334785,51747305,1650708149,178792307]⟩,⟨[fr359,fr1,fr277,fr129,fr3,fr63,fr64,fr5,fr6,fr307,fr371,fr43,fr372,fr46,fr126],[2,192893640,40498954,1150110188,1948130896,416832476,575062114,54614572,49629040,103494610,1577731684,1001167842,36848307,1002669570,318708818]⟩,⟨[fr359,fr1,fr277,fr3,fr4,fr5,fr6,fr7,fr12,fr307,fr371,fr43,fr372,fr46,fr48],[1,96446820,20249477,1757536780,79114819,27307286,24814520,159354409,7020,51747305,1363920936,1650708149,162187927,501334785,862593171]⟩,⟨[fr359,fr1,fr277,fr129,fr20,fr63,fr64,fr5,fr6,fr7,fr278,fr60,fr307,fr46,fr374],[1,96446820,20249477,1154687621,1286381078,602849159,681963978,27307286,24814520,159354409,209233315,178792307,51747305,501334785,1183298763]⟩,⟨[fr359,fr1,fr277,fr129,fr3,fr4,fr5,fr6,fr8,fr60,fr307,fr371,fr43,fr376,fr126],[4,385787280,80997908,3450344604,3579802516,316459276,109229144,99258080,3450372684,213834443,206989220,2005339140,6602832596,1445033544,637417636]⟩,⟨[fr359,fr1,fr277,fr3,fr4,fr5,fr6,fr7,fr56,fr60,fr307,fr371,fr44,fr46,fr304],[4,385787280,80997908,3579802516,316459276,109229144,99258080,637417636,3450372684,213834443,206989220,2005339140,(-297912772),2005339140,3450344604]⟩]
private theorem frk10:FQ.allOk 14 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[6,7848300,81270807,29162165,3396282,1277172,1493682,9421824,6301958,7171545,5472935,44208760,18946438,443154,1675518,2838516]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[6,7848300,81270807,29162165,3396282,1493682,9421824,6301958,7171545,5472935,44208760,18946438,443154,1675518,1277172,2838516]⟩,⟨[fr0,fr1,fr18,fr2,fr3,fr4,fr5,fr6,fr23,fr35,fr8,fr56,fr12,fr57,fr58,fr59],[3,3924150,221577,15794556,11844615,1698141,638586,746841,4710912,3972749,2400886,22854473,15795459,7106655,837759,1419258]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr6,fr23,fr35,fr8,fr56,fr12,fr57,fr16,fr17],[3,3924150,221577,837759,15794556,11844615,1698141,746841,4710912,3972749,2400886,22854473,15795459,7106655,638586,1419258]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr6,fr23,fr35,fr8,fr56,fr12,fr60,fr61],[3,3924150,221577,837759,15794556,11844615,1698141,638586,746841,4710912,3972749,2400886,22854473,15795459,5687397,1419258]⟩,⟨[fr273,fr1,fr276,fr277,fr2,fr20,fr4,fr6,fr22,fr23,fr278,fr279,fr280,fr25,fr281,fr282],[1,1366065,25803,187104,86746192,70623205,100,248150,1826334,1570668,97901508,2483835,33510431,(-6026042),503770,2483835]⟩,⟨[fr273,fr1,fr276,fr277,fr21,fr15,fr4,fr283,fr34,fr278,fr10,fr11,fr280,fr25,fr281,fr284],[3,4098195,77409,561312,6667256,1791562,300,482672,3188294,3084129,7736762,28305000,19209987,(-6758240),1511310,261778]⟩,⟨[fr273,fr1,fr276,fr277,fr21,fr4,fr285,fr278,fr10,fr11,fr279,fr280,fr25,fr281,fr286,fr284],[9,12294585,232227,1683936,22811491,900,7895370,18026792,6584790,91800747,3271380,55785582,(-22205408),4533930,482672,785334]⟩,⟨[fr273,fr1,fr276,fr277,fr3,fr4,fr287,fr7,fr34,fr35,fr278,fr10,fr25,fr281,fr286,fr288],[12,16392780,309636,2245248,98734736,1200,148731972,18848016,138854824,138798784,128872772,29834040,(-63531707),6045240,992600,163620972]⟩,⟨[fr273,fr1,fr276,fr277,fr2,fr20,fr28,fr4,fr287,fr23,fr278,fr11,fr25,fr281,fr37,fr289],[1,1366065,25803,187104,3127808,2503362,4670,100,1240750,2483835,30003,16116581,(-2299122),503770,913167,124075]⟩,⟨[fr273,fr1,fr276,fr277,fr2,fr4,fr7,fr23,fr35,fr278,fr10,fr11,fr25,fr281,fr293,fr294],[1,1366065,25803,187104,30603,100,316652,1254016,1209548,30003,625045,12394331,(-2299122),503770,1861125,124075]⟩,⟨[fr273,fr1,fr276,fr277,fr4,fr287,fr23,fr278,fr25,fr281,fr37,fr295,fr43,fr296,fr107,fr297],[58,79231770,1496574,10852032,5800,1046079539,144062430,709754913,(-224017266),29218660,52963686,16263169,872386661,18133638,472809442,254973981]⟩,⟨[fr273,fr1,fr276,fr277,fr129,fr4,fr287,fr23,fr278,fr11,fr25,fr281,fr37,fr295,fr43,fr298],[1,1366065,25803,187104,11758857,100,11169085,2483835,32338,1227581,(-2299122),503770,913167,124075,24790803,1243085]⟩,⟨[fr273,fr1,fr276,fr277,fr4,fr287,fr7,fr299,fr34,fr300,fr25,fr281,fr286,fr295,fr43,fr301],[59,80597835,1522377,11039136,5900,83162650,92669412,242740407,241579872,534672402,(-117038148),29722430,3722010,1737410,1609419877,630728779]⟩,⟨[fr273,fr1,fr276,fr277,fr3,fr4,fr7,fr25,fr281,fr295,fr44,fr303,fr46,fr304,fr47,fr48],[1,1366065,25803,187104,12364328,100,1570668,(-2299122),503770,124075,27278303,9926000,4967670,13018776,23565751,1227581]⟩,⟨[fr273,fr1,fr276,fr277,fr3,fr4,fr7,fr25,fr281,fr305,fr44,fr303,fr46,fr304,fr47,fr48],[1,1366065,25803,187104,12364328,100,1570668,(-2299122),503770,124075,27278303,8685250,4967670,13018776,23565751,3709081]⟩,⟨[fr273,fr1,fr276,fr277,fr2,fr4,fr283,fr23,fr50,fr278,fr10,fr11,fr279,fr280,fr25,fr275],[84,114749460,2167452,15716736,237388988,8400,10169991,46539240,3558203,454437910,183452118,735017653,10169991,308629241,(-144825260),42316680]⟩,⟨[fr273,fr1,fr276,fr277,fr3,fr4,fr287,fr34,fr35,fr50,fr278,fr10,fr53,fr306,fr37,fr288],[12,16392780,309636,2245248,57045536,1200,163620972,92202624,163613784,992600,163613772,56040,63531707,6045240,4974384,163620972]⟩,⟨[fr273,fr1,fr276,fr277,fr2,fr28,fr4,fr287,fr23,fr278,fr11,fr280,fr53,fr306,fr37,fr289],[1,1366065,25803,187104,1876127,4670,100,1240750,2483835,30003,14864900,1251681,2299122,503770,913167,124075]⟩,⟨[fr273,fr1,fr276,fr277,fr2,fr4,fr7,fr23,fr35,fr278,fr10,fr11,fr53,fr306,fr293,fr294],[1,1366065,25803,187104,30603,100,316652,1254016,1209548,30003,625045,12394331,2299122,503770,1861125,124075]⟩,⟨[fr273,fr1,fr276,fr277,fr2,fr20,fr21,fr28,fr15,fr4,fr283,fr10,fr11,fr53,fr306,fr284],[3,4098195,77409,561312,14531711,35231680,9751385,1594147,1791562,300,482672,6142615,47514987,6758240,1511310,261778]⟩,⟨[fr308,fr18,fr19,fr3,fr21,fr309,fr63,fr64,fr6,fr23,fr35,fr65,fr66,fr67,fr68,fr61],[1,25803,187104,24661414,5720338,1401542,2423413,2423513,248150,1570668,1826334,1366065,10037579,2321025,5070158,503770]⟩,⟨[fr308,fr18,fr19,fr3,fr21,fr63,fr64,fr6,fr23,fr35,fr65,fr66,fr67,fr68,fr70,fr54],[6,154818,1122624,136756148,20306608,17343562,17344162,1488900,9424008,10958004,8196390,63028558,13926150,33224032,2321849,3022620]⟩,⟨[fr308,fr19,fr3,fr63,fr64,fr6,fr7,fr34,fr35,fr65,fr16,fr66,fr72,fr13,fr54,fr73],[6,1122624,36075326,17343562,17344162,1488900,9424008,34682624,64488644,8196390,80374214,29804526,2321849,154818,3022620,47150182]⟩,⟨[fr308,fr1,fr3,fr96,fr4,fr6,fr23,fr9,fr66,fr311,fr81,fr97,fr98,fr322,fr323,fr320],[15,20490975,194364765,4713429,1500,3722250,23560020,13697505,74511315,(-44648604),33933547,99464521,55306350,387045,2806560,7556550]⟩,⟨[fr308,fr1,fr2,fr3,fr63,fr64,fr6,fr98,fr121,fr13,fr58,fr59,fr125,fr43,fr46,fr126],[6,8196390,76954708,53420982,17343562,17344162,1488900,22122540,2321849,154818,1122624,3022620,47150182,94293170,29806020,9424008]⟩,⟨[fr308,fr1,fr18,fr2,fr3,fr63,fr64,fr6,fr7,fr98,fr134,fr14,fr17,fr138,fr43,fr46],[6,8196390,154818,76954708,53420982,17343562,17344162,1488900,9424008,22122540,2321849,1122624,3022620,47150182,94293170,29806020]⟩,⟨[fr308,fr1,fr18,fr19,fr66,fr98,fr54,fr185,fr43,fr187,fr46,fr202,fr191,fr203,fr189,fr192],[4,5464260,103212,748416,19869684,14748360,2015080,4438593,89243528,19870680,7305336,6282672,34688324,992600,400,90171996]⟩,⟨[fr308,fr1,fr18,fr19,fr4,fr98,fr54,fr185,fr43,fr186,fr187,fr46,fr202,fr191,fr203,fr193],[4,5464260,103212,748416,70302312,14748360,2015080,4438593,109113212,19869684,39740364,7305336,6282672,34688324,992600,70301912]⟩,⟨[fr359,fr1,fr277,fr2,fr20,fr4,fr5,fr6,fr22,fr23,fr278,fr279,fr280,fr25,fr281,fr282],[2,192893640,40498954,17540987410,16466078199,158229638,54614572,49629040,365251934,318708818,19767494497,501334785,6738534192,(-1223554324),103494610,501334785]⟩,⟨[fr359,fr1,fr277,fr20,fr28,fr4,fr5,fr283,fr278,fr10,fr11,fr279,fr280,fr25,fr281,fr284],[18,1736042760,364490586,11413896911,3140627118,1424066742,491531148,287306951,5806352111,3715241020,13944904721,1084078996,12422562317,(-4156120778),931451490,159354409]⟩,⟨[fr359,fr1,fr277,fr20,fr28,fr4,fr5,fr278,fr10,fr11,fr279,fr280,fr25,fr281,fr286,fr284],[54,5208128280,1093471758,26197096105,2526514530,4272200226,1474593444,24314423157,11145723060,34364733437,6699920400,44737667677,(-13617590138),2794354470,287306951,478063227]⟩]
private theorem frk11:FQ.allOk 15 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr359,fr1,fr277,fr3,fr4,fr5,fr287,fr7,fr34,fr35,fr278,fr10,fr25,fr281,fr286,fr288],[12,1157361840,242993724,9874278320,949377828,327687432,14817731652,1912252908,959994556,899461936,12832485812,3038275020,(-6394540037),620967660,99258080,16306602852]⟩,⟨[fr359,fr1,fr277,fr2,fr3,fr20,fr28,fr4,fr5,fr287,fr23,fr11,fr25,fr281,fr37,fr289],[2,192893640,40498954,610288270,3255818,2630408386,10088770,158229638,54614572,248145200,501334785,3214057542,(-469029954),103494610,182625967,24814520]⟩,⟨[fr359,fr1,fr277,fr129,fr20,fr4,fr5,fr287,fr7,fr34,fr300,fr10,fr11,fr25,fr281,fr292],[1,96446820,20249477,186101880,81311145,79114819,27307286,372217800,159354409,251561676,249773109,251561676,614447971,(-234514977),51747305,12407260]⟩,⟨[fr359,fr1,fr277,fr20,fr15,fr4,fr5,fr23,fr300,fr10,fr11,fr25,fr281,fr37,fr293,fr294],[1,96446820,20249477,949833385,14040,79114819,27307286,184414702,1613869,65445756,1234825011,(-234514977),51747305,25060293,186101880,12407260]⟩,⟨[fr359,fr1,fr277,fr4,fr5,fr287,fr23,fr278,fr25,fr281,fr37,fr295,fr296,fr43,fr107,fr297],[174,16781746680,3523408998,13765978506,4751467764,313821792812,43616126295,212927235284,(-68006988758),9004031070,15888459129,4879001516,5440276552,74295982642,142648879206,76498328468]⟩,⟨[fr359,fr1,fr277,fr129,fr4,fr5,fr287,fr23,fr278,fr11,fr25,fr281,fr37,fr295,fr43,fr298],[2,192893640,40498954,2365665563,158229638,54614572,2238351185,501334785,1788567,236315142,(-469029954),103494610,182625967,24814520,2826997447,253189585]⟩,⟨[fr359,fr1,fr277,fr4,fr5,fr287,fr7,fr299,fr34,fr300,fr25,fr281,fr286,fr295,fr43,fr301],[59,5690362380,1194719143,4667774321,1611129874,8313243280,9401910131,24271530124,23891448565,53470200880,(-11975308683),3053090995,372214992,173705852,97391780791,62803545489]⟩,⟨[fr359,fr1,fr277,fr3,fr20,fr4,fr5,fr287,fr7,fr23,fr300,fr11,fr25,fr281,fr295,fr302],[5,482234100,101247385,1968059564,372334805,395574095,136536430,37440,796767365,4680,2506664565,4312937775,(-552216565),258736525,468,124071664]⟩,⟨[fr359,fr1,fr277,fr129,fr3,fr4,fr5,fr287,fr7,fr34,fr278,fr10,fr11,fr25,fr281,fr305],[1,96446820,20249477,270668843,413351346,79114819,27307286,868508200,159354409,5044385,411723437,253189585,366302771,(-234514977),51747305,12407260]⟩,⟨[fr359,fr1,fr277,fr20,fr4,fr283,fr23,fr50,fr278,fr10,fr11,fr279,fr280,fr25,fr16,fr275],[56,5401021920,1133970712,28683186032,4430429864,668827597,3157562720,240261841,30298647262,12321382306,33090715251,668827597,36318488755,(-9925046716),1529208016,2897849080]⟩,⟨[fr359,fr1,fr277,fr3,fr4,fr5,fr287,fr23,fr35,fr50,fr278,fr10,fr53,fr306,fr37,fr288],[12,1157361840,242993724,5705438960,949377828,327687432,16306602852,1852567602,3380913936,99258080,16306518612,60532620,6394540037,620967660,2322508614,16306602852]⟩,⟨[fr359,fr1,fr277,fr2,fr3,fr20,fr28,fr4,fr5,fr287,fr23,fr11,fr53,fr306,fr37,fr289],[2,192893640,40498954,610288270,3255818,2630408386,10088770,158229638,54614572,248145200,501334785,3214057542,469029954,103494610,182625967,24814520]⟩,⟨[fr359,fr1,fr277,fr129,fr3,fr20,fr4,fr5,fr287,fr7,fr34,fr10,fr11,fr53,fr306,fr292],[1,96446820,20249477,186101880,249773109,580857363,79114819,27307286,372217800,159354409,501334785,501334785,614447971,234514977,51747305,12407260]⟩,⟨[fr359,fr1,fr277,fr20,fr15,fr4,fr5,fr299,fr23,fr300,fr11,fr53,fr306,fr37,fr293,fr294],[1,96446820,20249477,818941873,14040,79114819,27307286,65445756,249860458,1613869,1234825011,234514977,51747305,90506049,186101880,12407260]⟩,⟨[fr359,fr1,fr277,fr129,fr3,fr4,fr5,fr287,fr7,fr34,fr278,fr10,fr11,fr53,fr306,fr295],[1,96446820,20249477,22523643,1033714346,79114819,27307286,992580800,159354409,5044385,908013837,253189585,118157571,234514977,51747305,12407260]⟩,⟨[fr359,fr1,fr277,fr129,fr3,fr4,fr5,fr287,fr7,fr34,fr278,fr10,fr11,fr53,fr306,fr305],[1,96446820,20249477,270668843,413351346,79114819,27307286,868508200,159354409,5044385,411723437,253189585,366302771,234514977,51747305,12407260]⟩,⟨[fr359,fr1,fr277,fr2,fr20,fr21,fr28,fr4,fr5,fr283,fr10,fr11,fr279,fr53,fr306,fr284],[18,1736042760,364490586,6616210206,36259021545,5806352111,3140627118,1424066742,491531148,287306951,3715241020,26367467038,1084078996,4156120778,931451490,159354409]⟩,⟨[fr359,fr1,fr277,fr129,fr63,fr64,fr5,fr7,fr283,fr278,fr60,fr307,fr43,fr46,fr375,fr293],[6,578680920,121496862,7625772144,1796416868,2271105782,163843716,956126454,148887120,408866352,2318088905,310483830,410959414,3008008710,9813793384,4981340252]⟩,⟨[fr359,fr1,fr277,fr129,fr3,fr63,fr64,fr5,fr7,fr60,fr307,fr43,fr46,fr375,fr293,fr292],[6,578680920,121496862,7811307816,1973327568,1498642628,1973331542,163843716,956126454,2318088905,310483830,2010922726,3008008710,12195987304,4981340252,74443560]⟩,⟨[fr359,fr1,fr277,fr129,fr3,fr63,fr64,fr5,fr7,fr60,fr307,fr43,fr46,fr375,fr293,fr295],[6,578680920,121496862,7811307816,1228891968,1746787828,2221476742,163843716,956126454,2752343005,310483830,1018341926,3008008710,13436713304,3740614252,74443560]⟩,⟨[fr359,fr1,fr277,fr129,fr3,fr63,fr64,fr5,fr7,fr60,fr307,fr43,fr46,fr375,fr293,fr305],[2,192893640,40498954,2603769272,161485456,664977676,823207314,54614572,318708818,938126435,103494610,8587042,1002669570,4396189368,1329586484,24814520]⟩,⟨[fr377,fr19,fr129,fr3,fr21,fr63,fr64,fr13,fr6,fr7,fr35,fr8,fr65,fr16,fr61,fr73],[1,20249477,1363920926,774021654,515125434,134719624,213834443,27307286,24814520,159354409,280244943,221089842,96446820,1155561018,51747305,715169228]⟩,⟨[fr377,fr19,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr23,fr35,fr65,fr67,fr68,fr70,fr54],[2,40498954,1699665044,1948130896,416832476,575062114,54614572,49629040,317957954,750864,1001167842,192893640,549554876,1028176808,66646303,103494610]⟩,⟨[fr377,fr19,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr23,fr35,fr65,fr16,fr72,fr54,fr73],[2,40498954,2727841852,370399212,416832476,575062114,54614572,49629040,317957954,750864,1001167842,192893640,2605908492,66646303,103494610,1577731684]⟩,⟨[fr377,fr1,fr19,fr3,fr20,fr63,fr13,fr6,fr7,fr76,fr68,fr72,fr54,fr98,fr46,fr379],[2,192893640,40498954,222972674,148928266,704356503,54614572,49629040,318708818,862586141,1865255711,(-220881239),103494610,742448516,1002669570,1725158222]⟩,⟨[fr377,fr1,fr19,fr129,fr3,fr4,fr13,fr6,fr7,fr68,fr72,fr54,fr43,fr98,fr46,fr380],[4,385787280,80997908,3450344564,7030175200,316459276,109229144,99258080,637417636,2005339140,420823663,206989220,6602832596,1484897032,2005339140,3450372684]⟩,⟨[fr377,fr1,fr19,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr72,fr54,fr44,fr46,fr98,fr390],[2,192893640,40498954,1150110168,1948130896,416832476,575062114,54614572,49629040,318708818,66646303,103494610,1001167842,1002669570,742448516,1577731684]⟩,⟨[fr377,fr1,fr20,fr63,fr64,fr13,fr6,fr7,fr34,fr300,fr311,fr98,fr323,fr320,fr391,fr51],[1,96446820,1799636415,783471322,862586141,27307286,24814520,159354409,862586141,1363920926,(-441762478),371224258,20249477,51747305,1725165252,2115020730]⟩,⟨[fr377,fr1,fr129,fr63,fr64,fr13,fr6,fr7,fr299,fr81,fr98,fr323,fr320,fr43,fr46,fr192],[1,96446820,575055084,141769935,220884754,27307286,24814520,159354409,788865842,66646303,371224258,20249477,51747305,500583921,501334785,974065448]⟩,⟨[fr377,fr1,fr129,fr4,fr13,fr6,fr8,fr311,fr98,fr323,fr320,fr43,fr391,fr376,fr126,fr392],[1,96446820,1363920926,79114819,27307286,24814520,1256209015,420823663,371224258,20249477,51747305,1650708149,393615844,754874230,159354409,501334785]⟩,⟨[fr377,fr1,fr129,fr3,fr4,fr13,fr6,fr7,fr300,fr311,fr98,fr323,fr320,fr43,fr239],[1,96446820,862586141,1256209015,79114819,27307286,24814520,159354409,501334785,420823663,371224258,20249477,51747305,1650708149,862593171]⟩,⟨[fr377,fr1,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr81,fr98,fr323,fr320,fr44,fr46,fr393],[1,96446820,575055084,974065448,141769935,220884754,27307286,24814520,159354409,66646303,371224258,20249477,51747305,500583921,501334785,788865842]⟩]
private theorem frk12:FQ.allOk 15 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr377,fr1,fr129,fr21,fr4,fr13,fr6,fr7,fr98,fr121,fr58,fr59,fr46,fr192,fr405,fr124],[4,385787280,5455683704,6602832596,316459276,109229144,99258080,637417636,1484897032,420823663,80997908,206989220,2005339140,13633007796,2005339140,3450372684]⟩,⟨[fr377,fr1,fr129,fr3,fr63,fr64,fr13,fr6,fr98,fr121,fr58,fr59,fr46,fr43,fr126,fr125],[2,192893640,1150110168,1948130896,416832476,575062114,54614572,49629040,742448516,66646303,40498954,103494610,1002669570,1001167842,318708818,1577731684]⟩,⟨[fr377,fr1,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr98,fr121,fr58,fr59,fr46,fr43,fr414],[2,192893640,2727841852,1948130896,416832476,575062114,54614572,49629040,318708818,742448516,66646303,40498954,103494610,1002669570,1001167842,1577731684]⟩,⟨[fr377,fr1,fr19,fr129,fr13,fr98,fr54,fr185,fr43,fr202,fr424,fr46,fr191,fr203,fr189,fr192],[4,385787280,80997908,3450344564,109229144,1484897032,206989220,420823663,6602832596,637417636,2005339140,730503868,3450372684,99258080,316459276,7346634476]⟩,⟨[fr377,fr1,fr19,fr129,fr4,fr13,fr98,fr54,fr185,fr43,fr202,fr424,fr46,fr191,fr203,fr193],[4,385787280,80997908,3450344564,7346634476,109229144,1484897032,206989220,420823663,6602832596,637417636,2005339140,730503868,3450372684,99258080,7030175200]⟩,⟨[fr377,fr129,fr3,fr63,fr64,fr13,fr6,fr267,fr268,fr59,fr270,fr58,fr43,fr46,fr462,fr463],[2,1150110168,1948130896,416832476,575062114,54614572,49629040,613852756,64297880,103494610,66646303,40498954,1001167842,365251934,1577731684,318708818]⟩,⟨[fr377,fr3,fr20,fr4,fr13,fr6,fr7,fr140,fr267,fr268,fr59,fr270,fr58,fr46,fr462,fr464],[1,894950629,1799664535,79114819,27307286,24814520,159354409,862593171,306926378,32148940,51747305,(-110442377),20249477,501334785,1363920926,1725179312]⟩,⟨[fr377,fr129,fr63,fr64,fr13,fr6,fr7,fr267,fr268,fr59,fr270,fr58,fr43,fr46,fr462,fr192],[2,1150110168,416832476,575062114,54614572,49629040,318708818,613852756,64297880,103494610,66646303,40498954,1001167842,1002669570,1577731684,1948130896]⟩,⟨[fr377,fr129,fr3,fr63,fr64,fr13,fr6,fr22,fr267,fr268,fr59,fr270,fr58,fr43,fr126,fr480],[2,1150110168,1948130896,416832476,575062114,54614572,49629040,1002669570,613852756,64297880,103494610,66646303,40498954,1001167842,318708818,1577731684]⟩]
private theorem frk13:FQ.allOk 15 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr4,fr5,fr6,fr22,fr23,fr11,fr24,fr25,fr26,fr27],[2,2616100,147718,558506,85283293,313830605,207974863,1132094,425724,497894,4249090,3140608,69488436,5265153,(-12634339),946172,5265153]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr28,fr4,fr5,fr29,fr30,fr10,fr11,fr25,fr26,fr31],[18,23544900,1329462,5026554,409600360,374353318,53539702,28332242,10188846,3831516,2910742,10762262,23391464,280679298,(-40460821),8515548,1570304]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr4,fr5,fr30,fr10,fr11,fr24,fr25,fr26,fr32,fr31],[54,70634700,3988386,15079662,1249761482,1253473434,230476914,30566538,11494548,62564622,24757638,902593566,4651068,(-133025431),25546644,2910742,4710912]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr21,fr4,fr5,fr33,fr7,fr34,fr35,fr10,fr25,fr26,fr32,fr36],[12,15696600,886308,3351036,101465360,26858448,6792564,2554344,145831896,18843648,108686496,105251940,33308196,(-62774257),5677032,995788,160768716]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr20,fr28,fr4,fr5,fr33,fr23,fr11,fr25,fr26,fr37,fr38],[2,2616100,147718,558506,43548165,502532,25447382,572426,1132094,425724,2489470,5265153,31773726,(-4593503),946172,2124545,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr28,fr4,fr5,fr33,fr7,fr23,fr10,fr11,fr25,fr26,fr39],[2,2616100,147718,558506,28335004,5481472,5827707,1132094,425724,7468410,2578054,562554,4702599,11857966,(-4593503),946172,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr28,fr4,fr5,fr23,fr11,fr24,fr25,fr26,fr37,fr40,fr41],[2,2616100,147718,558506,35577223,14484438,2068427,1132094,425724,5265153,23802784,502532,(-4593503),946172,2124545,3482939,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr28,fr4,fr5,fr33,fr23,fr11,fr25,fr26,fr37,fr42,fr43],[2,2616100,147718,558506,13674525,2992002,5551366,1132094,425724,19915760,5265153,1900086,(-4593503),946172,2124545,248947,29320958]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr7,fr25,fr26,fr42,fr44,fr45,fr46,fr47,fr48],[2,2616100,147718,558506,11774439,24807848,1132094,425724,3140608,(-4593503),946172,248947,33121130,19915760,10530306,47282972,1900086]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr28,fr4,fr5,fr33,fr23,fr11,fr25,fr26,fr37,fr49,fr43],[2,2616100,147718,558506,18653465,502532,5551366,1132094,425724,17426290,5265153,6879026,(-4593503),946172,2124545,248947,19363078]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr7,fr25,fr26,fr49,fr44,fr45,fr46,fr47,fr48],[2,2616100,147718,558506,11774439,24807848,1132094,425724,3140608,(-4593503),946172,248947,33121130,17426290,10530306,47282972,6879026]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr4,fr29,fr23,fr50,fr10,fr11,fr24,fr25,fr16,fr17],[56,73250800,4136104,15638168,1119893179,1005604730,295935554,31698632,6531059,28657240,2469991,133586990,684943418,6531059,(-96674952),11920272,26492816]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr21,fr4,fr5,fr33,fr34,fr35,fr50,fr10,fr53,fr54,fr37,fr36],[12,15696600,886308,3351036,66612780,103534124,6792564,2554344,160768716,20061364,88323544,995788,3434556,62774257,5677032,5055264,160768716]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr20,fr28,fr4,fr5,fr33,fr23,fr11,fr53,fr54,fr37,fr38],[2,2616100,147718,558506,43548165,502532,25447382,572426,1132094,425724,2489470,5265153,31773726,4593503,946172,2124545,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr28,fr4,fr5,fr33,fr7,fr23,fr10,fr11,fr53,fr54,fr39],[2,2616100,147718,558506,28335004,5481472,5827707,1132094,425724,7468410,2578054,562554,4702599,11857966,4593503,946172,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr28,fr55,fr4,fr5,fr23,fr11,fr53,fr54,fr37,fr40,fr41],[2,2616100,147718,558506,36582287,16494566,1063363,502532,1132094,425724,5265153,24807848,4593503,946172,2124545,3482939,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr33,fr7,fr34,fr35,fr10,fr11,fr53,fr54,fr42],[2,2616100,147718,558506,19225891,2992002,1132094,425724,19915760,3140608,18790652,18218226,5551366,1900086,4593503,946172,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr33,fr7,fr34,fr35,fr10,fr11,fr53,fr54,fr49],[2,2616100,147718,558506,24204831,502532,1132094,425724,17426290,3140608,8832772,8260346,5551366,6879026,4593503,946172,248947]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr20,fr21,fr28,fr55,fr4,fr5,fr29,fr10,fr11,fr53,fr54,fr31],[18,23544900,1329462,5026554,425743753,395877842,53539702,12188849,10762262,10188846,3831516,2910742,39534857,280679298,40460821,8515548,1570304]⟩,⟨[fr62,fr58,fr59,fr3,fr63,fr64,fr13,fr6,fr23,fr35,fr8,fr65,fr16,fr66,fr67,fr68,fr69],[1,73859,279253,16407577,1751996,2318043,212862,248947,1570304,660221,1464324,1308050,3556313,6628172,6219926,1363270,473086]⟩,⟨[fr62,fr58,fr59,fr2,fr3,fr63,fr64,fr13,fr6,fr23,fr35,fr65,fr16,fr66,fr67,fr70,fr71],[1,73859,279253,2053486,12990821,2240104,2806151,212862,248947,1570304,2124545,1308050,5407691,3211416,8071304,351059,473086]⟩,⟨[fr62,fr59,fr3,fr63,fr64,fr13,fr6,fr22,fr23,fr35,fr65,fr16,fr66,fr72,fr14,fr71,fr73],[1,279253,6973003,2240104,2806151,212862,248947,2053486,1570304,71059,1308050,13478995,5264902,351059,73859,473086,8071304]⟩,⟨[fr62,fr1,fr2,fr3,fr96,fr4,fr13,fr6,fr7,fr8,fr9,fr81,fr97,fr98,fr99,fr100,fr94],[6,7848300,31589412,49442031,1333428,3396282,1277172,1493682,9421824,19914684,5838117,7531822,34618051,23829978,443154,1675518,2838516]⟩,⟨[fr62,fr1,fr2,fr3,fr63,fr64,fr13,fr6,fr66,fr98,fr121,fr14,fr82,fr122,fr125,fr46,fr126],[1,1308050,8000245,15115366,2240104,2806151,212862,248947,5335961,3971663,351059,73859,279253,473086,8071304,5265153,1570304]⟩,⟨[fr62,fr1,fr58,fr2,fr3,fr63,fr64,fr13,fr6,fr7,fr66,fr98,fr134,fr15,fr135,fr138,fr46],[1,1308050,73859,8000245,15115366,2240104,2806151,212862,248947,1570304,5335961,3971663,351059,279253,473086,8071304,5265153]⟩,⟨[fr62,fr1,fr58,fr59,fr13,fr66,fr98,fr71,fr185,fr187,fr43,fr46,fr202,fr191,fr203,fr189,fr192],[4,5232200,295436,1117012,851448,21059608,15886652,1892344,4210387,21060612,45182652,8498180,6281216,33673812,995788,2264188,93851040]⟩,⟨[fr62,fr1,fr58,fr59,fr4,fr13,fr98,fr71,fr185,fr186,fr187,fr43,fr46,fr202,fr191,fr203,fr193],[4,5232200,295436,1117012,72791432,851448,15886652,1892344,4210387,21059608,42120220,66242260,8498180,6281216,33673812,995788,70527244]⟩,⟨[fr273,fr1,fr276,fr277,fr3,fr4,fr7,fr290,fr34,fr35,fr291,fr278,fr10,fr11,fr25,fr281,fr292],[1,1366065,25803,187104,589772,100,1570668,3722250,8068946,3101276,3722250,1860525,4967670,6190581,(-2299122),503770,124075]⟩,⟨[fr273,fr1,fr276,fr277,fr3,fr4,fr290,fr299,fr23,fr291,fr11,fr25,fr281,fr37,fr295,fr43,fr302],[1,1366065,25803,187104,8902261,100,640,4967510,2483835,640,8671601,(-1058452),503770,913167,8,9935101,248134]⟩,⟨[fr273,fr1,fr276,fr277,fr4,fr287,fr290,fr299,fr23,fr291,fr278,fr11,fr25,fr281,fr37,fr305,fr43],[1,1366065,25803,187104,100,1891728,6793522,2486170,2483835,6793522,6823525,3709081,(-2299122),503770,913167,124075,13036616]⟩,⟨[fr273,fr1,fr276,fr277,fr3,fr4,fr7,fr290,fr34,fr35,fr291,fr278,fr10,fr11,fr53,fr306,fr292],[1,1366065,25803,187104,589772,100,1570668,3722250,8068946,3101276,3722250,1860525,4967670,6190581,2299122,503770,124075]⟩,⟨[fr273,fr1,fr276,fr277,fr3,fr4,fr7,fr290,fr34,fr35,fr291,fr278,fr10,fr11,fr53,fr306,fr295],[1,1366065,25803,187104,589772,100,1570668,9926000,10550446,10545776,9926000,9305025,2486170,1227581,2299122,503770,124075]⟩]
private theorem frk14:FQ.allOk 16 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr273,fr1,fr276,fr277,fr2,fr4,fr7,fr290,fr34,fr35,fr291,fr278,fr10,fr11,fr53,fr306,fr305],[1,1366065,25803,187104,1891728,100,1570668,8685250,6177218,6172548,8685250,8715253,2486170,3709081,2299122,503770,124075]⟩,⟨[fr308,fr19,fr3,fr63,fr64,fr6,fr34,fr23,fr30,fr65,fr16,fr66,fr76,fr72,fr13,fr54,fr310],[4,748416,38145210,17341862,16074253,992600,48514077,6282672,18606471,5464260,27928842,21137693,1268009,4437643,103212,2015080,18606471]⟩,⟨[fr308,fr18,fr19,fr3,fr21,fr4,fr29,fr23,fr35,fr30,fr65,fr66,fr67,fr68,fr79,fr80,fr54],[1,25803,187104,35831097,19078653,100,248150,1570668,1081884,248150,1366065,6869616,2321025,1654045,11649881,1554672,503770]⟩,⟨[fr308,fr1,fr3,fr4,fr6,fr7,fr34,fr35,fr16,fr66,fr311,fr81,fr13,fr58,fr314,fr312,fr315],[6,8196390,36074726,600,1488900,9424008,34682624,64488644,72177824,29804526,(-25400928),17344162,154818,1122624,23575091,3022620,23575091]⟩,⟨[fr308,fr1,fr3,fr4,fr6,fr7,fr34,fr35,fr16,fr66,fr311,fr81,fr318,fr316,fr14,fr317,fr315],[6,8196390,36074726,600,1488900,9424008,34682624,64488644,72177824,29804526,(-25400928),17344162,23575091,154818,1122624,3022620,23575091]⟩,⟨[fr308,fr1,fr3,fr4,fr6,fr7,fr34,fr35,fr16,fr66,fr311,fr81,fr321,fr316,fr319,fr320,fr315],[6,8196390,36074726,600,1488900,9424008,34682624,64488644,72177824,29804526,(-25400928),17344162,23575091,154818,1122624,3022620,23575091]⟩,⟨[fr308,fr3,fr4,fr6,fr23,fr35,fr9,fr65,fr66,fr311,fr81,fr97,fr327,fr328,fr102,fr329,fr315],[6,65709795,600,1488900,9424008,5218506,2869749,8196390,29804526,(-25400928),17344162,29635069,154818,1122624,15364578,3022620,7322682]⟩,⟨[fr308,fr1,fr19,fr20,fr63,fr64,fr6,fr23,fr30,fr16,fr66,fr330,fr114,fr331,fr72,fr13,fr54],[2,2732130,374208,27974903,26292913,3764219,496300,3141336,1217556,17589826,21199289,11264447,15259833,(-12482003),5397589,51606,1007540]⟩,⟨[fr308,fr1,fr18,fr19,fr2,fr3,fr63,fr64,fr6,fr23,fr30,fr16,fr66,fr330,fr331,fr116,fr26],[5,6830325,129015,935520,1268009,44511490,42842533,1780631,1240750,7853340,3043890,28714732,44100297,20531201,(-23575091),5864056,2518850]⟩,⟨[fr308,fr1,fr129,fr63,fr6,fr7,fr34,fr30,fr16,fr330,fr331,fr121,fr13,fr58,fr59,fr123,fr124],[2,2732130,18940718,17575378,496300,3141336,48281010,19405450,49012298,8787789,(-28193239),7070659,51606,374208,1007540,37663349,19174034]⟩,⟨[fr308,fr1,fr2,fr3,fr4,fr6,fr7,fr331,fr98,fr121,fr13,fr58,fr59,fr125,fr43,fr46,fr332],[1,1366065,27279253,17575478,100,248150,1570668,8672081,21031252,(-1058372),25803,187104,503770,22311832,27278303,4967670,8672081]⟩,⟨[fr308,fr1,fr2,fr3,fr63,fr64,fr6,fr7,fr16,fr331,fr121,fr13,fr58,fr59,fr43,fr46,fr333],[5,6830325,24837105,20942394,22311332,22311832,1240750,7853340,28714732,(-23575091),5864056,129015,935520,2518850,47144187,24838350,23575091]⟩,⟨[fr308,fr1,fr129,fr20,fr21,fr63,fr64,fr7,fr29,fr16,fr331,fr121,fr13,fr58,fr59,fr46,fr334],[2,2732130,88832222,61605086,3037606,40688742,40688942,3141336,496300,90896584,(-49135382),17235127,51606,374208,1007540,9935340,49631682]⟩,⟨[fr308,fr1,fr2,fr3,fr63,fr64,fr6,fr22,fr16,fr331,fr121,fr13,fr58,fr59,fr43,fr126,fr335],[5,6830325,24837105,20942394,22311332,22311832,1240750,24838350,28714732,(-23575091),5864056,129015,935520,2518850,47144187,7853340,23575091]⟩,⟨[fr308,fr1,fr3,fr4,fr6,fr7,fr66,fr331,fr98,fr121,fr13,fr58,fr59,fr125,fr44,fr45,fr46],[1,1366065,44854731,100,248150,1570668,27279253,8672081,21031252,(-1058372),25803,187104,503770,22311832,(-950),8672081,4967670]⟩,⟨[fr308,fr1,fr18,fr3,fr63,fr6,fr7,fr16,fr330,fr331,fr134,fr14,fr17,fr136,fr137,fr43,fr46],[4,5464260,103212,925664,34687924,992600,6282672,19939964,17344162,(-17344162),4438593,748416,2015080,37213846,39740364,39736564,19870680]⟩,⟨[fr308,fr1,fr18,fr2,fr3,fr63,fr64,fr6,fr22,fr16,fr331,fr134,fr14,fr17,fr43,fr126,fr335],[5,6830325,129015,24837105,20942394,22311332,22311832,1240750,24838350,28714732,(-23575091),5864056,935520,2518850,47144187,7853340,23575091]⟩,⟨[fr308,fr1,fr18,fr3,fr4,fr6,fr7,fr66,fr331,fr98,fr134,fr14,fr17,fr138,fr44,fr45,fr46],[1,1366065,25803,44854731,100,248150,1570668,27279253,8672081,21031252,(-1058372),187104,503770,22311832,(-950),8672081,4967670]⟩,⟨[fr308,fr1,fr19,fr2,fr4,fr29,fr23,fr30,fr66,fr347,fr331,fr140,fr98,fr141,fr13,fr17,fr43],[3,4098195,561312,18020365,300,744450,4712004,1826334,6383043,8756695,25188201,9761442,26410892,(-4664016),77409,1511310,34579764]⟩,⟨[fr308,fr1,fr19,fr3,fr4,fr7,fr29,fr66,fr331,fr140,fr98,fr141,fr13,fr17,fr44,fr45,fr46],[3,4098195,561312,18020365,300,4712004,744450,15646713,7674811,27274832,26410892,(-4664016),77409,1511310,(-42911132),6930361,14903010]⟩,⟨[fr308,fr1,fr18,fr19,fr3,fr55,fr98,fr54,fr185,fr31,fr43,fr186,fr187,fr46,fr188,fr189,fr190],[4,5464260,103212,748416,70302312,4963000,14748360,2015080,9401593,992600,109113212,24832684,24851364,9944680,11584128,400,94244324]⟩,⟨[fr308,fr1,fr18,fr19,fr66,fr331,fr98,fr54,fr185,fr31,fr43,fr187,fr46,fr188,fr191,fr189,fr192],[4,5464260,103212,748416,24832684,4963000,24674360,2015080,8160843,992600,84280528,9944680,9944680,11584128,89281324,400,95134996]⟩,⟨[fr308,fr1,fr18,fr19,fr4,fr331,fr98,fr54,fr185,fr31,fr43,fr186,fr187,fr46,fr188,fr191,fr193],[4,5464260,103212,748416,70302312,4963000,24674360,2015080,8160843,992600,109113212,24832684,34777364,9944680,11584128,89281324,70301912]⟩,⟨[fr308,fr1,fr18,fr19,fr29,fr66,fr331,fr98,fr54,fr185,fr43,fr187,fr46,fr202,fr191,fr189,fr192],[4,5464260,103212,748416,992600,20862284,992600,16733560,2015080,5183043,88250928,17885480,7305336,6282672,45606924,400,60393996]⟩,⟨[fr308,fr1,fr18,fr19,fr4,fr29,fr331,fr98,fr54,fr185,fr43,fr186,fr187,fr46,fr202,fr191,fr193],[4,5464260,103212,748416,39531712,992600,992600,16733560,2015080,5183043,109113212,20862284,38747764,7305336,6282672,45606924,39531312]⟩,⟨[fr308,fr1,fr18,fr19,fr3,fr55,fr29,fr98,fr54,fr185,fr43,fr186,fr187,fr46,fr202,fr189,fr190],[4,5464260,103212,748416,39531712,992600,992600,14748360,2015080,5431193,109113212,20862284,36762564,7305336,6282672,400,46599524]⟩,⟨[fr308,fr1,fr18,fr19,fr21,fr4,fr29,fr331,fr145,fr98,fr217,fr54,fr31,fr43,fr46,fr137,fr218],[3,4098195,77409,561312,7959823,300,482672,1791562,9144685,51223134,6758240,1511310,261778,73875086,12285230,20464571,34983195]⟩,⟨[fr308,fr1,fr18,fr19,fr4,fr29,fr66,fr331,fr98,fr54,fr185,fr31,fr43,fr219,fr46,fr220,fr190],[384,524568960,9908352,71847936,38400,324891268,3322645756,492429188,2400700936,193447680,795426819,33507584,7152222596,922726904,1572509440,263109252,8746800172]⟩,⟨[fr308,fr1,fr18,fr19,fr4,fr66,fr331,fr145,fr98,fr217,fr54,fr31,fr43,fr46,fr221,fr222,fr137],[9,12294585,232227,1683936,900,186508633,3926670,68937587,316787498,73240147,4533930,785334,58996094,36855690,1448016,223445836,105793277]⟩,⟨[fr308,fr1,fr18,fr19,fr2,fr3,fr4,fr331,fr98,fr54,fr185,fr31,fr43,fr219,fr46,fr190,fr227],[4,5464260,103212,748416,34777364,70301912,400,4963000,24674360,2015080,8160843,992600,109113212,9944680,33112936,89281324,11584128]⟩,⟨[fr308,fr1,fr18,fr19,fr2,fr3,fr4,fr29,fr331,fr98,fr54,fr185,fr43,fr219,fr46,fr190,fr202],[4,5464260,103212,748416,38747764,39531312,400,992600,992600,16733560,2015080,5183043,109113212,17885480,7305336,45606924,6282672]⟩,⟨[fr308,fr1,fr18,fr19,fr21,fr4,fr22,fr331,fr145,fr98,fr217,fr54,fr31,fr43,fr137,fr218,fr228],[5,6830325,129015,935520,23724265,500,41391170,6203750,22320331,120124274,17699360,2518850,1240750,112667250,34751181,75681517,14480160]⟩]
private theorem frk15:FQ.allOk 16 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr308,fr1,fr18,fr19,fr29,fr22,fr331,fr98,fr54,fr185,fr43,fr137,fr218,fr240,fr191,fr189,fr192],[4,5464260,103212,748416,992600,19870680,992600,16733560,2015080,5183043,109113212,17885480,20862284,6282672,45606924,400,39531712]⟩,⟨[fr308,fr1,fr18,fr19,fr4,fr29,fr22,fr331,fr98,fr54,fr185,fr43,fr137,fr218,fr240,fr191,fr193],[4,5464260,103212,748416,39531712,992600,19870680,992600,16733560,2015080,5183043,109113212,17885480,20862284,6282672,45606924,39531312]⟩,⟨[fr308,fr1,fr18,fr19,fr3,fr4,fr29,fr22,fr331,fr98,fr54,fr185,fr31,fr43,fr190,fr137,fr136],[12,16392780,309636,2245248,151054408,1200,1930688,49140920,7166248,58577576,6045240,18690465,1047112,327339636,182893700,112054844,66775300]⟩,⟨[fr308,fr1,fr18,fr19,fr2,fr3,fr4,fr29,fr22,fr331,fr98,fr54,fr185,fr31,fr43,fr190,fr138],[12,16392780,309636,2245248,112054844,151054408,1200,1930688,49140920,7166248,58577576,6045240,18690465,1047112,327339636,182893700,45279544]⟩,⟨[fr308,fr1,fr18,fr19,fr4,fr23,fr331,fr98,fr217,fr54,fr37,fr350,fr351,fr352,fr43,fr186,fr187],[2,2732130,51606,374208,200,4967670,14875831,37125842,4598244,1007540,1826334,30003,12364328,248150,42192278,34633495,52000166]⟩,⟨[fr308,fr1,fr18,fr19,fr2,fr3,fr4,fr23,fr331,fr98,fr217,fr54,fr37,fr352,fr43,fr219,fr332],[1,1366065,25803,187104,32242253,12364328,100,2483835,13635081,30957252,2299122,503770,913167,124075,27278303,27274832,12394331]⟩,⟨[fr308,fr1,fr18,fr19,fr4,fr23,fr66,fr331,fr98,fr217,fr54,fr37,fr350,fr43,fr219,fr353,fr256],[62,84696030,1599786,11600448,6200,153997770,65764262,956598736,2141797052,340724754,31233740,56616354,681493046,1625490524,439277206,27510569,39635838]⟩,⟨[fr308,fr1,fr18,fr19,fr3,fr4,fr23,fr331,fr98,fr217,fr54,fr37,fr350,fr43,fr219,fr333,fr257],[4,5464260,103212,748416,70301912,400,9935340,7409071,29566502,4233488,2015080,3652668,27279253,109113212,7409569,19870182,992600]⟩,⟨[fr308,fr1,fr18,fr19,fr3,fr4,fr23,fr331,fr98,fr217,fr54,fr37,fr350,fr43,fr219,fr334,fr354],[6,8196390,154818,1122624,104000332,600,14903010,44627493,111377526,13794732,3022620,5479002,52090175,178577000,52100013,18182,744450]⟩,⟨[fr308,fr1,fr18,fr19,fr3,fr4,fr7,fr66,fr331,fr98,fr217,fr54,fr352,fr44,fr45,fr46,fr219],[1,1366065,25803,187104,44606581,100,1570668,32242253,13635081,30957252,2299122,503770,124075,(-4963950),12394331,4967670,27274832]⟩,⟨[fr308,fr1,fr18,fr19,fr3,fr55,fr4,fr23,fr331,fr98,fr54,fr185,fr37,fr334,fr355,fr43,fr190],[16,21857040,412848,2993664,277307984,19676,1600,39741360,(-19907044),19179352,8060320,32665975,14610672,35368,1985200,476192216,277807708]⟩,⟨[fr308,fr1,fr18,fr19,fr3,fr4,fr23,fr66,fr347,fr331,fr98,fr217,fr54,fr37,fr356,fr357,fr358],[4,5464260,103212,748416,46996375,400,9935340,108312057,36390228,104189004,77565456,14159488,2015080,3652668,9944680,801155,992600]⟩,⟨[fr308,fr1,fr18,fr19,fr3,fr4,fr29,fr23,fr35,fr66,fr347,fr331,fr140,fr145,fr98,fr54,fr264],[12,16392780,309636,2245248,72081460,1200,2977800,18848016,21916008,90308296,27476658,85407774,53778833,122393,105643568,6045240,18656064]⟩,⟨[fr308,fr18,fr19,fr2,fr3,fr63,fr64,fr6,fr23,fr30,fr66,fr330,fr331,fr140,fr265,fr266,fr59],[3,77409,561312,10143295,26706894,9286163,3414001,744450,4712004,1826334,7695199,2936231,(-4762565),11728112,(-2562055),(-4098195),1511310]⟩,⟨[fr308,fr18,fr19,fr2,fr3,fr63,fr64,fr6,fr23,fr30,fr66,fr330,fr331,fr267,fr268,fr59,fr269],[5,129015,935520,1268009,44511490,42842533,1780631,1240750,7853340,3043890,44100297,20531201,(-23575091),(-33268282),2276775,2518850,5864056]⟩,⟨[fr308,fr3,fr63,fr64,fr6,fr23,fr30,fr66,fr347,fr331,fr140,fr267,fr268,fr59,fr270,fr13,fr58],[40,565364336,29144398,29148398,9926000,62826720,24351120,233575576,34878736,80285088,179152958,132110432,18214200,20150800,(-27760681),1032120,7484160]⟩,⟨[fr308,fr18,fr19,fr3,fr4,fr29,fr23,fr35,fr66,fr347,fr331,fr140,fr145,fr267,fr268,fr59,fr271],[12,309636,2245248,72081460,1200,2977800,18848016,21916008,90308296,27476658,85407774,53778833,122393,94715048,5464260,6045240,18656064]⟩,⟨[fr308,fr18,fr19,fr2,fr3,fr63,fr64,fr6,fr23,fr30,fr65,fr66,fr330,fr331,fr140,fr272,fr59],[3,77409,561312,10143295,26706894,9286163,3414001,744450,4712004,1826334,1536140,7695199,2936231,(-4762565),11728112,2562055,1511310]⟩,⟨[fr359,fr1,fr277,fr3,fr63,fr64,fr5,fr6,fr7,fr291,fr307,fr371,fr43,fr372,fr46,fr288,fr373],[5,482234100,101247385,6595492522,467026096,862600191,136536430,124072600,796772045,1725165282,258736525,6819604680,4803139981,810939635,2506673925,1725165282,1725165282]⟩,⟨[fr377,fr19,fr129,fr3,fr20,fr55,fr63,fr64,fr13,fr6,fr7,fr30,fr65,fr16,fr378,fr61,fr310],[10,202494770,13639209260,5007459428,2976203476,3062079102,3661894064,4453042254,273072860,248145200,1593544090,1671115950,964468200,6718615724,604624307,517473050,4733195052]⟩,⟨[fr377,fr1,fr19,fr129,fr3,fr63,fr13,fr6,fr22,fr16,fr76,fr72,fr54,fr310,fr43,fr126,fr335],[14,1350255480,283492678,14641850710,7901051650,3345434788,382302004,347403280,7018686990,6274589632,4453042254,680327849,724462270,5735864622,5297745070,2230961726,5735864622]⟩,⟨[fr377,fr19,fr129,fr3,fr20,fr55,fr63,fr64,fr13,fr6,fr7,fr30,fr72,fr54,fr310,fr265,fr266],[10,202494770,13639209260,5007459428,2976203476,3062079102,3661894064,4453042254,273072860,248145200,1593544090,1671115950,1122097357,517473050,4733195052,(-6718615724),(-964468200)]⟩,⟨[fr377,fr19,fr129,fr3,fr20,fr55,fr63,fr64,fr13,fr6,fr7,fr30,fr72,fr54,fr310,fr267,fr268],[10,202494770,13639209260,5007459428,2976203476,3062079102,3661894064,4453042254,273072860,248145200,1593544090,1671115950,1122097357,517473050,4733195052,(-6397126324),321489400]⟩,⟨[fr377,fr19,fr129,fr3,fr20,fr55,fr63,fr64,fr13,fr6,fr7,fr30,fr72,fr54,fr310,fr381,fr272],[10,202494770,13639209260,5007459428,2976203476,3062079102,3661894064,4453042254,273072860,248145200,1593544090,1671115950,1122097357,517473050,4733195052,5754147524,964468200]⟩,⟨[fr377,fr19,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr72,fr54,fr310,fr44,fr45,fr46,fr265,fr266],[10,202494770,13639209260,5007459428,3661894064,4453042254,273072860,248145200,1593544090,1122097357,517473050,4733195052,(-1305087526),(-4733195052),5013347850,(-6718615724),(-964468200)]⟩,⟨[fr377,fr19,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr72,fr54,fr310,fr44,fr45,fr46,fr267,fr268],[10,202494770,13639209260,5007459428,3661894064,4453042254,273072860,248145200,1593544090,1122097357,517473050,4733195052,(-1305087526),(-4733195052),5013347850,(-6397126324),321489400]⟩,⟨[fr377,fr19,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr72,fr54,fr310,fr44,fr45,fr46,fr381,fr272],[10,202494770,13639209260,5007459428,3661894064,4453042254,273072860,248145200,1593544090,1122097357,517473050,4733195052,(-1305087526),(-4733195052),5013347850,5754147524,964468200]⟩,⟨[fr377,fr19,fr129,fr3,fr21,fr4,fr13,fr7,fr29,fr35,fr30,fr65,fr67,fr68,fr79,fr80,fr54],[1,20249477,1211807139,2187296084,1199002404,79114819,27307286,159354409,24814520,426891225,24814520,96446820,274777438,127299267,1160367411,160071417,51747305]⟩,⟨[fr377,fr1,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr23,fr35,fr16,fr81,fr58,fr314,fr312,fr315],[1,96446820,1363920926,185199606,141769935,220884754,27307286,24814520,158978977,375432,500583921,1206507426,66646303,20249477,394432921,51747305,394432921]⟩,⟨[fr377,fr1,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr23,fr35,fr16,fr81,fr318,fr14,fr317,fr315],[1,96446820,1363920926,185199606,141769935,220884754,27307286,24814520,158978977,375432,500583921,1206507426,66646303,394432921,20249477,51747305,394432921]⟩,⟨[fr377,fr1,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr23,fr35,fr16,fr81,fr321,fr319,fr320,fr315],[1,96446820,1363920926,185199606,141769935,220884754,27307286,24814520,158978977,375432,500583921,1206507426,66646303,394432921,20249477,51747305,394432921]⟩,⟨[fr377,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr23,fr300,fr65,fr311,fr97,fr328,fr102,fr329,fr315],[4,4291340874,1741966266,833664952,1150124228,109229144,99258080,216919481,420498155,1164342830,385787280,533170424,1001167842,80997908,880795640,206989220,494976348]⟩]
private theorem frk16:FQ.allOk 16 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr377,fr1,fr19,fr129,fr3,fr20,fr63,fr64,fr13,fr6,fr23,fr30,fr16,fr330,fr331,fr116,fr26],[30,2893404600,607484310,28544302294,2649052798,5741522248,23359007678,985801276,819218580,744435600,4780632270,1826259670,17262442572,12373325486,(-14199585156),3366292071,1552419150]⟩,⟨[fr377,fr1,fr3,fr4,fr13,fr6,fr7,fr331,fr98,fr121,fr58,fr59,fr46,fr410,fr43,fr332,fr125],[1,96446820,1757543800,79114819,27307286,24814520,159354409,862593171,2096410600,(-110442377),20249477,51747305,501334785,862600201,1650708149,862593171,1363920926]⟩,⟨[fr377,fr1,fr129,fr20,fr21,fr63,fr64,fr13,fr7,fr29,fr16,fr331,fr121,fr58,fr59,fr46,fr334],[2,192893640,12640893316,8165247282,136288784,3919699124,4077928762,54614572,318708818,49629040,9120973908,(-4931711212),1718821547,40498954,103494610,1002669570,4981340252]⟩,⟨[fr377,fr1,fr129,fr3,fr4,fr13,fr6,fr7,fr331,fr98,fr121,fr58,fr59,fr46,fr44,fr45,fr414],[1,96446820,1363920926,1757543800,79114819,27307286,24814520,159354409,862593171,2096410600,(-110442377),20249477,51747305,501334785,1650708149,862593171,2226521127]⟩,⟨[fr377,fr1,fr129,fr3,fr20,fr63,fr64,fr13,fr6,fr22,fr16,fr331,fr121,fr58,fr59,fr126,fr335],[10,964468200,13639209260,5007459428,1305087526,3661894064,4453042254,273072860,248145200,5013347850,5754147524,(-4733195052),1122097357,202494770,517473050,1593544090,4733195052]⟩,⟨[fr377,fr1,fr129,fr3,fr20,fr55,fr63,fr13,fr6,fr7,fr16,fr330,fr331,fr134,fr14,fr17,fr46],[10,964468200,9186167006,554417174,1305087526,280152798,8114936318,273072860,248145200,1593544090,5754147524,4453042254,(-4733195052),1122097357,202494770,517473050,5013347850]⟩,⟨[fr377,fr1,fr129,fr3,fr20,fr63,fr64,fr13,fr6,fr22,fr16,fr331,fr134,fr14,fr17,fr126,fr335],[10,964468200,13639209260,5007459428,1305087526,3661894064,4453042254,273072860,248145200,5013347850,5754147524,(-4733195052),1122097357,202494770,517473050,1593544090,4733195052]⟩,⟨[fr377,fr1,fr19,fr129,fr21,fr4,fr13,fr29,fr23,fr35,fr30,fr347,fr331,fr140,fr98,fr141,fr17],[3,289340460,60748431,3171472069,603777636,237344457,81921858,74443560,478063227,61877892,162000003,845847149,2449985004,1031117229,2630254186,(-480214251),155241915]⟩,⟨[fr377,fr1,fr19,fr129,fr4,fr13,fr331,fr145,fr98,fr217,fr54,fr31,fr43,fr227,fr46,fr423,fr191],[8,771574560,161995816,1875853068,632918552,218458288,3411374180,2812070080,21040822744,114909639,413978440,682274836,13205665192,11006111776,19200153472,483758676,30365510948]⟩,⟨[fr377,fr1,fr19,fr129,fr13,fr347,fr331,fr98,fr217,fr54,fr31,fr43,fr227,fr46,fr424,fr189,fr51],[3,289340460,60748431,732584452,81921858,2227391771,7054393113,6312891916,1075762731,155241915,74443560,4952124447,861920853,2483410461,759568755,237344457,1172199456]⟩,⟨[fr377,fr1,fr19,fr129,fr13,fr331,fr98,fr54,fr185,fr31,fr43,fr227,fr46,fr424,fr191,fr189,fr192],[4,385787280,80997908,3946634964,109229144,496290400,2477477832,206989220,793041463,99258080,6602832596,1149227804,3311213948,1012758340,8909567084,316459276,7346634476]⟩,⟨[fr377,fr1,fr19,fr129,fr4,fr13,fr331,fr98,fr54,fr185,fr31,fr43,fr227,fr46,fr424,fr191,fr193],[4,385787280,80997908,3946634964,7346634476,109229144,496290400,2477477832,206989220,793041463,99258080,6602832596,1149227804,3311213948,1012758340,8909567084,7030175200]⟩,⟨[fr377,fr1,fr19,fr21,fr4,fr13,fr22,fr66,fr331,fr145,fr98,fr217,fr54,fr31,fr43,fr219,fr228],[5,482234100,101247385,600358247,395574095,136536430,4139017435,1748881608,620363000,2227391771,12006414374,1792937885,258736525,124072600,5904300890,3493339696,1436534755]⟩,⟨[fr377,fr1,fr19,fr13,fr29,fr22,fr331,fr145,fr98,fr217,fr54,fr31,fr43,fr227,fr219,fr189,fr51],[14,1350255480,283492678,382302004,218610201,5905383592,862575596,4312927190,24173999564,3271344470,724462270,128793079,23109914086,87313696,9606462988,1107607466,2628331515]⟩,⟨[fr377,fr1,fr19,fr129,fr13,fr29,fr22,fr331,fr98,fr54,fr185,fr43,fr219,fr240,fr191,fr189,fr192],[4,385787280,80997908,3549602644,109229144,99258080,2005339140,99258080,1683413192,206989220,495267223,6602832596,1806822980,637417636,4542211564,316459276,4269633996]⟩,⟨[fr377,fr1,fr19,fr129,fr4,fr13,fr29,fr22,fr331,fr98,fr54,fr185,fr43,fr219,fr240,fr191,fr193],[4,385787280,80997908,3549602644,4269633996,109229144,99258080,2005339140,99258080,1683413192,206989220,495267223,6602832596,1806822980,637417636,4542211564,3953174720]⟩,⟨[fr377,fr1,fr19,fr129,fr13,fr29,fr331,fr98,fr54,fr185,fr43,fr202,fr424,fr46,fr191,fr189,fr192],[4,385787280,80997908,3549602644,109229144,99258080,99258080,1683413192,206989220,495267223,6602832596,637417636,1806822980,730503868,4542211564,316459276,4269633996]⟩,⟨[fr377,fr1,fr19,fr129,fr4,fr13,fr29,fr331,fr98,fr54,fr185,fr43,fr202,fr424,fr46,fr191,fr193],[4,385787280,80997908,3549602644,4269633996,109229144,99258080,99258080,1683413192,206989220,495267223,6602832596,637417636,1806822980,730503868,4542211564,3953174720]⟩,⟨[fr377,fr1,fr19,fr129,fr3,fr55,fr13,fr29,fr16,fr331,fr54,fr185,fr43,fr202,fr46,fr189,fr190],[8,771574560,161995816,10712851248,8539267992,1806822980,218458288,198516160,246819576,(-1608306820),413978440,1442240191,13205665192,1274835272,1461007736,632918552,10891246108]⟩,⟨[fr377,fr1,fr19,fr129,fr21,fr4,fr13,fr29,fr22,fr331,fr145,fr98,fr217,fr54,fr43,fr202,fr219],[5,482234100,101247385,1030344632,736296055,395574095,136536430,124072600,913129835,124072600,1135552891,6646478054,800357085,258736525,7517244690,796772045,3394081616]⟩,⟨[fr377,fr1,fr19,fr4,fr13,fr23,fr331,fr98,fr217,fr54,fr37,fr350,fr351,fr43,fr222,fr436,fr437],[8,771574560,161995816,632918552,218458288,2005339140,3084239956,9138273976,2474202211,413978440,730503868,3148982992,7030175200,6175489992,6362652780,7094918236,198516160]⟩,⟨[fr377,fr1,fr19,fr129,fr4,fr13,fr23,fr331,fr98,fr217,fr54,fr37,fr351,fr352,fr43,fr190,fr438],[164,15817278480,3320914228,167303771744,12974830316,4478394904,41109452370,83393897460,227668573232,10642111697,8486558020,14975329294,28189630060,5520426740,242526506376,250698822124,6971272200]⟩,⟨[fr377,fr1,fr19,fr129,fr3,fr55,fr4,fr13,fr23,fr331,fr98,fr54,fr37,fr351,fr43,fr190,fr439],[6,578680920,121496862,2811597112,5173334356,2846986466,474688914,163843716,1504004355,(-161022244),1905301060,310483830,547877901,2685964222,7218284672,2650617048,148887120]⟩,⟨[fr377,fr1,fr19,fr129,fr3,fr4,fr13,fr7,fr331,fr140,fr98,fr217,fr54,fr352,fr44,fr45,fr46],[3,289340460,60748431,4091762778,986505113,237344457,81921858,478063227,1353839186,2722811527,3821351146,703544931,155241915,37221780,(-5939121661),981621386,1504004355]⟩,⟨[fr377,fr1,fr19,fr129,fr13,fr23,fr331,fr98,fr217,fr54,fr37,fr43,fr189,fr190,fr333,fr351,fr353],[16,1543149120,323991632,773875632,436916576,4010678280,5221859716,16383307560,2253277675,827956880,1461007736,15886900792,1265837104,5995847828,7287731476,10524429592,198516160]⟩,⟨[fr377,fr1,fr19,fr129,fr3,fr13,fr23,fr331,fr98,fr54,fr185,fr37,fr43,fr189,fr190,fr453,fr354],[4,385787280,80997908,7440845304,7247376396,109229144,1002669570,(-496290400),492316232,206989220,793041463,365251934,7595413396,316459276,6924405484,20177540,49629040]⟩,⟨[fr377,fr1,fr19,fr129,fr3,fr55,fr13,fr23,fr16,fr331,fr54,fr185,fr37,fr43,fr189,fr190,fr439],[8,771574560,161995816,10911367408,14693268952,2005339140,218458288,2005339140,1040884216,(-2005339140),413978440,1342982111,730503868,13205665192,632918552,8906084508,198516160]⟩,⟨[fr377,fr1,fr19,fr129,fr4,fr13,fr23,fr66,fr347,fr331,fr98,fr217,fr54,fr37,fr356,fr357,fr358],[6,578680920,121496862,3918601554,474688914,163843716,1504004355,9597496718,5467541882,15627923736,11613025492,2151525462,310483830,547877901,1519137510,306752176,148887120]⟩,⟨[fr377,fr1,fr19,fr21,fr4,fr13,fr23,fr66,fr347,fr331,fr98,fr217,fr54,fr37,fr356,fr357,fr358],[6,578680920,121496862,3918601554,474688914,163843716,1504004355,5678895164,5467541882,15627923736,11613025492,2151525462,310483830,547877901,1519137510,306752176,148887120]⟩,⟨[fr377,fr1,fr19,fr129,fr4,fr13,fr29,fr23,fr35,fr30,fr66,fr347,fr331,fr140,fr98,fr54,fr264],[3,289340460,60748431,3775249705,237344457,81921858,74443560,478063227,61877892,162000003,603777636,845847149,2449985004,1031117229,2630254186,155241915,480214251]⟩,⟨[fr377,fr19,fr129,fr3,fr20,fr63,fr64,fr13,fr6,fr23,fr30,fr330,fr331,fr265,fr266,fr59,fr455],[30,607484310,28544302294,2649052798,5741522248,23359007678,985801276,819218580,744435600,4780632270,1826259670,12373325486,(-14199585156),(-20155847172),(-2893404600),1552419150,3366292071]⟩,⟨[fr377,fr19,fr129,fr3,fr20,fr63,fr64,fr13,fr6,fr23,fr30,fr330,fr331,fr265,fr266,fr59,fr456],[30,607484310,28544302294,2649052798,5741522248,23359007678,985801276,819218580,744435600,4780632270,1826259670,12373325486,(-14199585156),(-20155847172),(-2893404600),1552419150,3366292071]⟩]
private theorem frk17:FQ.allOk 16 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr377,fr19,fr129,fr55,fr4,fr13,fr6,fr7,fr29,fr30,fr347,fr331,fr265,fr266,fr59,fr43,fr457],[246,4981371342,227485817440,16689026766,19462245474,6717592356,2238672501,39201184614,3865699419,41109452370,104173030937,258586313094,168075752188,(-23725917720),12729837030,364964752284,34900223580]⟩,⟨[fr377,fr19,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr331,fr265,fr266,fr59,fr44,fr45,fr46,fr455],[10,202494770,13639209260,5007459428,3661894064,4453042254,273072860,248145200,1593544090,(-4733195052),(-6718615724),(-964468200),517473050,(-1305087526),(-4733195052),5013347850,1122097357]⟩,⟨[fr377,fr19,fr129,fr3,fr63,fr64,fr13,fr6,fr7,fr331,fr265,fr266,fr59,fr44,fr45,fr46,fr456],[10,202494770,13639209260,5007459428,3661894064,4453042254,273072860,248145200,1593544090,(-4733195052),(-6718615724),(-964468200),517473050,(-1305087526),(-4733195052),5013347850,1122097357]⟩,⟨[fr377,fr19,fr129,fr3,fr4,fr13,fr7,fr29,fr331,fr140,fr265,fr266,fr59,fr44,fr45,fr46,fr457],[3,60748431,4017319218,242069513,237344457,81921858,478063227,74443560,758290706,2722811527,2340913726,(-289340460),155241915,(-5939121661),683847146,1504004355,480214251]⟩,⟨[fr377,fr19,fr129,fr3,fr20,fr63,fr64,fr13,fr6,fr23,fr30,fr330,fr331,fr267,fr268,fr59,fr269],[30,607484310,28544302294,2649052798,5741522248,23359007678,985801276,819218580,744435600,4780632270,1826259670,12373325486,(-14199585156),(-19191378972),964468200,1552419150,3366292071]⟩,⟨[fr377,fr3,fr63,fr64,fr13,fr6,fr331,fr267,fr268,fr59,fr270,fr58,fr43,fr46,fr462,fr332,fr463],[10,13190984984,934052212,1725200402,273072860,248145200,3450330504,9969924788,321489400,517473050,(-241823569),202494770,9606279882,1826259670,13639209260,3450330504,1593544090]⟩,⟨[fr377,fr129,fr3,fr4,fr13,fr6,fr7,fr331,fr267,fr268,fr59,fr270,fr58,fr43,fr46,fr332,fr465],[1,1363920926,1757543800,79114819,27307286,24814520,159354409,862593171,2032112720,32148940,51747305,(-110442377),20249477,1650708149,501334785,862593171,2226521127]⟩,⟨[fr377,fr3,fr4,fr13,fr6,fr7,fr331,fr267,fr268,fr59,fr270,fr58,fr43,fr46,fr462,fr334,fr466],[1,1757557860,79114819,27307286,24814520,159354409,(-7030),306912318,32148940,51747305,(-110442377),20249477,1650715179,501334785,1363934986,7030,862607231]⟩,⟨[fr377,fr3,fr4,fr64,fr13,fr6,fr7,fr331,fr267,fr268,fr59,fr270,fr58,fr43,fr46,fr333,fr351],[5,1606834894,214934357,180639738,136536430,124072600,796772045,361244326,2257120542,160744700,258736525,(-461892016),101247385,4121179478,2506673925,3048557989,3409802315]⟩,⟨[fr377,fr129,fr3,fr4,fr13,fr6,fr7,fr331,fr267,fr268,fr59,fr270,fr58,fr43,fr46,fr333,fr478],[8,10911367408,14060350400,632918552,218458288,198516160,1274835272,(-2005339140),(-1555267256),257191520,413978440,1342982111,161995816,13205665192,4010678280,2005339140,8906084508]⟩,⟨[fr377,fr3,fr4,fr13,fr7,fr29,fr66,fr331,fr267,fr268,fr59,fr270,fr58,fr44,fr45,fr46,fr480],[1,2371998801,79114819,27307286,159354409,24814520,1383705121,1160367411,2627661200,32148940,51747305,(-160071417),20249477,267003028,1135552891,501334785,2722811527]⟩,⟨[fr377,fr19,fr129,fr21,fr4,fr13,fr29,fr23,fr35,fr30,fr347,fr331,fr140,fr267,fr268,fr59,fr271],[3,60748431,3171472069,603777636,237344457,81921858,74443560,478063227,61877892,162000003,845847149,2449985004,1031117229,2437360546,96446820,155241915,480214251]⟩,⟨[fr377,fr19,fr129,fr3,fr63,fr64,fr13,fr6,fr23,fr30,fr65,fr347,fr330,fr331,fr140,fr272,fr59],[6,121496862,6319462232,2935768104,2122305935,53622199,163843716,148887120,956126454,365251934,138223028,592376999,1271686325,140192738,1059440716,440457892,310483830]⟩]
private theorem frk18:FQ.allOk 16 frc18=true:=by decide +kernel
@[reducible] private noncomputable def frc19:List FQ.C:=[⟨[fr62,fr59,fr2,fr3,fr74,fr63,fr13,fr6,fr7,fr34,fr75,fr65,fr16,fr76,fr72,fr14,fr71,fr77],[1,279253,8422339,5568110,280478,2591390,212862,248947,1570304,6527298,3930817,1308050,5758977,3157437,526702,73859,473086,4211295]⟩,⟨[fr62,fr58,fr59,fr3,fr21,fr4,fr13,fr78,fr23,fr35,fr75,fr65,fr66,fr67,fr68,fr79,fr80,fr71],[2,147718,558506,49696736,15628626,1132094,425724,497894,3140608,2755408,497894,2616100,14239202,5327226,3211504,22811634,3099821,946172]⟩,⟨[fr62,fr1,fr2,fr3,fr63,fr64,fr13,fr6,fr23,fr35,fr16,fr66,fr81,fr14,fr82,fr86,fr84,fr87],[1,1308050,2053486,4919517,1537986,2104033,212862,248947,1570304,2124545,12170945,3211416,702118,73859,279253,4035652,473086,4035652]⟩,⟨[fr62,fr1,fr2,fr3,fr63,fr64,fr13,fr6,fr23,fr35,fr16,fr66,fr81,fr91,fr89,fr15,fr90,fr87],[1,1308050,2053486,4919517,1537986,2104033,212862,248947,1570304,2124545,12170945,3211416,702118,4035652,73859,279253,473086,4035652]⟩,⟨[fr62,fr1,fr2,fr3,fr63,fr64,fr13,fr6,fr23,fr35,fr16,fr66,fr81,fr95,fr89,fr93,fr94,fr87],[1,1308050,2053486,4919517,1537986,2104033,212862,248947,1570304,2124545,12170945,3211416,702118,4035652,73859,279253,473086,4035652]⟩,⟨[fr62,fr2,fr3,fr96,fr63,fr64,fr13,fr6,fr7,fr9,fr65,fr81,fr97,fr104,fr105,fr102,fr106,fr87],[10,52649020,45482605,344358,14691144,20351614,2128620,2489470,15703040,26325765,13080500,7021180,28057237,738590,2792530,25335230,4730860,12992840]⟩,⟨[fr62,fr1,fr59,fr20,fr74,fr63,fr64,fr13,fr6,fr7,fr75,fr16,fr66,fr114,fr115,fr72,fr14,fr71],[2,2616100,558506,43486136,9575971,14509746,15641840,425724,497894,3140608,3510102,18228820,10529804,17002541,(-13086073),5716887,147718,946172]⟩,⟨[fr62,fr1,fr58,fr59,fr2,fr3,fr20,fr74,fr63,fr64,fr13,fr6,fr7,fr75,fr16,fr115,fr116,fr117],[5,6540250,369295,1396265,26324510,24683113,14380666,15438657,19271824,22102059,1064310,1244735,7851520,8775255,28569509,(-24213912),5790947,2365430]⟩,⟨[fr62,fr1,fr20,fr74,fr63,fr13,fr6,fr7,fr75,fr16,fr120,fr115,fr121,fr14,fr82,fr122,fr123,fr124],[8,10464400,27138752,28079812,68263056,1702896,1991576,12562432,14040408,125258568,36395716,(-78515936),18950829,590872,2234024,3784688,78514932,36676412]⟩,⟨[fr62,fr1,fr2,fr3,fr4,fr13,fr6,fr7,fr66,fr115,fr98,fr121,fr14,fr82,fr122,fr125,fr46,fr127],[2,2616100,21612792,68384752,1132094,425724,497894,3140608,33121130,16836906,41617138,(-2104033),147718,558506,946172,44204118,10530306,16836906]⟩,⟨[fr62,fr1,fr2,fr3,fr20,fr63,fr64,fr13,fr6,fr7,fr16,fr115,fr121,fr14,fr82,fr122,fr46,fr128],[5,6540250,26324510,24683113,5605411,19271824,22102059,1064310,1244735,7851520,28569509,(-24213912),5790947,369295,1396265,2365430,26325765,24213912]⟩,⟨[fr62,fr1,fr129,fr20,fr21,fr63,fr64,fr13,fr7,fr78,fr16,fr115,fr121,fr14,fr82,fr122,fr46,fr130],[2,2616100,90806890,82845418,1352738,40250682,41382776,425724,3140608,497894,92895474,(-50419400),17591567,147718,558506,946172,10530306,50917294]⟩,⟨[fr62,fr1,fr2,fr3,fr20,fr63,fr64,fr13,fr6,fr22,fr16,fr115,fr121,fr14,fr82,fr122,fr126,fr131],[5,6540250,26324510,24683113,5605411,19271824,22102059,1064310,1244735,26325765,28569509,(-24213912),5790947,369295,1396265,2365430,7851520,24213912]⟩,⟨[fr62,fr1,fr58,fr20,fr63,fr64,fr13,fr6,fr23,fr75,fr16,fr120,fr115,fr134,fr15,fr135,fr136,fr137],[9,11772450,664731,21275506,76712821,166234,1915758,2240523,14132736,6373635,58643313,40820505,(-47194140),11025221,2513277,4257774,88204623,82189459]⟩,⟨[fr62,fr1,fr58,fr2,fr3,fr20,fr63,fr64,fr13,fr6,fr22,fr16,fr115,fr134,fr15,fr135,fr126,fr131],[5,6540250,369295,26324510,24683113,5605411,19271824,22102059,1064310,1244735,26325765,28569509,(-24213912),5790947,1396265,2365430,7851520,24213912]⟩,⟨[fr62,fr1,fr59,fr2,fr3,fr4,fr13,fr78,fr75,fr66,fr139,fr115,fr140,fr98,fr141,fr14,fr135,fr142],[54,70634700,15079662,23550266,361377714,30566538,11494548,8732226,79069714,568779748,275738520,780432632,61605262,672380986,(-121382463),3988386,25546644,4710912]⟩,⟨[fr62,fr1,fr59,fr2,fr3,fr20,fr4,fr13,fr23,fr115,fr140,fr98,fr141,fr14,fr135,fr37,fr143,fr144],[6,7848300,1675518,12835462,39015496,42268802,3396282,1277172,15795459,26222360,35408048,76274698,(-13780509),443154,2838516,6373635,18753950,746841]⟩,⟨[fr62,fr1,fr59,fr3,fr4,fr13,fr23,fr35,fr66,fr115,fr140,fr145,fr98,fr141,fr14,fr135,fr37,fr146],[6,7848300,1675518,36914138,3396282,1277172,13473951,4643016,35406542,(-7468410),18562663,16845385,76274698,(-13780509),443154,2838516,4052127,746841]⟩,⟨[fr62,fr1,fr59,fr2,fr3,fr4,fr13,fr23,fr66,fr139,fr115,fr98,fr141,fr14,fr135,fr37,fr147,fr148],[6,7848300,1675518,63951208,7815510,3396282,1277172,15795459,99363390,55323808,156785736,116106218,(-21248919),443154,2838516,6373635,16654098,1493682]⟩,⟨[fr62,fr1,fr58,fr59,fr3,fr74,fr13,fr98,fr71,fr185,fr142,fr186,fr187,fr43,fr46,fr188,fr189,fr190],[4,5232200,295436,1117012,72791432,4978940,851448,15886652,1892344,9189327,995788,26038548,27183400,66242260,11102732,11642968,2264188,93421092]⟩,⟨[fr62,fr1,fr58,fr59,fr13,fr66,fr115,fr98,fr71,fr185,fr142,fr187,fr43,fr46,fr188,fr191,fr189,fr192],[1,1308050,73859,279253,212862,6509637,1244735,6461133,473086,1986148,248947,2775683,10050928,2775683,2910742,22110538,566047,24707495]⟩,⟨[fr62,fr1,fr58,fr59,fr4,fr13,fr115,fr98,fr71,fr185,fr142,fr186,fr187,fr43,fr46,fr188,fr191,fr193],[1,1308050,73859,279253,18197858,212862,1244735,6461133,473086,1986148,248947,6509637,9285320,16560565,2775683,2910742,22110538,17631811]⟩,⟨[fr62,fr1,fr58,fr59,fr13,fr78,fr66,fr115,fr98,fr71,fr185,fr187,fr43,fr46,fr202,fr191,fr189,fr192],[1,1308050,73859,279253,212862,248947,5513849,248947,4469557,473086,1239307,4767259,11046716,2124545,1570304,11156870,566047,15994350]⟩,⟨[fr62,fr1,fr58,fr59,fr4,fr13,fr78,fr115,fr98,fr71,fr185,fr186,fr187,fr43,fr46,fr202,fr191,fr193],[1,1308050,73859,279253,10480501,212862,248947,248947,4469557,473086,1239307,5513849,10281108,16560565,2124545,1570304,11156870,9914454]⟩,⟨[fr62,fr1,fr58,fr59,fr3,fr74,fr13,fr78,fr98,fr71,fr185,fr186,fr187,fr43,fr46,fr202,fr189,fr190],[4,5232200,295436,1117012,41922004,995788,851448,995788,15886652,1892344,5206175,22055396,39132856,66242260,8498180,6281216,2264188,45623268]⟩,⟨[fr62,fr1,fr58,fr59,fr21,fr4,fr13,fr78,fr115,fr145,fr98,fr217,fr71,fr142,fr43,fr46,fr137,fr218],[90,117724500,6647310,25132770,213887200,50944230,19157580,14553710,53811310,269917036,1544740434,202304105,42577740,7851520,1276563650,395348570,636158186,1067486562]⟩,⟨[fr62,fr1,fr58,fr59,fr4,fr13,fr78,fr66,fr115,fr98,fr71,fr185,fr142,fr219,fr43,fr46,fr220,fr190],[576,753436800,42542784,160849728,326043072,122608512,499062068,5315000972,750310708,3788299304,272497536,1169028759,50249728,1532106712,4223884468,2530230848,405918324,13102446716]⟩,⟨[fr62,fr1,fr58,fr59,fr20,fr4,fr13,fr66,fr115,fr145,fr98,fr217,fr71,fr142,fr46,fr221,fr222,fr137],[27,35317350,1994193,7539831,126786733,15283269,5747274,573921988,11777280,209996177,970774169,225242149,12773322,2355456,118604571,4366113,693132574,328600748]⟩,⟨[fr62,fr1,fr58,fr59,fr21,fr4,fr13,fr22,fr115,fr145,fr98,fr217,fr71,fr142,fr43,fr137,fr218,fr228],[10,13080500,738590,2792530,44787270,5660470,2128620,85971670,12447350,44221076,241495634,35414865,4730860,2489470,120818380,71977906,153538522,29107420]⟩,⟨[fr62,fr1,fr58,fr59,fr13,fr78,fr22,fr115,fr98,fr71,fr185,fr43,fr137,fr218,fr240,fr191,fr189,fr192],[1,1308050,73859,279253,212862,248947,5265153,248947,4469557,473086,1239307,16560565,4767259,5513849,1570304,11156870,566047,10480501]⟩,⟨[fr62,fr1,fr58,fr59,fr4,fr13,fr78,fr22,fr115,fr98,fr71,fr185,fr43,fr137,fr218,fr240,fr191,fr193],[1,1308050,73859,279253,10480501,212862,248947,5265153,248947,4469557,473086,1239307,16560565,4767259,5513849,1570304,11156870,9914454]⟩,⟨[fr62,fr1,fr58,fr59,fr3,fr4,fr13,fr78,fr22,fr115,fr98,fr71,fr185,fr142,fr43,fr190,fr137,fr136],[9,11772450,664731,2513277,113569798,5094423,1915758,1455371,39534857,5381131,46507229,4257774,13509219,785152,149045085,134958518,89389364,52765249]⟩]
private theorem frk19:FQ.allOk 17 frc19=true:=by decide +kernel
@[reducible] private noncomputable def frc20:List FQ.C:=[⟨[fr62,fr1,fr58,fr59,fr2,fr3,fr4,fr13,fr78,fr22,fr115,fr98,fr71,fr185,fr142,fr43,fr190,fr138],[9,11772450,664731,2513277,89389364,113569798,5094423,1915758,1455371,39534857,5381131,46507229,4257774,13509219,785152,149045085,134958518,36624115]⟩,⟨[fr62,fr1,fr58,fr59,fr74,fr4,fr13,fr23,fr115,fr98,fr217,fr71,fr37,fr249,fr144,fr186,fr187,fr43],[2,2616100,147718,558506,502532,1132094,425724,5265153,14390862,36725050,4593503,946172,2124545,12403924,248947,35337652,52287878,20717206]⟩,⟨[fr62,fr1,fr58,fr59,fr2,fr3,fr4,fr13,fr23,fr115,fr98,fr217,fr71,fr37,fr144,fr219,fr43,fr127],[2,2616100,147718,558506,64691802,24807848,1132094,425724,5265153,26794786,61532898,4593503,946172,2124545,248947,54161998,33121130,24305316]⟩,⟨[fr62,fr1,fr58,fr59,fr4,fr13,fr23,fr66,fr115,fr98,fr217,fr71,fr37,fr143,fr219,fr43,fr255,fr256],[62,81099100,4579258,17313686,35094914,13197444,163219743,89626090,965018693,2176280492,346843683,29331332,65860895,683400033,446602199,937128940,28161866,40889018]⟩,⟨[fr62,fr1,fr58,fr59,fr3,fr4,fr13,fr23,fr115,fr98,fr217,fr71,fr37,fr143,fr219,fr43,fr128,fr257],[4,5232200,295436,1117012,70527244,2264188,851448,10530306,6306851,28500354,4208066,1892344,4249090,27366961,6307353,66242260,21060110,995788]⟩,⟨[fr62,fr1,fr58,fr59,fr3,fr4,fr13,fr23,fr115,fr98,fr217,fr71,fr37,fr143,fr219,fr43,fr130,fr258],[2,2616100,147718,558506,35528628,1132094,425724,5265153,14642128,37227582,4593503,946172,2124545,17513048,17704024,38481520,381450,248947]⟩,⟨[fr62,fr1,fr58,fr59,fr3,fr4,fr13,fr7,fr66,fr115,fr98,fr217,fr71,fr144,fr219,fr44,fr259,fr46],[2,2616100,147718,558506,89499650,1132094,425724,3140608,64691802,26794786,61532898,4593503,946172,248947,54161998,(-31570672),24305316,10530306]⟩,⟨[fr62,fr1,fr58,fr59,fr3,fr74,fr4,fr13,fr23,fr115,fr98,fr71,fr185,fr37,fr130,fr146,fr43,fr190],[2,2616100,147718,558506,35337652,143232,1132094,425724,5265153,(-2918664),2105998,946172,4151085,2124545,285962,248947,38386032,34978352]⟩,⟨[fr62,fr1,fr58,fr59,fr2,fr3,fr4,fr13,fr23,fr66,fr139,fr115,fr98,fr217,fr71,fr37,fr147,fr148],[6,7848300,443154,1675518,63951208,7815510,3396282,1277172,15795459,99363390,55323808,156785736,116106218,21248919,2838516,6373635,16654098,1493682]⟩,⟨[fr62,fr1,fr58,fr59,fr2,fr3,fr4,fr13,fr78,fr23,fr75,fr66,fr139,fr115,fr140,fr98,fr71,fr264],[6,7848300,443154,1675518,35418602,2989218,3396282,1277172,1493682,9421824,4249090,14692804,17028312,48329528,20105374,52375786,2838516,9299463]⟩,⟨[fr62,fr58,fr59,fr2,fr3,fr20,fr63,fr64,fr13,fr6,fr7,fr23,fr75,fr115,fr140,fr265,fr266,fr122],[6,443154,1675518,31589412,48150766,54314218,9227916,12624198,1277172,1493682,9414861,6963,10525664,(-10525664),23163788,(-5069650),(-7848300),2838516]⟩,⟨[fr62,fr58,fr59,fr2,fr3,fr20,fr74,fr63,fr64,fr13,fr6,fr7,fr75,fr115,fr267,fr268,fr122,fr269],[15,1107885,4188795,78973530,74049339,43141998,46315971,57815472,66306177,3192930,3734205,23554560,26325765,(-72641736),(-98789027),6540250,7096290,17372841]⟩,⟨[fr62,fr2,fr3,fr4,fr64,fr13,fr6,fr23,fr75,fr139,fr115,fr140,fr267,fr268,fr122,fr270,fr14,fr82],[72,500254528,616487718,36640362,4115022,15326064,17924184,113061888,50989080,121181584,312555672,281227878,363558344,31393200,34062192,(-73687677),5317848,20106216]⟩,⟨[fr62,fr58,fr59,fr2,fr3,fr4,fr13,fr78,fr23,fr75,fr66,fr139,fr115,fr140,fr267,fr268,fr122,fr271],[6,443154,1675518,35418602,2989218,3396282,1277172,1493682,9421824,4249090,14692804,17028312,48329528,20105374,47143586,2616100,2838516,9299463]⟩,⟨[fr62,fr58,fr59,fr2,fr3,fr20,fr63,fr64,fr13,fr6,fr7,fr23,fr75,fr65,fr115,fr140,fr272,fr122],[6,443154,1675518,31589412,48150766,54314218,9227916,12624198,1277172,1493682,9414861,6963,10525664,2778650,(-10525664),23163788,5069650,2838516]⟩,⟨[fr308,fr1,fr3,fr55,fr4,fr6,fr7,fr34,fr30,fr16,fr66,fr311,fr81,fr13,fr58,fr86,fr312,fr313],[20,27321300,183115996,5072036,2000,4963000,31413360,168331584,89228328,114858928,99348420,(-84669760),89247328,516060,3742080,23575091,10075400,23575091]⟩,⟨[fr308,fr1,fr3,fr55,fr4,fr6,fr7,fr34,fr30,fr16,fr66,fr311,fr81,fr91,fr316,fr14,fr317,fr313],[20,27321300,183115996,5072036,2000,4963000,31413360,168331584,89228328,114858928,99348420,(-84669760),89247328,23575091,516060,3742080,10075400,23575091]⟩,⟨[fr308,fr1,fr3,fr55,fr4,fr6,fr7,fr34,fr30,fr16,fr66,fr311,fr81,fr95,fr316,fr319,fr320,fr313],[20,27321300,183115996,5072036,2000,4963000,31413360,168331584,89228328,114858928,99348420,(-84669760),89247328,23575091,516060,3742080,10075400,23575091]⟩,⟨[fr308,fr3,fr55,fr64,fr6,fr7,fr34,fr30,fr65,fr66,fr311,fr81,fr58,fr324,fr325,fr102,fr326,fr313],[20,183117996,5072036,2000,4963000,31413360,168331584,89228328,27321300,99348420,(-84665760),89245328,833849,516060,2908231,142180228,10075400,23575091]⟩,⟨[fr308,fr1,fr18,fr19,fr2,fr3,fr4,fr29,fr348,fr331,fr98,fr217,fr54,fr31,fr43,fr219,fr46,fr349],[3,4098195,77409,561312,119460561,37763602,300,482672,45723425,47514987,106091244,6758240,1511310,261778,81834909,102766736,12285230,45723425]⟩,⟨[fr377,fr1,fr129,fr3,fr20,fr55,fr63,fr64,fr13,fr6,fr7,fr30,fr16,fr81,fr58,fr86,fr312,fr313],[10,964468200,13639209260,5007459428,2976203476,3062079102,1417699350,2208847540,273072860,248145200,1593544090,1671115950,5754147524,2244194714,202494770,1183298763,517473050,1183298763]⟩,⟨[fr377,fr1,fr129,fr3,fr20,fr55,fr63,fr64,fr13,fr6,fr7,fr30,fr16,fr81,fr91,fr14,fr317,fr313],[10,964468200,13639209260,5007459428,2976203476,3062079102,1417699350,2208847540,273072860,248145200,1593544090,1671115950,5754147524,2244194714,1183298763,202494770,517473050,1183298763]⟩,⟨[fr377,fr1,fr129,fr3,fr20,fr55,fr63,fr64,fr13,fr6,fr7,fr30,fr16,fr81,fr95,fr319,fr320,fr313],[10,964468200,13639209260,5007459428,2976203476,3062079102,1417699350,2208847540,273072860,248145200,1593544090,1671115950,5754147524,2244194714,1183298763,202494770,517473050,1183298763]⟩,⟨[fr377,fr129,fr3,fr20,fr55,fr63,fr64,fr13,fr6,fr7,fr30,fr65,fr81,fr58,fr325,fr102,fr326,fr313],[10,13639209260,5007459428,2976203476,3062079102,1417699350,2208847540,273072860,248145200,1593544090,1671115950,964468200,2244194714,54142107,148352663,6718615724,517473050,1183298763]⟩,⟨[fr377,fr1,fr129,fr20,fr63,fr64,fr13,fr6,fr7,fr411,fr16,fr331,fr121,fr58,fr59,fr46,fr412,fr413],[6,578680920,8183525556,4789020058,3198628324,3673317238,163843716,148887120,956126454,5844392688,9461439828,(-5844392688),1174004357,121496862,310483830,3008008710,5844392688,5007459428]⟩]
private theorem frk20:FQ.allOk 17 frc20=true:=by decide +kernel
@[reducible] private noncomputable def frc21:List FQ.C:=[⟨[fr62,fr1,fr2,fr3,fr20,fr74,fr63,fr64,fr13,fr6,fr7,fr75,fr16,fr81,fr14,fr82,fr83,fr84,fr85],[5,6540250,26324510,24683113,14380666,15438657,7689930,10520165,1064310,1244735,7851520,8775255,28569509,11581894,369295,1396265,6053478,2365430,6053478]⟩,⟨[fr62,fr1,fr2,fr3,fr20,fr74,fr63,fr64,fr13,fr6,fr7,fr75,fr16,fr81,fr88,fr89,fr15,fr90,fr85],[5,6540250,26324510,24683113,14380666,15438657,7689930,10520165,1064310,1244735,7851520,8775255,28569509,11581894,6053478,369295,1396265,2365430,6053478]⟩,⟨[fr62,fr1,fr2,fr3,fr20,fr74,fr63,fr64,fr13,fr6,fr7,fr75,fr16,fr81,fr92,fr89,fr93,fr94,fr85],[5,6540250,26324510,24683113,14380666,15438657,7689930,10520165,1064310,1244735,7851520,8775255,28569509,11581894,6053478,369295,1396265,2365430,6053478]⟩,⟨[fr62,fr2,fr3,fr20,fr74,fr63,fr64,fr13,fr6,fr7,fr75,fr65,fr81,fr14,fr82,fr101,fr102,fr103,fr85],[5,26324510,24683113,14380666,15438657,7689930,10520165,1064310,1244735,7851520,8775255,6540250,11581894,369295,73647,1322618,35109759,2365430,6053478]⟩,⟨[fr62,fr1,fr58,fr59,fr2,fr3,fr4,fr13,fr78,fr223,fr115,fr98,fr217,fr71,fr142,fr219,fr43,fr46,fr224],[18,23544900,1329462,5026554,718612800,227139596,10188846,3831516,2910742,269917036,280679298,632848530,40460821,8515548,1570304,613082302,298090170,79069714,269917036]⟩,⟨[fr62,fr1,fr58,fr59,fr2,fr3,fr4,fr13,fr225,fr98,fr71,fr185,fr142,fr219,fr43,fr46,fr190,fr226,fr227],[4,5232200,295436,1117012,27183400,70527244,2264188,851448,4978940,15886652,1892344,9189327,995788,1144852,66242260,34388668,93421092,4978940,11642968]⟩,⟨[fr62,fr1,fr58,fr59,fr2,fr3,fr4,fr13,fr78,fr225,fr98,fr71,fr185,fr219,fr43,fr46,fr190,fr226,fr202],[4,5232200,295436,1117012,39132856,39657816,2264188,851448,995788,995788,15886652,1892344,5206175,17077460,66242260,8498180,45623268,995788,6281216]⟩]
private theorem frk21:FQ.allOk 18 frc21=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 uk ur ezr erz kwz z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 uk ur ezr erz kwz z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos um ut erz az z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz av ezr erz az z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un uv ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz az z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 vr vw
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 vr vw
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.pay.floor ut rb ezr erz az z0x0 z0x1 z0x2
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit un uv rb ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ezr erz z0x0 z0x1 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv uk kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.pos ut uv uk kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv uk kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 19 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv uk cm hg ie gr her z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 20 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 21 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 0 ζ h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av cm hg ef z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 1 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 22 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 uk ur hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 5 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 6 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·rcases step53 k (37) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 8 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 wax3 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 23 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 10 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 wax3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 wax3 d1x0 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 d1x1 d1x2
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 16 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 17 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut uv ie high.eq high.w2 high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
      ·rcases step53 r (42) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d2x0
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 T (49) with d5x0|d5x0
          ·rcases step53 p (149) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk9 0 h.q.hv.1 h.q.hv.2 un ie lm high.eq g0x0 wax0 d0x1 d1x0 d5x0 d6x0
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 p (204) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 un lm high.eq g0x0 wax0 d0x1 d1x0 d2x0 d5x0 d9x0 d10x0
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 lm high.eq g0x0 wax0 d1x0 d2x0 d9x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 19 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.cz g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 20 ζ h.q.hc h.q.hL h.q.hX h.cz ie high.eq g0x0 wax1 eq7 d0x1 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 21 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz high.eq g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0
          ·rcases splitGap53 h.modT (by decide) (12) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d4x0 d5x0 d6x0
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d7x0
            ·rcases step53 p (155) with d8x0|d8x0
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 5 h.pay.floor high.eq high.w5 g0x0 eq7 d1x0 d7x0 d8x0 d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 22 ζ h.q.hc h.q.hL h.q.hX h.cz h.pay.floor ie high.eq g0x0 wax1 eq7 d2x0 d3x0 d4x0 d6x0 d7x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 23 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.floor high.eq g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d9x0
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 lm high.eq g0x0 wax0 d1x0 d2x0 d10x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.cz h.pay.floor g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d6x0 d9x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 25 ζ h.q.hc h.q.hL h.q.hX h.cz ie g0x0 wax1 eq7 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 26 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d1x0 d4x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d3x4
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 p (176) with d4x0|d4x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d1x0 d5x0 d6x0
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ya hg ie lm d1x0 d6x0 d7x0
            ·rcases step53 e (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie high.w5 g0x0 wax0 d5x0 d7x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.floor high.eq high.w5 g0x0 wax0 wax1 d0x1 d2x0 d3x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 26 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.floor ie high.eq g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d1x0 d5x0 d6x0
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ya hg ie lm d1x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 27 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 d0x1 d3x0 d4x0 d5x0 d7x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ay high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0 d6x0
           ·rcases splitGap53 h.modT (by decide) (12) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ya g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ya g0x0 wax1 eq7 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0
        ·rcases step53 k (69) with d4x0|d4x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d1x0 d4x0 d5x0
          ·rcases step53 r (44) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ya hg ie lm d1x0 d5x0 d6x0
           ·rcases step53 e (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie high.w5 g0x0 wax0 d4x0 d6x0 d7x0
            ·rcases step53 T (49) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz um high.eq high.w5 g0x0 wax0 wax1 d0x1 d2x0 d6x0 d7x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d3x0 d8x0 d9x0
             ·rcases step53 p (138) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.q.hv.2 h.pay.floor ie high.eq high.w5 g0x0 wax0 d6x0 d9x0
              ·rcases step53 k (68) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d6x0 d10x0
               ·rcases step53 b (0) with d11x0|d11x0
                ·rcases step53 i (0) with d12x0|d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 high.w5 g0x0 wax0 d4x0 d6x0 d7x0 d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 29 ζ h.q.hc h.q.hL h.q.hX h.cz h.pay.floor um high.eq g0x0 wax1 eq7 d2x0 d6x0 d7x0 d8x0 d10x0 d11x0 d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 30 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.floor um high.eq g0x0 wax1 eq7 d2x0 d6x0 d7x0 d8x0 d10x0 d11x0
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 hg high.eq eq7 d3x2 d4x0 d5x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 31 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor um high.eq g0x0 wax1 eq7 d0x1 d2x0 d4x0 d5x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor um high.eq g0x0 wax1 eq7 d0x1 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d2x4
     ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
      ·rcases step53 r (42) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 1 ζ h.q.hc h.q.hL h.q.hX h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x3 d1x0 d2x0 d3x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 ay d3x1 d4x0
         ·rcases step53 p (509) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 3 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x3 d1x0 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 6 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 eq7 d0x0 d0x2 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 12 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut av lm high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm high.eq high.w2 g0x1 y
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 z0x2 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.pos um ut ez az hz.hw z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.bi h.pay.floor un ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi av ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.limit ut ez erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 h.oddLimit un uv ay ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.pay.pole.1 ut uv ez ezr erz z0x0 z0x1 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 p (219) with d3x0|d3x0
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 11 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 13 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit h.pay.pole.1 re un ue z0x0 z0x1 d0x0 d1x3 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 28 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.oddLimit re ut ay erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 29 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit h.oddLimit re ut ay ez erz z0x0 z0x1 d1x0 d1x3 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.pay.floor ut rb ez ezr erz az hz.hw z0x0 z0x2
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.limit un uv rb ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 h.oddLimit un uv ay ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.pay.pole.1 ut uv ez ezr erz z0x0 z0x1 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 31 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 h.oddLimit un uv ay ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.pay.pole.1 h.oddLimit un uv ay ez ezr erz z0x0 z0x1 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.pay.floor ezr erz z0x0 z0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 21 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.pay.pos ut uv cm ie gr her z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 22 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm ie gr her z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 23 ζ h.q.hX h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv cm hg ie z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 1 ζ h.q.hX h.q.hi h.b0 h.so h.pay.pos un ut av cm hg ie ef z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 2 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 15 ζ h.q.hc h.q.hi h.q.ha h.bi h.pay.pos h.pay.pole.1 un av hg ie hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 3 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un uv hg ie hk hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 16 ζ h.q.hc h.q.hi h.q.ha h.bi h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 4 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 17 ζ h.q.hc h.q.hi h.q.ha h.bi h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 5 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 24 ζ h.q.hc h.q.hi h.q.hs h.bi h.pay.pos ut ur ie hk hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 18 ζ h.q.hi h.q.ha h.so h.pay.pos h.pay.pole.1 un av cm ie hk hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 6 ζ h.q.hi h.bi h.pay.pos ut uv ur cm ie hk hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 7 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut av hg ie la high.eq wax0 wax1
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·rcases step53 k (37) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 9 ζ h.q.hc h.q.he.2 h.b0 h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 wax3 d0x0 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 25 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 wax3 d1x0 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 wax3 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 14 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0 d1x1 d1x5
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 15 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 h.q.he.2 hg high.eq wax0 d0x0 d2x1 d2x3
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d1x5
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 18 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 19 ζ h.q.hc h.q.hX h.q.hi h.bi h.pay.pole.1 h.pay.floor ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d3x0
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 T (49) with d5x0|d5x0
          ·rcases step53 p (149) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk9 0 h.q.hv.1 h.q.hv.2 un ie lm high.eq g0x0 wax0 d0x1 d2x0 d5x0 d6x0
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 p (204) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 un lm high.eq g0x0 wax0 d0x1 d2x0 d3x0 d5x0 d9x0 d10x0
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 lm high.eq g0x0 wax0 d2x0 d3x0 d9x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 21 ζ h.q.hc h.q.hL h.q.hX ie high.eq g0x0 wax1 eq7 d0x1 d1x0 d3x0 d4x0 d5x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 22 ζ h.q.hc h.q.hL h.q.hX h.bi high.eq g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0
          ·rcases splitGap53 h.modT (by decide) (12) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d4x0 d5x0 d6x0
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d7x0
            ·rcases step53 p (155) with d8x0|d8x0
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 5 h.pay.floor high.eq high.w5 g0x0 eq7 d2x0 d7x0 d8x0 d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 23 ζ h.q.hc h.q.hL h.q.hX h.pay.floor ie high.eq g0x0 wax1 eq7 d1x0 d3x0 d4x0 d6x0 d7x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 24 ζ h.q.hc h.q.hL h.q.hX h.bi h.pay.floor high.eq g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d9x0
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 lm high.eq g0x0 wax0 d2x0 d3x0 d10x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.pay.floor g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d6x0 d9x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 27 ζ h.q.hc h.q.hL h.q.hX ie g0x0 wax1 eq7 d1x0 d3x0 d4x0 d6x0 d7x0 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 28 ζ h.q.hc h.q.hL h.q.hX h.bi g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d4x2
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 p (176) with d4x0|d4x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·rcases step53 e (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie high.w5 g0x0 wax0 d5x0 d7x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.pay.floor high.eq high.w5 g0x0 wax0 wax1 d0x1 d1x0 d3x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 27 ζ h.q.hc h.q.hL h.q.hX h.bi h.pay.floor ie high.eq g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
         ·rcases step53 k (69) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d5x0 d6x0
           ·rcases step53 r (44) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ya hg ie lm d2x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 28 ζ h.q.hc h.q.hL h.q.hX h.bi ie high.eq high.w5 g0x0 wax0 wax1 d0x1 d1x0 d3x0 d4x0 d5x0 d7x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor ay high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0 d6x0
           ·rcases splitGap53 h.modT (by decide) (12) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi high.eq g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d5x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor high.eq g0x0 wax1 eq7 d1x0 d2x0 d3x0 d5x0 d7x0
        ·rcases step53 k (69) with d4x0|d4x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d4x0 d5x0
          ·rcases step53 r (44) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ya hg ie lm d2x0 d5x0 d6x0
           ·rcases step53 e (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie high.w5 g0x0 wax0 d4x0 d6x0 d7x0
            ·rcases step53 T (49) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 31 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi um high.eq high.w5 g0x0 wax0 wax1 d0x1 d1x0 d6x0 d7x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d3x0 d8x0 d9x0
             ·rcases step53 p (138) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.q.hv.2 h.pay.floor ie high.eq high.w5 g0x0 wax0 d6x0 d9x0
              ·rcases step53 k (68) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d6x0 d10x0
               ·rcases step53 b (0) with d11x0|d11x0
                ·rcases step53 i (0) with d12x0|d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 high.w5 g0x0 wax0 d4x0 d6x0 d7x0 d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 0 ζ h.q.hc h.q.hL h.q.hX h.pay.floor um high.eq g0x0 wax1 eq7 d1x0 d6x0 d7x0 d8x0 d10x0 d11x0 d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 1 ζ h.q.hc h.q.hL h.q.hX h.bi h.pay.floor um high.eq g0x0 wax1 eq7 d1x0 d6x0 d7x0 d8x0 d10x0 d11x0
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 hg high.eq eq7 d3x2 d4x0 d5x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.floor um high.eq g0x0 wax1 eq7 d0x1 d1x0 d4x0 d5x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor um high.eq g0x0 wax1 eq7 d0x1 d1x0 d4x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x4
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 4 ζ h.q.hc h.q.hL h.q.hX h.bi ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3 d1x0 d2x0 d3x0
       ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi ut high.eq g0x0 wax0 wax1 d0x0 d0x3 d1x0 d2x0 d3x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 ay d3x1 d4x0
         ·rcases step53 p (509) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 6 ζ h.q.hc h.q.hL h.q.hX h.bi ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 6 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d1x1 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x3 d1x0 d1x1 d1x5 d2x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 6 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi ut high.eq g0x0 wax1 eq7 d0x0 d0x2 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.floor ut uv ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut av ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut av ie la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 15 ζ h.q.hi h.b0 h.so h.pay.pos ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 16 ζ h.q.hL h.q.hX h.q.hi h.bi h.pay.floor ut uv ie lm high.eq high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 17 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut av cm ie la high.eq high.w2 g0x1 y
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 5 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue erz z0x0 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 6 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un ue erz z0x0 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 29 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos um ut ez az hz.hw z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 30 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 31 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 0 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 1 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 3 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi h.cz ut ue ezr erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (219) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 4 ζ h.q.hc h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 5 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 6 ζ h.q.hc h.q.hX h.bi h.cz h.limit h.pay.pole.1 re un ue z0x0 z0x1 d0x0 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 7 h.q.he.1 h.q.hv.2 z0x0 d0x0 d1x3 d2x0 d3x0 d3x1 vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 7 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ue erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 9 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.pay.floor ut rb ez ezr erz az hz.hw z0x0 z0x1 z0x2
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 10 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi h.cz re ut ue erz z0x0 z0x1 d0x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 16 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az z0x0 z0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 uk ez kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 uk kwz z0x1 d1x0 d2x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 18 ζ h.q.hc h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay z0x1 d0x0 d1x0 d2x0 d3x0 d4x1 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 11 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kwz z0x1 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 17 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 17 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor ez z0x0 z0x1 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 20 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d1x0 d3x0 d4x1 d4x2 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 14 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x0 d1x0 d1x5 ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 21 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 19 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 22 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm gr her z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 23 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg z0x0 z0x2 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (32) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 24 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 her z0x0 z0x2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 20 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um hg ef z0x0 z0x2 d0x0 d1x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 21 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 22 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 23 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x2 d0x0 d2x0 d2x1
    ·rcases step53 r (65) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 hg z0x0 d0x0 d1x1 d1x3 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (32) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 h.q.he.2 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d1x0 d1x5 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 24 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 25 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 26 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 27 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 20 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 28 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hs hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 21 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 29 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hs wax0 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 22 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 30 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg hs wax0 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 27 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue hk g0x0 wax1 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 28 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 29 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pos uk hk g0x0 wax1 wax2 d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 30 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ue hk g0x0 wax1 wax2 d0x0 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 31 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 23 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 31 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (63) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 h.q.he.2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 7 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 9 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (51) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 10 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d1x0 d2x0
      ·rcases step53 r (50) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 k (37) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 wax3 d0x0 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 3 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d1x0 d4x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 h.q.he.2 d1x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax2 wax3 d0x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 h.q.he.2 d1x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 1 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 wax3 d0x0 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 ay d3x1 d4x0
        ·rcases step53 r (52) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk20 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ya hg high.eq wax0 wax2 wax3 d0x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 wax3 d0x0 d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax2 wax3 d0x0 d3x2
      ·rcases step53 r (52) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 hg high.eq wax0 d2x1 d2x3 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 wax3 d0x0 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 wax3 d0x1 d0x2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor ut uv av lm high.eq high.w2 g0x0 wax0 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (12) with d2x0|d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0
         ·rcases step53 p (167) with d5x0|d5x0
          ·rcases step53 a (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk9 1 h.q.hv.1 ie lm high.eq g0x0 wax0 d0x1 d2x0 d3x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 7 ay d6x0 d7x0
            ·rcases step53 k (68) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 8 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz high.eq high.w5 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0 d5x0 d8x0
          ·rcases step53 k (68) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 9 ζ h.q.hc h.q.hX h.q.he.2 h.cz lm high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0 d4x0 d7x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 10 ζ h.q.hc h.q.hX h.q.he.2 h.cz high.eq g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 11 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz high.eq g0x0 wax1 eq7 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 8 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x2 d4x0
         ·rcases step53 T (49) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (11) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 12 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz um ie high.eq high.w5 g0x0 wax0 wax1 d0x1 d1x0 d4x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 d3x0 d5x0 d6x0
          ·rcases step53 p (138) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 4 h.q.hv.1 h.q.hv.2 h.pay.floor ie high.eq high.w5 g0x0 wax0 d4x0 d6x0
           ·rcases step53 k (68) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 8 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d4x0 d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 13 ζ h.q.hc h.q.hX h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d4x0 d8x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 14 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor um high.eq g0x0 wax1 eq7 d1x0 d4x0 d5x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 15 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.floor um high.eq g0x0 wax1 eq7 d1x0 d4x0 d5x0 d7x0 d8x0
       ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 k (68) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d5x0
          ·rcases step53 p (155) with d6x0|d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 12 h.q.he.1 h.pay.floor high.eq high.w5 g0x0 wax0 d5x0 d6x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 16 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor high.eq g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 17 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.floor high.eq g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·rcases step53 k (69) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 9 h.q.he.1 lm high.eq g0x0 wax0 d8x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz h.pay.floor hg high.eq wax1 eq7 d1x0 d2x0 d4x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 3 ζ h.q.hc h.q.hX h.q.he.2 h.cz g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 4 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz g0x0 wax1 eq7 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 8 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x2 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 d1x0 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x4
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 k (69) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·rcases step53 r (42) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.ha hg high.eq d0x1 d1x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 4 high.eq g0x0 wax0 d3x0 d4x0 d5x0
         ·rcases step53 p (478) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 5 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d3x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 20 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d2x0 d3x0 d4x0 d5x0
        ·rcases step53 p (514) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 21 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d2x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 d0x0 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 d0x3 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 b (0) with d2x0|d2x0
       ·rcases step53 k (69) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 6 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
        ·rcases step53 p (514) with d4x0|d4x0
         ·rcases step53 a (0) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 6 h.q.he.2 high.eq g0x0 eq7 d0x2 d0x3 d1x0 d3x0 d4x0 d5x0
          ·rcases step53 r (43) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 5 hg high.eq eq7 d3x0 d5x0 d6x0
           ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk9 2 h.q.hv.1 h.q.hv.2 un high.eq high.w5 g0x0 wax0 d0x0 d0x1 d3x0 d4x0 d7x1
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 10 h.q.he.2 h.q.hi high.eq g0x0 d0x2 d1x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 24 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0 d7x1 d7x2 d7x3
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax1 eq7 d0x0 d1x0 d2x0 d3x0 d6x0 d7x3
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz ut hg high.eq wax1 eq7 d0x0 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 h.q.he.2 h.bi d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 27 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 28 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 29 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.floor ut uv av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 30 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 31 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 0 ζ h.q.hX h.q.he.2 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor av lm high.eq g0x0 g0x1 y d0x0 d1x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 1 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 2 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 3 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 4 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 9 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 8 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d5x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 8 d2x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 5 ζ h.q.hi h.b0 h.so h.cz h.pay.pos high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 r (128) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 6 ζ h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y d0x0 d0x2 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 6 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d4x0 d6x0
        ·rcases step53 w (256) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 7 ζ h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d5x2 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 7 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d3x0 d4x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 11 h.q.hv.1 ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 11 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 8 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d4x1 d4x2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 ay d4x1 d5x0
        ·rcases step53 k (128) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 13 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d4x1 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 7 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 9 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d4x1 d6x0
     ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 10 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um g0x0 g0x1 y d0x0 d0x2 d1x0 d2x1 d3x0
    ·rcases splitGap53 h.q.hp (by decide) (64) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 12 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 10 ζ h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 11 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor ut uv av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 12 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av cm lm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
