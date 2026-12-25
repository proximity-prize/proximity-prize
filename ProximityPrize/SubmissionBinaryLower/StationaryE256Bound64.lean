import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option linter.all false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35057084 (.sub (.v 0) (.v 1))) (.mul 2527347 (.v 1))) (.mul (-30538998) (.v 2))) (.mul 8709879 (.v 3))) (.mul 6560220 (.sub (.v 4) (.v 5)))) (.mul (-2169476) (.v 6))) (.mul (-8699656) (.sub (.v 7) (.v 5)))) (.mul 1069893 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2125578 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr11:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr13:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr14:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr17:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr18:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr19:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr20:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr21:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr22:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr23:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr24:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr25:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr26:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr27:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr29:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr30:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr31:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr32:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr34:FQ.R:=.le (.k 256) (.v 12)
private noncomputable def fr35:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr36:FQ.R:=.le (.v 12) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr38:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 12))
private noncomputable def fr39:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35057084 (.sub (.v 0) (.v 1))) (.mul 2527347 (.v 1))) (.mul (-30538998) (.v 2))) (.mul 8709879 (.v 3))) (.mul 6560220 (.sub (.v 4) (.v 5)))) (.mul (-2169476) (.v 6))) (.mul (-8699656) (.sub (.v 7) (.v 5)))) (.mul 1069893 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2125578 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 7012 (.v 13))) (.k 0)
private noncomputable def fr40:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr41:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr42:FQ.R:=.le (.v 12) (.v 13)
private noncomputable def fr43:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) (-1))
private noncomputable def fr44:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr45:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr46:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 0)
private noncomputable def fr47:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr48:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr49:FQ.R:=.le (.mulr (.v 12) 0) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr50:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr51:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr52:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr53:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr54:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def fr55:FQ.R:=.le (.sub (.add (.v 0) (.v 2)) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr56:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr57:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr58:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr59:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr60:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 5)
private noncomputable def fr61:FQ.R:=.le (.sub (.add (.v 3) (.v 5)) (.v 4)) (.mul 2 (.k 0))
private noncomputable def fr62:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr63:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr64:FQ.R:=.le (.mulr (.v 12) 1) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr65:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr66:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def fr67:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 2)
private noncomputable def fr68:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr69:FQ.R:=.le (.mulr (.v 12) 3) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr70:FQ.R:=.eq (.v 13) (.v 12)
private noncomputable def fr71:FQ.R:=.eq (.v 13) (.mul 2 (.v 12))
private noncomputable def fr72:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def fr73:FQ.R:=.le (.sub (.v 13) (.v 12)) (.v 11)
private noncomputable def fr74:FQ.R:=.eq (.v 13) (.mul 3 (.v 12))
private noncomputable def fr75:FQ.R:=.le (.mul 4 (.v 12)) (.v 11)
private noncomputable def fr76:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr77:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr78:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr79:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr80:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 43))
private noncomputable def fr81:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr82:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fr84:FQ.R:=.le (.mulr (.v 5) 3) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def fr85:FQ.R:=.eq (.v 6) (.v 5)
private noncomputable def fr86:FQ.R:=.le (.mul 4 (.add (.k 43) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def fr87:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 54))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr89:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr91:FQ.R:=.eq (.v 5) (.v 4)
private noncomputable def fr92:FQ.R:=.le (.mul 4 (.add (.k 43) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr93:FQ.R:=.le (.v 4) (.mul 16 (.k 16))
private noncomputable def fr94:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr95:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 12)
private noncomputable def fr96:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 7)
private noncomputable def fr97:FQ.R:=.le (.mulr (.v 12) 8) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr98:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 128))
private noncomputable def fr99:FQ.R:=.eq (.v 5) (.mul 3 (.v 4))
private noncomputable def fr100:FQ.R:=.le (.mul 4 (.add (.k 128) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr101:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 3)) (.mul 3 (.v 1))) (.mul 2 (.k 1))
private noncomputable def fr102:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 136))
private noncomputable def fr103:FQ.R:=.le (.mul 4 (.add (.k 136) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr104:FQ.R:=.le (.v 4) (.mul 16 (.k 17))
private noncomputable def fr105:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 12)
private noncomputable def fr106:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 144))
private noncomputable def fr107:FQ.R:=.le (.mul 4 (.add (.k 144) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr108:FQ.R:=.le (.v 4) (.mul 16 (.k 18))
private noncomputable def fr109:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 12)
private noncomputable def fr110:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 152))
private noncomputable def fr111:FQ.R:=.le (.mul 4 (.add (.k 152) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr112:FQ.R:=.le (.v 4) (.mul 16 (.k 19))
private noncomputable def fr113:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 12)
private noncomputable def fr114:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 160))
private noncomputable def fr115:FQ.R:=.le (.mul 4 (.add (.k 160) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr116:FQ.R:=.le (.v 4) (.mul 16 (.k 20))
private noncomputable def fr117:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 12)
private noncomputable def fr118:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 168))
private noncomputable def fr119:FQ.R:=.le (.mul 4 (.add (.k 168) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr120:FQ.R:=.le (.v 4) (.mul 16 (.k 21))
private noncomputable def fr121:FQ.R:=.le (.mul 16 (.add (.k 21) (.k 1))) (.v 12)
private noncomputable def fr122:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 176))
private noncomputable def fr123:FQ.R:=.le (.mul 4 (.add (.k 176) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr124:FQ.R:=.le (.v 4) (.mul 16 (.k 22))
private noncomputable def fr125:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 12)
private noncomputable def fr126:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 184))
private noncomputable def fr127:FQ.R:=.le (.mul 4 (.add (.k 184) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr128:FQ.R:=.le (.v 4) (.mul 16 (.k 23))
private noncomputable def fr129:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr130:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 12)
private noncomputable def fr131:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 192))
private noncomputable def fr132:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def fr133:FQ.R:=.le (.mul 4 (.add (.k 192) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr134:FQ.R:=.le (.v 12) (.mul 16 (.k 24))
private noncomputable def fr135:FQ.R:=.le (.mul 16 (.add (.k 24) (.k 1))) (.v 12)
private noncomputable def fr136:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 200))
private noncomputable def fr137:FQ.R:=.le (.mul 4 (.add (.k 200) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr138:FQ.R:=.le (.v 4) (.mul 16 (.k 25))
private noncomputable def fr139:FQ.R:=.le (.mul 16 (.add (.k 25) (.k 1))) (.v 12)
private noncomputable def fr140:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 208))
private noncomputable def fr141:FQ.R:=.le (.mul 4 (.add (.k 208) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr142:FQ.R:=.le (.v 4) (.mul 16 (.k 26))
private noncomputable def fr143:FQ.R:=.le (.mul 16 (.add (.k 26) (.k 1))) (.v 12)
private noncomputable def fr144:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 216))
private noncomputable def fr145:FQ.R:=.le (.mul 4 (.add (.k 216) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr146:FQ.R:=.le (.v 12) (.mul 16 (.k 27))
private noncomputable def fr147:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6))) (.mul 2 (.k 1))
private noncomputable def fr148:FQ.R:=.le (.mul 16 (.add (.k 27) (.k 1))) (.v 12)
private noncomputable def fr149:FQ.R:=.le (.mul 4 (.add (.k 128) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr150:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6)))
private noncomputable def fr151:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 8)
private noncomputable def fr152:FQ.R:=.le (.mulr (.v 12) 9) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr153:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr154:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr155:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr156:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr157:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr158:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr159:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr160:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr161:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr162:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr163:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr164:FQ.R:=.le (.sub (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6))) (.v 3)) (.mul 2 (.k 0))
private noncomputable def fr165:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6))
private noncomputable def fr166:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 54))
private noncomputable def fr167:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr168:FQ.R:=.le (.mul 4 (.add (.k 54) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr169:FQ.R:=.le (.v 12) (.mul 16 (.k 16))
private noncomputable def fr170:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 45))
private noncomputable def fr171:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr172:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr173:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr174:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.sub (.mul 3 (.v 1)) (.mul 2 (.v 6))) (.v 2))
private noncomputable def fr175:FQ.R:=.le (.mul 4 (.add (.k 45) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def fr176:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 58))
private noncomputable def fr177:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 5))) (.v 1))
private noncomputable def fr178:FQ.R:=.le (.mul 4 (.add (.k 45) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr179:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr180:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr181:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr182:FQ.R:=.le (.mulr (.v 7) 3) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr183:FQ.R:=.eq (.v 8) (.v 7)
private noncomputable def fr184:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 7)
private noncomputable def fr185:FQ.R:=.le (.v 2) (.k 239)
private noncomputable def fr186:FQ.R:=.le (.add (.k 239) (.k 1)) (.v 3)
private noncomputable def fr187:FQ.R:=.le (.v 12) (.mul 16 (.k 18))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr52,fr53,fr54,fr55],[2,1,3,2]⟩]
private theorem frk0:FQ.allOk 3 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr155,fr5,fr19,fr156,fr24],[3,2,1,1,2]⟩]
private theorem frk1:FQ.allOk 4 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr57,fr2,fr3,fr58,fr59,fr60,fr61],[2,7,3,1,1,3,2]⟩,⟨[fr52,fr88,fr89,fr90,fr91,fr92,fr93],[8,4,1,2,2,3,2]⟩,⟨[fr89,fr99,fr100,fr101,fr93],[1,2,3,2,6]⟩,⟨[fr89,fr99,fr101,fr103,fr104],[1,2,2,3,6]⟩,⟨[fr89,fr99,fr101,fr107,fr108],[1,2,2,3,6]⟩,⟨[fr89,fr99,fr101,fr111,fr112],[1,2,2,3,6]⟩,⟨[fr89,fr99,fr101,fr115,fr116],[1,2,2,3,6]⟩,⟨[fr89,fr99,fr101,fr119,fr120],[1,2,2,3,6]⟩,⟨[fr89,fr99,fr101,fr123,fr124],[1,2,2,3,6]⟩,⟨[fr89,fr99,fr101,fr127,fr128],[1,2,2,3,6]⟩,⟨[fr89,fr99,fr101,fr137,fr138],[1,2,2,3,6]⟩,⟨[fr89,fr99,fr101,fr141,fr142],[1,2,2,3,6]⟩,⟨[fr52,fr89,fr91,fr177,fr178,fr104],[4,3,2,2,3,2]⟩]
private theorem frk2:FQ.allOk 6 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr81,fr4,fr82,fr83,fr84,fr85,fr86,fr87],[8,12,3,6,2,6,5,4]⟩,⟨[fr58,fr159,fr160,fr161,fr162,fr163,fr164],[6,2,4,2,3,3,1]⟩,⟨[fr2,fr82,fr84,fr85,fr174,fr175,fr176],[4,9,2,6,6,5,4]⟩]
private theorem frk3:FQ.allOk 7 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr58,fr159,fr179,fr180,fr181,fr182,fr183,fr184,fr185],[6,4,2,2,6,3,4,5,6]⟩]
private theorem frk4:FQ.allOk 9 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11],[3,6376734,5259225,20729126,10990702,80179676,17409535,3209679,6507903,525,8689433,15006419358]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr12,fr13,fr7,fr8,fr10,fr14],[1,2125578,162112077,60362651,30390301,32529737,5002139611,175,1069893,2169476,(-23830081),80179676]⟩,⟨[fr0,fr1,fr15,fr16,fr6,fr12,fr13,fr7,fr17,fr18,fr19,fr20],[1,2125578,4390744,22078556,2139436,5002139611,175,1069893,6560220,4431007,8860814,30390301]⟩,⟨[fr0,fr1,fr5,fr12,fr13,fr7,fr21,fr10,fr22,fr18,fr19,fr23,fr24],[1,2125578,35057084,5002139611,175,175,1069718,6560220,1069718,16339817,30538998,2169476,2527347]⟩,⟨[fr0,fr1,fr2,fr5,fr12,fr13,fr7,fr21,fr8,fr17,fr10,fr22,fr25],[1,2125578,15953106,32529737,5002139611,175,175,1069718,13812470,16339817,(-9779597),1069718,27982811]⟩,⟨[fr0,fr1,fr16,fr5,fr12,fr7,fr10,fr22,fr26,fr27,fr28,fr29,fr30],[1,2125578,2527347,32529737,5002139786,1069893,(-26119414),17409535,30538998,17409535,350,2169476,32679634]⟩,⟨[fr0,fr1,fr3,fr5,fr6,fr12,fr13,fr7,fr21,fr8,fr10,fr31,fr32],[2,4251156,12650584,54037359,11022115,10004279222,350,387061,1752725,4338952,23369133,18744661,10248693]⟩]
private theorem frk5:FQ.allOk 12 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr0,fr1,fr15,fr2,fr3,fr5,fr33,fr13,fr7,fr21,fr34,fr17,fr35,fr36],[2,4251156,26201246,29766776,29764376,65059474,20008558444,10004279572,350,2139436,8709879,30540198,2139436,8709879]⟩,⟨[fr0,fr1,fr2,fr3,fr5,fr6,fr33,fr13,fr7,fr34,fr8,fr37,fr38],[3,6376734,16249402,31719828,80179676,17409535,30012837666,15006419358,3209679,9840330,6508428,10991227,9840330]⟩]
private theorem frk6:FQ.allOk 13 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr39,fr1,fr40,fr3,fr41,fr5,fr6,fr33,fr13,fr7,fr34,fr42,fr19,fr43],[1,2125578,2169426,12742752,10991227,30390301,2139436,10004279222,5002139786,1069893,3287122,7012,9238502,3280110]⟩,⟨[fr39,fr1,fr5,fr6,fr33,fr13,fr44,fr7,fr34,fr42,fr45,fr46,fr19,fr23],[1,2125578,30390301,2139436,10015270449,5002139786,10991227,1069893,7012,7012,12742752,3280110,9238502,14912178]⟩,⟨[fr39,fr1,fr16,fr6,fr47,fr33,fr13,fr7,fr34,fr42,fr46,fr19,fr25,fr20],[6,12753468,105885294,34819070,21982454,60025675332,30012838716,6419358,42072,42072,8689433,43957708,8965898,160359352]⟩,⟨[fr39,fr1,fr5,fr47,fr33,fr13,fr7,fr34,fr42,fr48,fr19,fr49,fr25,fr24],[2,4251156,70114168,30540198,20008558444,10004279572,2139786,14024,14024,34819070,61077996,8709879,26201346,5054694]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr6,fr12,fr33,fr44,fr7,fr34,fr42,fr26,fr43],[1,2125578,2169426,12742752,30390301,2139436,5002139786,10990877,10991227,1069893,3287122,7012,9238502,3280110]⟩,⟨[fr39,fr1,fr40,fr16,fr5,fr12,fr7,fr34,fr42,fr26,fr50,fr28,fr51,fr49],[2,4251156,4338852,5054694,65059474,10004279572,2139786,14024,14024,61077996,30540198,700,34819070,8709879]⟩,⟨[fr39,fr1,fr3,fr5,fr6,fr12,fr7,fr34,fr42,fr45,fr46,fr26,fr28,fr56],[3,6376734,22754080,80179676,17409535,15006419358,3209679,21036,21036,4482949,9840330,(-5258175),1050,10991227]⟩,⟨[fr39,fr1,fr2,fr3,fr5,fr6,fr33,fr13,fr7,fr34,fr42,fr45,fr46,fr56],[3,6376734,5258175,22754080,80179676,17409535,30012837666,15006419358,3209679,21036,21036,4482949,9840330,10991227]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr6,fr33,fr13,fr62,fr7,fr34,fr42,fr63,fr64],[2,4251156,4338852,25485504,60780602,4278872,20027035448,10004279572,18477004,2139786,4445031,14024,21982454,4431007]⟩,⟨[fr39,fr1,fr2,fr3,fr5,fr6,fr7,fr34,fr42,fr45,fr65,fr66,fr11,fr28,fr67],[10,21255780,61492158,105156872,237955648,43376814,10698930,415282,44035028,288194,21982454,(-21982454),50021397860,3500,21809873]⟩,⟨[fr39,fr1,fr3,fr5,fr7,fr21,fr34,fr45,fr68,fr66,fr19,fr11,fr28,fr69,fr70],[6,12753468,63211742,195178422,1050,6418308,235099,19663078,32679634,104457210,100359168,30012838716,2100,26129637,78153812]⟩,⟨[fr39,fr3,fr5,fr6,fr7,fr34,fr45,fr68,fr65,fr66,fr19,fr11,fr28,fr71,fr72],[12,130550221,324804549,38966253,12838716,17114752,9069782,21809873,13293021,52136598,17810877,60025677432,4200,(-8557376),(-25506936)]⟩,⟨[fr39,fr3,fr5,fr6,fr7,fr73,fr34,fr45,fr68,fr65,fr66,fr19,fr11,fr28,fr74],[12,130550221,324804549,38966253,12838716,25506936,165192,9069782,21809873,13293021,52136598,17810877,60025677432,4200,(-8557376)]⟩,⟨[fr39,fr3,fr5,fr6,fr7,fr73,fr34,fr45,fr68,fr65,fr66,fr19,fr11,fr28,fr75],[12,130550221,324804549,38966253,12838716,16949560,17279944,9069782,21809873,13293021,52136598,17810877,60025677432,4200,8557376]⟩,⟨[fr39,fr1,fr40,fr2,fr3,fr5,fr6,fr76,fr21,fr34,fr42,fr66,fr11,fr77,fr67],[10,21255780,21694260,61492158,105445066,259938102,65359268,3500,10698930,415282,44035028,(-21982454),50021397860,32681384,21809873]⟩,⟨[fr39,fr1,fr3,fr5,fr76,fr21,fr34,fr45,fr68,fr66,fr19,fr11,fr77,fr69,fr70],[6,12753468,63211742,195178422,2100,6419358,235099,19663078,32679634,104457210,100359168,30012838716,1050,26129637,78153812]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr76,fr21,fr34,fr68,fr66,fr19,fr11,fr77,fr71,fr72],[12,4223239,139620003,338097570,52259274,4200,12838716,17114752,21809873,52136598,17810877,60025677432,26131737,(-8557376),(-25506936)]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr76,fr21,fr73,fr34,fr68,fr66,fr19,fr11,fr77,fr74],[12,4223239,139620003,338097570,52259274,4200,12838716,25506936,165192,21809873,52136598,17810877,60025677432,26131737,(-8557376)]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr76,fr21,fr73,fr34,fr68,fr66,fr19,fr11,fr77,fr75],[12,4223239,139620003,338097570,52259274,4200,12838716,16949560,17279944,21809873,52136598,17810877,60025677432,26131737,8557376]⟩,⟨[fr39,fr1,fr2,fr3,fr5,fr6,fr12,fr13,fr7,fr34,fr42,fr45,fr65,fr66,fr67],[10,21255780,61492158,105156872,237955648,43376814,50021396110,1750,10698930,415282,44035028,288194,21982454,(-21982454),21809873]⟩,⟨[fr39,fr1,fr40,fr5,fr12,fr13,fr7,fr34,fr66,fr19,fr78,fr79,fr69,fr70,fr80],[4,8502312,2071366,130118948,20008558444,700,4279572,8910508,21688407,117101298,29764376,5054694,17419758,43348766,13130663]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr12,fr13,fr7,fr66,fr94,fr19,fr78,fr69,fr70,fr95],[6,12753468,52114498,11097244,195178422,30012837666,1050,6419358,39097942,26261326,67091440,39097942,26129637,78153812,235099]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr12,fr13,fr21,fr34,fr65,fr66,fr19,fr78,fr71,fr72],[6,10855624,37095192,145077980,2158832,30012837666,1050,6419358,8557376,23970805,4258426,41620248,21809873,(-4278688),(-12753468)]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr7,fr73,fr34,fr45,fr65,fr66,fr74,fr96],[10,61492158,105156872,237955648,43376814,50021396110,1750,10698930,21255780,21947533,288194,21982454,(-21982454),(-65290808),21809873]⟩,⟨[fr39,fr5,fr6,fr12,fr13,fr21,fr73,fr34,fr66,fr19,fr78,fr79,fr74,fr97,fr98],[16,507500236,12975556,80034233776,2800,17118288,34009248,124455214,66254611,429478524,104010582,7243220,98387782,56703476,62117479]⟩,⟨[fr39,fr5,fr6,fr12,fr13,fr21,fr73,fr66,fr19,fr78,fr79,fr74,fr97,fr95,fr102],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[fr39,fr5,fr6,fr12,fr13,fr21,fr73,fr66,fr19,fr78,fr79,fr74,fr97,fr105,fr106],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[fr39,fr5,fr6,fr12,fr13,fr21,fr73,fr66,fr19,fr78,fr79,fr74,fr97,fr109,fr110],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[fr39,fr5,fr6,fr12,fr13,fr21,fr73,fr66,fr19,fr78,fr79,fr74,fr97,fr113,fr114],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[fr39,fr5,fr6,fr12,fr13,fr21,fr73,fr66,fr19,fr78,fr79,fr74,fr97,fr117,fr118],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[fr39,fr5,fr6,fr12,fr13,fr21,fr73,fr66,fr19,fr78,fr79,fr74,fr97,fr121,fr122],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[fr39,fr5,fr6,fr12,fr13,fr21,fr73,fr66,fr19,fr78,fr79,fr74,fr97,fr125,fr126],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩]
private theorem frk7:FQ.allOk 14 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr39,fr2,fr129,fr5,fr12,fr13,fr7,fr73,fr45,fr65,fr66,fr78,fr74,fr130,fr131],[10,68008872,16231006,192406596,50021396110,1750,10698930,21255780,107617304,66445387,(-8166618),28717791,(-37659136),91721628,45791984]⟩,⟨[fr39,fr40,fr5,fr12,fr13,fr21,fr66,fr19,fr78,fr79,fr74,fr132,fr97,fr133,fr134],[4,58873590,130118948,20008558444,700,4279572,20618514,117101298,27624590,5054694,35540772,2834104,9249587,16340342,32625620]⟩,⟨[fr39,fr5,fr6,fr12,fr13,fr21,fr73,fr66,fr19,fr78,fr79,fr74,fr97,fr135,fr136],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[fr39,fr5,fr6,fr12,fr13,fr21,fr73,fr66,fr19,fr78,fr79,fr74,fr97,fr139,fr140],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[fr39,fr2,fr129,fr5,fr12,fr13,fr7,fr73,fr45,fr65,fr66,fr78,fr74,fr143,fr144],[10,68008872,16231006,192406596,50021396110,1750,10698930,21255780,107617304,66445387,(-8166618),28717791,(-37659136),91721628,45791984]⟩,⟨[fr39,fr40,fr5,fr12,fr13,fr21,fr66,fr19,fr78,fr79,fr74,fr132,fr97,fr145,fr146],[4,58873590,130118948,20008558444,700,4279572,20618514,117101298,27624590,5054694,35540772,2834104,9249587,16340342,32625620]⟩,⟨[fr39,fr3,fr5,fr12,fr13,fr7,fr73,fr66,fr19,fr78,fr79,fr74,fr97,fr147,fr148],[6,2071366,195178422,30012837666,1050,6419358,12753468,39097942,172544898,43610881,8617724,65400344,26129637,13130663,82596]⟩,⟨[fr39,fr40,fr2,fr3,fr129,fr12,fr13,fr7,fr73,fr65,fr66,fr74,fr149,fr150,fr151],[6,207295596,387137196,180014340,90721212,30012837666,1050,6419358,12753468,97589211,(-91007240),(-194810020),41298,97261885,71459574]⟩,⟨[fr39,fr3,fr129,fr5,fr12,fr13,fr7,fr73,fr68,fr66,fr19,fr79,fr74,fr149,fr152],[12,193415506,14829250,390356844,60025675332,2100,12838716,25506936,72643046,232219387,170145204,2907266,148275510,26212233,52259274]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr12,fr13,fr7,fr73,fr34,fr65,fr66,fr19,fr78,fr75],[6,17274982,37095192,151497338,8578190,30012837666,1050,6419358,8474780,8639972,17551447,4258426,41620248,21809873,4278688]⟩,⟨[fr39,fr1,fr40,fr16,fr2,fr5,fr6,fr12,fr13,fr21,fr34,fr42,fr66,fr153,fr67],[2,4251156,69701620,5056094,36963356,32378790,32680684,10004279222,350,2139786,13155610,61097220,(-30541598),32681384,23970805]⟩,⟨[fr39,fr1,fr40,fr5,fr12,fr13,fr7,fr21,fr34,fr68,fr66,fr19,fr154,fr69,fr70],[6,12753468,104649152,195178422,30012837666,1050,1050,6418308,235099,32679634,104457210,224671398,41437410,26129637,78153812]⟩,⟨[fr39,fr40,fr5,fr6,fr12,fr13,fr7,fr34,fr68,fr65,fr66,fr19,fr154,fr71,fr72],[24,400720445,649609098,77932506,120051350664,4200,25677432,34229504,43619746,26586042,104273196,454481763,139620003,(-17114752),(-51013872)]⟩,⟨[fr39,fr40,fr16,fr2,fr5,fr6,fr12,fr13,fr21,fr73,fr34,fr66,fr153,fr74,fr96],[2,69701620,5056094,36963356,32378790,32680684,10004279222,350,2139786,4251156,23998337,(-30541598),32681384,(-65348376),23970805]⟩,⟨[fr39,fr16,fr12,fr13,fr7,fr21,fr73,fr34,fr68,fr66,fr19,fr154,fr74,fr97,fr20],[18,376236962,90038512998,3150,3150,19254924,38260404,247788,98038902,313371630,569365042,19663078,196201032,78388911,585535266]⟩,⟨[fr39,fr40,fr5,fr6,fr12,fr13,fr7,fr73,fr34,fr68,fr65,fr66,fr19,fr154,fr75],[24,400720445,649609098,77932506,120051350664,4200,25677432,33899120,34559888,43619746,26586042,104273196,454481763,139620003,17114752]⟩,⟨[fr39,fr1,fr2,fr3,fr6,fr12,fr13,fr21,fr34,fr42,fr45,fr157,fr66,fr158,fr67],[2,4251156,324224154,64342932,65059474,10004279222,350,2139786,13155610,125854800,60721322,32378790,(-62920388),65060174,56349595]⟩,⟨[fr39,fr1,fr5,fr12,fr13,fr21,fr34,fr45,fr68,fr66,fr19,fr69,fr70,fr165,fr166],[48,102027744,1561427376,240102701328,8400,51354864,159906647,662990160,261434272,1025288706,802881744,303852609,751651180,126426284,189631026]⟩,⟨[fr39,fr1,fr3,fr5,fr12,fr13,fr21,fr45,fr66,fr167,fr19,fr69,fr70,fr168,fr169],[10,21255780,127141426,325297370,50021396110,1750,10698930,10981524,(-5642462),32679284,167267030,35378699,119362092,16341392,13225995]⟩,⟨[fr39,fr1,fr5,fr12,fr13,fr21,fr45,fr68,fr66,fr19,fr69,fr70,fr95,fr170,fr171],[8,17004624,260237896,40017116888,1400,40163615,78893889,33037555,107670409,165418095,34839516,83134502,21384046,31605871,31604471]⟩,⟨[fr39,fr1,fr3,fr5,fr12,fr13,fr172,fr45,fr68,fr167,fr19,fr69,fr70,fr95,fr173],[6,12753468,63211742,195178422,30012837666,1050,4027413,30108799,1342471,20891442,89913447,26129637,78153812,235099,10446771]⟩,⟨[fr39,fr1,fr3,fr5,fr12,fr13,fr21,fr45,fr68,fr66,fr19,fr70,fr165,fr186,fr187],[3,6376734,14185413,97589211,15006418833,525,3209679,1121835,7629763,26098968,76309746,21657148,350,26129637,21657148]⟩,⟨[fr39,fr1,fr3,fr5,fr12,fr13,fr21,fr45,fr68,fr66,fr19,fr69,fr70,fr165,fr109],[6,12753468,63210342,195178422,30012837666,1050,6419358,19663428,32679284,104457210,100360218,26129637,78153812,700,235099]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr21,fr34,fr45,fr68,fr66,fr158,fr71,fr72],[6,30292167,71921621,169048785,26129637,30012837666,1050,6419358,8557376,37085986,23970805,52200036,26131737,(-4278688),(-12753468)]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr21,fr73,fr34,fr45,fr66,fr158,fr74,fr151],[2,129951414,31964142,32378790,32680684,10004279222,350,2139786,4251156,27532,28342532,(-30541598),32681384,(-65348376),23970805]⟩,⟨[fr39,fr3,fr5,fr12,fr13,fr21,fr73,fr34,fr45,fr68,fr66,fr19,fr158,fr74,fr152],[6,63211742,195178422,30012837666,1050,6419358,12753468,26212233,19666228,32680684,104459310,100356018,2100,65400344,26129637]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr21,fr73,fr34,fr45,fr68,fr66,fr158,fr75],[6,30292167,71921621,169048785,26129637,30012837666,1050,6419358,8474780,8639972,37085986,23970805,52200036,26131737,4278688]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr6,fr12,fr7,fr34,fr42,fr66,fr26,fr27,fr28,fr67],[10,21255780,21694260,105445066,259938102,65359268,50021397860,10698930,415282,44035028,(-21982454),(-61492158),(-21982454),3500,21809873]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr12,fr21,fr34,fr66,fr94,fr26,fr27,fr28,fr69,fr70],[6,12753468,13016556,50195186,195178422,30012838716,6419358,235099,39097942,65359268,(-128398270),32678584,2100,26129637,78153812]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr12,fr7,fr21,fr34,fr66,fr94,fr26,fr28,fr71,fr72],[6,13016556,58905065,169048785,26129637,30012838716,2160932,4258426,8557376,4258426,21809873,(-67429117),2100,(-4278688),(-12753468)]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr12,fr7,fr21,fr73,fr34,fr66,fr94,fr26,fr28,fr74],[6,13016556,58905065,169048785,26129637,30012838716,2160932,4258426,12753468,82596,4258426,21809873,(-67429117),2100,(-4278688)]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr12,fr7,fr73,fr34,fr66,fr94,fr26,fr27,fr28,fr75],[6,13016556,58905065,169048785,26129637,30012838716,6419358,8474780,8639972,4258426,21809873,(-67429117),4258426,2100,4278688]⟩]
private theorem frk8:FQ.allOk 14 frc8=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stE256range0x64 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so yn ez ezr d0x0 d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pole.1 ut yn ez d0x0 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 2 ζ h.q.hc h.q.he.1 h.q.hi h.so h.pay.pole.1 ut yn erz d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 3 ζ h.q.hc h.bi h.pay.pole.1 ut yn ay d0x0 d1x1 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 4 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut yn ay ez erz d0x0 d1x1 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn d0x0 d1x1 d3x0 d3x1 d3x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk5 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay hmin erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hmin ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (1) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so un ut yn hmin hg d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 1 ζ h.q.hc h.bi h.so un ut uk yn hmin hg ie d0x0 d2x0 d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 2 ζ h.q.hc h.q.hi h.so re un ut yn hmin hg d0x0 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 3 ζ h.q.hc h.bi re un ut yn hmin hg d1x0 d2x0 d3x0 d4x0 d5x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 un uk yn hmin hg d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hmin hg d2x0 d2x2 d2x5 d3x0 d4x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk0 0 h.q.he.2 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 yn hmin hg ie d0x0 d2x0 d2x5 d4x0
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 7 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hmin hg ie d0x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut uv yn hmin hg hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases h.mains60 high.toHigh53 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases splitMultiple53 hb0 (by omega) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 9 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so yn hmin hg ie la high.eq d1x0 d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 10 ζ h.q.hc h.q.hv.2 h.bi yn ay hmin ie lm high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 11 ζ h.q.hv.2 h.bi h.so yn hmin ie lm la high.eq d0x0 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 12 ζ h.q.hv.2 h.bi h.so yn cm hmin ie lm la high.eq d0x0 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 13 ζ h.q.hv.2 h.bi h.so yn cm hmin ie lm la high.eq d0x0 d1x0 d2x0 d4x1
    ·rcases splitMultiple53 hb0 (by omega) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so um ay hmin hg high.eq d1x0 d2x2 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 15 ζ h.q.hc h.q.hv.2 h.bi um ay hmin ie lm high.eq d0x0 d1x0 d2x2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 16 ζ h.q.he.2 h.q.hv.2 h.bi h.so um ay hmin lm high.eq d0x0 d1x0 d2x2 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 17 ζ h.q.he.2 h.q.hv.2 h.bi h.so um ay cm hmin lm high.eq d0x0 d1x0 d2x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 18 ζ h.q.he.2 h.q.hv.2 h.bi h.so um ay cm hmin lm high.eq d0x0 d1x0 d2x2 d4x1
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 19 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn hmin hg ie la high.eq d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hgap (by decide) (43) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 20 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn hmin high.eq d0x0 d1x1 d1x2 d2x0 d3x0 d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 0 h.q.he.2 h.q.ha high.eq d1x1 d2x0 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 1 h.q.he.2 h.q.ha high.eq d1x1 d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 21 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 ut yn high.eq high.w2 d0x0 d1x1 d2x0 d3x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 22 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay hmin la high.eq d0x0 d1x1 d3x0 d3x1
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 23 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm hmin ie la high.eq d3x0 d4x0
      ·rcases splitMultiple53 hgap (by decide) (128) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 24 ζ h.bi h.so h.pay.pole.1 ut ay cm hmin high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 2 high.eq d3x0 d5x0 d6x0 d7x0
         ·rcases splitMultiple53 hgap (by decide) (136) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 25 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 3 high.eq d3x0 d6x0 d8x0 d9x0
           ·rcases splitMultiple53 hgap (by decide) (144) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 26 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d9x0 d10x0
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 4 high.eq d3x0 d6x0 d10x0 d11x0
             ·rcases splitMultiple53 hgap (by decide) (152) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 27 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d11x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 5 high.eq d3x0 d6x0 d12x0 d13x0
               ·rcases splitMultiple53 hgap (by decide) (160) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 28 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d13x0 d14x0
                ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 6 high.eq d3x0 d6x0 d14x0 d15x0
                 ·rcases splitMultiple53 hgap (by decide) (168) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 29 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d15x0 d16x0
                  ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 7 high.eq d3x0 d6x0 d16x0 d17x0
                   ·rcases splitMultiple53 hgap (by decide) (176) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 30 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d17x0 d18x0
                    ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 8 high.eq d3x0 d6x0 d18x0 d19x0
                     ·rcases splitMultiple53 hgap (by decide) (184) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 31 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d19x0 d20x0
                      ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 9 high.eq d3x0 d6x0 d20x0 d21x0
                       ·rcases splitMultiple53 hkpe (by decide) (192) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 0 ζ h.q.hv.1 h.q.ha h.bi h.pay.pole.1 ut yn cm ie la high.eq d1x1 d3x0 d21x0 d22x0
                        ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 1 ζ h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x1 d1x2 d3x0 d3x1 d4x0 d22x0 d23x0
                         ·rcases splitMultiple53 hgap (by decide) (200) with d24x0|d24x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 2 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d23x0 d24x0
                          ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 10 high.eq d3x0 d6x0 d24x0 d25x0
                           ·rcases splitMultiple53 hgap (by decide) (208) with d26x0|d26x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 3 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d25x0 d26x0
                            ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 11 high.eq d3x0 d6x0 d26x0 d27x0
                             ·rcases splitMultiple53 hkpe (by decide) (216) with d28x0|d28x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 4 ζ h.q.hv.1 h.q.ha h.bi h.pay.pole.1 ut yn cm ie la high.eq d1x1 d3x0 d27x0 d28x0
                              ·rcases splitMultiple53 h.hd (by decide) (27) with d29x0|d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 5 ζ h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x1 d1x2 d3x0 d3x1 d4x0 d28x0 d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 6 ζ h.q.hv.2 h.bi h.pay.pole.1 ut yn cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d6x0 d29x0
        ·rcases splitMultiple53 hb0 (by omega) (8) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 7 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.pay.pole.1 ut yn cm la high.eq d3x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 8 ζ h.q.hv.2 h.q.ha h.bi h.pay.pole.1 ut yn cm lm high.eq d0x0 d1x2 d3x0 d5x0 d7x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 9 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm hmin la high.eq d0x0 d1x1 d3x1
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay hmin hg high.eq d1x2 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 11 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn ay hmin lm high.eq d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 12 ζ h.q.he.2 h.bi h.so h.pay.pole.1 ut yn hmin lm la high.eq d0x0 d1x1 d3x0 d3x1
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 13 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay cm hmin high.eq d1x2 d3x0 d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 14 ζ h.q.hi h.pay.pole.1 ut yn ay cm hmin lm high.eq d0x0 d1x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk1 0 h.q.he.2 h.bi d0x0 d1x1 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 15 ζ h.q.he.2 h.bi h.so h.pay.pole.1 ut yn cm hmin lm la high.eq d0x0 d1x1 d3x1
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 16 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay hmin hg ie hw high.eq d1x1 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 1 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x1 d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 17 ζ h.q.hc h.bi h.pay.pole.1 ut ay hmin ie lm high.eq d0x0 d2x0 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 18 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d2x0 d3x0 d5x0 d6x0
        ·rcases splitMultiple53 hgap (by decide) (45) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 19 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d3x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 20 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie lm high.w5 d0x0 d2x0 d3x0 d6x0 d8x0
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 2 h.q.he.1 high.eq d2x0 d3x0 d4x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 12 h.q.he.2 high.eq d3x0 d4x0 d7x0 d9x0
           ·rcases step53 k (239) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk4 0 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d9x0 d10x0
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 21 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d3x0 d4x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d3x0 d4x0 d11x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 23 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay hmin ie lm high.eq d1x1 d3x0 d3x1
     ·rcases splitMultiple53 hb0 (by omega) (8) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 24 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm hmin ie high.eq d1x1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 25 ζ h.q.hv.2 h.bi h.pay.pole.1 ut ay cm hmin ie lm high.eq d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 26 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm hmin ie lm high.eq d1x1 d3x1
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 16 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay hmin hg ie hw high.eq d1x1 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 1 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x1 d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 17 ζ h.q.hc h.bi h.pay.pole.1 ut ay hmin ie lm high.eq d0x0 d2x0 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 18 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d2x0 d3x0 d5x0 d6x0
        ·rcases splitMultiple53 hgap (by decide) (45) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 19 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d3x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 20 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie lm high.w5 d0x0 d2x0 d3x0 d6x0 d8x0
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 2 h.q.he.1 high.eq d2x0 d3x0 d4x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 12 h.q.he.2 high.eq d3x0 d4x0 d7x0 d9x0
           ·rcases step53 k (239) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk4 0 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d9x0 d10x0
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 21 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d3x0 d4x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d3x0 d4x0 d11x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 23 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay hmin ie lm high.eq d1x1 d3x0 d3x1
     ·rcases splitMultiple53 hb0 (by omega) (8) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 24 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm hmin ie high.eq d1x1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 25 ζ h.q.hv.2 h.bi h.pay.pole.1 ut ay cm hmin ie lm high.eq d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 26 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm hmin ie lm high.eq d1x1 d3x1
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 27 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn hmin hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 28 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 ay hmin high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 29 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn ay hmin high.eq high.w2 d0x0 d0x5 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 30 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn ay cm hmin high.eq high.w2 d0x0 d0x5 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 31 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm hmin high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
