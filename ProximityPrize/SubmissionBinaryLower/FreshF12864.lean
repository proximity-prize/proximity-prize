import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 186878661 (.sub (.v 0) (.v 1))) (.mul 174679378 (.v 1))) (.mul (-164059230) (.v 2))) (.mul 38677442 (.v 3))) (.mul 96880393 (.sub (.v 4) (.v 5)))) (.mul (-69617485) (.v 6))) (.mul (-9998628) (.sub (.v 7) (.v 5)))) (.mul 31514509 (.v 8))) (.mul 2466274 (.v 9))) (.mul 37147963 (.v 10))) (.mul 4741 (.v 11))) (.mul 4436303 (.v 12))) (.mul 1750803 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr9:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr18:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr19:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr20:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr21:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fr22:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr23:FQ.R:=.le (.v 14) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr24:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr25:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr26:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr27:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr29:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr30:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr31:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr32:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr33:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr34:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr36:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr37:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr40:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr41:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fr42:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr43:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr44:FQ.R:=.le (.v 7) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr45:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 8)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr46:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr47:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr48:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr49:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def fr51:FQ.R:=.le (.v 9) (.k 479)
private noncomputable def fr52:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr54:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr55:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr56:FQ.R:=.le (.v 3) (.k 34)
private noncomputable def fr57:FQ.R:=.le (.add (.k 479) (.k 1)) (.v 9)
private noncomputable def fr58:FQ.R:=.le (.v 14) (.mul 16 (.k 8))
private noncomputable def fr59:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 3)
private noncomputable def fr60:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 14) 1)
private noncomputable def fr61:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr62:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fr63:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def fr64:FQ.R:=.le (.v 2) (.k 35)
private noncomputable def fr65:FQ.R:=.le (.mulr (.v 5) 2) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr66:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr67:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 1))) (.add (.sub (.v 3) (.v 5)) (.v 0))
private noncomputable def fr68:FQ.R:=.le (.v 6) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr69:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr70:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 6)
private noncomputable def fr71:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr72:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def fr73:FQ.R:=.le (.mulr (.v 14) 2) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr74:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 14)
private noncomputable def fr75:FQ.R:=.le (.v 3) (.k 40)
private noncomputable def fr76:FQ.R:=.le (.add (.k 40) (.k 1)) (.v 3)
private noncomputable def fr77:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr78:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr79:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr80:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr81:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr82:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr83:FQ.R:=.le (.add (.add (.v 3) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr84:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 4)) (.v 0))
private noncomputable def fr85:FQ.R:=.le (.sub (.add (.v 2) (.v 4)) (.v 3)) (.mul 2 (.neg (.k 1)))
private noncomputable def fr86:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr87:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fr88:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr89:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr90:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 186878661 (.sub (.v 0) (.v 1))) (.mul 174679378 (.v 1))) (.mul (-164059230) (.v 2))) (.mul 38677442 (.v 3))) (.mul 96880393 (.sub (.v 4) (.v 5)))) (.mul (-69617485) (.v 6))) (.mul (-9998628) (.sub (.v 7) (.v 5)))) (.mul 31514509 (.v 8))) (.mul 32775786 (.v 6))) (.mul 2466274 (.v 9))) (.mul 37147963 (.v 10))) (.mul (-70269260) (.v 16))) (.mul 4741 (.v 11))) (.mul 4436303 (.v 12))) (.mul 1750803 (.v 13))) (.k 0)
private noncomputable def fr91:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr92:FQ.R:=.le (.v 14) (.v 16)
private noncomputable def fr93:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 14))) (.v 13)
private noncomputable def fr94:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr95:FQ.R:=.le (.add (.v 15) (.mul 2 (.v 16))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr96:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 186878661 (.sub (.v 0) (.v 1))) (.mul 174679378 (.v 1))) (.mul (-164059230) (.v 2))) (.mul 38677442 (.v 3))) (.mul 96880393 (.sub (.v 4) (.v 5)))) (.mul (-69617485) (.v 6))) (.mul (-9998628) (.sub (.v 7) (.v 5)))) (.mul 31514509 (.v 8))) (.mul 32775786 (.v 6))) (.mul 2466274 (.v 9))) (.mul 37147963 (.v 10))) (.mul (-70269260) (.v 15))) (.mul 4741 (.v 11))) (.mul 4436303 (.v 12))) (.mul 1750803 (.v 13))) (.k 0)
private noncomputable def fr97:FQ.R:=.le (.v 14) (.v 15)
private noncomputable def fr98:FQ.R:=.le (.sub (.add (.mul 2 (.v 15)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr99:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 8)
private noncomputable def fr100:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr101:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr102:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fr103:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr104:FQ.R:=.le (.mul (-15) (.v 14)) (.v 13)
private noncomputable def fr105:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr106:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 12)
private noncomputable def fr107:FQ.R:=.le (.v 17) (.v 14)
private noncomputable def fr108:FQ.R:=.le (.mul (-10) (.v 14)) (.v 13)
private noncomputable def fr109:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr110:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def fr111:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr112:FQ.R:=.le (.v 17) (.mul 2 (.v 14))
private noncomputable def fr113:FQ.R:=.le (.mul 2 (.v 14)) (.v 12)
private noncomputable def fr114:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def fr115:FQ.R:=.le (.v 16) (.mul 2 (.v 14))
private noncomputable def fr116:FQ.R:=.le (.v 17) (.mul 3 (.v 14))
private noncomputable def fr117:FQ.R:=.le (.mul 6 (.v 14)) (.v 13)
private noncomputable def fr118:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 12)
private noncomputable def fr119:FQ.R:=.le (.v 16) (.mul 3 (.v 14))
private noncomputable def fr120:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 31))
private noncomputable def fr121:FQ.R:=.eq (.v 15) (.v 14)
private noncomputable def fr122:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr123:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr124:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 35))
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.add (.k 35) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr126:FQ.R:=.le (.v 14) (.mul 16 (.k 9))
private noncomputable def fr127:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 14)
private noncomputable def fr128:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 39))
private noncomputable def fr129:FQ.R:=.le (.mul 2 (.add (.k 39) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr130:FQ.R:=.le (.v 14) (.mul 16 (.k 10))
private noncomputable def fr131:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 14)
private noncomputable def fr132:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 43))
private noncomputable def fr133:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr134:FQ.R:=.le (.v 14) (.mul 16 (.k 11))
private noncomputable def fr135:FQ.R:=.le (.mul 16 (.add (.k 11) (.k 1))) (.v 14)
private noncomputable def fr136:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 47))
private noncomputable def fr137:FQ.R:=.le (.mul 2 (.add (.k 47) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr138:FQ.R:=.le (.v 14) (.mul 16 (.k 12))
private noncomputable def fr139:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 14)
private noncomputable def fr140:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr141:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr142:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr143:FQ.R:=.le (.mul 4 (.v 14)) (.v 12)
private noncomputable def fr144:FQ.R:=.le (.mul 30 (.v 14)) (.v 13)
private noncomputable def fr145:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 8)
private noncomputable def fr146:FQ.R:=.le (.mul 2 (.v 14)) (.v 16)
private noncomputable def fr147:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul 5 (.v 17))) (.v 13)
private noncomputable def fr148:FQ.R:=.le (.mul 2 (.v 14)) (.v 15)
private noncomputable def fr149:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul 5 (.v 16))) (.v 13)
private noncomputable def fr150:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 15)) (.v 14))
private noncomputable def fr151:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fr152:FQ.R:=.le (.mul 2 (.v 0)) (.v 1)
private noncomputable def fr153:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def fr154:FQ.R:=.le (.mul 4 (.v 15)) (.v 12)
private noncomputable def fr155:FQ.R:=.le (.mul 4 (.v 15)) (.v 16)
private noncomputable def fr156:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr157:FQ.R:=.eq (.v 15) (.mul 3 (.v 14))
private noncomputable def fr158:FQ.R:=.le (.mul 4 (.v 14)) (.v 8)
private noncomputable def fr159:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr160:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr161:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr162:FQ.R:=.le (.v 6) (.v 8)
private noncomputable def fr163:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr164:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr165:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.v 6))
private noncomputable def fr166:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.v 6))
private noncomputable def fr167:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr168:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr169:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr171:FQ.R:=.le (.mul 0 (.v 14)) (.v 13)
private noncomputable def fr172:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 14))
private noncomputable def fr173:FQ.R:=.le (.mul (-13) (.v 14)) (.v 13)
private noncomputable def fr174:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 14))
private noncomputable def fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 14))
private noncomputable def fr176:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fr177:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr178:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr179:FQ.R:=.eq (.v 16) (.v 14)
private noncomputable def fr180:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr181:FQ.R:=.le (.mul (-12) (.v 14)) (.v 13)
private noncomputable def fr182:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr183:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr184:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 21))
private noncomputable def fr185:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr186:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 27))
private noncomputable def fr187:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr188:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 6 (.v 4))
private noncomputable def fr189:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr190:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr191:FQ.R:=.le (.v 4) (.mul 16 (.k 8))
private noncomputable def fr192:FQ.R:=.le (.v 9) (.k 454)
private noncomputable def fr193:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6))) (.mul 2 (.k 0))
private noncomputable def fr194:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr195:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6)))
private noncomputable def fr196:FQ.R:=.le (.add (.k 454) (.k 1)) (.v 9)
private noncomputable def fr197:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr198:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fr199:FQ.R:=.le (.v 4) (.v 6)
private noncomputable def fr200:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr201:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr202:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr203:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fr204:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr205:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def fr206:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr207:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 2))
private noncomputable def fr208:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr209:FQ.R:=.eq (.v 7) (.v 5)
private noncomputable def fr210:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 25)))
private noncomputable def fr211:FQ.R:=.le (.v 5) (.mul 16 (.k 9))
private noncomputable def fr212:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6))) (.mul 2 (.k 1))
private noncomputable def fr213:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr214:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 4) (.mul 2 (.v 2))) (.v 5)) (.mul 3 (.v 3)))
private noncomputable def fr215:FQ.R:=.le (.mul 2 (.add (.neg (.k 25)) (.k 1))) (.sub (.sub (.v 4) (.v 16)) (.v 6))
private noncomputable def fr216:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr217:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr218:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr219:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr220:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr221:FQ.R:=.le (.mul 7 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr222:FQ.R:=.le (.mul (-9) (.v 14)) (.v 13)
private noncomputable def fr223:FQ.R:=.le (.mul 8 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr224:FQ.R:=.eq (.v 16) (.mul 2 (.v 14))
private noncomputable def fr225:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr226:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fr227:FQ.R:=.eq (.v 16) (.mul 3 (.v 14))
private noncomputable def fr228:FQ.R:=.le (.mul 4 (.v 14)) (.v 16)
private noncomputable def fr229:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183910287 (.sub (.v 0) (.v 1))) (.mul 175669361 (.v 1))) (.mul (-164995791) (.v 2))) (.mul 40731832 (.v 3))) (.mul 95596691 (.sub (.v 4) (.v 5)))) (.mul (-136327923) (.v 6))) (.mul (-12792565) (.sub (.v 7) (.v 5)))) (.mul 28379758 (.v 8))) (.mul 2480286 (.v 9))) (.mul 32488805 (.v 10))) (.mul 66033 (.v 11))) (.mul 4314398 (.v 12))) (.mul 807123 (.v 14))) (.mul 1599071 (.v 13))) (.k 0)
private noncomputable def fr230:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr231:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183910287 (.sub (.v 0) (.v 1))) (.mul 175669361 (.v 1))) (.mul (-164995791) (.v 2))) (.mul 40731832 (.v 3))) (.mul 95596691 (.sub (.v 4) (.v 5)))) (.mul (-136327923) (.v 6))) (.mul (-12792565) (.sub (.v 7) (.v 5)))) (.mul 28379758 (.v 8))) (.mul 2480286 (.v 9))) (.mul 32488805 (.v 10))) (.mul 66033 (.v 11))) (.mul 4314398 (.v 12))) (.mul 807123 (.v 16))) (.mul 1599071 (.v 13))) (.k 0)
private noncomputable def fr232:FQ.R:=.le (.mul (-2) (.v 14)) (.v 16)
private noncomputable def fr233:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr234:FQ.R:=.le (.v 7) (.neg (.k 3))
private noncomputable def fr235:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.v 7)
private noncomputable def fr236:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def fr237:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def fr238:FQ.R:=.le (.v 7) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr239:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr240:FQ.R:=.le (.add (.neg (.k 3)) (.k 1)) (.v 5)
private noncomputable def fr241:FQ.R:=.le (.v 6) (.k 479)
private noncomputable def fr242:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr243:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr244:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183910287 (.sub (.v 0) (.v 1))) (.mul 175669361 (.v 1))) (.mul (-164995791) (.v 2))) (.mul 40731832 (.v 3))) (.mul 95596691 (.sub (.v 4) (.v 5)))) (.mul (-136327923) (.v 6))) (.mul (-12792565) (.sub (.v 7) (.v 5)))) (.mul 28379758 (.v 8))) (.mul 2480286 (.v 9))) (.mul 32488805 (.v 10))) (.mul 66033 (.v 11))) (.mul 4314398 (.v 12))) (.mul 807123 (.v 15))) (.mul 1599071 (.v 13))) (.k 0)
private noncomputable def fr245:FQ.R:=.le (.mul (-2) (.v 14)) (.v 15)
private noncomputable def fr246:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr247:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr248:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr249:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183910287 (.sub (.v 0) (.v 1))) (.mul 175669361 (.v 1))) (.mul (-164995791) (.v 2))) (.mul 40731832 (.v 3))) (.mul 95596691 (.sub (.v 4) (.v 5)))) (.mul (-136327923) (.v 6))) (.mul (-12792565) (.sub (.v 7) (.v 5)))) (.mul 28379758 (.v 8))) (.mul 99453849 (.v 6))) (.mul 2480286 (.v 9))) (.mul 32488805 (.v 10))) (.mul (-67651025) (.v 16))) (.mul 66033 (.v 11))) (.mul 4314398 (.v 12))) (.mul 807123 (.v 17))) (.mul 1599071 (.v 13))) (.k 0)
private noncomputable def fr250:FQ.R:=.le (.mul (-2) (.v 14)) (.v 17)
private noncomputable def fr251:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183910287 (.sub (.v 0) (.v 1))) (.mul 175669361 (.v 1))) (.mul (-164995791) (.v 2))) (.mul 40731832 (.v 3))) (.mul 95596691 (.sub (.v 4) (.v 5)))) (.mul (-136327923) (.v 6))) (.mul (-12792565) (.sub (.v 7) (.v 5)))) (.mul 28379758 (.v 8))) (.mul 99453849 (.v 6))) (.mul 2480286 (.v 9))) (.mul 32488805 (.v 10))) (.mul (-67651025) (.v 15))) (.mul 66033 (.v 11))) (.mul 4314398 (.v 12))) (.mul 807123 (.v 16))) (.mul 1599071 (.v 13))) (.k 0)
private noncomputable def fr252:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183910287 (.sub (.v 0) (.v 1))) (.mul 175669361 (.v 1))) (.mul (-164995791) (.v 2))) (.mul 40731832 (.v 3))) (.mul 95596691 (.sub (.v 4) (.v 5)))) (.mul (-136327923) (.v 6))) (.mul (-12792565) (.sub (.v 7) (.v 5)))) (.mul 28379758 (.v 8))) (.mul 99453849 (.v 6))) (.mul 2480286 (.v 9))) (.mul 32488805 (.v 10))) (.mul (-67651025) (.v 16))) (.mul 66033 (.v 11))) (.mul 4314398 (.v 12))) (.mul 807123 (.v 18))) (.mul 1599071 (.v 13))) (.k 0)
private noncomputable def fr253:FQ.R:=.le (.neg (.v 14)) (.v 18)
private noncomputable def fr254:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183910287 (.sub (.v 0) (.v 1))) (.mul 175669361 (.v 1))) (.mul (-164995791) (.v 2))) (.mul 40731832 (.v 3))) (.mul 95596691 (.sub (.v 4) (.v 5)))) (.mul (-136327923) (.v 6))) (.mul (-12792565) (.sub (.v 7) (.v 5)))) (.mul 28379758 (.v 8))) (.mul 99453849 (.v 6))) (.mul 2480286 (.v 9))) (.mul 32488805 (.v 10))) (.mul (-67651025) (.v 15))) (.mul 66033 (.v 11))) (.mul 4314398 (.v 12))) (.mul 807123 (.v 17))) (.mul 1599071 (.v 13))) (.k 0)
private noncomputable def fr255:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 14))) (.v 17)
private noncomputable def fr256:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr257:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr258:FQ.R:=.le (.v 14) (.v 18)
private noncomputable def fr259:FQ.R:=.le (.mul 3 (.v 14)) (.v 16)
private noncomputable def fr260:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr261:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 14))) (.v 18)
private noncomputable def fr262:FQ.R:=.le (.neg (.v 14)) (.v 17)
private noncomputable def fr263:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr264:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 9)) (.v 8)) (.v 3))
private noncomputable def fr265:FQ.R:=.eq (.v 9) (.v 7)
private noncomputable def fr266:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.v 7))
private noncomputable def fr267:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 8))
private noncomputable def fr268:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 6))
private noncomputable def fr269:FQ.R:=.le (.add (.add (.v 2) (.v 8)) (.mul 2 (.v 4))) (.mul 4 (.k 27))
private noncomputable def fr270:FQ.R:=.le (.v 6) (.k 373)
private noncomputable def fr271:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fr272:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr273:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr274:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 0))
private noncomputable def fr275:FQ.R:=.eq (.v 5) (.v 3)
private noncomputable def fr276:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 0)
private noncomputable def fr277:FQ.R:=.le (.v 3) (.mul 16 (.k 8))
private noncomputable def fr278:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def fr279:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183951573 (.sub (.v 0) (.v 1))) (.mul 175655592 (.v 1))) (.mul (-164982765) (.v 2))) (.mul 40908008 (.v 3))) (.mul 95409795 (.sub (.v 4) (.v 5)))) (.mul (-136317204) (.v 6))) (.mul (-12548954) (.sub (.v 7) (.v 5)))) (.mul 27762189 (.v 8))) (.mul 2480091 (.v 9))) (.mul 32553608 (.v 10))) (.mul 20 (.v 11))) (.mul 4352937 (.v 12))) (.mul 946013 (.v 14))) (.mul 1568619 (.v 13))) (.k 0)
private noncomputable def fr280:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183951573 (.sub (.v 0) (.v 1))) (.mul 175655592 (.v 1))) (.mul (-164982765) (.v 2))) (.mul 40908008 (.v 3))) (.mul 95409795 (.sub (.v 4) (.v 5)))) (.mul (-136317204) (.v 6))) (.mul (-12548954) (.sub (.v 7) (.v 5)))) (.mul 27762189 (.v 8))) (.mul 2480091 (.v 9))) (.mul 32553608 (.v 10))) (.mul 20 (.v 11))) (.mul 4352937 (.v 12))) (.mul 946013 (.v 16))) (.mul 1568619 (.v 13))) (.k 0)
private noncomputable def fr281:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183951573 (.sub (.v 0) (.v 1))) (.mul 175655592 (.v 1))) (.mul (-164982765) (.v 2))) (.mul 40908008 (.v 3))) (.mul 95409795 (.sub (.v 4) (.v 5)))) (.mul (-136317204) (.v 6))) (.mul (-12548954) (.sub (.v 7) (.v 5)))) (.mul 27762189 (.v 8))) (.mul 2480091 (.v 9))) (.mul 32553608 (.v 10))) (.mul 20 (.v 11))) (.mul 4352937 (.v 12))) (.mul 946013 (.v 15))) (.mul 1568619 (.v 13))) (.k 0)
private noncomputable def fr282:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183951573 (.sub (.v 0) (.v 1))) (.mul 175655592 (.v 1))) (.mul (-164982765) (.v 2))) (.mul 40908008 (.v 3))) (.mul 95409795 (.sub (.v 4) (.v 5)))) (.mul (-136317204) (.v 6))) (.mul (-12548954) (.sub (.v 7) (.v 5)))) (.mul 27762189 (.v 8))) (.mul 50 (.v 6))) (.mul 2480091 (.v 9))) (.mul 32553608 (.v 10))) (.mul (-67308317) (.v 16))) (.mul 20 (.v 11))) (.mul 4352937 (.v 12))) (.mul 946013 (.v 17))) (.mul 1568619 (.v 13))) (.k 0)
private noncomputable def fr283:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183951573 (.sub (.v 0) (.v 1))) (.mul 175655592 (.v 1))) (.mul (-164982765) (.v 2))) (.mul 40908008 (.v 3))) (.mul 95409795 (.sub (.v 4) (.v 5)))) (.mul (-136317204) (.v 6))) (.mul (-12548954) (.sub (.v 7) (.v 5)))) (.mul 27762189 (.v 8))) (.mul 50 (.v 6))) (.mul 2480091 (.v 9))) (.mul 32553608 (.v 10))) (.mul (-67308317) (.v 15))) (.mul 20 (.v 11))) (.mul 4352937 (.v 12))) (.mul 946013 (.v 16))) (.mul 1568619 (.v 13))) (.k 0)
private noncomputable def fr284:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183951573 (.sub (.v 0) (.v 1))) (.mul 175655592 (.v 1))) (.mul (-164982765) (.v 2))) (.mul 40908008 (.v 3))) (.mul 95409795 (.sub (.v 4) (.v 5)))) (.mul (-136317204) (.v 6))) (.mul (-12548954) (.sub (.v 7) (.v 5)))) (.mul 27762189 (.v 8))) (.mul 50 (.v 6))) (.mul 2480091 (.v 9))) (.mul 32553608 (.v 10))) (.mul (-67308317) (.v 16))) (.mul 20 (.v 11))) (.mul 4352937 (.v 12))) (.mul 946013 (.v 18))) (.mul 1568619 (.v 13))) (.k 0)
private noncomputable def fr285:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 183951573 (.sub (.v 0) (.v 1))) (.mul 175655592 (.v 1))) (.mul (-164982765) (.v 2))) (.mul 40908008 (.v 3))) (.mul 95409795 (.sub (.v 4) (.v 5)))) (.mul (-136317204) (.v 6))) (.mul (-12548954) (.sub (.v 7) (.v 5)))) (.mul 27762189 (.v 8))) (.mul 50 (.v 6))) (.mul 2480091 (.v 9))) (.mul 32553608 (.v 10))) (.mul (-67308317) (.v 15))) (.mul 20 (.v 11))) (.mul 4352937 (.v 12))) (.mul 946013 (.v 17))) (.mul 1568619 (.v 13))) (.k 0)
private noncomputable def fr286:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr287:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr288:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr289:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr290:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 44)))
private noncomputable def fr291:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 18))
private noncomputable def fr292:FQ.R:=.le (.mul 4 (.add (.k 18) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr293:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr294:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr295:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 46)))
private noncomputable def fr296:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 1))
private noncomputable def fr297:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.v 4))
private noncomputable def fr298:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr299:FQ.R:=.le (.mul 2 (.add (.neg (.k 46)) (.k 1))) (.add (.sub (.sub (.v 3) (.mul 2 (.v 1))) (.v 5)) (.mul 3 (.v 2)))
private noncomputable def fr300:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 7))
private noncomputable def fr301:FQ.R:=.le (.mul 4 (.add (.k 7) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr302:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 21))
private noncomputable def fr303:FQ.R:=.le (.mul 4 (.add (.k 7) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr304:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr305:FQ.R:=.le (.v 4) (.mul 16 (.k 9))
private noncomputable def fr306:FQ.R:=.le (.v 7) (.v 9)
private noncomputable def fr307:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr308:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 8)) (.v 4))
private noncomputable def fr309:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.v 7))
private noncomputable def fr310:FQ.R:=.le (.mul 2 (.add (.neg (.k 44)) (.k 1))) (.add (.sub (.sub (.v 6) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 5)))
private noncomputable def fr311:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr312:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr313:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def fr314:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr46,fr47],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr151,fr152,fr153],[1,1,1]⟩,⟨[fr273,fr47,fr288],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr39,fr83,fr84,fr85],[1,1,1,1]⟩]
private theorem frk2:FQ.allOk 5 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr39,fr61,fr62,fr63,fr64,fr65],[4,4,2,4,4,1]⟩,⟨[fr187,fr188,fr189,fr190,fr191],[16,1,4,4,6]⟩,⟨[fr197,fr2,fr208,fr216,fr217,fr218],[2,1,1,1,(-3),1]⟩,⟨[fr273,fr274,fr275,fr276,fr277,fr278],[2,1,2,2,2,1]⟩,⟨[fr187,fr297,fr303,fr304,fr305],[16,1,4,4,3]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr39,fr66,fr67,fr68,fr64,fr69,fr70],[12,4,4,1,4,8,1]⟩,⟨[fr197,fr8,fr198,fr199,fr200,fr201,fr202,fr203],[7,6,8,8,2,3,3,12]⟩,⟨[fr197,fr8,fr200,fr213,fr208,fr201,fr214],[80,24,7,14,3,12,17]⟩,⟨[fr187,fr198,fr199,fr296,fr297,fr218,fr298,fr299],[30,7,16,(-8),3,(-18),6,10]⟩]
private theorem frk4:FQ.allOk 7 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr197,fr16,fr206,fr207,fr208,fr209,fr201,fr210,fr211],[80,24,7,(-3),3,17,12,51,17]⟩]
private theorem frk5:FQ.allOk 8 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr8,fr17,fr18,fr39,fr40,fr41,fr42,fr43,fr44,fr45],[1,51,43,2,2,1,1,4,1,1]⟩,⟨[fr17,fr18,fr159,fr39,fr160,fr161,fr162,fr163,fr164,fr165],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[fr17,fr18,fr159,fr39,fr160,fr161,fr162,fr163,fr164,fr166],[14,6,1,2,2,1,2,5,(-1),1]⟩,⟨[fr3,fr61,fr41,fr238,fr239,fr240,fr241,fr217,fr242,fr243],[5,42,10,10,1,60,2,(-42),80,80]⟩]
private theorem frk6:FQ.allOk 9 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr263,fr39,fr61,fr41,fr264,fr265,fr266,fr267,fr268,fr269,fr270],[80,336,336,70,220,440,(-85),120,8,20,16]⟩,⟨[fr123,fr17,fr1,fr39,fr41,fr306,fr307,fr308,fr309,fr310,fr46],[24,24,12,12,7,16,6,(-8),3,10,24]⟩]
private theorem frk7:FQ.allOk 10 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,31514509,126003308,17264280,12199283,4741,2466274,37147963,88617145,36263940,69617485,12412130,9998628,4436303,1750803]⟩]
private theorem frk8:FQ.allOk 14 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr15,fr2,fr4,fr5,fr55,fr31,fr24,fr37,fr49,fr57,fr53,fr58,fr59,fr60],[2,63029018,8872606,349358756,24398566,9482,173763530,86881765,3501606,12585839,328118460,4932548,34528560,45386374,97352140,36513768]⟩,⟨[fr0,fr1,fr15,fr2,fr4,fr5,fr6,fr7,fr31,fr9,fr21,fr86,fr87,fr88,fr49,fr89],[4,126058036,17745212,434956112,48797132,18964,9865096,72180462,76411390,194704280,2099849,69057120,19845061,7003212,656236920,278469940]⟩,⟨[fr0,fr1,fr15,fr2,fr4,fr5,fr6,fr7,fr21,fr11,fr86,fr87,fr88,fr77,fr79,fr80],[4,126058036,17745212,156486172,48797132,18964,9865096,148591852,2099849,194704280,347527060,19845061,7003212,266828360,347527060,278469940]⟩,⟨[fr229,fr1,fr2,fr4,fr5,fr6,fr7,fr8,fr141,fr10,fr22,fr86,fr12,fr13,fr230,fr14],[2,56759516,136628673,16481852,132066,4960572,64977610,57945797,107660055,57946997,107048794,1200,(-81462464),8628796,1614246,3198142]⟩,⟨[fr279,fr1,fr2,fr4,fr5,fr6,fr7,fr8,fr141,fr10,fr22,fr86,fr12,fr13,fr230,fr14],[2,55524378,136744419,16591962,40,4960182,65107216,58067643,107651643,58068841,106913924,1198,(-81814818),8705874,1892026,3137238]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr15,fr16,fr17,fr18,fr3,fr4,fr5,fr19,fr20,fr21,fr10,fr22,fr23,fr24,fr25],[18,567261162,79853454,2438575616,4509681671,272351903,485213740,219587094,85338,7244969,192984784,196534517,306718894,3191986668,276387971,31514454,37147963]⟩,⟨[fr0,fr1,fr15,fr16,fr4,fr5,fr26,fr7,fr8,fr27,fr28,fr21,fr29,fr10,fr23,fr24,fr30],[3,94543527,13308909,56055386,36597849,14223,294004650,52253313,49698121,114600994,2466274,66591394,152238986,112668855,79900303,5252409,294004650]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr4,fr5,fr26,fr7,fr31,fr21,fr10,fr22,fr32,fr23,fr24,fr33],[2,63029018,8872606,61818370,74434888,24398566,9482,24662740,62526731,11769195,3614401,75112570,113609400,131719180,12487007,3501606,2466274]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr3,fr4,fr5,fr26,fr7,fr8,fr21,fr10,fr22,fr23,fr24,fr34],[2,63029018,8872606,37155630,123760368,57730960,24398566,9482,73988220,74295926,58301610,3614401,116032570,48026660,12487007,3501606,2466274]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr17,fr35,fr4,fr5,fr31,fr21,fr22,fr36,fr23,fr24,fr37,fr38],[2,63029018,8872606,94886590,446668,115461920,62219025,24398566,9482,86881765,3614401,221790190,11769195,12487007,3501606,12585839,2466274]⟩,⟨[fr0,fr1,fr15,fr3,fr4,fr5,fr26,fr31,fr21,fr23,fr24,fr37,fr48,fr49,fr50,fr51,fr52],[122,3844770098,541228966,7105987770,1488312526,578402,13974350240,5299787665,1598415636,2139644602,213597966,767736179,174679378,20015226060,4542282140,48473328,7619936280]⟩,⟨[fr0,fr1,fr15,fr17,fr4,fr5,fr26,fr31,fr21,fr29,fr23,fr24,fr37,fr48,fr50,fr51,fr53],[4,126058036,17745212,764960634,48797132,18964,1390108240,173763530,343636077,1421197554,361381289,7003212,25171678,17376353,847876900,24887610,1229609379]⟩,⟨[fr0,fr1,fr15,fr2,fr3,fr4,fr5,fr26,fr31,fr21,fr23,fr24,fr37,fr48,fr49,fr50,fr52],[2,63029018,8872606,48473328,124438050,24398566,9482,197301920,86881765,16270476,25143082,3501606,12585839,2466274,328118460,50624300,126903600]⟩,⟨[fr0,fr1,fr15,fr54,fr2,fr4,fr5,fr26,fr55,fr31,fr21,fr23,fr24,fr37,fr48,fr49,fr56],[2,63029018,8872606,2465550,48473328,24398566,9482,197301920,124438050,86881765,16270476,25143082,3501606,12585839,2466274,328118460,50624300]⟩,⟨[fr0,fr1,fr15,fr54,fr2,fr4,fr5,fr55,fr31,fr24,fr37,fr48,fr49,fr71,fr72,fr58,fr60],[54,1701783486,239560362,165220810,5452120176,658761282,256014,3359827350,2345807655,94543362,339817653,7398822,8859198420,39460384,4552201500,1237763468,998203106]⟩,⟨[fr0,fr1,fr15,fr54,fr2,fr4,fr5,fr26,fr55,fr31,fr21,fr24,fr37,fr48,fr49,fr71,fr73],[6,189087054,26617818,9927865,251731014,73195698,28446,455220150,373314150,260645295,38179364,10504818,37757517,5880093,984355380,1012486,32398591]⟩,⟨[fr0,fr1,fr15,fr54,fr2,fr4,fr5,fr26,fr55,fr31,fr23,fr24,fr37,fr48,fr49,fr74,fr75],[2,63029018,8872606,2465550,48473328,24398566,9482,197301920,124438050,86881765,25143082,3501606,12585839,2466274,328118460,16270476,50624300]⟩,⟨[fr0,fr1,fr15,fr54,fr2,fr4,fr5,fr26,fr55,fr31,fr23,fr24,fr37,fr48,fr49,fr71,fr76],[170,5357466530,754171510,290924130,7537032840,2073878110,805970,12377634680,10577234250,7384950025,754171510,297636510,1069796315,160821862,27890069100,32540952,578077300]⟩,⟨[fr0,fr1,fr15,fr2,fr4,fr5,fr7,fr28,fr21,fr23,fr24,fr48,fr77,fr78,fr79,fr80,fr81],[6,189087054,26617818,644177032,73195698,28446,198588114,1012486,5780773,32398591,10504818,5880093,984355380,470407440,533440422,388304445,1283754450]⟩,⟨[fr0,fr1,fr15,fr2,fr4,fr5,fr26,fr7,fr8,fr27,fr28,fr21,fr29,fr10,fr23,fr24,fr82],[8,252116072,35490424,304592819,97594264,37928,686010850,296144648,605414467,308081355,43294,14241134,11485725,496453380,49731558,14006424,9800155]⟩,⟨[fr96,fr1,fr15,fr54,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr21,fr97,fr87,fr93,fr98],[3,94543527,13308909,110525097,365002301,259715893,12078221,48676070,14223,7398822,111443889,37757517,407954043,407834950,92214137,5252409,309321365]⟩,⟨[fr96,fr15,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr99,fr21,fr100,fr101,fr102,fr103,fr104],[6,26617818,1348647332,354367756,24156442,97352140,28446,14797644,222887778,75515034,189087054,12837082,165064030,232528506,386114224,9340093,10504818]⟩,⟨[fr96,fr1,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr100,fr105,fr121,fr113,fr117,fr122,fr58],[3,94543527,674323666,60919625,12078221,48676070,14223,7398822,111443889,37757517,198796268,(-18680186),210807780,13308909,5252409,309321365,152675508]⟩,⟨[fr96,fr1,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr100,fr105,fr121,fr113,fr117,fr125,fr126],[3,94543527,674323666,60919625,12078221,48676070,14223,7398822,111443889,37757517,198796268,(-18680186),210807780,13308909,5252409,309321365,152675508]⟩,⟨[fr96,fr1,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr100,fr105,fr121,fr113,fr117,fr129,fr130],[3,94543527,674323666,60919625,12078221,48676070,14223,7398822,111443889,37757517,198796268,(-18680186),210807780,13308909,5252409,309321365,152675508]⟩,⟨[fr96,fr1,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr100,fr105,fr121,fr113,fr117,fr133,fr134],[3,94543527,674323666,60919625,12078221,48676070,14223,7398822,111443889,37757517,198796268,(-18680186),210807780,13308909,5252409,309321365,152675508]⟩,⟨[fr96,fr1,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr100,fr105,fr121,fr113,fr117,fr137,fr138],[3,94543527,674323666,60919625,12078221,48676070,14223,7398822,111443889,37757517,198796268,(-18680186),210807780,13308909,5252409,309321365,152675508]⟩,⟨[fr96,fr1,fr2,fr140,fr4,fr91,fr5,fr6,fr7,fr31,fr141,fr21,fr105,fr142,fr121,fr143,fr144],[15,472717635,1480685359,50059563,39728021,143261224,71115,36994110,181918950,375300495,552625485,630,(-93400930),943921777,1054038900,66544545,26262045]⟩,⟨[fr244,fr1,fr15,fr245,fr54,fr2,fr4,fr5,fr7,fr8,fr10,fr24,fr235,fr57,fr58,fr59,fr60],[8,227038064,34515184,6456984,430640220,1405354888,65927408,528264,259910440,657533320,659983164,12792568,2449844,19842288,188759855,430645020,141330703]⟩,⟨[fr244,fr1,fr15,fr245,fr54,fr2,fr39,fr91,fr5,fr6,fr31,fr9,fr21,fr87,fr88,fr89,fr49],[12,340557096,51772776,9685476,499494040,1564630680,43900412,142791524,792396,29763432,389865660,213918192,4568973,75712701,19188852,1136441036,1408783396]⟩,⟨[fr244,fr1,fr15,fr245,fr2,fr4,fr5,fr6,fr7,fr21,fr87,fr88,fr77,fr246,fr79,fr80,fr159],[4,113519032,17257592,3228492,702677444,32963704,264132,9921144,129955220,1522991,25237567,6396284,659983164,272657046,331216504,545311692,603873550]⟩,⟨[fr244,fr1,fr15,fr245,fr2,fr4,fr5,fr6,fr7,fr21,fr87,fr88,fr77,fr79,fr80,fr247,fr248],[4,113519032,17257592,3228492,702677444,32963704,264132,9921144,129955220,1522991,25237567,6396284,114669072,331216504,545311692,214097588,545314092]⟩,⟨[fr281,fr1,fr15,fr245,fr54,fr2,fr4,fr5,fr7,fr8,fr10,fr24,fr235,fr57,fr58,fr59,fr60],[8,222097512,34823496,7568104,430606572,1405244736,66367848,160,260428864,656975392,659931060,12548952,2955668,19840728,188737097,430611364,138777393]⟩,⟨[fr281,fr1,fr15,fr245,fr54,fr2,fr39,fr91,fr5,fr6,fr31,fr9,fr21,fr87,fr88,fr89,fr49],[12,333146268,52235244,11352156,498663008,1565935332,43261576,142813348,240,29761092,390643296,213043500,4232121,79171677,18823428,1137143440,1408539788]⟩,⟨[fr281,fr1,fr15,fr245,fr2,fr4,fr5,fr6,fr7,fr21,fr87,fr88,fr77,fr246,fr79,fr80,fr159],[4,111048756,17411748,3784052,702622368,33183924,80,9920364,130214432,1410707,26390559,6274476,659931060,272635606,331443364,545268816,604078970]⟩,⟨[fr281,fr1,fr15,fr245,fr2,fr4,fr5,fr6,fr7,fr21,fr87,fr88,fr77,fr79,fr80,fr247,fr248],[4,111048756,17411748,3784052,702622368,33183924,80,9920364,130214432,1410707,26390559,6274476,114659848,331443364,545268816,213827848,545271212]⟩]
private theorem frk10:FQ.allOk 16 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr90,fr1,fr15,fr54,fr2,fr35,fr39,fr91,fr5,fr6,fr7,fr8,fr20,fr21,fr92,fr93,fr94,fr95],[5,157572545,22181515,184208495,342001468,87045408,103392429,164388844,23705,12331370,185739815,53813497,162740774,193184934,346676674,8754015,99225305,249786182]⟩,⟨[fr90,fr1,fr15,fr54,fr2,fr17,fr35,fr39,fr91,fr5,fr6,fr7,fr20,fr21,fr92,fr87,fr93,fr95],[12,378174108,53235636,442100388,916059816,147461788,394844216,295769976,442161372,56892,29595288,445775556,347527060,332666439,641511432,59535183,21009636,742371276]⟩,⟨[fr96,fr1,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr8,fr27,fr21,fr97,fr105,fr13,fr110,fr108,fr111],[6,189087054,221050194,210572816,24156442,97352140,28446,14797644,222887778,73656230,594946820,401300355,815669900,(-37360372),26617818,309321365,10504818,309321365]⟩,⟨[fr96,fr1,fr54,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr21,fr97,fr105,fr115,fr113,fr114,fr111],[6,189087054,221050194,730004602,519431786,24156442,97352140,28446,14797644,222887778,75515034,229253170,815669900,(-37360372),309321365,26617818,10504818,309321365]⟩,⟨[fr96,fr1,fr54,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr21,fr97,fr105,fr118,fr119,fr117,fr111,fr120],[3,94543527,475527398,259715893,12078221,48676070,14223,7398822,111443889,37757517,184486325,1137839552,(-18680186),13308909,323852924,5252409,337161833,365002301]⟩,⟨[fr96,fr1,fr54,fr18,fr39,fr91,fr5,fr6,fr123,fr31,fr97,fr105,fr118,fr119,fr117,fr111,fr74,fr124],[6,189087054,1026569830,594946820,24156442,97352140,28446,14797644,75515034,222887778,2426709172,(-37360372),26617818,685463365,10504818,712081183,406730167,805519636]⟩,⟨[fr96,fr1,fr54,fr18,fr39,fr91,fr5,fr6,fr123,fr31,fr97,fr105,fr118,fr119,fr117,fr111,fr127,fr128],[6,189087054,1026569830,594946820,24156442,97352140,28446,14797644,75515034,222887778,2426709172,(-37360372),26617818,685463365,10504818,712081183,406730167,805519636]⟩,⟨[fr96,fr1,fr54,fr18,fr39,fr91,fr5,fr6,fr123,fr31,fr97,fr105,fr118,fr119,fr117,fr111,fr131,fr132],[6,189087054,1026569830,594946820,24156442,97352140,28446,14797644,75515034,222887778,2426709172,(-37360372),26617818,685463365,10504818,712081183,406730167,805519636]⟩,⟨[fr96,fr1,fr54,fr18,fr39,fr91,fr5,fr6,fr123,fr31,fr97,fr105,fr118,fr119,fr117,fr111,fr135,fr136],[6,189087054,1026569830,594946820,24156442,97352140,28446,14797644,75515034,222887778,2426709172,(-37360372),26617818,685463365,10504818,712081183,406730167,805519636]⟩,⟨[fr96,fr1,fr54,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr97,fr105,fr118,fr119,fr117,fr111,fr139],[6,189087054,221050194,730004602,519431786,24156442,97352140,28446,14797644,222887778,75515034,815669900,(-37360372),26617818,282703547,10504818,309321365,3970349]⟩,⟨[fr96,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr8,fr27,fr99,fr21,fr105,fr118,fr148,fr149,fr111,fr150],[6,221050194,210572816,24156442,97352140,28446,14797644,222887778,73656230,594946820,189087054,119523929,(-37360372),26617818,84039126,10504818,309321365,230179457]⟩,⟨[fr96,fr2,fr39,fr91,fr5,fr6,fr7,fr31,fr141,fr21,fr105,fr142,fr148,fr149,fr111,fr154,fr155,fr156],[6,508046226,24156442,97352140,28446,14797644,72767580,150120198,221050194,105049344,(-37360372),297473410,84039126,10504818,50059563,26617818,2464527,(-189087054)]⟩,⟨[fr96,fr2,fr39,fr91,fr5,fr6,fr7,fr31,fr141,fr99,fr21,fr105,fr142,fr149,fr111,fr154,fr155,fr157],[6,508046226,24156442,97352140,28446,14797644,72767580,150120198,221050194,189087054,1416,(-37360372),297473410,10504818,50059563,26617818,2464527,(-84039126)]⟩,⟨[fr96,fr2,fr39,fr91,fr5,fr6,fr55,fr31,fr141,fr99,fr21,fr105,fr142,fr149,fr111,fr154,fr155,fr158],[6,653581386,24156442,97352140,28446,14797644,145535160,222887778,75515034,105047928,168079668,(-37360372),297473410,10504818,50059563,26617818,2464527,84039126]⟩,⟨[fr90,fr1,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr92,fr100,fr167,fr168,fr169,fr170,fr13,fr171],[12,378174108,811144758,1053904300,56892,29595288,256309965,189465591,221216666,431414712,799497908,158047460,600147848,394966190,(-821364514),184041598,53235636,21009636]⟩,⟨[fr90,fr1,fr15,fr16,fr2,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr92,fr167,fr169,fr172,fr173],[2,63029018,8872606,10164,78983074,16690772,122988558,9482,4932548,62466637,11829289,50034984,908,106918572,73693562,(-123728546),17508060,3501606]⟩,⟨[fr90,fr1,fr16,fr2,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr92,fr167,fr169,fr174,fr13,fr114],[2,63029018,10164,78983074,16690772,122988558,9482,4932548,62466637,11829289,50034984,29883120,106918572,73693562,(-123728546),17508060,8872606,3501606]⟩,⟨[fr90,fr1,fr15,fr16,fr2,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr92,fr167,fr169,fr175,fr176],[2,63029018,8872606,10164,78983074,16690772,122988558,9482,4932548,62466637,11829289,50034984,848,106918572,73693562,(-123728546),17508060,3501606]⟩,⟨[fr90,fr1,fr2,fr4,fr5,fr19,fr27,fr20,fr21,fr100,fr177,fr169,fr178,fr179,fr180,fr13,fr181,fr25],[486,15316051374,1552508379,5928851538,2304126,195614163,4404367644,9263406712,3160409166,12958827304,25653303850,72907094006,13276546030,77351832972,(-15120487539),2156043258,850890258,1002995001]⟩,⟨[fr90,fr1,fr16,fr2,fr4,fr5,fr31,fr21,fr169,fr179,fr180,fr13,fr181,fr37,fr182,fr183,fr49,fr184],[2,63029018,50754652,245775248,24398566,9482,86881765,70893364,5278805,151096130,(-44001461),8872606,3501606,12585839,85670180,2466274,328118460,105054115]⟩,⟨[fr90,fr1,fr54,fr17,fr35,fr4,fr5,fr31,fr169,fr178,fr179,fr180,fr13,fr181,fr37,fr183,fr185,fr186],[6,189087054,317977484,1964947596,223304664,73195698,28446,260645295,255994017,737325744,933603594,(-176610235),26617818,10504818,37757517,7398822,226887053,178423408]⟩,⟨[fr90,fr1,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr182,fr183,fr49,fr74,fr192,fr193],[306,9643439754,3732980598,1450746,13292910045,4175714364,30438413918,65676363940,(-12702811593),1357508718,535745718,1925633367,15799848084,974398728,50202124380,4111557002,1194117612,7632564538]⟩,⟨[fr90,fr1,fr35,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr194,fr183,fr49,fr74,fr195],[42,1323609378,1563132648,512369886,199122,1824517065,1623286488,4092806686,4643776340,(-924030681),186324726,73533726,264302619,145710372,51791754,6744777288,18003034,122451958]⟩,⟨[fr90,fr1,fr16,fr2,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr49,fr196,fr126,fr193],[6,189087054,397592536,756019848,73195698,28446,260645295,97352140,118292890,268792780,(-58016163),26617818,10504818,37757517,984355380,14797644,46753618,173763530]⟩,⟨[fr90,fr1,fr35,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr194,fr49,fr196,fr126,fr195],[6,189087054,756019848,73195698,28446,260645295,102947172,129482954,268792780,(-58016163),26617818,10504818,37757517,369617376,614738004,14797644,46753618,207043910]⟩,⟨[fr90,fr1,fr2,fr35,fr4,fr5,fr31,fr177,fr169,fr178,fr179,fr180,fr13,fr181,fr37,fr183,fr49,fr127],[6,189087054,49156780,174147884,73195698,28446,260645295,221050194,562990918,25018382,663396620,(-132004383),26617818,10504818,37757517,7398822,884281852,2571862]⟩,⟨[fr90,fr1,fr54,fr2,fr4,fr5,fr7,fr21,fr169,fr178,fr179,fr180,fr13,fr181,fr183,fr77,fr78,fr79],[6,189087054,221050194,270206974,73195698,28446,222887778,2571862,120890530,467118770,663396620,(-132004383),26617818,10504818,7398822,(-884119700),46902310,521290590]⟩,⟨[fr90,fr1,fr54,fr2,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr204,fr49,fr205,fr58],[6,189087054,247011754,223304664,73195698,28446,260645295,269991320,735985740,813621760,(-132004383),26617818,10504818,37757517,7398822,1132331820,225337710,147653278]⟩,⟨[fr90,fr1,fr54,fr2,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr204,fr49,fr127,fr212],[6,189087054,21674044,223304664,73195698,28446,260645295,269991320,660873170,663396620,(-132004383),26617818,10504818,37757517,7398822,1132331820,2571862,75112570]⟩,⟨[fr90,fr1,fr54,fr2,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr204,fr49,fr74,fr215],[6,189087054,21674044,223304664,73195698,28446,260645295,269991320,735985740,588284050,(-132004383),26617818,10504818,37757517,7398822,1132331820,77684432,225337710]⟩,⟨[fr90,fr1,fr16,fr17,fr4,fr5,fr31,fr21,fr100,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr219,fr220],[2,63029018,82152900,43624672,24398566,9482,86881765,17299114,371743132,205839460,517743070,352666820,(-68664201),8872606,3501606,12585839,124438050,4932548]⟩,⟨[fr90,fr1,fr15,fr54,fr17,fr4,fr5,fr19,fr8,fr31,fr20,fr21,fr177,fr169,fr178,fr179,fr221,fr222],[6,189087054,26617818,84022016,40794228,73195698,28446,14797644,328041366,222887778,134518800,65484661,122230534,246970446,222657702,426634316,87611451,10504818]⟩]
private theorem frk11:FQ.allOk 17 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr90,fr1,fr15,fr54,fr18,fr4,fr5,fr7,fr19,fr31,fr20,fr21,fr177,fr169,fr178,fr179,fr104,fr223],[6,189087054,26617818,77222978,6799038,73195698,28446,174219240,14797644,48668538,141317838,90067204,129029572,260568522,209059626,426634316,10504818,87611451]⟩,⟨[fr90,fr15,fr54,fr2,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr177,fr167,fr169,fr178,fr224,fr225,fr226],[2,8872606,20949520,146630918,52956318,9482,4932548,66043231,8252695,52419380,123260298,14056436,38677442,(-48927514),30247328,(-76571270),(-63029018),3501606]⟩,⟨[fr90,fr15,fr54,fr2,fr39,fr5,fr6,fr7,fr31,fr20,fr145,fr21,fr177,fr167,fr169,fr178,fr227,fr226],[2,8872606,20949520,146630918,52956318,9482,4932548,66043231,8252695,52419380,63029018,136802550,14056436,38677442,(-48927514),30247328,(-76571270),3501606]⟩,⟨[fr90,fr15,fr54,fr2,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr177,fr167,fr169,fr178,fr228,fr158,fr226],[2,8872606,20949520,146630918,52956318,9482,4932548,66043231,8252695,52419380,276402838,14056436,38677442,(-48927514),30247328,13542252,63029018,3501606]⟩,⟨[fr231,fr1,fr15,fr232,fr17,fr4,fr5,fr19,fr55,fr21,fr29,fr10,fr22,fr36,fr32,fr23,fr24,fr25],[18,510835644,77659164,14528214,198277711,148336668,1188594,12156343,558480423,166728886,273441697,582793109,864587017,174600368,1844855809,273444478,28783278,32488805]⟩,⟨[fr231,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr31,fr28,fr21,fr29,fr10,fr23,fr24,fr37,fr30],[4,113519032,17257592,3228492,18122152,171960452,32963704,264132,412520468,52656916,3307048,95651297,394395916,132793624,119365873,6396284,2070848,412520468]⟩,⟨[fr231,fr1,fr15,fr232,fr2,fr17,fr3,fr4,fr5,fr26,fr55,fr31,fr21,fr22,fr23,fr24,fr37,fr33],[1,28379758,4314398,807123,32854668,66067303,31004175,8240926,66033,12401430,2194231,41402063,2264105,127932977,8192749,1599071,8913258,1240143]⟩,⟨[fr231,fr1,fr15,fr232,fr54,fr2,fr17,fr4,fr5,fr26,fr7,fr8,fr21,fr10,fr22,fr23,fr24,fr34],[1,28379758,4314398,807123,18601545,57657528,58055535,8240926,66033,37204290,32488805,82804126,2264105,82804126,28721537,8192749,1599071,1240143]⟩,⟨[fr231,fr1,fr15,fr232,fr17,fr3,fr4,fr5,fr7,fr55,fr31,fr141,fr21,fr22,fr23,fr24,fr233,fr38],[1,28379758,4314398,807123,16461583,600,8240926,66033,7514076,6543853,24974729,32854668,2264105,90728687,8192749,1599071,18602145,1240143]⟩,⟨[fr231,fr1,fr15,fr232,fr54,fr2,fr17,fr4,fr5,fr26,fr7,fr8,fr10,fr23,fr24,fr48,fr71,fr234],[2,56759516,8628796,1614246,52438055,143836240,90169350,16481852,132066,76161210,64977610,254552680,210080466,11857288,3198142,1121823,905642,94077934]⟩,⟨[fr231,fr1,fr15,fr232,fr4,fr5,fr26,fr31,fr21,fr29,fr23,fr24,fr37,fr48,fr235,fr51,fr49,fr236],[174,4938077892,750705252,140439402,1433921124,11489742,31367223301,7203958962,3112765900,21282728377,4144349956,278238354,1550906892,487666045,19946717622,543762326,7426539257,7646060299]⟩,⟨[fr231,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr31,fr21,fr23,fr24,fr37,fr48,fr235,fr49,fr237],[2,56759516,8628796,1614246,260254416,11626747,16481852,132066,235539963,82804126,4528210,16385498,3198142,17826516,2480286,41768366,329991582,37117083]⟩,⟨[fr231,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr7,fr8,fr21,fr29,fr10,fr23,fr24,fr48,fr56],[4,113519032,17257592,3228492,92530732,293460696,32963704,264132,396845760,129955220,132793624,29940603,195973036,232005064,53655179,6396284,4960572,83536732]⟩,⟨[fr231,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr7,fr31,fr21,fr29,fr10,fr24,fr48,fr235,fr73],[1,28379758,4314398,807123,2248500,115133540,8240926,66033,99211440,28203825,4284980,10456854,90761625,37117083,1599071,1240143,20884183,8192749]⟩,⟨[fr231,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr7,fr31,fr29,fr10,fr23,fr24,fr48,fr235,fr74],[1,28379758,4314398,807123,2248500,115133540,8240926,66033,99211440,28203825,4284980,90761625,37117083,8192749,1599071,1240143,20884183,2264105]⟩,⟨[fr231,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr7,fr8,fr21,fr29,fr10,fr22,fr23,fr24,fr82],[1,28379758,4314398,807123,27051360,74010573,8240926,66033,86810010,32488805,33198406,2264105,41155905,58001266,3918677,8192749,1599071,1240143]⟩,⟨[fr251,fr1,fr15,fr232,fr54,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr21,fr97,fr87,fr93,fr98],[3,85139274,12943194,2421369,110622222,316631132,227410237,28801619,53524397,198099,7440858,97466415,53479548,405588717,400920475,94412369,4797213,301936775]⟩,⟨[fr251,fr15,fr232,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr99,fr21,fr100,fr101,fr102,fr103,fr104],[6,25886388,4842738,1237135814,307818970,57603238,107048794,396198,14881716,194932830,106959096,170278548,18479146,147001504,235627602,368245948,7573351,9594426]⟩,⟨[fr251,fr1,fr2,fr140,fr39,fr91,fr5,fr6,fr7,fr31,fr141,fr21,fr105,fr142,fr121,fr143,fr259,fr144],[30,851392740,2805354480,101739321,84537548,331765328,1980990,74408580,285713370,688950780,1106222220,1980,(-151467020),1811406209,2029530750,129431940,24213690,47972130]⟩,⟨[fr280,fr1,fr15,fr232,fr17,fr4,fr5,fr19,fr55,fr21,fr29,fr10,fr22,fr36,fr32,fr23,fr24,fr25],[18,499719402,78352866,17028234,196984066,149327658,360,12088030,558803469,167272564,273426430,582979529,863644174,174856070,1847141842,279681898,28235142,32553608]⟩,⟨[fr280,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr31,fr28,fr21,fr29,fr10,fr23,fr24,fr37,fr30],[2,55524378,8705874,1892026,9186920,85846996,16591962,40,206117564,26263163,1653394,47792267,196929446,66518042,60282193,3137238,837403,206117564]⟩,⟨[fr280,fr1,fr15,fr232,fr2,fr17,fr3,fr4,fr5,fr26,fr55,fr31,fr21,fr22,fr23,fr24,fr37,fr33],[2,55524378,8705874,1892026,65830708,131871418,62003473,16591962,40,24800910,4514569,82860841,4529846,255719384,17019772,3137238,17753625,2480091]⟩,⟨[fr280,fr1,fr15,fr232,fr54,fr2,fr17,fr4,fr5,fr26,fr7,fr8,fr21,fr10,fr22,fr23,fr24,fr34],[2,55524378,8705874,1892026,37200167,115432528,116102042,16591962,40,74402730,65107216,165721682,4529846,165721682,57312104,17019772,3137238,2480091]⟩,⟨[fr280,fr1,fr15,fr232,fr17,fr3,fr4,fr5,fr7,fr55,fr31,fr141,fr21,fr22,fr23,fr24,fr233,fr38],[2,55524378,8705874,1892026,32667778,1198,16591962,40,15161729,13086591,49945487,65830708,4529846,181316654,17019772,3137238,37201365,2480091]⟩,⟨[fr280,fr1,fr15,fr232,fr54,fr2,fr17,fr4,fr5,fr26,fr7,fr8,fr10,fr23,fr24,fr48,fr71,fr234],[5,138810945,21764685,4730065,130937925,359667120,225704705,41479905,100,190253595,162768040,636314325,525309265,31224815,7843095,2802843,2264923,235009610]⟩,⟨[fr280,fr1,fr15,fr232,fr4,fr5,fr26,fr31,fr21,fr29,fr23,fr24,fr37,fr48,fr235,fr51,fr49,fr236],[174,4830620886,757411038,164606262,1443500694,3480,31364760421,7208893167,3112695322,21281054551,4199318884,272939706,1544565375,487627789,19956155952,543719744,7425946559,7645462699]⟩,⟨[fr280,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr31,fr21,fr23,fr24,fr37,fr48,fr235,fr49,fr237],[2,55524378,8705874,1892026,260233953,11625919,16591962,40,235521443,82860841,4529846,17019772,3137238,17753625,2480091,41891536,329965530,37114163]⟩,⟨[fr280,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr7,fr8,fr21,fr29,fr10,fr23,fr24,fr48,fr56],[2,55524378,8705874,1892026,46388285,146465888,16591962,40,198407280,65107216,66518042,15002730,97725806,116119862,27492656,3137238,2480091,41891536]⟩,⟨[fr280,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr7,fr31,fr21,fr29,fr10,fr24,fr48,fr235,fr73],[2,55524378,8705874,1892026,4496749,230248960,16591962,40,198407280,56474701,8632515,21549618,181508878,74228326,3137238,2480091,41891536,17019772]⟩,⟨[fr280,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr7,fr31,fr29,fr10,fr23,fr24,fr48,fr235,fr74],[2,55524378,8705874,1892026,4496749,230248960,16591962,40,198407280,56474701,8632515,181508878,74228326,17019772,3137238,2480091,41891536,4529846]⟩,⟨[fr280,fr1,fr15,fr232,fr54,fr2,fr4,fr5,fr26,fr7,fr8,fr21,fr29,fr10,fr22,fr23,fr24,fr82],[2,55524378,8705874,1892026,54098569,148135946,16591962,40,173606370,65107216,66518042,4529846,82305238,116119862,7710284,17019772,3137238,2480091]⟩,⟨[fr283,fr1,fr15,fr232,fr54,fr2,fr39,fr91,fr5,fr6,fr8,fr31,fr27,fr21,fr97,fr87,fr93,fr98],[6,166573134,26117622,5676078,817902924,178888696,57138038,106913924,120,14880546,455719144,195321648,562240894,816268131,804308038,190605581,9411714,604078970]⟩]
private theorem frk12:FQ.allOk 17 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr283,fr15,fr232,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr8,fr27,fr99,fr21,fr101,fr102,fr103,fr104],[3,13058811,2838039,225550361,391483833,28569019,53456962,60,7440273,97660824,32537924,281120447,83286567,10791790,118638384,183401101,3952525,4705857]⟩,⟨[fr283,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr141,fr21,fr105,fr121,fr143,fr259,fr144,fr49,fr286],[1,27762189,39338438,649,8295981,20,2480091,32553608,53456313,136317154,40,(-40908008),67308317,4352937,946013,1568619,164982765,53456962]⟩,⟨[fr283,fr1,fr54,fr17,fr39,fr91,fr5,fr6,fr55,fr31,fr141,fr21,fr260,fr121,fr143,fr259,fr144,fr287],[1,27762189,110797983,56614499,12158023,20454004,20,2480091,7765546,32553608,17753625,40,34945312,67308317,4352937,946013,1568619,112740986]⟩,⟨[fr283,fr1,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr21,fr105,fr121,fr143,fr259,fr144,fr77,fr79,fr289],[3,83286567,106911977,391483833,28569019,53456962,60,7440273,97660824,120,(-15810100),201924951,13058811,2838039,4705857,281120447,248582523,302039485]⟩]
private theorem frk13:FQ.allOk 17 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr90,fr1,fr54,fr2,fr17,fr35,fr39,fr91,fr5,fr6,fr7,fr20,fr21,fr92,fr105,fr106,fr107,fr108,fr109],[12,378174108,442100388,916059816,147461788,394844216,295769976,442161372,56892,29595288,445775556,347527060,245822253,641511432,420193440,53235636,132357183,21009636,185592819]⟩,⟨[fr90,fr1,fr54,fr2,fr17,fr35,fr39,fr91,fr5,fr6,fr7,fr20,fr21,fr92,fr105,fr112,fr113,fr114,fr109],[12,378174108,442100388,916059816,147461788,394844216,295769976,442161372,56892,29595288,445775556,347527060,334777794,641511432,420193440,185592819,53235636,21009636,185592819]⟩,⟨[fr90,fr1,fr54,fr2,fr17,fr35,fr39,fr91,fr5,fr6,fr7,fr20,fr21,fr92,fr105,fr106,fr116,fr117,fr109],[12,378174108,442100388,916059816,147461788,394844216,295769976,442161372,56892,29595288,445775556,347527060,317262063,641511432,420193440,53235636,132357183,21009636,185592819]⟩,⟨[fr90,fr54,fr2,fr35,fr39,fr91,fr5,fr6,fr7,fr8,fr20,fr141,fr145,fr21,fr105,fr106,fr146,fr147,fr109],[3,65010092,210808952,71855494,64839493,101437342,14223,7398822,111443889,44154676,86428322,45515005,94543527,261239868,86842358,13308909,200303379,5252409,39570954]⟩,⟨[fr249,fr1,fr15,fr250,fr54,fr2,fr35,fr39,fr91,fr5,fr6,fr7,fr8,fr20,fr21,fr92,fr93,fr94,fr95],[5,141898790,21571990,4035615,184370370,299517541,59706531,123410723,164615353,330165,12401430,162444025,85531999,166517543,216995148,366568693,7995355,126187835,226224074]⟩,⟨[fr249,fr1,fr15,fr250,fr54,fr2,fr17,fr35,fr39,fr91,fr5,fr6,fr7,fr20,fr21,fr92,fr87,fr93,fr95],[12,340557096,51772776,9685476,442488888,839982420,173855044,393431756,356755896,455647008,792396,29763432,389865660,331216504,354220413,637484220,75712701,19188852,724648260]⟩,⟨[fr254,fr1,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr8,fr27,fr21,fr97,fr105,fr118,fr255,fr110,fr108,fr111],[6,170278548,221244444,178441790,57603238,107048794,396198,14881716,194932830,64954814,561779570,399117177,801840950,(-30293404),25886388,4842738,271207649,9594426,301936775]⟩,⟨[fr254,fr1,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr8,fr27,fr21,fr97,fr105,fr115,fr113,fr257,fr114,fr111],[6,170278548,221244444,178441790,57603238,107048794,396198,14881716,194932830,64954814,561779570,230551324,801840950,(-30293404),301936775,25886388,4842738,9594426,301936775]⟩,⟨[fr254,fr1,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr8,fr27,fr21,fr97,fr105,fr118,fr255,fr119,fr117,fr111],[6,170278548,221244444,178441790,57603238,107048794,396198,14881716,194932830,64954814,561779570,10212695,801840950,(-30293404),25886388,4842738,271207649,9594426,301936775]⟩,⟨[fr254,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr8,fr27,fr99,fr21,fr105,fr118,fr255,fr148,fr149,fr111,fr150],[6,221244444,178441790,57603238,107048794,396198,14881716,194932830,64954814,561779570,170278548,118173395,(-30293404),25886388,4842738,79177422,9594426,301936775,223235519]⟩,⟨[fr254,fr2,fr39,fr91,fr5,fr6,fr7,fr31,fr141,fr21,fr105,fr142,fr255,fr148,fr149,fr111,fr154,fr155,fr156],[12,918663150,115206476,214097588,792396,29763432,114285348,275580312,442488888,182205624,(-60586808),561779570,9685476,158354844,19188852,101739321,51772776,3890415,(-340557096)]⟩,⟨[fr254,fr2,fr39,fr91,fr5,fr6,fr7,fr31,fr141,fr99,fr21,fr105,fr142,fr255,fr149,fr111,fr154,fr155,fr157],[12,918663150,115206476,214097588,792396,29763432,114285348,275580312,442488888,340557096,3372,(-60586808),561779570,9685476,19188852,101739321,51772776,3890415,(-158354844)]⟩,⟨[fr254,fr2,fr39,fr91,fr5,fr6,fr8,fr31,fr141,fr99,fr21,fr105,fr142,fr255,fr149,fr111,fr154,fr155,fr158],[12,918663150,115206476,214097588,792396,29763432,228570696,389865660,442488888,182202252,316713060,(-60586808),561779570,9685476,19188852,101739321,51772776,3890415,158354844]⟩,⟨[fr249,fr1,fr250,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr92,fr100,fr167,fr168,fr169,fr170,fr13,fr171],[4,113519032,3228492,240346070,359132864,264132,9921144,65723133,64232087,67584110,135619084,256660688,48551988,196048284,110414870,(-263632394),57292310,17257592,6396284]⟩,⟨[fr249,fr1,fr15,fr250,fr16,fr2,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr92,fr167,fr169,fr172,fr173],[2,56759516,8628796,1614246,2193020,64055902,18606632,135400484,132066,4960572,49423797,15553813,44833542,232,106247370,75941168,(-120774710),17604668,3198142]⟩,⟨[fr249,fr1,fr16,fr2,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr92,fr167,fr169,fr174,fr13,fr262,fr114],[2,56759516,2193020,64055902,18606632,135400484,132066,4960572,49423797,15553813,44833542,27818168,106247370,75941168,(-120774710),17604668,8628796,1614246,3198142]⟩,⟨[fr249,fr1,fr15,fr16,fr2,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr92,fr167,fr169,fr175,fr257,fr176],[2,56759516,8628796,2193020,64055902,18606632,135400484,132066,4960572,49423797,15553813,44833542,808,106247370,75941168,(-120774710),17604668,1614246,3198142]⟩,⟨[fr249,fr1,fr250,fr18,fr4,fr5,fr19,fr27,fr20,fr21,fr100,fr177,fr169,fr178,fr179,fr180,fr13,fr181,fr25],[162,4597520796,130753926,63459651,1335030012,10697346,109407087,1911483651,2859597437,825682398,3685709747,8087906423,22975525144,4552266914,24558890646,(-4792445820),698932476,259049502,292399245]⟩,⟨[fr249,fr1,fr250,fr16,fr2,fr4,fr5,fr31,fr21,fr169,fr179,fr180,fr13,fr181,fr37,fr182,fr183,fr49,fr184],[4,113519032,3228492,84508768,494333420,32963704,264132,165608252,139545070,24331875,319267850,(-90337552),17257592,6396284,35653032,181457374,4960572,659983164,206731219]⟩,⟨[fr249,fr1,fr250,fr35,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr182,fr49,fr185,fr186,fr271],[24,681114192,19370952,3818410940,197782224,1584792,993649512,1405354888,3444148103,2890501254,(-564962601),103545552,38377704,213918192,443465902,3959898984,1320742041,1282286436,59526864]⟩,⟨[fr249,fr1,fr250,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr182,fr183,fr49,fr74,fr192,fr193],[306,8684205948,246979638,2521723356,20206098,12669031278,4752975108,31596179218,64881671654,(-12519770658),1320205788,489315726,2727456948,15165448344,940378551,50488712046,3871204306,1121789586,7231979960]⟩,⟨[fr249,fr1,fr250,fr35,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr194,fr183,fr49,fr74,fr195],[21,595974918,16949583,689948028,173059446,1386693,869443323,844757331,2179036639,2399715479,(-474272148),90602358,33580491,187178418,30489231,26043003,3434422380,9052351,43793413]⟩,⟨[fr249,fr1,fr250,fr2,fr17,fr35,fr4,fr5,fr31,fr177,fr178,fr179,fr180,fr13,fr181,fr37,fr196,fr126,fr193],[18,510835644,14528214,2127056506,115973486,71552846,148336668,1188594,745237134,87839187,771474431,866361702,(-183293244),77659164,28783278,160438644,44645148,141058002,191964715]⟩,⟨[fr249,fr1,fr250,fr35,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr194,fr49,fr196,fr126,fr195],[21,595974918,16949583,2565044244,173059446,1386693,869443323,390864993,576771883,1010755319,(-213842118),90602358,33580491,187178418,1258230801,2206680810,52086006,164567669,710990347]⟩,⟨[fr249,fr1,fr250,fr2,fr35,fr4,fr5,fr31,fr177,fr169,fr178,fr179,fr180,fr13,fr181,fr37,fr183,fr49,fr127],[3,85139274,2421369,20669203,77894801,24722778,198099,124206189,110622222,291176155,18214196,342816497,(-67753164),12943194,4797213,26739774,3720429,422130589,1293193]⟩,⟨[fr249,fr1,fr250,fr54,fr2,fr4,fr5,fr7,fr21,fr169,fr178,fr179,fr180,fr13,fr181,fr183,fr77,fr78,fr79],[3,85139274,2421369,110622222,131291425,24722778,198099,97466415,1293193,69931711,239458640,342816497,(-67753164),12943194,4797213,3720429,(-462847187),32727421,248412378]⟩,⟨[fr249,fr1,fr250,fr2,fr4,fr5,fr31,fr21,fr177,fr169,fr272,fr179,fr180,fr13,fr181,fr37,fr204,fr49,fr184],[8,227038064,6456984,262837344,65927408,528264,331216504,104984102,309192562,676062865,39019514,812641738,(-180675104),34515184,12792568,71306064,9921144,1518389208,152303381]⟩,⟨[fr249,fr1,fr250,fr54,fr2,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr204,fr49,fr127,fr212],[3,85139274,2421369,19509757,98564004,24722778,198099,124206189,140334407,350600525,342816497,(-67753164),12943194,4797213,26739774,3720429,569395953,1293193,33198406]⟩,⟨[fr249,fr1,fr250,fr54,fr2,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr204,fr49,fr74,fr215],[3,85139274,2421369,19509757,98564004,24722778,198099,124206189,140334407,383798931,309618091,(-67753164),12943194,4797213,26739774,3720429,569395953,34491599,99595218]⟩,⟨[fr249,fr1,fr250,fr16,fr17,fr4,fr5,fr31,fr21,fr100,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr219,fr220],[3,85139274,2421369,119880643,52090539,24722778,198099,124206189,26096053,547077912,305942659,781028469,541239377,(-104957454),12943194,4797213,26739774,174003798,7440858]⟩,⟨[fr249,fr1,fr15,fr250,fr54,fr17,fr35,fr4,fr5,fr19,fr31,fr20,fr21,fr177,fr169,fr178,fr179,fr221,fr222],[3,85139274,12943194,2421369,46298519,25610943,36092340,24722778,198099,7440858,97466415,17826516,33290512,56882845,124170537,125692950,223762769,45430590,4797213]⟩,⟨[fr249,fr1,fr15,fr250,fr54,fr17,fr35,fr4,fr5,fr19,fr31,fr20,fr21,fr177,fr169,fr178,fr179,fr104,fr223],[3,85139274,12943194,2421369,46298519,25610943,36092340,24722778,198099,7440858,97466415,17826516,49937824,56882845,124170537,125692950,223762769,4797213,45430590]⟩]
private theorem frk14:FQ.allOk 18 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr249,fr15,fr250,fr54,fr2,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr177,fr167,fr169,fr178,fr224,fr225,fr226],[42,181204716,33899166,391057388,2768146158,1364618052,2773386,104172012,1121629581,242900229,997324278,2250874640,302285248,855368472,(-945837006),627756264,(-1451421790),(-1191949836),67160982]⟩,⟨[fr249,fr15,fr250,fr54,fr2,fr39,fr5,fr6,fr7,fr31,fr20,fr145,fr21,fr177,fr167,fr169,fr178,fr227,fr226],[42,181204716,33899166,391057388,2768146158,1364618052,2773386,104172012,1121629581,242900229,997324278,1191949836,2510346594,302285248,855368472,(-945837006),627756264,(-1451421790),67160982]⟩,⟨[fr249,fr15,fr250,fr54,fr2,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr177,fr167,fr169,fr178,fr228,fr158,fr226],[42,181204716,33899166,391057388,2768146158,1364618052,2773386,104172012,1121629581,242900229,997324278,5153718220,302285248,855368472,(-945837006),627756264,259471954,1191949836,67160982]⟩,⟨[fr282,fr1,fr15,fr250,fr54,fr2,fr35,fr39,fr91,fr5,fr6,fr7,fr8,fr20,fr21,fr92,fr93,fr94,fr95],[5,138810945,21764685,4730065,681585770,297652452,51490807,121904301,163384206,100,12400455,162768040,99826798,171377001,224228381,373099621,7843095,131952795,222867808]⟩,⟨[fr282,fr1,fr15,fr250,fr54,fr2,fr17,fr35,fr39,fr91,fr5,fr6,fr7,fr20,fr21,fr92,fr87,fr93,fr95],[12,333146268,52235244,11352156,1635805848,841040568,173487928,393451400,355907664,455459436,240,29761092,390643296,331443364,363970425,642089724,79171677,18823428,724894764]⟩,⟨[fr285,fr1,fr54,fr2,fr39,fr91,fr5,fr6,fr31,fr27,fr21,fr97,fr100,fr105,fr118,fr255,fr110,fr108,fr111],[6,166573134,1273622068,634607840,57138038,106913924,120,14880546,195321648,106521750,402475335,804308038,455719144,(-31620200),26117622,5676078,270245785,9411714,302039485]⟩,⟨[fr285,fr1,fr54,fr2,fr18,fr39,fr91,fr5,fr6,fr31,fr27,fr21,fr97,fr105,fr115,fr113,fr257,fr114,fr111],[6,166573134,817902924,634607840,455719144,57138038,106913924,120,14880546,195321648,106521750,233640884,804308038,(-31620200),302039485,26117622,5676078,9411714,302039485]⟩,⟨[fr285,fr1,fr54,fr2,fr39,fr91,fr5,fr6,fr31,fr27,fr21,fr97,fr100,fr105,fr118,fr255,fr119,fr117,fr111],[6,166573134,1273622068,634607840,57138038,106913924,120,14880546,195321648,106521750,12571189,804308038,455719144,(-31620200),26117622,5676078,270245785,9411714,302039485]⟩,⟨[fr285,fr54,fr2,fr39,fr91,fr5,fr6,fr31,fr27,fr99,fr21,fr100,fr105,fr118,fr255,fr148,fr149,fr111,fr150],[6,1273622068,634607840,57138038,106913924,120,14880546,195321648,106521750,166573134,118938643,455719144,(-31620200),26117622,5676078,78132312,9411714,302039485,223187215]⟩,⟨[fr285,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr31,fr141,fr21,fr105,fr142,fr255,fr148,fr149,fr154,fr155,fr156],[12,989888802,920018286,114276076,213827848,240,29761092,216436773,174206523,645917046,176884368,(-63240400),562240894,11352156,156264624,18823428,52235244,105469296,(-333146268)]⟩,⟨[fr285,fr2,fr4,fr5,fr6,fr7,fr8,fr141,fr99,fr21,fr105,fr255,fr149,fr111,fr154,fr155,fr157,fr49,fr286],[2,78675578,16591962,40,4960182,65107216,106912626,272634308,55524378,454,(-81816016),1892026,3137238,649,8705874,17577567,(-26044104),329965530,106913924]⟩,⟨[fr285,fr54,fr17,fr39,fr91,fr5,fr6,fr55,fr31,fr141,fr99,fr21,fr260,fr255,fr149,fr154,fr155,fr157,fr287],[1,110797983,56614499,12158023,20454004,20,2480091,7765546,32553608,17753625,27762189,227,34945312,946013,1568619,4352937,8789108,(-13022052),112740986]⟩,⟨[fr285,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr99,fr21,fr105,fr255,fr149,fr154,fr155,fr157,fr77,fr79,fr289],[3,106911977,391483833,28569019,53456962,60,7440273,97660824,83286567,681,(-15810100),2838039,4705857,13058811,26367324,(-39066156),281120447,248582523,302039485]⟩,⟨[fr285,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr31,fr141,fr99,fr21,fr105,fr142,fr255,fr149,fr154,fr155,fr158],[12,989888802,920018286,114276076,213827848,240,29761092,216436773,174206523,645917046,176881644,312531972,(-63240400),562240894,11352156,18823428,52235244,105469296,156264624]⟩,⟨[fr282,fr1,fr250,fr54,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr92,fr167,fr168,fr169,fr170,fr13,fr171],[16,444195024,15136208,1445268172,598484510,1338876888,320,39681456,300446373,220411355,294983582,545832032,984646676,735806292,321317610,(-1030789874),204271114,69646992,25097904]⟩,⟨[fr282,fr1,fr15,fr250,fr2,fr39,fr5,fr6,fr7,fr167,fr169,fr179,fr172,fr173,fr290,fr58,fr49,fr79,fr291],[48,1332585072,208940976,45408624,3697807152,2167727088,960,119044368,1562573184,1282967088,(-1967259596),(-703719976),(-9781491),75293712,1325768264,545512031,2787304368,3977320368,641475756]⟩,⟨[fr282,fr1,fr15,fr250,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr169,fr179,fr172,fr173,fr58,fr49,fr79,fr292],[24,666292536,104470488,22704312,5687927576,3131870664,228552152,427655696,480,59522184,781286592,(-1208157940),(-800916272),270419285,37646856,649629823,2248963576,1988660184,1208157940]⟩,⟨[fr282,fr1,fr15,fr250,fr54,fr2,fr39,fr91,fr5,fr6,fr123,fr21,fr169,fr179,fr172,fr173,fr49,fr293,fr294],[2,55524378,8705874,1892026,272634308,140173428,59317944,75909906,40,4960182,165721682,1238087,(-120815794),(-107014954),17500949,3137238,26325906,65107216,120815794]⟩,⟨[fr282,fr1,fr15,fr250,fr2,fr18,fr4,fr5,fr6,fr7,fr27,fr100,fr169,fr179,fr172,fr173,fr58,fr78,fr295],[1,27762189,4352937,946013,257777516,28664313,8295981,20,2480091,32553608,82860841,53457611,(-9801293),47705731,(-10227002),1568619,43661735,53456962,63258255]⟩,⟨[fr282,fr1,fr15,fr250,fr54,fr2,fr18,fr39,fr91,fr5,fr6,fr7,fr20,fr92,fr169,fr172,fr173,fr74,fr300],[18,499719402,78352866,17028234,1470080272,2378408860,526670908,337135796,486463454,360,44641638,585964944,497165046,766408886,(-988979296),59145691,28235142,109505633,491814250]⟩,⟨[fr282,fr1,fr15,fr250,fr54,fr17,fr35,fr39,fr5,fr6,fr7,fr20,fr92,fr167,fr169,fr172,fr173,fr301,fr302],[24,666292536,104470488,22704312,2696984480,1118138120,261565060,2008315332,480,59522184,781286592,662886728,1476970014,1103709438,(-1546184811),279227258,37646856,373258763,108717652]⟩,⟨[fr282,fr1,fr15,fr250,fr54,fr2,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr92,fr167,fr169,fr172,fr173,fr127],[2,55524378,8705874,1892026,196724402,64263522,18579982,135227850,40,4960182,49605207,15502009,44905888,107014954,75909906,(-120815794),17500949,3137238,1238087]⟩,⟨[fr282,fr1,fr15,fr250,fr54,fr17,fr35,fr39,fr91,fr5,fr6,fr7,fr20,fr21,fr92,fr169,fr172,fr173,fr311],[6,166573134,26117622,5676078,817902924,86743964,196725700,177953832,227729718,120,14880546,195321648,165721682,3714261,321044862,(-362447382),52502847,9411714,420520284]⟩,⟨[fr282,fr1,fr54,fr2,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr92,fr167,fr169,fr174,fr13,fr262,fr114],[2,55524378,196724402,64263522,18579982,135227850,40,4960182,49605207,15502009,44905888,28844656,107014954,75909906,(-120815794),17500949,8705874,1892026,3137238]⟩,⟨[fr282,fr1,fr15,fr54,fr17,fr39,fr91,fr5,fr6,fr7,fr8,fr20,fr21,fr92,fr169,fr175,fr257,fr176,fr302],[4,111048756,17411748,78023856,843122440,212084840,245268764,80,9920364,130214432,1234491968,521978444,154639789,307478860,(-288356064),23320779,3784052,6274476,233622380]⟩,⟨[fr282,fr1,fr15,fr54,fr2,fr39,fr91,fr5,fr6,fr7,fr8,fr20,fr169,fr179,fr175,fr257,fr176,fr312,fr58],[14,388670646,60941118,2380889596,1264683660,320735720,436879454,280,34721274,455750512,526670908,562240894,(-798465614),(-654614790),134317879,13244182,21960666,236224720,143797721]⟩,⟨[fr282,fr1,fr15,fr54,fr2,fr17,fr39,fr5,fr6,fr7,fr31,fr20,fr92,fr167,fr169,fr175,fr257,fr176,fr74],[2,55524378,8705874,196724402,64263522,18579982,135227850,40,4960182,49605207,15502009,44905888,107014954,75909906,(-120815794),17500949,1892026,3137238,1392621]⟩,⟨[fr282,fr1,fr250,fr54,fr18,fr4,fr5,fr19,fr27,fr20,fr21,fr177,fr169,fr178,fr179,fr180,fr13,fr181,fr25],[81,2248737309,76627053,6208062707,1874552440,671974461,1620,54396135,953858301,1430985820,477343407,4046774452,11496189851,2276051851,12257255571,(-2402091792),352587897,127058139,146491236]⟩,⟨[fr282,fr1,fr250,fr17,fr18,fr4,fr5,fr31,fr21,fr169,fr179,fr180,fr13,fr181,fr37,fr182,fr194,fr183,fr313],[10,277621890,9460130,10717255488,10727704468,82959810,200,414304205,1390599230,5746750910,12166584990,(-2294056460),43529370,15686190,88768125,1915585800,1639378670,219178644,413556378]⟩,⟨[fr282,fr1,fr250,fr35,fr4,fr5,fr31,fr21,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr194,fr183,fr49,fr212],[14,388670646,13244182,460814956,116143734,280,580025887,16909158,165090362,655912942,1593780874,(-316784398),60941118,21960666,124275375,617380224,17360637,1692378486,169529782]⟩,⟨[fr282,fr1,fr250,fr54,fr35,fr4,fr5,fr31,fr169,fr179,fr180,fr13,fr181,fr37,fr194,fr271,fr58,fr49,fr314],[2,55524378,1892026,68740370,244397260,16591962,40,82860841,(-19602586),95411462,(-20454004),8705874,3137238,17753625,175655592,4960182,14118346,154309938,49139082]⟩,⟨[fr282,fr1,fr250,fr54,fr2,fr4,fr5,fr7,fr21,fr169,fr178,fr179,fr180,fr13,fr181,fr183,fr77,fr78,fr79],[2,55524378,1892026,272634308,87562972,16591962,40,65107216,2415594,46533174,159584390,227682982,(-45254914),8705874,3137238,2480091,(-308372030),21732264,165721682]⟩]
private theorem frk15:FQ.allOk 18 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr282,fr1,fr250,fr54,fr17,fr35,fr4,fr5,fr31,fr169,fr178,fr179,fr180,fr13,fr181,fr37,fr194,fr183,fr74],[2,55524378,1892026,97508364,45683114,65830708,16591962,40,82860841,46533174,72021418,227682982,(-45254914),8705874,3137238,17753625,87562972,2480091,2415594]⟩,⟨[fr282,fr1,fr250,fr54,fr2,fr4,fr5,fr31,fr21,fr177,fr272,fr179,fr180,fr13,fr181,fr37,fr204,fr49,fr184],[22,610768158,20812286,1736716920,724137788,182511582,440,911469251,418777930,287039868,444920726,2112306406,(-497804054),95764614,34509618,195289875,27281001,4175240850,588309594]⟩,⟨[fr282,fr1,fr250,fr54,fr2,fr35,fr4,fr5,fr31,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr204,fr49,fr74],[2,55524378,1892026,267244843,32571687,33259021,16591962,40,82860841,104593105,255719384,227682982,(-45254914),8705874,3137238,17753625,2480091,379567350,2415594]⟩,⟨[fr282,fr1,fr250,fr17,fr18,fr4,fr5,fr31,fr21,fr100,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr219,fr220],[2,55524378,1892026,34850766,118935576,16591962,40,82860841,18949534,245880720,203987886,520644706,359954502,(-70055824),8705874,3137238,17753625,116119862,4960182]⟩,⟨[fr282,fr1,fr250,fr54,fr17,fr4,fr5,fr31,fr21,fr100,fr177,fr169,fr179,fr180,fr13,fr181,fr37,fr219,fr220],[2,55524378,1892026,118935576,34850766,16591962,40,82860841,18949534,364816296,203987886,520644706,359954502,(-70055824),8705874,3137238,17753625,116119862,4960182]⟩,⟨[fr282,fr1,fr15,fr250,fr54,fr17,fr35,fr4,fr5,fr19,fr31,fr20,fr21,fr177,fr169,fr178,fr179,fr221,fr222],[1,27762189,4352937,946013,114856487,8259282,12116933,8295981,20,2480091,32553608,5917875,11787719,18980576,41387011,41831043,74160035,15187184,1568619]⟩,⟨[fr282,fr1,fr15,fr250,fr54,fr17,fr35,fr4,fr5,fr19,fr31,fr20,fr21,fr177,fr169,fr178,fr179,fr104,fr223],[1,27762189,4352937,946013,114856487,8259282,12116933,8295981,20,2480091,32553608,5917875,17563189,18980576,41387011,41831043,74160035,1568619,15187184]⟩,⟨[fr282,fr15,fr250,fr54,fr2,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr177,fr167,fr169,fr178,fr224,fr225,fr226],[21,91411677,19866273,2282749534,1381936866,684852567,420,52081911,562659633,120966135,499381797,1124429467,150376616,429534084,(-477786033),311779983,(-726609842),(-583005969),32940999]⟩,⟨[fr282,fr15,fr250,fr54,fr2,fr39,fr5,fr6,fr7,fr31,fr20,fr145,fr21,fr177,fr167,fr169,fr178,fr227,fr226],[21,91411677,19866273,2282749534,1381936866,684852567,420,52081911,562659633,120966135,499381797,583005969,1268033340,150376616,429534084,(-477786033),311779983,(-726609842),32940999]⟩,⟨[fr282,fr15,fr250,fr54,fr2,fr39,fr5,fr6,fr7,fr31,fr20,fr21,fr177,fr167,fr169,fr178,fr228,fr158,fr226],[21,91411677,19866273,2282749534,1381936866,684852567,420,52081911,562659633,120966135,499381797,2577649151,150376616,429534084,(-477786033),311779983,143603873,583005969,32940999]⟩]
private theorem frk16:FQ.allOk 18 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr252,fr1,fr54,fr2,fr35,fr39,fr91,fr5,fr6,fr8,fr31,fr20,fr21,fr92,fr105,fr13,fr253,fr107,fr108,fr109],[4,113519032,147496296,279994140,189095600,118918632,151882336,264132,9921144,86055396,129955220,52453820,84916053,212494740,140837344,17257592,3228492,60387355,6396284,60387355]⟩,⟨[fr252,fr1,fr54,fr2,fr35,fr39,fr91,fr5,fr6,fr8,fr31,fr20,fr21,fr92,fr105,fr112,fr113,fr256,fr114,fr109],[4,113519032,147496296,279994140,189095600,118918632,151882336,264132,9921144,86055396,129955220,52453820,113442646,212494740,140837344,60387355,17257592,3228492,6396284,60387355]⟩,⟨[fr252,fr1,fr54,fr2,fr35,fr39,fr91,fr5,fr6,fr8,fr31,fr20,fr21,fr92,fr105,fr116,fr113,fr258,fr117,fr109],[4,113519032,147496296,279994140,189095600,118918632,151882336,264132,9921144,86055396,129955220,52453820,107454055,212494740,140837344,60387355,17257592,3228492,6396284,60387355]⟩,⟨[fr252,fr54,fr2,fr35,fr39,fr91,fr5,fr6,fr7,fr8,fr20,fr141,fr145,fr21,fr260,fr106,fr261,fr146,fr147,fr109],[3,71022967,194155903,86382743,36374970,61097748,198099,7440858,97466415,4246184,71019769,39599255,85139274,262273962,44894153,12943194,2421369,196991223,4797213,39350628]⟩,⟨[fr284,fr1,fr54,fr2,fr17,fr35,fr39,fr91,fr5,fr6,fr7,fr20,fr21,fr92,fr105,fr253,fr106,fr107,fr108,fr109],[12,333146268,1635805848,841040568,173487928,393451400,355907664,455459436,240,29761092,390643296,331443364,261279597,642089724,420022776,11352156,52235244,128988447,18823428,181223691]⟩,⟨[fr284,fr1,fr54,fr2,fr17,fr35,fr39,fr91,fr5,fr6,fr7,fr20,fr21,fr92,fr105,fr112,fr113,fr256,fr114,fr109],[12,333146268,1635805848,841040568,173487928,393451400,355907664,455459436,240,29761092,390643296,331443364,346465974,642089724,420022776,181223691,52235244,11352156,18823428,181223691]⟩,⟨[fr284,fr1,fr54,fr2,fr17,fr35,fr39,fr91,fr5,fr6,fr7,fr20,fr21,fr92,fr105,fr106,fr116,fr258,fr117,fr109],[12,333146268,1635805848,841040568,173487928,393451400,355907664,455459436,240,29761092,390643296,331443364,327181863,642089724,420022776,52235244,128988447,11352156,18823428,181223691]⟩,⟨[fr284,fr54,fr2,fr35,fr39,fr91,fr5,fr6,fr7,fr8,fr20,fr141,fr145,fr21,fr260,fr106,fr261,fr146,fr147,fr109],[1,123250959,64860236,28952271,12158023,20454004,20,2480091,32553608,1053081,23615909,13066195,27762189,87761598,14887710,4352937,946013,65590232,1568619,13142045]⟩]
private theorem frk17:FQ.allOk 19 frc17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem freshF128_0_64 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨186878661,174679378,-164059230,38677442,96880393,-69617485,-9998628,0,31514509,32775786,2466274,37147963,-70269260,4741,4436303,0,1750803⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 0 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 un uk ezr kz t0 l0 y0
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av hmin ezr erz t0 y0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 1 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.cz h.limit h.pay.pole.1 un uv rb hmin ez ezr t0 y0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut hmin ezr erz hz.hw t0 y0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un hmin ezr erz t0 y0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz ut hmin erz az t0 y0 d0x0 d0x3
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw t0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases step53 k (35) with d3x0|d3x0
      ·rcases step53 p (479) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 5 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut hmin t0 y0 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 6 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit ut hmin ez t0 y0 d0x0 d0x3 d3x0 d4x0 d5x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 7 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.limit ut hmin t0 y0 d0x0 d0x3 d1x0 d3x0 d5x0
        ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
         ·rcases step53 k (34) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit re ut hmin t0 y0 d0x0 d0x3 d1x0 d7x0
          ·rcases splitMultiple53 hb0 (by omega) (1) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz re ut y0 d0x0 d1x0 d4x0 d5x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.hv.1 h.q.hv.2 hmin hz.hw d3x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 0 h.q.hv.1 ez erz t0 d3x0 d5x0 d6x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·rcases splitMultiple53 hb0 (by omega) (1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz re ut y0 d0x0 d0x3 d1x0 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit re ut hmin y0 d0x0 d0x3 d1x0 d2x0 d5x0
       ·rcases step53 k (40) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit re ut t0 y0 d0x0 d0x3 d1x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit re ut t0 y0 d0x0 d0x3 d1x0 d2x0 d5x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 13 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 rb hmin t0 y0 d0x3 d1x0 d1x1 d1x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 14 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv rb hmin ez ezr t0 y0 d0x3
  ·have tf:4*(k-r+w)≤ -H:=by clear * - t0 hmin;omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitMultiple53 hwke (by decide) (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.hv.1 ez kwz d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uk hmin kwz tf y0 d0x0 d1x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin kz kwz tf y0 d0x0 d0x5 ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hmin hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hmin hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hmin hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 16 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hmin ie gr her z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk lmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk lmu wax0 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hmin hg hk lmu wax0 wax3 d0x0 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 17 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax3 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (35) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hg hk lmu wax0 wax3 d0x0 d2x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 18 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax3 d3x0 d4x0
        ·rcases splitGap53 h.q.hp (by decide) (39) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hg hk lmu wax0 wax3 d0x0 d4x0 d5x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 19 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax3 d5x0 d6x0
          ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hg hk lmu wax0 wax3 d0x0 d6x0 d7x0
           ·rcases splitMultiple53 h.hd (by decide) (11) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 20 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax3 d7x0 d8x0
            ·rcases splitGap53 h.q.hp (by decide) (47) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hg hk lmu wax0 wax3 d0x0 d8x0 d9x0
             ·rcases splitMultiple53 h.hd (by decide) (12) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 21 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax3 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk lmu wax0 wax3 d0x0 d10x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 22 ζ h.q.hc h.q.hi h.q.hs h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut ue hmin hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hmin hk lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 10 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hmin hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hmin g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 11 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hmin hk rv g0x0 y d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 12 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hmin hk rv y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 13 ζ h.q.hi h.b0 h.so h.cz h.pay.pos re ut ue cm hmin hk rv y d0x0 d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 14 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 16 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 18 ζ h.q.hc h.q.hi h.bi h.cz h.pay.floor uv av hmin ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 19 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
      ·rcases splitMultiple53 hkpe (by decide) (27) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 20 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d2x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.he.2 wax0 d2x0 d3x0 d4x0
        ·rcases step53 p (454) with d5x0|d5x0
         ·rcases splitMultiple53 hgre (by decide) (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 21 ζ h.q.hc h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 22 ζ h.q.hc h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d4x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·rcases splitMultiple53 hgre (by decide) (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 24 ζ h.q.hc h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 25 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.he.2 h.q.ha hmin hg lm d0x1 d1x0 d2x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases splitMultiple53 hrp (by decide) (-25) with d4x0|d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d0x1 d4x0 d5x0
         ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 30 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 30 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor un ut av hmin lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 1 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 2 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
theorem freshF128_1_64 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨183910287,175669361,-164995791,40731832,95596691,-136327923,-12792565,0,28379758,99453849,2480286,32488805,-67651025,66033,4314398,807123,1599071⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 3 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz t0 l0 x0 y0
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor re hmin ez ezr erz az hz.hw t0 y0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut rb hmin ez ezr t0 y0 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut hmin erz t0 y0 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un hmin ezr erz t0 y0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 re ut ue hmin erz t0 y0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw t0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·rcases step53 w (-3) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr t0 y0 d0x3 d1x0 d2x0
     ·rcases step53 p (479) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 10 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut hmin ez t0 y0 d0x0 d0x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut hmin t0 y0 d0x0 d0x3 d2x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 3 h.q.he.1 h.q.hv.2 hmin t0 d0x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·rcases step53 k (34) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un hmin ez ezr t0 y0 d0x3 d5x0
        ·rcases splitMultiple53 hb0 (by omega) (1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ezr y0 d2x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut hmin ez ezr y0 d0x3 d2x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut ez ezr t0 y0 d0x3 d2x0 d4x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un hmin ez ezr erz t0 y0 d0x3
  ·have tf:4*(k-r+w)≤ -H:=by clear * - t0 hmin;omega
   rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.hv.1 ez kwz d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk hmin tf y0 d0x0 d1x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin tf y0 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 26 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin tf y0 d1x0 d1x5 ve d2x0 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hmin hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hmin hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hmin hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 17 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hmin ie gr her z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos un ut av hmin hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos un ut av hmin hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos un ut av hmin hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk lmu xmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 18 ζ h.q.hc h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hmin hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hmin hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hmin hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hmin g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 10 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hmin hk rv xmu g0x0 y d0x0 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 11 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hmin hk rv xmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 12 ζ h.q.hi h.b0 h.so h.cz h.pay.pos un ut ue cm hmin hk rv xmu y d0x0 d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 13 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 15 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 17 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz h.pay.floor uv av hmin ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
      ·rcases splitMultiple53 hkpe (by decide) (27) with d3x0|d3x0
       ·rcases step53 p (373) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 hmin high.eq g0x0 wax0 d0x1 d0x3 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 19 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.he.2 wax0 d2x0 d3x0 d4x0
        ·rcases step53 p (454) with d5x0|d5x0
         ·rcases splitMultiple53 hgre (by decide) (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 20 ζ h.q.hc h.q.hX h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 21 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d4x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·rcases splitMultiple53 hgre (by decide) (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 22 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz ut lm high.w2 g0x0 wax0 wax1 wax2 d0x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 23 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 24 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.he.2 h.q.ha hmin hg lm d0x1 d1x0 d2x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·rcases splitMultiple53 hgap (by decide) (21) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 26 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut hmin lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 h.q.he.2 high.eq g0x0 d2x0 d3x0 d4x0
       ·rcases splitMultiple53 hrp (by decide) (-25) with d4x0|d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d0x1 d4x0 d5x0
         ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 29 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 29 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
theorem freshF128_2_64 {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨183951573,175655592,-164982765,40908008,95409795,-136317204,-12548954,0,27762189,50,2480091,32553608,-67308317,20,4352937,946013,1568619⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz t0 l0 x0 y0
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor re hmin ez ezr erz az hz.hw t0 y0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut rb hmin ez ezr t0 y0 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 21 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut hmin erz t0 y0 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un hmin ezr erz t0 y0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 23 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 re ut ue hmin erz t0 y0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw t0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·rcases step53 w (-3) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr t0 y0 d0x3 d1x0 d2x0
     ·rcases step53 p (479) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 25 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut hmin ez t0 y0 d0x0 d0x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut hmin t0 y0 d0x0 d0x3 d2x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 3 h.q.he.1 h.q.hv.2 hmin t0 d0x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·rcases step53 k (34) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un hmin ez ezr t0 y0 d0x3 d5x0
        ·rcases splitMultiple53 hb0 (by omega) (1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ezr y0 d2x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut hmin ez ezr y0 d0x3 d2x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut ez ezr t0 y0 d0x3 d2x0 d4x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un hmin ez ezr erz t0 y0 d0x3
  ·have tf:4*(k-r+w)≤ -H:=by clear * - t0 hmin;omega
   rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.hv.1 ez kwz d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk hmin tf y0 d0x0 d1x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 29 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin tf y0 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hmin tf y0 d1x0 d1x5 ve d2x0 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hmin hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hmin hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hmin hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hmin gr her z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk hX lmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hmin hg ie hk lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hmin hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg hk lmu wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hmin hg ie hk lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 un ue hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos re ut ue hmin hs g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 7 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hmin hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hmin ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hmin g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hmin hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 10 ζ h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue cm hmin hk xmu y d0x0 d1x0 d1x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 11 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos re ut ue cm hmin hs xmu y d1x0 d1x1 d2x0 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 cm hmin hk xmu y d1x0 d1x1 d2x0 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hmin hk rv xmu y d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la hw high.eq wax0 wax1 wax2
   ·rcases splitMultiple53 hgre (by decide) (-44) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitMultiple53 hkpe (by decide) (18) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hmin high.eq g0x0 wax0 wax1 d2x0 d3x1 d3x2
      ·rcases splitMultiple53 hgre (by decide) (-46) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 uv ie high.eq g0x0 wax0 wax1 d1x0 d2x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.he.2 hmin hg high.eq wax0 d2x1 d2x3 d3x0
     ·rcases splitMultiple53 hgap (by decide) (7) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 d1x0 d2x0
      ·rcases splitMultiple53 hkpe (by decide) (21) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d2x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 h.q.he.2 wax0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d4x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 1 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hmin hg la high.eq wax0 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg high.eq wax0 wax1 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 23 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitMultiple53 hkpe (by decide) (21) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hmin hg high.eq wax0 wax1 wax2 d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 d1x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av hmin lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases step53 p (373) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 28 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitMultiple53 hgre (by decide) (1) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 29 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut hmin lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 30 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d3x1 d3x5
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.he.2 h.q.ha hmin hg lm d0x1 d1x0 d2x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·rcases splitMultiple53 hgap (by decide) (21) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut hmin lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 h.q.he.2 high.eq g0x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 3 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor ut av hmin lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hmin lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
