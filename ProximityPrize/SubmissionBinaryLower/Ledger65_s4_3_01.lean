import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 100004 (.v 1))) (.mul (-93671) (.v 2))) (.mul 27958 (.v 3))) (.mul 49621 (.sub (.v 4) (.v 5)))) (.mul (-22425) (.v 6))) (.mul (-23227) (.sub (.v 7) (.v 5)))) (.mul 6157 (.v 8))) (.mul 1811 (.v 9))) (.mul 20493 (.v 10))) (.mul 4 (.v 11))) (.mul 2563 (.v 12))) (.mul 442 (.v 13))) (.mul 1525 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr8:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr15:FQ.R:=.le (.k 16) (.v 11)
private noncomputable def fr16:FQ.R:=.le (.mul 0 (.k 16)) (.v 14)





private noncomputable def fr22:FQ.R:=.le (.neg (.k 16)) (.v 12)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr24:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr26:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr27:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr28:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def fr30:FQ.R:=.le (.mul (-4) (.k 16)) (.v 13)
private noncomputable def fr31:FQ.R:=.le (.mul (-3) (.k 16)) (.v 14)
private noncomputable def fr32:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr33:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr34:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr35:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr36:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr38:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr40:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr43:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr45:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr46:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr47:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr48:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr49:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr50:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr51:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr52:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr54:FQ.R:=.le (.v 3) (.k 3)
private noncomputable def fr55:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr56:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr57:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr58:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr59:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr60:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr61:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr62:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr63:FQ.R:=.le (.v 7) (.k 0)

private noncomputable def fr65:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def fr66:FQ.R:=.le (.mul (-8) (.k 16)) (.v 13)
private noncomputable def fr67:FQ.R:=.le (.mul (-6) (.k 16)) (.v 14)

private noncomputable def fr69:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr70:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr71:FQ.R:=.le (.mul (-12) (.k 16)) (.v 13)

private noncomputable def fr73:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr74:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr76:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def fr77:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr78:FQ.R:=.le (.mul (-2) (.k 16)) (.v 14)
private noncomputable def fr79:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 16))
private noncomputable def fr80:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr81:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 100004 (.v 1))) (.mul (-93671) (.v 2))) (.mul 27958 (.v 3))) (.mul 49621 (.sub (.v 4) (.v 5)))) (.mul (-22425) (.v 6))) (.mul (-23227) (.sub (.v 7) (.v 5)))) (.mul 6157 (.v 8))) (.mul 4 (.v 6))) (.mul 1811 (.v 9))) (.mul 20493 (.v 10))) (.mul (-23379) (.v 15))) (.mul 4 (.v 11))) (.mul 2563 (.v 12))) (.mul 442 (.v 13))) (.mul 1525 (.v 14))) (.k 0)
private noncomputable def fr82:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr83:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr84:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr85:FQ.R:=.le (.sub (.v 15) (.k 16)) (.v 8)
private noncomputable def fr86:FQ.R:=.le (.k 16) (.v 15)
private noncomputable def fr87:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr88:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr89:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 100004 (.v 1))) (.mul (-93671) (.v 2))) (.mul 27958 (.v 3))) (.mul 49621 (.sub (.v 4) (.v 5)))) (.mul (-22425) (.v 6))) (.mul (-23227) (.sub (.v 7) (.v 5)))) (.mul 6157 (.v 8))) (.mul 4 (.v 6))) (.mul 1811 (.v 9))) (.mul 20493 (.v 10))) (.mul (-23379) (.v 16))) (.mul 4 (.v 11))) (.mul 2563 (.v 12))) (.mul 442 (.v 13))) (.mul 1525 (.v 14))) (.k 0)
private noncomputable def fr90:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr91:FQ.R:=.le (.sub (.v 16) (.k 16)) (.v 8)
private noncomputable def fr92:FQ.R:=.le (.k 16) (.v 16)
private noncomputable def fr93:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr94:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr95:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr96:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr97:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)

private noncomputable def fr99:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def fr100:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def fr101:FQ.R:=.le (.mul 2 (.k 16)) (.v 15)
private noncomputable def fr102:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr103:FQ.R:=.eq (.v 15) (.mul 3 (.k 16))
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr105:FQ.R:=.le (.mul 4 (.k 16)) (.v 15)
private noncomputable def fr106:FQ.R:=.le (.mul 4 (.k 16)) (.v 8)
private noncomputable def fr107:FQ.R:=.le (.mul 4 (.k 16)) (.v 16)

private noncomputable def fr109:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 13)
private noncomputable def fr110:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def fr112:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr113:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr114:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr116:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr117:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr118:FQ.R:=.le (.mul (-5) (.k 16)) (.v 13)
private noncomputable def fr119:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr120:FQ.R:=.le (.v 17) (.k 16)
private noncomputable def fr121:FQ.R:=.le (.mul (-4) (.k 16)) (.v 14)
private noncomputable def fr122:FQ.R:=.le (.mul 2 (.k 16)) (.v 12)
private noncomputable def fr123:FQ.R:=.le (.mul 4 (.k 16)) (.v 12)
private noncomputable def fr124:FQ.R:=.le (.mul 6 (.k 16)) (.v 14)
private noncomputable def fr125:FQ.R:=.le (.v 16) (.k 16)
private noncomputable def fr126:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr127:FQ.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def fr128:FQ.R:=.le (.v 17) (.mul 2 (.k 16))
private noncomputable def fr129:FQ.R:=.le (.v 16) (.mul 2 (.k 16))
private noncomputable def fr130:FQ.R:=.le (.mul 9 (.k 16)) (.v 13)
private noncomputable def fr131:FQ.R:=.le (.v 17) (.mul 3 (.k 16))
private noncomputable def fr132:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 12)

private noncomputable def fr134:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr135:FQ.R:=.le (.v 16) (.mul 3 (.k 16))
private noncomputable def fr136:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr137:FQ.R:=.eq (.v 16) (.k 16)
private noncomputable def fr138:FQ.R:=.le (.sub (.v 18) (.k 16)) (.v 12)
private noncomputable def fr139:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr140:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr141:FQ.R:=.eq (.v 15) (.k 16)
private noncomputable def fr142:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr143:FQ.R:=.le (.mul 2 (.k 16)) (.v 16)
private noncomputable def fr144:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr145:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 18))) (.v 13)
private noncomputable def fr146:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr147:FQ.R:=.le (.sub (.v 16) (.k 16)) (.v 12)
private noncomputable def fr148:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr149:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def fr150:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr151:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr152:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def fr153:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr154:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr155:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def fr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 16))


private noncomputable def fr159:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr160:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr161:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr162:FQ.R:=.le (.mul (-9) (.k 16)) (.v 13)




private noncomputable def fr167:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr168:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr169:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr170:FQ.R:=.le (.k 16) (.v 8)
private noncomputable def fr171:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr172:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 16))
private noncomputable def fr173:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 6))
private noncomputable def fr174:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr175:FQ.R:=.le (.v 4) (.k 14)
private noncomputable def fr176:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def fr178:FQ.R:=.le (.mul (-6) (.k 16)) (.v 13)
private noncomputable def fr179:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 4)
private noncomputable def fr180:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def fr181:FQ.R:=.le (.mul (-3) (.k 16)) (.v 13)
private noncomputable def fr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def fr183:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def fr184:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def fr185:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def fr186:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 5))
private noncomputable def fr187:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def fr188:FQ.R:=.le (.mul 0 (.k 16)) (.v 13)
private noncomputable def fr189:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def fr190:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr191:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr192:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def fr193:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fr194:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr195:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr196:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def fr197:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr198:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr199:FQ.R:=.le (.k 16) (.v 5)
private noncomputable def fr200:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr201:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 4))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr203:FQ.R:=.le (.k 16) (.v 4)
private noncomputable def fr204:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr206:FQ.R:=.le (.mul 2 (.add (.k 4) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr207:FQ.R:=.le (.v 0) (.k 10)
private noncomputable def fr208:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 0)
private noncomputable def fr209:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr210:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 5))
private noncomputable def fr211:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr212:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr213:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr214:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr215:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def fr216:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr217:FQ.R:=.le (.v 3) (.k 13)
private noncomputable def fr218:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def fr219:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr220:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr221:FQ.R:=.le (.v 5) (.sub (.add (.mul 2 (.v 3)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr222:FQ.R:=.eq (.v 7) (.k 16)
private noncomputable def fr223:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def fr224:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr225:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 5))
private noncomputable def fr226:FQ.R:=.le (.v 2) (.k 13)
private noncomputable def fr227:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr228:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def fr229:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr230:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr231:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 100004 (.v 1))) (.mul (-93671) (.v 2))) (.mul 27958 (.v 3))) (.mul 49621 (.sub (.v 4) (.v 5)))) (.mul (-22425) (.v 6))) (.mul (-23227) (.sub (.v 7) (.v 5)))) (.mul 6157 (.v 8))) (.mul 4 (.v 6))) (.mul 1811 (.v 9))) (.mul 20493 (.v 10))) (.mul (-23379) (.v 17))) (.mul 4 (.v 11))) (.mul 2563 (.v 12))) (.mul 442 (.v 13))) (.mul 1525 (.v 14))) (.k 0)
private noncomputable def fr232:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 15)) (.v 4))
private noncomputable def fr233:FQ.R:=.eq (.v 17) (.k 16)
private noncomputable def fr234:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr235:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 1))
private noncomputable def fr236:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr237:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr238:FQ.R:=.eq (.v 6) (.k 16)
private noncomputable def fr239:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr240:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr241:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr242:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr243:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr244:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr245:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr246:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr247:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr248:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr249:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr250:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))

private noncomputable def fr252:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr253:FQ.R:=.eq (.v 16) (.mul 2 (.k 16))
private noncomputable def fr254:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr255:FQ.R:=.eq (.v 16) (.mul 3 (.k 16))
private noncomputable def fr256:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr257:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 16))
private noncomputable def fr258:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 16))
private noncomputable def fr259:FQ.R:=.le (.mul 17 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr52,fr53],[1,1]⟩,⟨[fr99,fr100],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr208,fr209,fr210],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr229,fr209,fr230,fr190],[3,1,1,2]⟩]
private theorem frk4:FQ.allOk 3 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr202,fr203,fr204,fr205,fr206,fr207],[2,2,(-1),1,1,4]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr197,fr83,fr198,fr25,fr199,fr200,fr201],[5,3,3,3,4,1,6]⟩,⟨[fr197,fr2,fr244,fr245,fr246,fr247],[2,1,1,(-3),1,1]⟩,⟨[fr248,fr244,fr245,fr246,fr249],[1,1,(-5),1,1]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr236,fr237,fr238,fr223,fr209,fr224,fr239,fr226],[18,4,16,(-5),10,10,4,20]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr39,fr24,fr23,fr83,fr151,fr152,fr153,fr154,fr155],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr39,fr24,fr23,fr83,fr151,fr152,fr153,fr154,fr156],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr39,fr24,fr23,fr83,fr151,fr152,fr154,fr182,fr183],[56,24,4,8,8,8,(-4),(-1),20]⟩,⟨[fr219,fr220,fr221,fr222,fr223,fr224,fr225,fr52,fr226],[13,39,1,26,(-10),4,1,32,40]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr167,fr39,fr24,fr168,fr83,fr169,fr170,fr171,fr172,fr173],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr39,fr168,fr83,fr169,fr170,fr174,fr171,fr172,fr175,fr176],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr167,fr39,fr168,fr83,fr170,fr184,fr171,fr185,fr186,fr52],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem frk9:FQ.allOk 9 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[14,86198,600745,27155,56,25354,286902,211913,82721,102037,553660,270868,35882,6188,21350]⟩,⟨[fr0,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr15,fr16],[14,86198,600745,27155,25354,286902,211913,82721,102037,553660,270868,35882,6188,56,21350]⟩,⟨[fr0,fr1,fr22,fr25,fr4,fr5,fr6,fr40,fr26,fr28,fr29,fr30,fr31,fr47,fr54],[4,24628,10252,105576,16,7244,29184,52788,89700,310316,(-76777),1768,6100,195284,195276]⟩,⟨[fr0,fr1,fr22,fr23,fr2,fr5,fr6,fr35,fr9,fr26,fr28,fr29,fr30,fr15,fr16],[2,12314,5126,48821,97638,3622,40986,52788,52788,40883,61487,(-13979),884,8,3050]⟩,⟨[fr0,fr1,fr22,fr73,fr2,fr4,fr5,fr6,fr40,fr74,fr10,fr75,fr76,fr77,fr78],[4,24628,10252,89700,89700,16,7244,37883,44089,17398,187342,105576,44317,1768,6100]⟩,⟨[fr0,fr1,fr22,fr73,fr2,fr5,fr6,fr40,fr74,fr10,fr75,fr76,fr77,fr15,fr16],[4,24628,10252,89700,89700,7244,37883,44089,17398,187342,105576,44317,1768,16,6100]⟩,⟨[fr0,fr1,fr22,fr73,fr2,fr4,fr5,fr6,fr40,fr74,fr10,fr75,fr77,fr79,fr80],[4,24628,10252,89700,89700,16,7244,37883,44089,17398,187342,105576,1768,38217,6100]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr22,fr23,fr24,fr25,fr4,fr5,fr9,fr26,fr27,fr28,fr29,fr30,fr31,fr32],[2,12314,5126,40715,38982,15009,8,1345,15009,59171,11385,157049,(-36749),884,3050,2277]⟩,⟨[fr0,fr1,fr22,fr23,fr4,fr33,fr6,fr34,fr35,fr36,fr37,fr9,fr29,fr30,fr31,fr38],[4,24628,10252,117604,16,284424,81972,7244,160136,83536,108972,91088,(-115363),1768,6100,291668]⟩,⟨[fr0,fr1,fr22,fr23,fr2,fr39,fr4,fr33,fr5,fr6,fr40,fr26,fr29,fr30,fr31,fr41],[20,123140,51260,1433005,26196,1493680,80,131970,9826,145920,263940,1815520,(-271760),8840,30500,13197]⟩,⟨[fr0,fr1,fr22,fr23,fr2,fr25,fr4,fr33,fr6,fr35,fr9,fr26,fr29,fr30,fr31,fr42],[2,12314,5126,57876,3466,25267,8,54330,40986,2254,27521,66150,(-32089),884,3050,1811]⟩,⟨[fr0,fr1,fr22,fr23,fr39,fr24,fr4,fr5,fr6,fr40,fr26,fr29,fr30,fr31,fr43,fr44],[70,430990,179410,3860780,4159616,383406,280,21194,510720,923790,5166590,(-1017145),30940,106750,791820,52788]⟩,⟨[fr0,fr1,fr22,fr23,fr2,fr4,fr6,fr7,fr40,fr26,fr30,fr31,fr46,fr47,fr55,fr56],[54,332478,138402,698909,1186784,216,393984,447336,712638,1290478,23868,82350,5433,2477278,28976,2886092]⟩,⟨[fr0,fr1,fr22,fr2,fr4,fr6,fr34,fr29,fr30,fr31,fr46,fr57,fr58,fr59,fr60,fr61],[84,517188,215292,5142832,336,1721412,6290,(-1328868),37128,128100,72917,7868364,5827070,2217096,1512825,12400316]⟩,⟨[fr0,fr1,fr22,fr4,fr33,fr5,fr6,fr7,fr40,fr26,fr28,fr29,fr30,fr31,fr62,fr47],[24,147768,61512,96,1139110,10918,175104,307996,316728,148839,428681,(-330478),10608,36600,16273,1950426]⟩,⟨[fr0,fr1,fr22,fr2,fr4,fr6,fr29,fr30,fr31,fr62,fr57,fr58,fr59,fr60,fr61,fr63],[2,12314,5126,123946,8,40986,(-32089),884,3050,1811,187342,126770,52788,35795,300038,29930]⟩,⟨[fr0,fr1,fr22,fr23,fr4,fr5,fr6,fr34,fr35,fr9,fr26,fr27,fr28,fr65,fr66,fr67],[86,529502,220418,2196941,344,58108,1762398,97638,1879332,2074608,1953245,97638,3425045,(-796373),38012,131150]⟩,⟨[fr0,fr1,fr22,fr24,fr4,fr34,fr40,fr69,fr37,fr9,fr26,fr27,fr28,fr70,fr71,fr67],[42,258594,107646,2312797,168,30960,499890,15034,200395,144588,565907,30960,2795503,505819,18564,64050]⟩,⟨[fr81,fr22,fr73,fr2,fr24,fr82,fr83,fr84,fr4,fr5,fr6,fr40,fr85,fr86,fr87,fr80,fr88],[1,2563,22421,56981,46379,15716,11823,11823,4,1811,7296,13197,6157,59212,442,1525,38217]⟩,⟨[fr81,fr22,fr73,fr2,fr83,fr84,fr4,fr5,fr6,fr40,fr85,fr95,fr96,fr97,fr93,fr87,fr67],[3,7689,64835,222730,51185,51185,12,5433,21888,39591,18471,76273,51666,78701,646,1326,4575]⟩,⟨[fr81,fr22,fr73,fr2,fr83,fr84,fr4,fr5,fr6,fr40,fr85,fr95,fr96,fr97,fr29,fr71,fr67],[3,7689,64835,222730,51185,51185,12,5433,21888,39591,18471,76273,51666,78701,4624,1326,4575]⟩,⟨[fr81,fr22,fr73,fr2,fr24,fr83,fr84,fr4,fr5,fr6,fr40,fr96,fr29,fr71,fr101,fr102,fr67],[3,7689,67263,222730,76273,51185,51185,12,5433,21888,39591,130367,4624,1326,78701,(-18471),4575]⟩,⟨[fr81,fr22,fr73,fr2,fr24,fr83,fr84,fr4,fr5,fr6,fr40,fr96,fr29,fr71,fr103,fr104,fr67],[3,7689,67263,222730,76273,51185,51185,12,5433,21888,39591,130367,4624,1326,(-72544),6157,4575]⟩,⟨[fr81,fr22,fr73,fr2,fr83,fr84,fr4,fr5,fr6,fr40,fr95,fr29,fr71,fr105,fr106,fr88,fr67],[3,7689,143536,92363,51185,51185,12,5433,21888,39591,76273,4624,1326,190597,18471,130367,4575]⟩,⟨[fr81,fr73,fr2,fr83,fr84,fr4,fr5,fr6,fr40,fr85,fr95,fr96,fr97,fr109,fr65,fr12,fr67],[3,64835,222730,51185,51185,12,5433,21888,39591,18471,76273,51666,78701,1326,646,7689,4575]⟩,⟨[fr81,fr22,fr73,fr2,fr4,fr5,fr6,fr40,fr85,fr95,fr96,fr97,fr110,fr109,fr70,fr67],[2,5126,213840,387350,8,3622,14592,26394,12314,187342,34444,18344,102370,884,16631,3050]⟩,⟨[fr81,fr1,fr2,fr83,fr84,fr4,fr5,fr6,fr7,fr40,fr8,fr117,fr136,fr141,fr123,fr130,fr124],[6,36942,242979,102370,102370,24,10866,93711,134526,29247,49935,36992,76273,140274,15378,2652,9150]⟩,⟨[fr81,fr1,fr22,fr39,fr83,fr84,fr4,fr5,fr35,fr40,fr95,fr141,fr187,fr188,fr16,fr191,fr192],[8,49256,20504,1361956,415908,415908,32,14488,116736,163944,447692,187032,(-57523),3536,12200,627060,838244]⟩,⟨[fr81,fr1,fr22,fr23,fr2,fr4,fr5,fr6,fr40,fr141,fr187,fr188,fr16,fr191,fr47,fr193],[4,24628,10252,15892,400016,16,7244,29184,52788,93516,23227,1768,6100,105576,374684,204740]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr0,fr1,fr22,fr2,fr25,fr4,fr6,fr7,fr40,fr45,fr29,fr30,fr31,fr46,fr47,fr48,fr49],[12,73884,30756,646181,1613763,48,87552,211625,158364,866135,(-198824),5304,18300,10866,1124052,3145,866135]⟩,⟨[fr0,fr1,fr22,fr4,fr33,fr5,fr6,fr50,fr40,fr26,fr29,fr30,fr31,fr46,fr47,fr48,fr51],[2746,16907122,7037998,10984,115328545,2089156,20034816,21794257,36238962,54343970,(-33663327),1213732,4187650,1441925,148532626,25455,21794257]⟩,⟨[fr89,fr22,fr73,fr2,fr39,fr90,fr83,fr84,fr4,fr5,fr6,fr40,fr91,fr92,fr93,fr87,fr80,fr94],[10,25630,224210,227456,93402,260734,257528,257528,40,18110,72960,131970,61570,349248,30359,4420,15250,260734]⟩,⟨[fr89,fr22,fr73,fr2,fr39,fr90,fr83,fr84,fr4,fr5,fr6,fr40,fr29,fr71,fr107,fr106,fr94,fr67],[10,25630,224210,227456,93402,260734,257528,257528,40,18110,72960,131970,58869,4420,287678,61570,260734,15250]⟩,⟨[fr89,fr22,fr73,fr2,fr4,fr6,fr34,fr35,fr36,fr112,fr91,fr113,fr97,fr110,fr114,fr30,fr67],[2,5126,37364,87726,8,40986,3622,141798,183720,3622,12314,34444,3856,145834,21223,884,3050]⟩,⟨[fr89,fr22,fr73,fr2,fr4,fr6,fr34,fr40,fr112,fr91,fr95,fr113,fr97,fr110,fr116,fr71,fr67],[2,5126,221084,271446,8,20025,3622,20961,3622,12314,183720,34444,3856,145834,21223,884,3050]⟩,⟨[fr81,fr1,fr73,fr2,fr24,fr83,fr84,fr4,fr5,fr6,fr40,fr86,fr117,fr12,fr125,fr118,fr126,fr121],[6,36942,134526,184726,152546,102370,102370,24,10866,43776,79182,381194,36992,15378,130367,2652,130367,9150]⟩,⟨[fr81,fr1,fr73,fr2,fr24,fr83,fr84,fr4,fr5,fr6,fr40,fr86,fr117,fr12,fr118,fr126,fr125,fr121],[6,36942,134526,184726,152546,102370,102370,24,10866,43776,79182,381194,36992,15378,2652,130367,130367,9150]⟩,⟨[fr81,fr1,fr73,fr2,fr24,fr83,fr84,fr4,fr5,fr6,fr40,fr86,fr117,fr129,fr122,fr127,fr126,fr16],[6,36942,134526,184726,152546,102370,102370,24,10866,43776,79182,381194,36992,130367,15378,2652,130367,9150]⟩,⟨[fr81,fr1,fr73,fr2,fr24,fr83,fr84,fr4,fr5,fr6,fr40,fr86,fr117,fr122,fr127,fr126,fr129,fr16],[6,36942,134526,184726,152546,102370,102370,24,10866,43776,79182,381194,36992,15378,2652,130367,130367,9150]⟩,⟨[fr81,fr1,fr73,fr2,fr24,fr83,fr84,fr4,fr5,fr6,fr40,fr86,fr117,fr122,fr130,fr126,fr135,fr16],[6,36942,134526,184726,152546,102370,102370,24,10866,43776,79182,381194,36992,15378,2652,130367,130367,9150]⟩,⟨[fr89,fr1,fr39,fr83,fr84,fr4,fr5,fr6,fr40,fr112,fr92,fr159,fr160,fr161,fr65,fr12,fr162,fr67],[4,24628,53918,193128,13760,16,7244,51423,30549,14826,115504,89684,1082,(-104510),23764,10252,1768,6100]⟩,⟨[fr89,fr1,fr22,fr73,fr2,fr83,fr84,fr4,fr5,fr6,fr40,fr92,fr159,fr161,fr177,fr178,fr121,fr179],[8,49256,20504,26822,85460,339888,34796,32,14488,58368,105576,118060,152546,(-152546),37755,3536,12200,93402]⟩,⟨[fr89,fr1,fr2,fr39,fr83,fr84,fr4,fr5,fr6,fr40,fr112,fr92,fr159,fr161,fr180,fr12,fr181,fr78],[10,61570,3246,129926,481738,33318,40,18110,127746,77184,36524,287678,224210,(-260734),58869,25630,4420,15250]⟩,⟨[fr89,fr1,fr22,fr73,fr24,fr90,fr4,fr5,fr35,fr40,fr92,fr161,fr187,fr188,fr16,fr189,fr190],[1,6157,2563,22421,93671,13197,4,1811,14592,20493,3015,(-13197),9106,442,1525,64382,193675]⟩,⟨[fr89,fr1,fr22,fr2,fr4,fr5,fr6,fr95,fr161,fr137,fr187,fr188,fr16,fr191,fr57,fr58,fr59],[2,12314,5126,412694,8,3622,40986,212686,102370,251498,(-13979),884,3050,257528,(-25344),102370,52788]⟩,⟨[fr89,fr1,fr23,fr4,fr5,fr112,fr95,fr194,fr161,fr195,fr137,fr196,fr12,fr30,fr31,fr47,fr32],[6,36942,14425,24,4035,30018,112809,227605,686952,30018,603758,(-110247),15378,2652,9150,299127,6831]⟩,⟨[fr89,fr1,fr2,fr4,fr6,fr40,fr161,fr137,fr196,fr12,fr30,fr31,fr47,fr211,fr212,fr213,fr191],[2,12314,123946,8,14592,26394,96460,239678,(-32089),5126,884,3050,187342,78350,1811,28274,94918]⟩,⟨[fr89,fr1,fr4,fr5,fr6,fr40,fr161,fr137,fr196,fr12,fr30,fr31,fr47,fr214,fr215,fr216,fr217],[4,24628,16,7244,29184,52788,200008,493532,(-76777),10252,1768,6100,174676,200008,305584,310332,195276]⟩,⟨[fr89,fr1,fr73,fr2,fr4,fr6,fr40,fr161,fr137,fr196,fr12,fr30,fr31,fr47,fr212,fr215,fr218],[2,12314,44842,123946,8,14592,26394,18110,82978,7086,5126,884,3050,187342,1811,16568,156700]⟩,⟨[fr89,fr1,fr73,fr2,fr4,fr6,fr40,fr161,fr137,fr196,fr12,fr30,fr31,fr47,fr227,fr228,fr218],[2,12314,136934,196386,8,14592,26394,(-18110),10538,25196,5126,884,3050,223562,1811,19652,229140]⟩,⟨[fr89,fr1,fr23,fr39,fr4,fr6,fr40,fr95,fr194,fr161,fr137,fr196,fr12,fr30,fr31,fr242,fr243],[2,12314,17408,23428,8,14592,26394,210770,111572,336258,272986,(-50199),5126,884,3050,16568,3622]⟩]
private theorem frk12:FQ.allOk 17 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr89,fr1,fr73,fr2,fr4,fr6,fr161,fr195,fr137,fr196,fr12,fr30,fr31,fr57,fr58,fr59,fr212],[6,36942,134526,41870,24,122958,194462,329968,529198,(-96267),15378,2652,9150,(-757846),140132,158364,5433]⟩,⟨[fr89,fr1,fr22,fr4,fr5,fr34,fr112,fr95,fr194,fr161,fr195,fr137,fr116,fr66,fr67,fr47,fr32],[44,270908,112772,176,26705,2885,220132,948436,1681605,5078038,214362,4458332,814248,19448,67100,2095508,50094]⟩,⟨[fr89,fr1,fr22,fr73,fr39,fr4,fr6,fr40,fr161,fr195,fr137,fr116,fr66,fr67,fr211,fr214,fr212],[6,36942,15378,1655,288319,24,43776,79182,194462,189836,529198,96267,2652,9150,49131,91001,5433]⟩,⟨[fr89,fr1,fr22,fr73,fr4,fr6,fr40,fr194,fr161,fr250,fr137,fr116,fr66,fr67,fr47,fr234,fr227],[6,36942,15378,250447,24,43776,79182,130880,338310,58956,529198,96267,2652,9150,719817,49131,5433]⟩,⟨[fr89,fr1,fr22,fr23,fr39,fr4,fr6,fr40,fr95,fr194,fr161,fr137,fr116,fr66,fr67,fr242,fr243],[2,12314,5126,17408,23428,8,14592,26394,210770,111572,336258,272986,50199,884,3050,16568,3622]⟩,⟨[fr89,fr1,fr22,fr73,fr24,fr4,fr6,fr34,fr161,fr195,fr137,fr116,fr66,fr67,fr57,fr58,fr59],[6,36942,15378,123660,66790,24,122958,10866,107534,329968,355342,63669,2652,9150,(-824636),96668,158364]⟩,⟨[fr89,fr1,fr22,fr73,fr24,fr4,fr6,fr34,fr40,fr112,fr194,fr161,fr195,fr137,fr71,fr252,fr67],[6,36942,15378,2332,188118,24,80766,10866,42192,24660,121328,350190,87312,355342,2652,63669,9150]⟩,⟨[fr89,fr22,fr2,fr90,fr83,fr4,fr5,fr6,fr40,fr194,fr159,fr161,fr195,fr253,fr254,fr181,fr78,fr47],[1,2563,16023,4838,27958,4,1811,7296,13197,8442,13979,6509,2739,(-3528),(-6157),442,1525,26799]⟩,⟨[fr89,fr22,fr73,fr2,fr83,fr84,fr4,fr5,fr6,fr161,fr195,fr253,fr254,fr181,fr78,fr57,fr58,fr59],[1,2563,22421,38444,13979,13979,4,1811,20493,(-10375),19623,(-3528),(-6157),442,1525,(-40737),(-10375),26394]⟩,⟨[fr89,fr22,fr23,fr39,fr90,fr83,fr4,fr5,fr6,fr40,fr95,fr159,fr161,fr255,fr256,fr181,fr78,fr257],[30,76890,9738,370422,9618,1545168,120,54330,218880,395910,90216,772584,(-782202),(-986174),61570,13260,45750,176607]⟩,⟨[fr89,fr2,fr90,fr83,fr4,fr5,fr6,fr40,fr194,fr159,fr195,fr255,fr256,fr181,fr78,fr47,fr258,fr12],[60,805164,212172,1911804,240,108660,437760,791820,389358,955902,203394,(-400972),123140,26520,91500,983076,58581,153780]⟩,⟨[fr89,fr22,fr2,fr90,fr4,fr5,fr6,fr34,fr40,fr194,fr161,fr255,fr256,fr181,fr78,fr47,fr259],[78,199914,2069790,1012080,312,123972,569088,17286,1029366,1731552,4199862,2976914,160082,34476,118950,7306338,579753]⟩,⟨[fr89,fr22,fr73,fr2,fr83,fr84,fr4,fr5,fr6,fr161,fr255,fr256,fr181,fr78,fr57,fr58,fr59,fr257],[30,76890,672630,682368,772584,772584,120,54330,614790,(-782202),(-986174),61570,13260,45750,(-280206),(-782202),791820,176607]⟩,⟨[fr89,fr73,fr2,fr4,fr5,fr6,fr161,fr195,fr255,fr256,fr181,fr78,fr57,fr58,fr59,fr258,fr12],[6,134526,342496,24,10866,122958,49582,257528,214810,12314,2652,9150,(-468086),49582,158364,(-41937),15378]⟩,⟨[fr89,fr22,fr73,fr24,fr4,fr6,fr34,fr161,fr195,fr255,fr256,fr181,fr78,fr57,fr58,fr59,fr259],[6,15378,123660,66790,24,122958,10866,107534,329968,330714,12314,2652,9150,(-824636),96668,158364,63669]⟩,⟨[fr89,fr22,fr73,fr2,fr83,fr4,fr5,fr6,fr40,fr112,fr91,fr194,fr159,fr161,fr195,fr106,fr181,fr78],[14,35882,43922,268244,391412,56,25354,137859,149043,23810,36806,74266,195706,3282,126190,49392,6188,21350]⟩]
private theorem frk13:FQ.allOk 17 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr89,fr1,fr73,fr2,fr39,fr90,fr83,fr84,fr4,fr5,fr6,fr40,fr92,fr117,fr12,fr118,fr119,fr120,fr121],[20,123140,448420,454912,186804,521468,515056,515056,80,36220,145920,263940,575356,470952,51260,8840,130367,130367,30500]⟩,⟨[fr89,fr1,fr73,fr2,fr39,fr90,fr83,fr84,fr4,fr5,fr6,fr112,fr92,fr117,fr122,fr127,fr119,fr128,fr16],[20,123140,448420,454912,362764,345508,515056,515056,80,36220,409860,175960,575356,470952,51260,8840,130367,130367,30500]⟩,⟨[fr89,fr1,fr73,fr2,fr39,fr90,fr83,fr84,fr4,fr5,fr6,fr112,fr92,fr117,fr122,fr130,fr119,fr131,fr16],[20,123140,448420,454912,362764,345508,515056,515056,80,36220,409860,175960,575356,470952,51260,8840,130367,130367,30500]⟩,⟨[fr89,fr1,fr73,fr2,fr39,fr90,fr83,fr84,fr4,fr5,fr6,fr112,fr92,fr117,fr131,fr122,fr130,fr119,fr16],[20,123140,448420,454912,362764,345508,515056,515056,80,36220,409860,175960,575356,470952,130367,51260,8840,130367,30500]⟩,⟨[fr89,fr1,fr2,fr83,fr84,fr4,fr5,fr6,fr7,fr35,fr112,fr8,fr117,fr136,fr132,fr137,fr130,fr119,fr124],[2,12314,70741,40958,40958,8,3622,40986,44842,21510,20504,6393,26000,1503,5126,5750,884,5126,3050]⟩,⟨[fr81,fr73,fr2,fr83,fr84,fr4,fr5,fr6,fr40,fr146,fr85,fr117,fr136,fr147,fr101,fr148,fr149,fr126,fr150],[12,66666,216906,204740,204740,48,21732,188745,57171,202386,73884,73984,152546,30756,126408,18300,5304,67356,15912]⟩,⟨[fr231,fr1,fr2,fr4,fr6,fr40,fr45,fr232,fr233,fr196,fr12,fr30,fr31,fr47,fr234,fr227,fr191,fr235],[6,36942,1231850,24,43776,79182,687420,633090,1406454,(-96267),15378,2652,9150,992032,321346,5433,1315884,687420]⟩,⟨[fr231,fr1,fr2,fr4,fr5,fr6,fr40,fr240,fr232,fr233,fr196,fr12,fr30,fr31,fr47,fr191,fr241,fr218],[8,49256,800032,32,14488,58368,105576,15892,(-15892),155248,50427,20504,3536,12200,749368,179368,15892,425372]⟩]
private theorem frk14:FQ.allOk 18 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr89,fr73,fr2,fr39,fr90,fr83,fr84,fr4,fr5,fr6,fr112,fr91,fr142,fr12,fr132,fr143,fr144,fr145,fr119,fr140],[20,448420,454912,362764,345508,279580,279580,80,36220,409860,175960,123140,235476,8413,42847,698496,30500,8840,103847,26520]⟩,⟨[fr89,fr73,fr2,fr39,fr90,fr83,fr84,fr4,fr5,fr6,fr112,fr146,fr91,fr142,fr132,fr143,fr144,fr145,fr119,fr134],[9,171336,182982,109636,133037,125811,125811,36,16299,184437,69031,30453,55413,95100,23067,296874,13725,3978,50517,11934]⟩,⟨[fr89,fr73,fr2,fr39,fr90,fr83,fr84,fr4,fr5,fr6,fr112,fr146,fr91,fr142,fr138,fr143,fr144,fr145,fr139,fr140],[3,32976,47202,916,31703,41937,41937,12,5433,61479,14965,34287,18471,24804,7689,78270,4575,1326,9150,11667]⟩]
private theorem frk15:FQ.allOk 19 frc15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s4_3_01:MixRules62 .psi 16 ⟨100004,100004,-93671,27958,49621,-22425,-23227,0,6157,4,1811,20493,-23379,4,2563,0,442⟩ 1525:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hc h.q.hi h.q.hs h.cz h.pay.pos h.pay.pole.1 re ur ezr kz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hc h.q.hi h.q.hs h.pay.pos h.pay.pole.1 re ur ezr kz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.pay.pos ezr erz az hz.hw z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit h.pay.pole.1 h.pay.floor un uv ez ezr z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pos h.pay.pole.1 ut erz z0x0 z0x1 d0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pos h.pay.pole.1 ut erz z0x0 z0x1 d0x1 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 0 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.cz h.pay.pole.1 re ut ay z0x0 z0x1 d0x1 d1x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 1 ζ h.q.hc h.q.hL h.cz h.limit h.pay.pos h.pay.pole.1 h.oddLimit ut erz z0x0 z0x1 d0x1 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d3x0
      ·rcases step53 k (3) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hc h.q.hL h.q.hr h.cz h.pay.pos h.pay.pole.1 ut erz hz.hw z0x0 z0x1 d0x1 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 re ut erz z0x1 d0x1 d1x3 d2x0 d3x0 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d1x3 d2x0 d2x1 d2x5 ve vr
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.hc h.q.hL h.cz h.limit h.pay.pos h.pay.pole.1 re ut erz hz.hw z0x0 z0x1 d0x1 d1x3 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.pay.pos h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.pay.pos h.pay.pole.1 h.pay.floor un ezr erz az hz.hw z0x0 z0x1 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ζ h.q.hc h.q.hL h.q.hv.2 h.cz h.pay.floor ut rb ez ezr erz az hz.hw z0x0 z0x1 d0x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uk kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.pay.pos h.pay.pole.1 ut uk kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uk kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hg z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hg z0x0 z0x1 d0x1 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm ie gr her z0x0 z0x1 d0x2
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 13 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm ie gr her z0x0 z0x1 d1x2
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 14 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut gr z0x0 z0x1 d0x0 d1x1 d2x2
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 15 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut gr z0x0 z0x1 d1x0 d1x1 d2x2
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ie z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 17 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm ie gr her z0x2 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 18 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut cm ie gr her hw z0x2 d0x0 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 4 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 5 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 h.pay.floor ut av cm ie gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg hk hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg hk hL wax0 wax1 d1x0 d2x1
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg hk hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg hk hL wax1 d0x0 d2x0 d2x1
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg hk wax0 wax1 wax3 d1x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg hk wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d1x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg hk wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re un av ur hk rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re un av ur hk rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re un av ur hk rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 19 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re ut ur hk rv g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk15 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk15 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk15 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hs lmu g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv lmu2 g0x0 y2 y d0x0 d1x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 11 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (14) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (6) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg la high.eq wax0 wax1 d0x1 d1x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 13 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·rcases step53 k (9) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 2 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.cz h.pay.pos un ut hg high.eq wax0 wax2 d0x2 d2x0 d3x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos un ut ie g0x0 wax0 wax2 d0x2 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 15 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d2x1 d2x5
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 16 ζ h.q.hc h.q.he.1 h.cz h.pay.pos av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1
     ·rcases splitGap53 h.q.hp (by decide) (4) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 h.q.ha hg high.eq d2x1 d3x0 d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·rcases splitGap53 h.q.hp (by decide) (5) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 17 ζ h.q.hc h.q.hi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1 d2x3 d5x0 d6x0
        ·rcases step53 k (13) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 18 ζ h.q.hc h.cz h.pay.pos h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 19 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x3 d4x0 d6x0
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (13) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 lm high.eq high.w2 g0x0 wax0 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 20 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 h.q.he.2 d1x0 d2x1 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 6 ζ h.q.hc h.q.hi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1 d2x3 d3x0 d4x0
       ·rcases step53 k (13) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.he.2 high.w5 g0x0 wax0 d1x0 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 7 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 21 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 21 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d2x1 d2x3
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x4 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 ie high.w2 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 ie high.w2 d1x0 d1x1 d2x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ h.q.hc h.q.hL h.cz h.pay.pos h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz h.pay.pole.1 ut high.eq high.w2 g0x0 wax0 y7 d0x1 d2x1 d2x2 d2x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 3 ζ h.q.hc h.q.hL h.q.he.2 h.cz h.pay.pole.1 ut lm high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d2x1 d2x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 y7 d0x1 d2x1 d2x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 y7 d0x1 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x5
    ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 7 ζ h.q.hL h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut lm la high.eq high.w2 g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 8 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d0x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 9 ζ h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut ie la high.eq g0x0 g0x1 y y2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 10 ζ h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut lm la high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 11 ζ h.q.hL h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 12 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 13 ζ h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 14 ζ h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 15 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm lm la high.eq high.w2 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
