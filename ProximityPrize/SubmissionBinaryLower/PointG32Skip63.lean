import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18094073 (.sub (.v 0) (.v 1))) (.mul 17666424 (.v 1))) (.mul (-16593310) (.v 2))) (.mul 3967370 (.v 3))) (.mul 9743182 (.sub (.v 4) (.v 5)))) (.mul (-13709952) (.v 6))) (.mul (-4263857) (.sub (.v 7) (.v 5)))) (.mul 786705 (.v 8))) (.mul 249437 (.v 9))) (.mul 1585774 (.v 10))) (.mul 140710 (.v 11))) (.mul 351026 (.v 12))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.mul (-2) (.k 32)) (.v 11)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr19:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr20:FQ.R:=.le (.mul (-4) (.k 32)) (.v 12)
private noncomputable def fr21:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr22:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr23:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr24:FQ.R:=.le (.v 13) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr25:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr26:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr27:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr28:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def fr29:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr30:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.v 13) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr31:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr32:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr33:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 13)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr34:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 13)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr35:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 13)) (.v 6)) (.v 9)
private noncomputable def fr36:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 13)
private noncomputable def fr37:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 13))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr38:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr39:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr40:FQ.R:=.le (.v 9) (.k 62)
private noncomputable def fr41:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr42:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr43:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr44:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr45:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr46:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr47:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr48:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 32)
private noncomputable def fr49:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr50:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr51:FQ.R:=.le (.v 6) (.k 62)
private noncomputable def fr52:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr53:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr54:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr55:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def fr56:FQ.R:=.le (.sub (.v 13) (.v 14)) (.mul 2 (.k 0))
private noncomputable def fr57:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr58:FQ.R:=.le (.v 13) (.k 2)
private noncomputable def fr59:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 13) (.v 14))
private noncomputable def fr60:FQ.R:=.le (.add (.k 62) (.k 1)) (.v 9)
private noncomputable def fr61:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 13)
private noncomputable def fr62:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr63:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr64:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 7)
private noncomputable def fr65:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr66:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def fr67:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr68:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 9)
private noncomputable def fr69:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def fr70:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def fr71:FQ.R:=.le (.v 9) (.k 87)
private noncomputable def fr72:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr73:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr74:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def fr75:FQ.R:=.le (.v 9) (.k 88)
private noncomputable def fr76:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 9)
private noncomputable def fr77:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr78:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 13)
private noncomputable def fr79:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def fr80:FQ.R:=.le (.mul (-8) (.k 32)) (.v 12)
private noncomputable def fr81:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr82:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr83:FQ.R:=.le (.mul (-12) (.k 32)) (.v 12)
private noncomputable def fr84:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr85:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr86:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr87:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr88:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18094073 (.sub (.v 0) (.v 1))) (.mul 17666424 (.v 1))) (.mul (-16593310) (.v 2))) (.mul 3967370 (.v 3))) (.mul 9743182 (.sub (.v 4) (.v 5)))) (.mul (-13709952) (.v 6))) (.mul (-4263857) (.sub (.v 7) (.v 5)))) (.mul 786705 (.v 8))) (.mul 50 (.v 6))) (.mul 249437 (.v 9))) (.mul 1585774 (.v 10))) (.mul (-3581316) (.v 13))) (.mul 140710 (.v 11))) (.mul 351026 (.v 12))) (.k 0)
private noncomputable def fr89:FQ.R:=.le (.sub (.v 13) (.k 32)) (.v 8)
private noncomputable def fr90:FQ.R:=.le (.k 32) (.v 13)
private noncomputable def fr91:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fr92:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def fr93:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18094073 (.sub (.v 0) (.v 1))) (.mul 17666424 (.v 1))) (.mul (-16593310) (.v 2))) (.mul 3967370 (.v 3))) (.mul 9743182 (.sub (.v 4) (.v 5)))) (.mul (-13709952) (.v 6))) (.mul (-4263857) (.sub (.v 7) (.v 5)))) (.mul 786705 (.v 8))) (.mul 50 (.v 6))) (.mul 249437 (.v 9))) (.mul 1585774 (.v 10))) (.mul (-3581316) (.v 14))) (.mul 140710 (.v 11))) (.mul 351026 (.v 12))) (.k 0)
private noncomputable def fr94:FQ.R:=.le (.sub (.v 14) (.k 32)) (.v 8)
private noncomputable def fr95:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def fr96:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr97:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def fr98:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr99:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def fr100:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def fr101:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fr102:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr103:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 12)
private noncomputable def fr104:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr105:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr106:FQ.R:=.le (.mul 5 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr107:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr108:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr109:FQ.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def fr110:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def fr111:FQ.R:=.le (.mul (-5) (.k 32)) (.v 12)
private noncomputable def fr112:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 13) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fr113:FQ.R:=.le (.v 14) (.k 32)
private noncomputable def fr114:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fr115:FQ.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def fr116:FQ.R:=.le (.mul 2 (.k 32)) (.v 12)
private noncomputable def fr117:FQ.R:=.le (.v 14) (.mul 2 (.k 32))
private noncomputable def fr118:FQ.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def fr119:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def fr120:FQ.R:=.le (.mul 9 (.k 32)) (.v 12)
private noncomputable def fr121:FQ.R:=.le (.v 14) (.mul 3 (.k 32))
private noncomputable def fr122:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr123:FQ.R:=.eq (.v 13) (.k 32)
private noncomputable def fr124:FQ.R:=.le (.mul 3 (.k 32)) (.v 11)
private noncomputable def fr125:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr126:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr127:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr128:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr129:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr130:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr131:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr132:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr133:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr134:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr135:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr136:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr137:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr138:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 32))) (.v 11)
private noncomputable def fr139:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def fr140:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 15))) (.v 12)
private noncomputable def fr141:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr142:FQ.R:=.le (.sub (.v 14) (.mul 2 (.k 32))) (.v 11)
private noncomputable def fr143:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 14))) (.v 12)
private noncomputable def fr144:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr145:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fr146:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr147:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr148:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def fr149:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def fr150:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def fr151:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr152:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 13)) (.v 4))
private noncomputable def fr153:FQ.R:=.le (.mul (-9) (.k 32)) (.v 12)
private noncomputable def fr154:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def fr155:FQ.R:=.le (.mul (-6) (.k 32)) (.v 12)
private noncomputable def fr156:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fr157:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def fr158:FQ.R:=.le (.mul (-3) (.k 32)) (.v 12)
private noncomputable def fr159:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 12))
private noncomputable def fr160:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr162:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr163:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def fr164:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr165:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def fr166:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr167:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr168:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fr169:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def fr171:FQ.R:=.le (.mul 0 (.k 32)) (.v 12)
private noncomputable def fr172:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr173:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fr174:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fr175:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr176:FQ.R:=.eq (.v 14) (.k 32)
private noncomputable def fr177:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 6))
private noncomputable def fr178:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def fr179:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr180:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr181:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr182:FQ.R:=.le (.v 2) (.k 22)
private noncomputable def fr183:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr184:FQ.R:=.le (.mul 4 (.add (.k 6) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def fr186:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)))) (.mul 2 (.v 9))
private noncomputable def fr187:FQ.R:=.le (.v 9) (.k 213)
private noncomputable def fr188:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def fr189:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 9)
private noncomputable def fr190:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr191:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr192:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr193:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr194:FQ.R:=.le (.v 2) (.k 21)
private noncomputable def fr195:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 0)
private noncomputable def fr196:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 10))
private noncomputable def fr197:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr198:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr199:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr200:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr201:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr202:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def fr203:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr204:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr205:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr206:FQ.R:=.eq (.v 14) (.mul 2 (.k 32))
private noncomputable def fr207:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr208:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 32))
private noncomputable def fr209:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 32))
private noncomputable def fr210:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr211:FQ.R:=.eq (.v 14) (.mul 3 (.k 32))
private noncomputable def fr212:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr213:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 32))
private noncomputable def fr214:FQ.R:=.eq (.v 5) (.mul 3 (.k 32))
private noncomputable def fr215:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 31))
private noncomputable def fr216:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr217:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr218:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18094073 (.sub (.v 0) (.v 1))) (.mul 17666424 (.v 1))) (.mul (-16593310) (.v 2))) (.mul 3967370 (.v 3))) (.mul 9743182 (.sub (.v 4) (.v 5)))) (.mul (-13709952) (.v 6))) (.mul (-4263857) (.sub (.v 7) (.v 5)))) (.mul 786705 (.v 8))) (.mul 50 (.v 6))) (.mul 249437 (.v 9))) (.mul 1585774 (.v 10))) (.mul (-3581316) (.v 15))) (.mul 140710 (.v 11))) (.mul 351026 (.v 12))) (.k 0)
private noncomputable def fr219:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 13)) (.v 4))
private noncomputable def fr220:FQ.R:=.eq (.v 15) (.mul 3 (.k 32))
private noncomputable def fr221:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr222:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 32))
private noncomputable def fr223:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr224:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr225:FQ.R:=.eq (.v 13) (.mul 3 (.k 32))
private noncomputable def fr226:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 8))
private noncomputable def fr227:FQ.R:=.le (.v 4) (.k 64)
private noncomputable def fr228:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 4)
private noncomputable def fr229:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr230:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 7)) (.v 4))
private noncomputable def fr231:FQ.R:=.eq (.v 9) (.mul 3 (.k 32))
private noncomputable def fr232:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 32))
private noncomputable def fr233:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr234:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 0))
private noncomputable def fr235:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr236:FQ.R:=.le (.v 3) (.k 64)
private noncomputable def fr237:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 3)
private noncomputable def fr238:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr239:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr240:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr241:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr242:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr243:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def fr244:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 4))
private noncomputable def fr245:FQ.R:=.eq (.v 8) (.mul 3 (.k 32))
private noncomputable def fr246:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 16 (.k 32))
private noncomputable def fr247:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr248:FQ.R:=.le (.sub (.v 13) (.v 14)) (.v 13)
private noncomputable def fr249:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 32))
private noncomputable def fr250:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr251:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr252:FQ.R:=.eq (.v 6) (.mul 3 (.k 32))
private noncomputable def fr253:FQ.R:=.le (.mul 17 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr254:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def fr255:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18308514 (.sub (.v 0) (.v 1))) (.mul 17594906 (.v 1))) (.mul (-16525651) (.v 2))) (.mul 4077222 (.v 3))) (.mul 9577654 (.sub (.v 4) (.v 5)))) (.mul (-13654276) (.v 6))) (.mul (-4711508) (.sub (.v 7) (.v 5)))) (.mul 1687218 (.v 8))) (.mul 248425 (.v 9))) (.mul 1468482 (.v 10))) (.mul 197867 (.v 11))) (.mul 328610 (.v 12))) (.k 0)
private noncomputable def fr256:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 1))) (.add (.sub (.v 3) (.v 5)) (.v 0))
private noncomputable def fr257:FQ.R:=.le (.v 9) (.k 86)
private noncomputable def fr258:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 9)
private noncomputable def fr259:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr260:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18308514 (.sub (.v 0) (.v 1))) (.mul 17594906 (.v 1))) (.mul (-16525651) (.v 2))) (.mul 4077222 (.v 3))) (.mul 9577654 (.sub (.v 4) (.v 5)))) (.mul (-13654276) (.v 6))) (.mul (-4711508) (.sub (.v 7) (.v 5)))) (.mul 1687218 (.v 8))) (.mul 19277031 (.v 6))) (.mul 248425 (.v 9))) (.mul 1468482 (.v 10))) (.mul (-3551037) (.v 13))) (.mul 197867 (.v 11))) (.mul 328610 (.v 12))) (.k 0)
private noncomputable def fr261:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18308514 (.sub (.v 0) (.v 1))) (.mul 17594906 (.v 1))) (.mul (-16525651) (.v 2))) (.mul 4077222 (.v 3))) (.mul 9577654 (.sub (.v 4) (.v 5)))) (.mul (-13654276) (.v 6))) (.mul (-4711508) (.sub (.v 7) (.v 5)))) (.mul 1687218 (.v 8))) (.mul 19277031 (.v 6))) (.mul 248425 (.v 9))) (.mul 1468482 (.v 10))) (.mul (-3551037) (.v 14))) (.mul 197867 (.v 11))) (.mul 328610 (.v 12))) (.k 0)
private noncomputable def fr262:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr263:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 32)
private noncomputable def fr264:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr265:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr266:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 32))
private noncomputable def fr267:FQ.R:=.le (.v 4) (.k 28)
private noncomputable def fr268:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def fr269:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def fr270:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr271:FQ.R:=.le (.v 4) (.k 25)
private noncomputable def fr272:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 4)
private noncomputable def fr273:FQ.R:=.le (.v 13) (.k 0)
private noncomputable def fr274:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 4 (.k 32))
private noncomputable def fr275:FQ.R:=.le (.v 3) (.k 19)
private noncomputable def fr276:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 13)
private noncomputable def fr277:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 3)
private noncomputable def fr278:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr279:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr280:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr282:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 1))
private noncomputable def fr283:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def fr284:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 4)))
private noncomputable def fr285:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 0)) (.mul 4 (.v 4))) (.v 7)) (.v 3))) (.mul 18 (.v 6))) (.mul 10 (.v 2))) (.v 5)
private noncomputable def fr286:FQ.R:=.le (.sub (.v 6) (.mul 2 (.v 2))) (.mul 4 (.k 6))
private noncomputable def fr287:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 1) (.v 3))
private noncomputable def fr288:FQ.R:=.le (.v 5) (.k 94)
private noncomputable def fr289:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr290:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr291:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr292:FQ.R:=.le (.v 3) (.k 34)
private noncomputable def fr293:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 32))
private noncomputable def fr294:FQ.R:=.le (.v 9) (.k 94)
private noncomputable def fr295:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 3)
private noncomputable def fr296:FQ.R:=.le (.add (.k 94) (.k 1)) (.v 9)
private noncomputable def fr297:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 5))
private noncomputable def fr298:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr299:FQ.R:=.le (.v 1) (.k 25)
private noncomputable def fr300:FQ.R:=.le (.mul 4 (.add (.k 5) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr301:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr302:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr303:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def fr304:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr305:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr306:FQ.R:=.le (.v 2) (.k 34)
private noncomputable def fr307:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 10)
private noncomputable def fr308:FQ.R:=.le (.mul 4 (.add (.k 6) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr309:FQ.R:=.le (.v 9) (.k 239)
private noncomputable def fr310:FQ.R:=.le (.add (.k 239) (.k 1)) (.v 9)
private noncomputable def fr311:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr312:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18308514 (.sub (.v 0) (.v 1))) (.mul 17594906 (.v 1))) (.mul (-16525651) (.v 2))) (.mul 4077222 (.v 3))) (.mul 9577654 (.sub (.v 4) (.v 5)))) (.mul (-13654276) (.v 6))) (.mul (-4711508) (.sub (.v 7) (.v 5)))) (.mul 1687218 (.v 8))) (.mul 19277031 (.v 6))) (.mul 248425 (.v 9))) (.mul 1468482 (.v 10))) (.mul (-3551037) (.v 15))) (.mul 197867 (.v 11))) (.mul 328610 (.v 12))) (.k 0)
private noncomputable def fr313:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 14))
private noncomputable def fr314:FQ.R:=.eq (.v 15) (.k 32)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr134,fr126],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr133,fr134,fr135],[1,1,1]⟩,⟨[fr133,fr195,fr196],[1,1,1]⟩,⟨[fr126,fr216,fr217],[2,1,1]⟩,⟨[fr290,fr291,fr135],[1,1,1]⟩,⟨[fr298,fr299,fr300],[2,1,1]⟩,⟨[fr2,fr308,fr190],[2,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr262,fr263],[1,1]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr16,fr62,fr125,fr65,fr126,fr127],[4,1,1,1,3,2]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr62,fr47,fr178,fr179,fr180,fr181,fr182],[3,2,4,1,1,3,6]⟩,⟨[fr192,fr17,fr178,fr180,fr193,fr190,fr194],[7,6,8,2,3,3,12]⟩,⟨[fr192,fr2,fr199,fr200,fr52,fr201],[2,1,1,1,(-3),1]⟩,⟨[fr192,fr62,fr47,fr17,fr180,fr214,fr215],[5,3,3,3,1,(-4),6]⟩,⟨[fr192,fr62,fr47,fr180,fr214,fr181,fr249],[5,3,3,1,(-4),3,6]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr192,fr47,fr251,fr199,fr252,fr52,fr201,fr249],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[fr16,fr62,fr162,fr167,fr274,fr272,fr275,fr67],[28,4,4,12,(-1),4,12,12]⟩,⟨[fr62,fr47,fr301,fr302,fr303,fr304,fr305,fr306],[20,8,12,4,16,5,4,20]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr17,fr47,fr48,fr49,fr50,fr51,fr52,fr53,fr54],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[fr62,fr63,fr48,fr49,fr64,fr65,fr66,fr67],[93,93,(-10),1,15,98,3,60]⟩,⟨[fr16,fr43,fr15,fr62,fr144,fr145,fr146,fr147,fr148],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr16,fr43,fr15,fr62,fr144,fr145,fr146,fr147,fr149],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr62,fr238,fr179,fr239,fr240,fr241,fr242],[3,1,3,1,2,1,2]⟩,⟨[fr62,fr63,fr256,fr48,fr49,fr64,fr65,fr192,fr66],[273,153,60,(-10),1,15,218,60,3]⟩,⟨[fr16,fr43,fr15,fr62,fr144,fr145,fr147,fr266,fr267],[14,6,6,2,2,12,(-6),1,10]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr77,fr16,fr43,fr161,fr62,fr162,fr163,fr164,fr165,fr166],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr16,fr161,fr62,fr162,fr163,fr167,fr164,fr165,fr168,fr169],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr16,fr62,fr144,fr243,fr244,fr245,fr246,fr247,fr236,fr126],[32,8,8,4,(-4),(-8),(-1),4,20,24]⟩,⟨[fr281,fr282,fr283,fr284,fr285,fr286,fr41,fr287,fr288,fr289],[105,60,120,10,1,18,26,100,1,55]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr16,fr62,fr162,fr229,fr230,fr231,fr232,fr233,fr234,fr235,fr236],[40,16,16,28,28,56,(-11),72,28,24,76]⟩]
private theorem frk8:FQ.allOk 10 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[1,786705,4021300,427649,249437,1585774,64828,5413297,65428,8231227,600,(-3966770),140710,351026]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr39,fr25,fr26,fr9,fr19,fr20,fr27,fr46,fr68],[2,1573410,281420,19132106,855298,10958650,5479325,261712,16462454,(-1983685),702052,2307777,262912,498874]⟩,⟨[fr0,fr1,fr14,fr73,fr2,fr3,fr25,fr9,fr19,fr20,fr27,fr70,fr76,fr44],[4,3146820,562840,21653188,37479076,1710596,10958650,33186620,1446527,1404104,4615554,21655588,997748,21917300]⟩,⟨[fr0,fr1,fr14,fr73,fr2,fr3,fr4,fr25,fr84,fr26,fr85,fr10,fr86,fr87],[2,1573410,281420,17927084,17404564,855298,498874,3171548,4615554,9492820,11846900,10958650,2765435,702052]⟩,⟨[fr255,fr1,fr2,fr16,fr3,fr23,fr4,fr5,fr6,fr7,fr9,fr11,fr12,fr13],[1,1687218,3940030,1051209,713308,300,248425,1468482,300,4866446,8787830,(-4076622),197867,328610]⟩,⟨[fr255,fr1,fr14,fr2,fr16,fr3,fr39,fr25,fr9,fr19,fr20,fr27,fr46,fr68],[2,3374436,395734,17612352,2103618,1427216,9732292,4866146,17577460,(-2038611),657220,1929182,1200,496850]⟩,⟨[fr255,fr1,fr14,fr73,fr2,fr3,fr25,fr9,fr19,fr20,fr27,fr70,fr258,fr74],[8,13497744,1582936,43131604,74656644,5708864,19464584,66102604,(-7102635),2628880,7716728,4207236,1987400,38929168]⟩,⟨[fr255,fr1,fr14,fr73,fr2,fr3,fr5,fr6,fr8,fr19,fr20,fr70,fr72,fr68],[2,3374436,395734,10782901,35189812,1427216,2936964,23319010,16525651,2355754,657220,17577460,6793359,496850]⟩,⟨[fr255,fr1,fr14,fr73,fr2,fr3,fr25,fr9,fr19,fr20,fr27,fr70,fr76,fr74],[8,13497744,1582936,43131604,74656644,5708864,19464584,66102604,(-7102635),2628880,7716728,4207236,1987400,38929168]⟩,⟨[fr255,fr1,fr14,fr73,fr2,fr62,fr23,fr4,fr5,fr84,fr26,fr10,fr86,fr87],[2,3374436,395734,4717474,29283298,1187840,2615056,496850,2936964,9732292,22591078,12347348,2817167,657220]⟩]
private theorem frk9:FQ.allOk 13 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr14,fr15,fr16,fr17,fr18,fr3,fr4,fr8,fr9,fr19,fr20,fr21,fr22],[774,608909670,108909540,2942194923,13432916570,798926121,415628516,331000326,124875956,1779557365,11358511890,(-1598943127),271694124,74687106,68188282]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr23,fr24,fr4,fr25,fr26,fr19,fr20,fr21,fr27,fr28],[2,1573410,281420,206854286,198601788,855298,78873274,498874,5479325,228367216,(-34565046),702052,5906974,2307777,84780248]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr17,fr3,fr24,fr25,fr9,fr19,fr20,fr21,fr27,fr29],[42,33041610,5909820,116296100,529252908,19693640,17961258,51926305,115065825,665467734,(-94950085),14743092,455465,48463317,5238177]⟩,⟨[fr0,fr1,fr14,fr16,fr3,fr24,fr5,fr6,fr26,fr8,fr9,fr19,fr20,fr21,fr30],[106,83390730,14915260,903938764,45330794,386964805,168092044,542248350,92198540,561528400,723787142,(-256616965),37208756,9640025,13220161]⟩,⟨[fr0,fr1,fr14,fr16,fr17,fr3,fr25,fr8,fr9,fr19,fr20,fr21,fr27,fr31,fr32],[84,66083220,11819640,802848496,8704235,35922516,147522300,82609350,1015733918,(-189900170),29486184,910930,14317284,157600775,10476354]⟩,⟨[fr0,fr1,fr14,fr16,fr3,fr24,fr5,fr25,fr26,fr8,fr9,fr19,fr20,fr21,fr33],[106,83390730,14915260,222975754,45330794,1035501005,149869299,18222745,748217850,272181480,344642902,(-281560665),37208756,22111875,13220161]⟩,⟨[fr0,fr1,fr14,fr16,fr3,fr24,fr5,fr25,fr26,fr8,fr9,fr19,fr20,fr21,fr34],[106,83390730,14915260,420030984,45330794,910782505,164835519,3256525,566128840,287147700,519248802,(-266594445),37208756,14628765,13220161]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr17,fr18,fr3,fr4,fr35,fr8,fr9,fr19,fr20,fr22],[774,608909670,108909540,2942194923,13432916570,798926121,415628516,331000326,50188850,74687106,1779557365,11358511890,(-1598943127),271694124,68188282]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr18,fr3,fr36,fr26,fr8,fr9,fr19,fr20,fr37,fr22],[54,42482070,7598340,448897108,1250660444,2238940,23093046,65109050,220264758,26491590,904171098,(-130173635),18955404,2904092,4757322]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr24,fr5,fr6,fr38,fr26,fr8,fr19,fr20,fr37,fr28],[12,9440460,1688520,99244364,5131788,143673384,19029288,9656596,3769576,123711224,35819460,(-61539491),4212312,997748,158639604]⟩,⟨[fr0,fr1,fr14,fr15,fr2,fr16,fr17,fr3,fr24,fr25,fr9,fr19,fr20,fr27,fr29],[2,1573410,281420,5255955,910930,24681988,981170,855298,2494370,5479325,31428674,(-4478055),702052,2307777,249437]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr24,fr5,fr6,fr7,fr26,fr8,fr9,fr19,fr20,fr30],[4,3146820,562840,3861587,1710596,14966220,6343096,6498837,15418463,7480710,6498837,22947428,(-8956110),1404104,498874]⟩,⟨[fr0,fr1,fr14,fr16,fr18,fr3,fr39,fr25,fr7,fr9,fr19,fr20,fr27,fr31,fr32],[2,1573410,281420,14709308,2400,855298,1316225,5025060,908530,23947964,(-4478055),702052,1853512,3740355,249437]⟩,⟨[fr0,fr1,fr14,fr17,fr3,fr39,fr25,fr19,fr20,fr37,fr27,fr33,fr40,fr41,fr42],[538,423247290,75701980,1973073480,230075162,6816517416,1473938425,(-1652484785),188851988,94220928,620792013,17666424,183798526,8927200780,9021670366]⟩,⟨[fr0,fr1,fr14,fr43,fr3,fr24,fr25,fr19,fr20,fr27,fr33,fr40,fr41,fr44,fr45],[10,7867050,1407100,32421678,4276490,137105520,27396625,(-27056615),3510260,11538885,1713819,933268,133511422,20516870,128530425]⟩,⟨[fr0,fr1,fr14,fr16,fr3,fr25,fr26,fr9,fr19,fr20,fr37,fr27,fr33,fr40,fr46],[108,84964140,15196680,3299916486,46186092,295883550,1604499534,1743747216,(-315333340),37910808,17533840,124619958,3287595,32237514,1971679109]⟩,⟨[fr0,fr1,fr14,fr3,fr24,fr25,fr9,fr19,fr20,fr37,fr27,fr33,fr60,fr61,fr45],[5250,4130201250,738727500,2245157250,22085168145,14383228125,43557438750,(-9201266885),1842886500,202567163,6057914625,196842213,308158335,9376298550,26422762370]⟩,⟨[fr0,fr1,fr14,fr16,fr3,fr25,fr26,fr9,fr19,fr20,fr37,fr27,fr33,fr46,fr44],[54,42482070,7598340,953269746,23093046,147941775,248839110,800234688,(-100952525),18955404,3990992,62309979,748311,332432905,161187570]⟩,⟨[fr0,fr1,fr14,fr16,fr3,fr24,fr5,fr6,fr26,fr8,fr9,fr19,fr20,fr34,fr69],[16,12587280,2251360,102042924,6842384,139684720,25372384,7849360,51227620,47759280,110394852,(-50453205),5616416,1995496,58515060]⟩,⟨[fr0,fr1,fr14,fr3,fr5,fr39,fr6,fr8,fr19,fr20,fr37,fr34,fr70,fr71,fr58],[18580,14616978900,2614391800,7945718420,29463680920,76580936280,206497841300,154151849900,(-14099649955),6522063080,2483488888,2316135508,209300110620,7448198220,124877152240]⟩,⟨[fr0,fr1,fr14,fr3,fr5,fr6,fr26,fr8,fr19,fr20,fr37,fr70,fr71,fr61,fr72],[412,324122460,57972520,176191388,653338888,1258125812,3320836008,1757803856,1009037631,144622712,113972072,10229589844,239148172,1709581080,6338646276]⟩,⟨[fr0,fr1,fr14,fr73,fr2,fr3,fr25,fr9,fr19,fr20,fr37,fr27,fr34,fr70,fr74],[48,37761840,6754080,238636111,93552876,20527152,131503800,398239440,(-45899206),16849248,3492118,55386648,748311,176454096,143277840]⟩,⟨[fr0,fr1,fr14,fr2,fr3,fr5,fr6,fr7,fr8,fr19,fr20,fr37,fr34,fr70,fr58],[1940,1526207700,272977400,12905384220,829639060,3076401560,31000341340,9439210440,16095510700,(-710535215),680990440,58873484,153643664,13355242860,9871954220]⟩,⟨[fr0,fr1,fr14,fr3,fr5,fr6,fr26,fr8,fr19,fr20,fr37,fr70,fr61,fr75,fr42],[206,162061230,28986260,88095694,326669444,629062906,1660418004,878901928,(-287811969),72311356,56986036,1945471784,854790540,119574086,3169323138]⟩,⟨[fr0,fr1,fr14,fr73,fr2,fr3,fr24,fr25,fr8,fr9,fr19,fr20,fr27,fr61,fr68],[2,1573410,281420,10826594,13456497,855298,5413897,5348469,130856,16462454,(-1983685),702052,2176921,5413897,498874]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr3,fr4,fr77,fr25,fr26,fr9,fr78,fr79,fr80,fr21],[2,1573410,281420,266055706,326065369,855298,498874,4615554,3171548,216740581,71255704,5479325,(-12942335),702052,5479325]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr17,fr18,fr3,fr35,fr26,fr8,fr9,fr79,fr80,fr22],[18,14160690,2532780,133785361,390594640,13910947,10832962,7697682,2904092,50188850,41385055,278157630,(-39519089),6318468,1585774]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr3,fr5,fr25,fr36,fr26,fr8,fr9,fr79,fr80,fr37],[6,4720230,844260,22214510,92166414,2565894,7244844,2269800,7483110,19716540,2943510,79319802,(-10939795),2106156,498874]⟩,⟨[fr0,fr1,fr14,fr15,fr16,fr3,fr35,fr77,fr81,fr26,fr8,fr9,fr78,fr82,fr83],[12,9440460,1688520,89213857,223442266,5131788,614583,41367516,792887,83675410,16949514,152493774,614583,21060146,4212312]⟩,⟨[fr88,fr14,fr73,fr2,fr3,fr23,fr4,fr5,fr6,fr38,fr84,fr89,fr90,fr91,fr92],[1,140710,13709902,3955872,376104,51545,249437,1585774,18984397,16387130,8076592,786705,8267129,351026,5530870]⟩,⟨[fr88,fr73,fr2,fr62,fr23,fr4,fr25,fr38,fr89,fr90,fr98,fr19,fr83,fr12,fr92],[3,51061397,14851027,6948280,8231227,748311,4757322,6923331,2360115,40954571,9931691,1140086,1053078,422130,24669202]⟩,⟨[fr88,fr14,fr73,fr2,fr62,fr23,fr4,fr25,fr38,fr89,fr98,fr99,fr19,fr83,fr100],[3,422130,51061397,39520229,6948280,8231227,748311,4757322,6923331,2360115,9931691,24669202,1140086,1053078,16285369]⟩]
private theorem frk10:FQ.allOk 14 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr88,fr14,fr73,fr2,fr62,fr23,fr4,fr5,fr6,fr38,fr89,fr99,fr101,fr102,fr103],[3,422130,24844337,29588538,6948280,8231227,748311,4757322,417047,16855022,2360115,8383833,16285369,2019148,1053078]⟩,⟨[fr88,fr1,fr2,fr3,fr4,fr5,fr6,fr84,fr7,fr122,fr123,fr124,fr120,fr41,fr42],[1,786705,3955872,427649,249437,1585774,8231227,650,13709902,(-3966720),3581316,140710,351026,16593310,8230577]⟩,⟨[fr88,fr1,fr73,fr2,fr3,fr4,fr5,fr122,fr123,fr124,fr120,fr41,fr44,fr67,fr128],[1,786705,13709902,17666424,427649,249437,1585774,9743182,3581316,140710,351026,16593310,5479325,5479325,13710552]⟩,⟨[fr88,fr1,fr73,fr62,fr23,fr4,fr5,fr39,fr108,fr123,fr124,fr120,fr41,fr67,fr129],[3,2360115,16460504,4668108,5951055,748311,4757322,24669202,2280172,10743948,422130,1053078,16855022,16437975,29588538]⟩,⟨[fr88,fr1,fr73,fr2,fr3,fr4,fr84,fr130,fr122,fr123,fr124,fr120,fr41,fr131,fr132],[1,786705,13709902,3955872,427649,249437,8231227,5479325,4263857,3581316,140710,351026,16593310,13710552,1585774]⟩,⟨[fr88,fr1,fr73,fr2,fr62,fr23,fr4,fr5,fr108,fr123,fr124,fr120,fr136,fr67,fr137],[3,2360115,16460504,29588538,4668108,5951055,748311,4757322,2280172,10743948,422130,1053078,16855022,16437975,24669202]⟩,⟨[fr88,fr1,fr73,fr2,fr62,fr23,fr4,fr5,fr6,fr38,fr123,fr157,fr109,fr158,fr160],[3,2360115,16460504,29588538,6948280,8231227,748311,4757322,417047,16855022,10743948,1140086,422130,1053078,24669202]⟩,⟨[fr88,fr1,fr73,fr2,fr62,fr23,fr4,fr5,fr123,fr170,fr12,fr171,fr67,fr172,fr41],[3,2360115,41129706,29588538,6948280,8231227,748311,4757322,10743948,1140086,422130,1053078,16437975,24669202,16855022]⟩,⟨[fr88,fr2,fr16,fr3,fr4,fr5,fr175,fr225,fr226,fr158,fr222,fr109,fr67,fr223,fr227],[2,18870394,32663196,855298,498874,3171548,16462454,6113692,524470,702052,(-1983685),281420,10958650,27419804,32923608]⟩,⟨[fr88,fr73,fr2,fr3,fr4,fr5,fr225,fr226,fr158,fr222,fr109,fr41,fr67,fr223,fr237],[4,32922308,70665696,1710596,997748,6343096,12227384,1048940,1404104,4263857,562840,66373240,21917300,21917300,32924908]⟩,⟨[fr88,fr73,fr62,fr23,fr4,fr5,fr225,fr226,fr158,fr222,fr109,fr41,fr67,fr223,fr129],[3,16460504,6948280,8231227,748311,4757322,9170538,786705,1053078,1140086,422130,16855022,16437975,24669202,29588538]⟩,⟨[fr88,fr73,fr2,fr62,fr23,fr4,fr77,fr225,fr226,fr158,fr222,fr109,fr41,fr132,fr250],[3,16460504,29588538,6948280,8231227,748311,16437975,9170538,786705,1053078,1140086,422130,16855022,4757322,24669202]⟩,⟨[fr255,fr1,fr14,fr15,fr16,fr17,fr18,fr3,fr4,fr8,fr9,fr19,fr20,fr21,fr22],[258,435302244,51049686,940392894,4405356994,218139540,128708626,184110864,43045408,522491624,3811995852,(-520398071),84781380,23467416,21048242]⟩,⟨[fr255,fr1,fr14,fr15,fr16,fr23,fr24,fr4,fr25,fr26,fr19,fr20,fr21,fr27,fr28],[1,1687218,197867,96790651,93983831,713608,37336553,248425,2433073,107655050,(-16273863),328610,2789877,964591,40126430]⟩,⟨[fr255,fr1,fr14,fr15,fr16,fr3,fr24,fr4,fr25,fr9,fr19,fr20,fr21,fr27,fr29],[128,215963904,25326976,390899659,1694782108,91341824,155481106,670770,311433344,2060670868,(-286423342),42062080,157044,123467648,15563815]⟩,⟨[fr255,fr1,fr14,fr16,fr3,fr24,fr5,fr6,fr26,fr8,fr9,fr19,fr20,fr21,fr30],[106,178845108,20973902,889662824,75642448,386576323,155659092,482133768,104820578,498972622,769308004,(-256550487),34832660,8419427,13166525]⟩,⟨[fr255,fr1,fr14,fr16,fr17,fr3,fr25,fr26,fr8,fr9,fr19,fr20,fr27,fr31,fr32],[2,3374436,395734,18807304,275448,1427216,4104177,274248,761969,25030210,(-4522861),657220,1167213,3726375,248425]⟩,⟨[fr255,fr1,fr14,fr16,fr3,fr24,fr5,fr25,fr26,fr8,fr9,fr19,fr20,fr21,fr33],[106,178845108,20973902,211462574,75642448,1032481323,108552976,47106116,758178328,210799622,391702004,(-281392987),34832660,20840677,13166525]⟩,⟨[fr255,fr1,fr14,fr16,fr3,fr24,fr5,fr25,fr26,fr8,fr9,fr19,fr20,fr21,fr34],[106,178845108,20973902,407718324,75642448,908268823,123458476,32200616,576828078,225705122,565599504,(-266487487),34832660,13387927,13166525]⟩,⟨[fr255,fr1,fr14,fr15,fr16,fr17,fr18,fr3,fr4,fr35,fr8,fr9,fr19,fr20,fr22],[258,435302244,51049686,940392894,4405356994,218139540,128708626,184110864,19577992,23467416,522491624,3811995852,(-520398071),84781380,21048242]⟩,⟨[fr255,fr1,fr14,fr15,fr16,fr43,fr3,fr36,fr8,fr9,fr78,fr19,fr20,fr37,fr22],[18,30369924,3561606,71097770,407194146,82759320,12844944,12842448,17189232,287337816,9515802,(-43042879),5914980,1001056,1468482]⟩,⟨[fr255,fr1,fr14,fr2,fr3,fr24,fr5,fr6,fr38,fr26,fr8,fr19,fr20,fr37,fr28],[3,5061654,593601,24710893,2140824,37545315,4405446,2403500,2710562,32575015,7145688,(-15860089),985830,248425,41271690]⟩,⟨[fr255,fr1,fr14,fr15,fr16,fr3,fr24,fr4,fr25,fr9,fr19,fr20,fr37,fr27,fr29],[280,472421040,55402760,854295515,3707875700,199810240,337096730,1197390,681260440,4506981380,(-626428370),92010800,157044,270085480,33945239]⟩,⟨[fr255,fr1,fr14,fr73,fr3,fr24,fr5,fr39,fr6,fr7,fr8,fr9,fr19,fr20,fr30],[2,3374436,395734,3725175,1427216,7452750,2936964,1121349,2795342,4694252,3916691,12608960,(-4522861),657220,248425]⟩,⟨[fr255,fr1,fr14,fr16,fr17,fr3,fr39,fr25,fr26,fr9,fr19,fr20,fr27,fr31,fr32],[2,3374436,395734,17283366,275448,1427216,761969,4866146,274248,25030210,(-4522861),657220,1929182,3726375,248425]⟩,⟨[fr255,fr1,fr14,fr17,fr3,fr39,fr25,fr19,fr20,fr37,fr27,fr33,fr40,fr41,fr42],[1614,2723169852,319357338,5895261910,1151763312,20366485394,3926979822,(-4988191217),530376540,281518496,1556849874,52784718,549166974,26672400714,27909036900]⟩,⟨[fr255,fr1,fr14,fr43,fr3,fr24,fr25,fr19,fr20,fr27,fr33,fr40,fr41,fr44,fr45],[20,33744360,3957340,64575598,14272160,273097520,48661460,(-54523300),6572200,19291820,3413719,1858938,265937422,29048540,256016925]⟩,⟨[fr255,fr1,fr14,fr16,fr3,fr25,fr26,fr9,fr19,fr20,fr37,fr27,fr33,fr40,fr46],[270,455548860,53424090,7526691552,192674160,656929710,3447109242,4270754040,(-737496355),88724700,38929168,260439570,7299219,64311192,4262350697]⟩,⟨[fr255,fr1,fr14,fr3,fr24,fr25,fr9,fr19,fr20,fr37,fr27,fr33,fr60,fr61,fr45],[1000,1687218000,197867000,713608000,4399158330,2433073000,8262825500,(-1783221290),328610000,33813252,964591000,42578327,61828590,1500090950,5009492605]⟩,⟨[fr255,fr1,fr14,fr16,fr3,fr25,fr26,fr9,fr19,fr20,fr37,fr27,fr33,fr46,fr74],[54,91109772,10684818,563536632,38534832,131385942,119195946,668362920,(-102243247),17744940,3974800,52087914,745275,73828337,128622384]⟩,⟨[fr255,fr1,fr14,fr16,fr3,fr24,fr5,fr25,fr26,fr8,fr9,fr19,fr20,fr34,fr69],[16,26995488,3165872,96906724,11417728,139118000,22676880,818832,55745692,38110336,114675388,(-49570815),5257760,1987400,53551708]⟩,⟨[fr255,fr1,fr14,fr3,fr5,fr39,fr6,fr8,fr19,fr20,fr37,fr34,fr70,fr71,fr58],[5574,9404553132,1102910658,3977650992,8185318668,22821389667,64990080870,46056989337,(-4054117382),1831672140,732104716,714006368,64354409260,2239605934,38998875020]⟩]
private theorem frk11:FQ.allOk 14 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr255,fr1,fr14,fr3,fr5,fr6,fr26,fr8,fr19,fr20,fr37,fr70,fr61,fr257,fr42],[206,347566908,40760602,147003248,302507292,748136564,1653721466,875281320,(-293127289),67693660,56755614,1937623136,851334210,119091292,3278192084]⟩,⟨[fr255,fr1,fr14,fr73,fr2,fr3,fr25,fr9,fr19,fr20,fr37,fr27,fr34,fr70,fr44],[48,80986464,9497616,237673499,93188964,34253184,116787504,396615624,(-11548808),15773280,3477950,46300368,745275,318440424,114331008]⟩,⟨[fr255,fr1,fr14,fr3,fr5,fr6,fr26,fr8,fr19,fr20,fr37,fr70,fr71,fr61,fr72],[103,173783454,20380301,73501624,151253646,374068282,826860733,437640660,263210366,33846830,28377807,2607907610,59545646,425667105,1639096042]⟩,⟨[fr255,fr1,fr14,fr2,fr3,fr5,fr6,fr7,fr8,fr19,fr20,fr37,fr34,fr70,fr58],[194,327320292,38386198,1300673797,138439952,284885508,3200876107,938932137,1602988147,(-64760252),63750340,5390746,16011106,1388014140,1039916230]⟩,⟨[fr255,fr1,fr14,fr3,fr5,fr6,fr26,fr8,fr19,fr20,fr37,fr70,fr61,fr72,fr75],[103,173783454,20380301,73501624,151253646,374068282,826860733,437640660,263210366,33846830,28377807,2607907610,425667105,1639096042,59545646]⟩,⟨[fr255,fr1,fr14,fr15,fr16,fr3,fr4,fr77,fr25,fr26,fr78,fr259,fr79,fr80,fr21],[2,3374436,395734,169189520,158580624,1427216,496850,3858364,2936964,191631926,4866146,66238920,(-11770903),657220,4866146]⟩,⟨[fr255,fr1,fr14,fr16,fr17,fr3,fr35,fr26,fr8,fr9,fr78,fr259,fr79,fr80,fr22],[6,10123308,1187202,38222362,10148856,4281648,1001056,19577992,12150968,46748170,3448526,40469470,(-13012885),1971660,489494]⟩,⟨[fr255,fr1,fr14,fr15,fr16,fr3,fr5,fr25,fr36,fr26,fr9,fr78,fr79,fr80,fr37],[6,10123308,1187202,25668844,95031288,4281648,4930986,3879906,7145688,23180994,81929256,307062,(-11084333),1971660,496850]⟩,⟨[fr255,fr1,fr14,fr15,fr16,fr3,fr35,fr77,fr81,fr26,fr8,fr9,fr78,fr82,fr83],[4,6748872,791468,30890169,75840386,2854432,259459,13879856,244747,28552638,4260846,52434330,259459,7043610,1314440]⟩,⟨[fr260,fr14,fr2,fr43,fr62,fr23,fr4,fr5,fr6,fr84,fr89,fr90,fr98,fr91,fr92],[1,197867,17338349,7830144,54580,768188,248425,1468482,1618020,6484166,1687218,9404849,5622755,328610,5634334]⟩,⟨[fr260,fr15,fr2,fr62,fr23,fr4,fr77,fr25,fr89,fr90,fr98,fr19,fr83,fr12,fr92],[6,4892464,39188434,13295812,17577460,1490550,11575092,8810892,10123308,82365758,28844066,2672897,1971660,1187202,46774336]⟩,⟨[fr260,fr14,fr15,fr2,fr62,fr23,fr4,fr25,fr38,fr89,fr98,fr99,fr19,fr83,fr100],[6,1187202,16467556,74387678,13295812,17577460,1490550,8810892,11575092,10123308,17268974,46774336,2672897,1971660,35591422]⟩,⟨[fr260,fr14,fr15,fr2,fr62,fr23,fr4,fr77,fr25,fr89,fr90,fr98,fr102,fr103,fr92],[6,1187202,4892464,39188434,13295812,17577460,1490550,11575092,8810892,10123308,82365758,28844066,3242083,1971660,46774336]⟩,⟨[fr260,fr1,fr15,fr2,fr265,fr3,fr4,fr5,fr84,fr130,fr108,fr141,fr123,fr124,fr120],[18,30369924,101209590,140366454,5522199,12844944,4471650,26432676,51301200,18144714,24587582,99555695,63918666,3561606,5914980]⟩,⟨[fr260,fr1,fr16,fr62,fr23,fr4,fr5,fr123,fr157,fr109,fr158,fr272,fr67,fr275,fr46],[2,3374436,15771402,10778460,12205676,496850,2936964,7102074,(-695665),395734,657220,21937968,9732292,19039568,11245510]⟩,⟨[fr260,fr1,fr15,fr2,fr62,fr23,fr4,fr5,fr98,fr123,fr170,fr12,fr171,fr67,fr279],[6,10123308,51666800,85962770,13295812,17577460,1490550,8810892,28844066,21306222,2672897,1187202,1971660,29196876,46774336]⟩]
private theorem frk12:FQ.allOk 14 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr0,fr1,fr14,fr2,fr17,fr3,fr5,fr6,fr7,fr55,fr8,fr9,fr19,fr20,fr33,fr56],[2,1573410,281420,13780851,21203345,855298,3171548,28814911,9579409,19954960,15097076,1496234,(-4478055),702052,249437,19954960]⟩,⟨[fr0,fr1,fr14,fr3,fr5,fr57,fr6,fr7,fr26,fr8,fr9,fr19,fr20,fr33,fr58,fr59],[4,3146820,562840,1710596,6343096,36048333,13094858,4313830,29689976,15349164,2992468,(-8956110),1404104,498874,39909920,36048333]⟩,⟨[fr93,fr14,fr73,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr94,fr95,fr96,fr91,fr97],[15,2110650,205648530,73935084,41798323,46610981,59410602,65825337,3741555,23786610,27396625,11800575,106096047,2238861,5265390,74007606]⟩,⟨[fr93,fr73,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr94,fr95,fr19,fr83,fr12,fr97],[15,205648530,73935084,41798323,46610981,59410602,65825337,3741555,23786610,27396625,11800575,106096047,18035031,5265390,2110650,74007606]⟩,⟨[fr93,fr14,fr73,fr2,fr43,fr3,fr35,fr25,fr38,fr36,fr94,fr104,fr101,fr105,fr106,fr20],[2,281420,23546998,49436568,29568814,855298,498874,3171548,3118932,498874,1573410,5589222,3373932,22448942,2981433,702052]⟩,⟨[fr93,fr14,fr73,fr2,fr3,fr35,fr25,fr38,fr36,fr94,fr98,fr104,fr101,fr105,fr107,fr83],[2,281420,53115812,49436568,855298,498874,3171548,3118932,498874,1573410,29568814,5589222,3373932,22448942,2981433,702052]⟩,⟨[fr88,fr1,fr73,fr2,fr62,fr23,fr4,fr5,fr6,fr38,fr90,fr108,fr109,fr113,fr111,fr114],[3,2360115,41129706,4919336,4668108,5951055,748311,4757322,417047,16855022,38594456,2280172,422130,12334601,1053078,12334601]⟩,⟨[fr88,fr1,fr73,fr2,fr62,fr23,fr4,fr5,fr6,fr38,fr90,fr108,fr117,fr12,fr116,fr114],[3,2360115,41129706,4919336,4668108,5951055,748311,4757322,417047,16855022,38594456,2280172,12334601,422130,1053078,12334601]⟩,⟨[fr88,fr1,fr73,fr2,fr62,fr23,fr4,fr5,fr6,fr38,fr90,fr108,fr121,fr119,fr120,fr114],[3,2360115,41129706,4919336,4668108,5951055,748311,4757322,417047,16855022,38594456,2280172,12334601,422130,1053078,12334601]⟩,⟨[fr88,fr73,fr2,fr62,fr23,fr4,fr5,fr25,fr7,fr89,fr108,fr141,fr142,fr100,fr143,fr114],[3,32050743,13346847,4668108,5951055,748311,1077816,3679506,9078963,2360115,2280172,8427511,422130,5941623,1053078,3581364]⟩,⟨[fr93,fr1,fr14,fr73,fr16,fr62,fr23,fr4,fr25,fr36,fr95,fr150,fr151,fr152,fr79,fr153],[7,5506935,984970,66052820,18220999,59170290,2330845,1746059,11100418,5384813,45533402,29916494,3822121,(-35301307),9180772,2457182]⟩,⟨[fr93,fr1,fr14,fr73,fr2,fr16,fr18,fr62,fr4,fr5,fr95,fr150,fr152,fr154,fr155,fr67],[5,3933525,703550,46607731,2703249,4800566,2727423,41745313,1247185,7928870,31431824,21941779,(-24669202),6011677,1755130,27396625]⟩,⟨[fr93,fr1,fr14,fr73,fr2,fr16,fr62,fr23,fr4,fr77,fr95,fr152,fr154,fr155,fr132,fr156],[5,3933525,703550,68549510,24645028,4800566,19803534,21941779,1247185,27396625,31431824,(-24669202),6011677,1755130,7928870,24669202]⟩,⟨[fr93,fr1,fr73,fr16,fr18,fr62,fr23,fr4,fr5,fr95,fr152,fr157,fr109,fr158,fr67,fr159],[3,2360115,65774734,22596362,29588538,16811126,18094073,748311,4757322,48433128,(-29588538),6071509,422130,1053078,16437975,24645028]⟩,⟨[fr93,fr1,fr73,fr2,fr16,fr62,fr23,fr4,fr77,fr95,fr152,fr157,fr109,fr158,fr132,fr156],[5,3933525,68549510,24645028,4800566,19803534,21941779,1247185,27396625,31431824,(-24669202),6011677,703550,1755130,7928870,24669202]⟩,⟨[fr93,fr1,fr73,fr2,fr62,fr23,fr4,fr5,fr95,fr152,fr170,fr12,fr171,fr67,fr136,fr173],[5,3933525,68549510,24645028,19803534,21941779,1247185,7928870,31431824,(-24669202),6011677,703550,1755130,27396625,(-4800566),(-24669202)]⟩,⟨[fr93,fr1,fr73,fr2,fr16,fr62,fr23,fr4,fr77,fr95,fr152,fr170,fr12,fr171,fr132,fr156],[5,3933525,68549510,24645028,4800566,19803534,21941779,1247185,27396625,31431824,(-24669202),6011677,703550,1755130,7928870,24669202]⟩,⟨[fr93,fr1,fr14,fr73,fr43,fr3,fr174,fr152,fr175,fr176,fr107,fr80,fr22,fr41,fr177,fr67],[2,1573410,281420,12281896,8567676,855298,12643538,40424984,5969910,37438448,6972425,702052,498874,739304,5808184,17586278]⟩,⟨[fr93,fr1,fr14,fr73,fr43,fr3,fr35,fr77,fr152,fr183,fr176,fr107,fr80,fr22,fr41,fr172],[90,70803450,12663900,645077034,196779440,38488410,14520460,413850550,54164810,267324668,1499946732,197595445,31592340,7928870,1296618460,652134298]⟩,⟨[fr93,fr1,fr14,fr73,fr43,fr3,fr35,fr36,fr174,fr152,fr175,fr176,fr107,fr80,fr41,fr184],[6,4720230,844260,64158070,10862496,2565894,1496622,4615554,16604720,46695228,20651598,48459472,8944299,2106156,1475418,9514644]⟩,⟨[fr93,fr1,fr14,fr73,fr16,fr3,fr25,fr98,fr152,fr176,fr107,fr80,fr27,fr185,fr186,fr187],[10,7867050,1407100,1095413904,463377494,4276490,27396625,629310594,520903060,1077619280,201817195,3510260,11538885,329004290,19189877,35885384]⟩,⟨[fr93,fr1,fr14,fr18,fr25,fr174,fr152,fr176,fr107,fr80,fr27,fr188,fr186,fr189,fr41,fr190],[538,423247290,75701980,2861823028,1473938425,466395464,2331627620,4724421392,873109615,188851988,620792013,3454765906,33949835,66297436,5472434874,230075162]⟩,⟨[fr93,fr1,fr14,fr73,fr18,fr3,fr25,fr174,fr152,fr176,fr107,fr80,fr27,fr189,fr41,fr191],[6,4720230,844260,60317633,16437975,42739101,16437975,21941779,49387362,32495504,5951055,2106156,6923331,1496622,99559860,40173207]⟩,⟨[fr93,fr1,fr14,fr73,fr2,fr3,fr5,fr152,fr175,fr176,fr107,fr80,fr186,fr136,fr173,fr67],[6,4720230,844260,82259412,20708444,2565894,9514644,25458764,53861038,72405424,13434165,2106156,748311,(-115884292),17975654,32875950]⟩,⟨[fr93,fr1,fr14,fr73,fr2,fr3,fr25,fr174,fr183,fr176,fr107,fr80,fr27,fr197,fr41,fr198],[30,23601150,4221300,250911794,13663950,12829470,82189875,12471850,94286022,434696168,67170825,10530780,34616655,3741555,572630400,109003572]⟩,⟨[fr93,fr1,fr14,fr73,fr3,fr25,fr98,fr174,fr152,fr176,fr107,fr80,fr27,fr202,fr203,fr204],[6,4720230,844260,39393238,2565894,16437975,97357090,55840344,157094412,112315344,20917275,2106156,6923331,17909730,2202770,1496622]⟩,⟨[fr93,fr1,fr14,fr43,fr3,fr25,fr98,fr174,fr152,fr176,fr107,fr80,fr27,fr202,fr203,fr204],[6,4720230,844260,39393238,2565894,16437975,57963852,55840344,157094412,112315344,20917275,2106156,6923331,17909730,2202770,1496622]⟩,⟨[fr93,fr1,fr14,fr73,fr3,fr35,fr38,fr36,fr98,fr174,fr152,fr175,fr176,fr83,fr205,fr22],[162,127446210,22795020,1906622232,69279138,26136828,351048624,131294122,485497114,702382348,2073349580,430069090,1917342960,56866212,355671801,14271966]⟩,⟨[fr93,fr1,fr14,fr73,fr16,fr18,fr3,fr25,fr152,fr175,fr176,fr83,fr205,fr27,fr188,fr186],[6,4720230,844260,40842524,53758960,2732790,2565894,16437975,25458764,33152594,72405424,2106156,13434165,6923331,20708444,748311]⟩,⟨[fr93,fr1,fr14,fr73,fr2,fr3,fr5,fr6,fr38,fr152,fr175,fr183,fr176,fr83,fr205,fr197],[6,4720230,844260,79249978,2732790,2565894,9514644,3992342,36868292,(-7483110),19414447,16470937,72405424,2106156,13434165,748311]⟩,⟨[fr93,fr1,fr14,fr73,fr3,fr25,fr98,fr174,fr152,fr176,fr83,fr205,fr27,fr202,fr203,fr204],[6,4720230,844260,39393238,2565894,16437975,97357090,55840344,157094412,112315344,2106156,20917275,6923331,17909730,2202770,1496622]⟩,⟨[fr93,fr1,fr14,fr43,fr3,fr25,fr98,fr174,fr152,fr176,fr83,fr205,fr27,fr202,fr203,fr204],[6,4720230,844260,39393238,2565894,16437975,57963852,55840344,157094412,112315344,2106156,20917275,6923331,17909730,2202770,1496622]⟩]
private theorem frk13:FQ.allOk 15 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr93,fr14,fr73,fr2,fr16,fr62,fr23,fr4,fr25,fr36,fr150,fr152,fr206,fr207,fr158,fr208],[5,703550,47726603,3822121,8646861,40626441,1118872,1247185,7928870,3846295,20822907,(-24669202),(-35365349),(-3933525),1755130,6011677]⟩,⟨[fr93,fr14,fr73,fr2,fr16,fr62,fr23,fr4,fr25,fr36,fr150,fr152,fr206,fr207,fr158,fr209],[5,703550,47726603,3822121,8646861,40626441,1118872,1247185,7928870,3846295,20822907,(-24669202),(-35365349),(-3933525),1755130,6011677]⟩,⟨[fr93,fr14,fr73,fr2,fr18,fr3,fr4,fr25,fr36,fr174,fr152,fr206,fr207,fr158,fr41,fr210],[6,844260,60317633,40173207,11822421,2565894,1496622,9514644,4615554,21941779,49387362,27775274,(-4720230),2106156,94944306,5951055]⟩,⟨[fr93,fr14,fr73,fr2,fr62,fr23,fr4,fr5,fr152,fr206,fr207,fr158,fr136,fr173,fr67,fr208],[5,703550,68549510,24645028,19803534,21941779,1247185,7928870,(-24669202),(-35365349),(-3933525),1755130,(-4800566),(-24669202),27396625,6011677]⟩,⟨[fr93,fr14,fr73,fr2,fr62,fr23,fr4,fr5,fr152,fr206,fr207,fr158,fr136,fr173,fr67,fr209],[5,703550,68549510,24645028,19803534,21941779,1247185,7928870,(-24669202),(-35365349),(-3933525),1755130,(-4800566),(-24669202),27396625,6011677]⟩,⟨[fr93,fr14,fr73,fr2,fr3,fr5,fr35,fr152,fr175,fr206,fr207,fr158,fr136,fr173,fr67,fr210],[6,844260,80762790,5742224,2565894,9514644,1496622,13485788,53861038,43739242,(-4720230),2106156,(-115884292),11989166,32875950,8944299]⟩,⟨[fr93,fr14,fr73,fr2,fr16,fr62,fr23,fr4,fr25,fr36,fr150,fr152,fr211,fr212,fr158,fr213],[5,703550,47726603,3822121,8646861,40626441,1118872,1247185,7928870,3846295,20822907,(-24669202),(-34054174),1311175,1755130,6011677]⟩,⟨[fr93,fr2,fr3,fr5,fr35,fr98,fr152,fr211,fr212,fr158,fr222,fr109,fr136,fr173,fr67,fr250],[2,46807862,855298,3171548,498874,26940108,22448942,51011576,524470,702052,(-2981433),281420,6246512,21950068,10958650,53861038]⟩,⟨[fr93,fr14,fr73,fr3,fr35,fr25,fr38,fr36,fr98,fr174,fr152,fr175,fr211,fr212,fr158,fr253],[18,2532780,225061698,7697682,4489866,28543932,1475418,13354856,32095682,49322354,139102072,62938406,135937956,4720230,6318468,26832897]⟩,⟨[fr93,fr14,fr73,fr2,fr62,fr23,fr4,fr25,fr36,fr94,fr174,fr150,fr152,fr175,fr254,fr158],[24,3377040,257186194,123394146,84770835,182469,5986488,38058576,18462216,3026176,24425483,47425971,7388262,47335866,15854744,8424624]⟩,⟨[fr255,fr1,fr14,fr2,fr17,fr3,fr5,fr6,fr7,fr55,fr8,fr9,fr19,fr20,fr33,fr56],[2,3374436,395734,12543226,21117325,1427216,2936964,27515866,9540776,19874000,13853691,2671960,(-4522861),657220,248425,19874000]⟩,⟨[fr255,fr1,fr14,fr2,fr3,fr5,fr57,fr25,fr26,fr8,fr9,fr19,fr20,fr33,fr58,fr59],[4,6748872,791468,1933354,2854432,4767466,40198877,1106462,38163104,8625830,5343920,(-9045722),1314440,496850,39748000,40198877]⟩,⟨[fr261,fr14,fr15,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr94,fr95,fr96,fr91,fr97],[30,5936010,168682650,145270512,91538474,91661548,113253396,134661636,7452750,44054460,48661460,50616540,224731446,7176753,9858300,140323008]⟩,⟨[fr261,fr15,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr94,fr95,fr19,fr83,fr12,fr97],[30,168682650,145270512,91538474,91661548,113253396,134661636,7452750,44054460,48661460,50616540,224731446,36751653,9858300,5936010,140323008]⟩,⟨[fr261,fr14,fr15,fr2,fr62,fr4,fr5,fr6,fr36,fr94,fr95,fr264,fr104,fr102,fr103,fr97],[16,3165872,140592842,90421176,39211034,3974800,23495712,107827768,61895368,26995488,98665994,50628762,4696362,6767787,5257760,61895368]⟩,⟨[fr261,fr14,fr2,fr43,fr3,fr35,fr25,fr38,fr36,fr94,fr98,fr104,fr101,fr105,fr103,fr82],[2,395734,49974100,14427024,1427216,496850,2936964,2367814,496850,3374436,15759614,3727638,4017254,23539660,657220,5003971]⟩,⟨[fr261,fr14,fr2,fr43,fr3,fr35,fr25,fr38,fr36,fr94,fr98,fr104,fr101,fr105,fr106,fr20],[2,395734,49974100,14427024,1427216,496850,2936964,2367814,496850,3374436,15759614,3727638,4017254,23539660,3032311,657220]⟩,⟨[fr261,fr14,fr2,fr43,fr3,fr35,fr25,fr38,fr36,fr94,fr98,fr104,fr101,fr105,fr107,fr83],[2,395734,49974100,14427024,1427216,496850,2936964,2367814,496850,3374436,15759614,3727638,4017254,23539660,3032311,657220]⟩,⟨[fr260,fr1,fr15,fr2,fr62,fr23,fr4,fr25,fr38,fr90,fr98,fr108,fr109,fr113,fr111,fr114],[3,5061654,8233778,13806671,3975009,6115833,745275,4405446,5787546,36121225,8634487,2672897,593601,11693584,985830,11693584]⟩,⟨[fr260,fr1,fr15,fr2,fr62,fr23,fr4,fr25,fr38,fr90,fr98,fr108,fr117,fr12,fr116,fr114],[3,5061654,8233778,13806671,3975009,6115833,745275,4405446,5787546,36121225,8634487,2672897,11693584,593601,985830,11693584]⟩,⟨[fr260,fr1,fr15,fr2,fr62,fr23,fr4,fr25,fr38,fr90,fr98,fr108,fr121,fr119,fr120,fr114],[3,5061654,8233778,13806671,3975009,6115833,745275,4405446,5787546,36121225,8634487,2672897,11693584,593601,985830,11693584]⟩,⟨[fr260,fr15,fr2,fr23,fr4,fr5,fr25,fr84,fr130,fr89,fr108,fr141,fr142,fr100,fr143,fr114],[6,33736530,40666437,4281648,1490550,4410375,4400517,15900036,2247903,10123308,7995800,25022057,1187202,17225814,1971660,7102182]⟩,⟨[fr261,fr1,fr14,fr16,fr62,fr23,fr4,fr25,fr36,fr95,fr98,fr150,fr151,fr152,fr79,fr153],[6,10123308,1187202,164562483,78252233,13191195,1490550,8810892,3858364,55753192,68407873,34671343,52325527,(-38529707),17815436,1971660]⟩,⟨[fr261,fr1,fr14,fr16,fr62,fr23,fr4,fr25,fr36,fr95,fr150,fr152,fr154,fr155,fr268,fr269],[9,15184962,1780803,23498515,75133240,1665202,2235825,13216338,5787546,59506269,39945255,(-45732801),11631479,2957490,90550050,84490219]⟩,⟨[fr261,fr1,fr14,fr15,fr2,fr62,fr23,fr4,fr25,fr36,fr98,fr152,fr176,fr154,fr155,fr270],[18,30369924,3561606,162717128,219304670,43745800,56590744,4471650,26432676,11575092,59523650,(-11575092),40768482,9947873,5914980,121031188]⟩,⟨[fr261,fr1,fr16,fr62,fr23,fr4,fr5,fr6,fr36,fr95,fr98,fr152,fr157,fr109,fr158,fr271],[3,5061654,108444005,21790445,23931269,745275,4405446,121684413,45427617,80202123,16868265,(-45427617),8907718,593601,985830,52325527]⟩,⟨[fr261,fr1,fr15,fr2,fr3,fr4,fr5,fr6,fr36,fr152,fr176,fr157,fr109,fr158,fr272,fr273],[2,3374436,11245510,35189812,1427216,496850,2936964,89421614,33051302,17577460,42256994,(-2038611),395734,657220,44887212,50628762]⟩,⟨[fr261,fr1,fr15,fr2,fr3,fr4,fr5,fr95,fr152,fr157,fr109,fr158,fr67,fr276,fr277,fr41],[4,6748872,22491020,70379624,2854432,993700,5873928,5260436,(-9732292),7144581,791468,1314440,19464584,9732292,44887212,66102604]⟩,⟨[fr261,fr1,fr2,fr62,fr23,fr4,fr5,fr95,fr98,fr152,fr157,fr109,fr158,fr67,fr276,fr136],[10,16872180,104651054,37751132,44887212,2484250,14684820,58038302,56227550,(-46774336),12250551,1978670,3286100,48661460,46774336,(-70519888)]⟩,⟨[fr261,fr1,fr15,fr2,fr16,fr62,fr23,fr4,fr77,fr95,fr152,fr157,fr109,fr158,fr132,fr156],[10,16872180,56227550,48423504,14292338,37751132,44887212,2484250,48661460,58038302,(-46774336),12250551,1978670,3286100,14684820,46774336]⟩,⟨[fr261,fr1,fr2,fr62,fr23,fr4,fr5,fr95,fr150,fr152,fr170,fr12,fr171,fr172,fr67,fr278],[8,13497744,18470140,56186504,4207236,1987400,11747856,29279836,28844066,(-28844066),8371207,1582936,2628880,88118444,38929168,73826106]⟩,⟨[fr261,fr1,fr15,fr2,fr16,fr62,fr23,fr4,fr77,fr95,fr152,fr170,fr12,fr171,fr132,fr156],[10,16872180,56227550,48423504,14292338,37751132,44887212,2484250,48661460,58038302,(-46774336),12250551,1978670,3286100,14684820,46774336]⟩]
private theorem frk14:FQ.allOk 15 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr261,fr1,fr14,fr73,fr16,fr3,fr98,fr152,fr175,fr176,fr107,fr80,fr22,fr177,fr67,fr280],[2,3374436,395734,36125056,156279936,1427216,9714398,2484250,44904210,12070574,7007111,657220,496850,6006336,16776464,40140418]⟩,⟨[fr261,fr1,fr14,fr16,fr3,fr98,fr152,fr183,fr176,fr107,fr80,fr22,fr177,fr67,fr198,fr292],[2,3374436,395734,65967296,1427216,99018598,2484250,26841682,119437302,29333161,657220,496850,6006336,16776464,31605474,89304200]⟩,⟨[fr261,fr1,fr14,fr15,fr2,fr3,fr152,fr176,fr293,fr80,fr22,fr177,fr41,fr67,fr294,fr295],[20,33744360,3957340,161116560,351898120,14272160,48661460,168343660,60053635,6572200,9732292,145811616,330513020,291623232,4763792,711050660]⟩,⟨[fr261,fr1,fr14,fr16,fr3,fr98,fr152,fr183,fr176,fr107,fr80,fr22,fr67,fr198,fr296,fr292],[6,10123308,1187202,210415088,4281648,309568994,2447470,83027686,358311906,94881743,1971660,489494,24301936,107329622,1001056,335483880]⟩,⟨[fr261,fr1,fr14,fr15,fr2,fr3,fr152,fr176,fr293,fr80,fr22,fr177,fr41,fr67,fr198,fr295],[4,6748872,791468,36987104,70379624,2854432,4968500,24141148,8437883,1314440,993700,12012672,66102604,33552928,9527584,89808420]⟩,⟨[fr261,fr1,fr14,fr43,fr3,fr35,fr77,fr174,fr152,fr176,fr107,fr80,fr22,fr41,fr278,fr172],[18,30369924,3561606,48388398,12844944,3003168,72905808,90666166,282344076,265942154,39038655,5914980,1468482,249073320,202221334,269120806]⟩,⟨[fr261,fr1,fr14,fr15,fr3,fr77,fr98,fr152,fr183,fr176,fr107,fr80,fr22,fr41,fr279,fr297],[2,3374436,395734,35721680,1427216,16776464,9714398,2484250,8980842,47993942,7007111,657220,496850,23336904,13744634,6006336]⟩,⟨[fr261,fr1,fr14,fr15,fr2,fr3,fr35,fr77,fr152,fr176,fr293,fr80,fr41,fr279,fr307,fr295],[4,6748872,791468,40961904,39574924,2854432,993700,19464584,993700,16191548,5456783,1314440,66102604,17477184,5873928,46085620]⟩,⟨[fr261,fr1,fr14,fr18,fr3,fr35,fr36,fr98,fr174,fr152,fr175,fr176,fr107,fr80,fr184,fr280],[84,141726312,16620828,223241640,59943072,20867700,54017096,413983352,338339399,758627161,230038559,462183834,127357062,27603240,123352488,417535167]⟩,⟨[fr261,fr1,fr14,fr16,fr3,fr35,fr98,fr152,fr183,fr176,fr107,fr80,fr184,fr198,fr67,fr292],[8,13497744,1582936,191329084,5708864,1987400,323534292,1987400,80536828,354530408,89757469,2628880,11747856,115491196,15433456,310512900]⟩,⟨[fr261,fr1,fr14,fr15,fr2,fr3,fr35,fr152,fr176,fr293,fr80,fr184,fr198,fr41,fr67,fr295],[4,6748872,791468,40961904,39574924,2854432,993700,993700,16191548,5456783,1314440,5873928,17477184,66102604,7716728,46085620]⟩,⟨[fr261,fr1,fr14,fr3,fr35,fr77,fr98,fr174,fr152,fr176,fr107,fr80,fr184,fr41,fr156,fr278],[8,13497744,1582936,5708864,1987400,15433456,50381203,43177017,94158640,44017508,12129244,2628880,11747856,81824005,37359811,39765254]⟩,⟨[fr261,fr1,fr14,fr15,fr3,fr35,fr77,fr98,fr152,fr183,fr176,fr107,fr80,fr184,fr41,fr279],[2,3374436,395734,31051290,1427216,496850,3858364,3255348,496850,4608562,26530022,3032311,657220,2936964,29795954,13347154]⟩,⟨[fr261,fr1,fr14,fr73,fr16,fr43,fr18,fr3,fr25,fr175,fr176,fr107,fr80,fr27,fr186,fr280],[2,3374436,395734,16473658,79765036,2758498,2484250,1427216,4866146,27514460,7102074,4522861,657220,1929182,248425,27719168]⟩,⟨[fr261,fr1,fr14,fr3,fr25,fr98,fr152,fr176,fr107,fr80,fr27,fr185,fr186,fr198,fr41,fr309],[62,104607516,12267754,44243696,150850526,88635722,974545805,2169255904,344035011,20373820,59804642,693707735,28083807,433732647,935954640,40765264]⟩,⟨[fr261,fr1,fr14,fr15,fr2,fr3,fr25,fr152,fr176,fr107,fr80,fr27,fr185,fr198,fr41,fr310],[2,3374436,395734,20977802,35189812,1427216,4866146,8788730,24679534,2038611,657220,1929182,8788730,18521022,33051302,496850]⟩,⟨[fr261,fr1,fr14,fr2,fr3,fr5,fr98,fr152,fr176,fr107,fr80,fr186,fr198,fr136,fr173,fr67],[2,3374436,395734,90825684,1427216,2936964,66069722,27514460,62130994,4522861,657220,248425,54824212,(-33018420),25030210,9732292]⟩,⟨[fr261,fr1,fr14,fr2,fr3,fr25,fr174,fr152,fr183,fr176,fr107,fr80,fr27,fr311,fr197,fr41],[18,30369924,3561606,75726664,12844944,43795314,101831010,283134780,1842372,230233674,40705749,5914980,17362638,39097448,2235825,381275666]⟩,⟨[fr261,fr1,fr14,fr15,fr2,fr3,fr25,fr98,fr174,fr152,fr176,fr107,fr80,fr27,fr202,fr204],[6,10123308,1187202,62927794,10126410,4281648,14598438,99153906,54431794,156456756,116492558,21021333,1971660,5787546,14291376,1490550]⟩,⟨[fr261,fr1,fr14,fr15,fr2,fr3,fr35,fr36,fr98,fr174,fr152,fr175,fr176,fr83,fr205,fr22],[18,30369924,3561606,4246064,127287048,12844944,3003168,24301936,199977382,92668278,264048476,18295600,221342506,5914980,39038655,1468482]⟩,⟨[fr261,fr1,fr14,fr2,fr3,fr25,fr38,fr98,fr152,fr175,fr183,fr176,fr83,fr205,fr27,fr197],[6,10123308,1187202,38274704,4281648,11061129,7074618,39097448,(-7452750),16971835,17585959,76744558,1971660,13568583,2250237,745275]⟩,⟨[fr261,fr1,fr14,fr15,fr2,fr3,fr25,fr98,fr174,fr152,fr176,fr83,fr205,fr27,fr202,fr204],[6,10123308,1187202,62927794,10126410,4281648,14598438,99153906,54431794,156456756,116492558,1971660,21021333,5787546,14291376,1490550]⟩,⟨[fr261,fr14,fr15,fr2,fr16,fr62,fr23,fr4,fr25,fr36,fr150,fr152,fr175,fr206,fr207,fr158],[3,593601,19170943,22024814,25817765,6277687,3813155,745275,4405446,1929182,2302678,(-4231860),12250551,(-2872263),(-5061654),985830]⟩,⟨[fr261,fr14,fr15,fr2,fr16,fr62,fr23,fr4,fr25,fr36,fr150,fr152,fr211,fr212,fr158,fr213],[30,5936010,289713838,24239324,62168834,234284584,13630448,7452750,44054460,19291820,121031188,(-140323008),(-207859266),16872180,9858300,36751653]⟩,⟨[fr261,fr15,fr2,fr62,fr23,fr4,fr5,fr36,fr174,fr150,fr175,fr211,fr212,fr158,fr222,fr109],[144,1171596896,711181128,474810546,151477338,35773200,211461408,233575008,148873796,213046380,172005966,(-246118784),80986464,47319840,35481867,28492848]⟩,⟨[fr261,fr14,fr15,fr2,fr3,fr35,fr25,fr36,fr98,fr174,fr152,fr175,fr211,fr212,fr158,fr253],[6,1187202,32090312,7674942,4281648,1490550,8810892,3858364,21299350,18162582,52119932,18499048,46146886,3374436,1971660,9096933]⟩,⟨[fr261,fr14,fr15,fr2,fr16,fr62,fr23,fr4,fr25,fr36,fr94,fr150,fr152,fr175,fr254,fr158],[3,593601,19170943,22024814,25817765,6277687,3813155,745275,4405446,1929182,2189391,2302678,(-4231860),12250551,2872263,985830]⟩]
private theorem frk15:FQ.allOk 15 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr93,fr1,fr73,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr95,fr108,fr109,fr110,fr111,fr112],[30,23601150,411297060,147870168,83596646,93221962,46681080,59510550,7483110,47573220,54793250,188590944,72140124,4221300,37003803,10530780,37003803]⟩,⟨[fr93,fr1,fr73,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr95,fr108,fr115,fr12,fr116,fr112],[30,23601150,411297060,147870168,83596646,93221962,46681080,59510550,7483110,47573220,54793250,188590944,72140124,37003803,4221300,10530780,37003803]⟩,⟨[fr93,fr1,fr73,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr95,fr108,fr118,fr119,fr120,fr112],[30,23601150,411297060,147870168,83596646,93221962,46681080,59510550,7483110,47573220,54793250,188590944,72140124,37003803,4221300,10530780,37003803]⟩,⟨[fr93,fr73,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr7,fr94,fr108,fr138,fr139,fr140,fr112],[9,121008792,43408920,22381291,27331835,14004324,17853165,2244933,14271966,15644533,2380326,7080345,21165972,1266390,60801237,3159234,10744092]⟩,⟨[fr218,fr2,fr62,fr23,fr4,fr55,fr219,fr220,fr221,fr158,fr222,fr109,fr41,fr67,fr223,fr56,fr224],[5,65774734,6093632,8231877,1247185,16460504,16460504,48205238,1311175,1755130,(-843274),703550,50039042,11538885,68549510,16460504,7928870]⟩,⟨[fr218,fr73,fr2,fr3,fr4,fr5,fr55,fr219,fr220,fr221,fr158,fr222,fr109,fr41,fr67,fr56,fr228],[2,27419804,35332848,855298,498874,3171548,16462454,16462454,39038600,524470,702052,(-1983685),281420,33186620,10958650,16462454,43883558]⟩,⟨[fr218,fr73,fr2,fr3,fr4,fr5,fr248,fr219,fr220,fr221,fr158,fr222,fr109,fr41,fr67,fr59,fr237],[8,109679216,141331392,3421192,1995496,12686192,21917300,(-21917300),(-19379832),2097880,2808208,14007039,1125680,132746480,43834600,21917300,87767116]⟩,⟨[fr261,fr1,fr15,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr95,fr108,fr109,fr110,fr111,fr112],[15,25308270,84341325,72635256,45769237,45830774,19875045,30579165,3726375,22027230,24330730,87057453,36751653,2968005,17540376,4929150,17540376]⟩,⟨[fr261,fr1,fr15,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr95,fr108,fr115,fr12,fr116,fr112],[15,25308270,84341325,72635256,45769237,45830774,19875045,30579165,3726375,22027230,24330730,87057453,36751653,17540376,2968005,4929150,17540376]⟩,⟨[fr261,fr1,fr15,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr95,fr108,fr118,fr119,fr120,fr112],[15,25308270,84341325,72635256,45769237,45830774,19875045,30579165,3726375,22027230,24330730,87057453,36751653,17540376,2968005,4929150,17540376]⟩,⟨[fr261,fr15,fr2,fr16,fr18,fr62,fr23,fr4,fr5,fr36,fr94,fr122,fr109,fr138,fr139,fr140,fr112],[15,84341325,72635256,45769237,45830774,56626698,67330818,3726375,22027230,24330730,25308270,73503306,215079,2752926,112365723,4929150,17540376]⟩,⟨[fr312,fr1,fr14,fr15,fr2,fr3,fr25,fr313,fr248,fr219,fr175,fr314,fr83,fr205,fr27,fr185,fr186],[12,20246616,2374404,7401589,98958819,8563296,29196876,19538635,19538635,55438336,49576953,153489116,3943320,27137166,11575092,60071471,1490550]⟩]
private theorem frk16:FQ.allOk 16 frc16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG32_skip_0_63:MixRules62 .skip 32 ⟨18094073,17666424,-16593310,3967370,9743182,-13709952,-4263857,0,786705,50,249437,1585774,-3581316,0,0,140710,351026⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 0 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.pos ezr erz z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 1 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.so h.limit h.pay.pos ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 3 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 4 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hr h.bi ut ezr erz z0x0 z0x1 d0x0 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 5 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 6 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d0x0 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.pos h.pay.floor ezr erz z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi av ez ezr erz z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 9 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 11 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un ue ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 12 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (62) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 13 ζ h.q.hc h.q.hX h.q.hr h.bi re ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 14 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.limit ut z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 15 ζ h.q.hc h.q.hX h.q.hv.1 h.bi ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d5x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.he.1 h.q.hv.2 z0x0 d0x0 d1x3 d2x0 d3x0 d3x1 vr
     ·rcases step53 a (2) with d3x0|d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 0 ζ h.q.hc h.q.hX h.q.hi h.q.hr h.bi h.pay.pole.1 un ue ay ezr erz z0x0 z0x1 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 1 ζ h.q.hc h.q.hX h.bi h.pay.pole.1 h.oddLimit un ue ez ezr erz z0x0 z0x1 d1x3 d3x0 d4x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 16 ζ h.q.hc h.q.hX h.bi h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 p (88) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 ez z0x0 d0x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 17 ζ h.q.hc h.q.hX h.q.hv.1 h.bi ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 1 ζ h.q.hc h.q.hX h.q.hi h.bi re ut ez erz z0x0 z0x1 d1x0 d4x0 d5x0
    ·rcases step53 k (8) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 18 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x0
     ·rcases step53 p (87) with d3x0|d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 19 ζ h.q.hc h.q.hX h.bi h.pay.pole.1 re un ezr z0x0 z0x1 d0x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 r (1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 20 ζ h.q.hc h.q.hX h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d5x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 22 ζ h.q.hc h.q.hX h.q.hi h.bi h.pay.pole.1 un ue ezr z0x0 z0x1 d0x0 d1x3 d2x0 d4x0
       ·rcases step53 p (88) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 23 ζ h.q.hc h.q.hX h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut erz z0x0 z0x1 d1x0 d2x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 24 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.limit ut ezr erz z0x0 z0x1 d1x0 d4x0 d5x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 25 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.pos um ut ez erz az z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 26 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.floor ez ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 27 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut av ez ezr erz z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 28 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.floor um rb ez ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 29 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un uv uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 2 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 30 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 31 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv cm ie gr z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 0 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv cm gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 4 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.pay.floor ut uv av cm gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 5 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un uk ue hk g0x0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.hv.1 h.b0 h.so d1x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 hk g0x0 wax1 wax2 d0x0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 3 ζ h.q.hc h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 re hs g0x0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos uk ur hk g0x0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hs g0x0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av ue cm hs xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ue cm hs rv xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos ut av hg la hw high.eq wax0 wax2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 d0x1 d0x2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (12) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv g0x0 wax0 wax2 wax3 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax2 wax3 d0x1 d0x2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (22) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 wax2 d0x1 d0x2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.modT (by decide) (6) with d2x0|d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d2x0 d3x0
        ·rcases step53 r (22) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.hv.1 h.q.hv.2 hg ie lm d3x2 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.pay.floor um high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.pay.floor av lm high.eq high.w2 g0x0 wax0 y7 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x4
     ·rcases step53 p (213) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 20 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 b (0) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 21 ζ h.q.hc h.q.hX h.q.ha ut lm high.eq g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi ut lm high.eq g0x0 wax0 y7 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 high.eq high.w2 g0x0 wax0 y7 d0x3 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (21) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 24 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut lm high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 25 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 26 ζ h.q.hc h.q.hX h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 27 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 29 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 un uv high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 30 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 31 ζ h.q.hc h.q.hX h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 0 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 1 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 2 ζ h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.pay.pos ut av lm high.eq g0x0 g0x1 y d0x0 d1x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 3 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 4 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 5 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 h.pay.floor high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 6 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 d2x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 4 ζ h.q.hi h.b0 h.so h.pay.pos ay high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 r (64) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 8 ζ h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y d0x0 d0x2 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 5 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ay high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d4x0 d6x0
        ·rcases step53 k (64) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 h.q.hv.1 h.b0 h.so ay high.eq g0x0 d0x0 d3x0 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 9 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 ay ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 ay ie lm high.eq d4x0 d5x1
       ·rcases step53 k (64) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 2 h.q.hv.1 h.b0 h.so ya high.eq g0x0 d0x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 10 ζ h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 6 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ya high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d4x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos um g0x0 g0x1 y d0x0 d0x2 d1x0 d2x1 d3x0
    ·rcases splitGap53 h.q.hp (by decide) (32) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 7 ζ h.q.hi h.bi h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 8 ζ h.q.hX h.q.he.2 h.bi h.pay.floor ut uv av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 9 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut av cm lm la high.eq high.w2 g0x1 y
theorem mixG32_skip_1_63:MixRules62 .skip 32 ⟨18308514,17594906,-16525651,4077222,9577654,-13654276,-4711508,0,1687218,19277031,248425,1468482,-3551037,0,0,197867,328610⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 4 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un ue erz z0x0 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 12 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.pos ezr erz z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.so h.limit h.pay.pos ut ez z0x0 z0x1 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 14 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.limit h.pay.pos ut erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 15 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 16 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hr h.bi ut ez ezr erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 17 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 18 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d0x0 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 19 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.pos h.pay.floor ezr erz z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 20 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi av ezr erz az z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 21 ζ h.q.hc h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 22 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.limit h.pay.pos ut erz z0x0 z0x1 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 23 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.limit h.pay.pole.1 re un ue ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 24 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hr h.bi re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (62) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 25 ζ h.q.hc h.q.hX h.q.hr h.bi re ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 26 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.limit ut z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 27 ζ h.q.hc h.q.hX h.q.hv.1 h.bi ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d5x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.he.1 h.q.hv.2 z0x0 d0x0 d1x3 d2x0 d3x0 d3x1 vr
     ·rcases step53 a (2) with d3x0|d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 10 ζ h.q.hc h.q.hX h.q.hi h.q.hr h.bi h.pay.pole.1 un ue ay ezr erz z0x0 z0x1 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 11 ζ h.q.hc h.q.hX h.q.hi h.bi h.pay.pole.1 h.oddLimit ut ez ezr erz z0x0 z0x1 d1x3 d3x0 d4x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 28 ζ h.q.hc h.q.hX h.bi h.limit ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 r (1) with d5x0|d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 5 h.q.hv.1 ez erz z0x0 d0x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 5 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.bi re ut erz z0x0 z0x1 d1x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 29 ζ h.q.hc h.q.hX h.q.hv.1 h.bi ut ez erz z0x0 z0x1 d0x0 d1x0 d1x3 d4x0 d5x0
    ·rcases step53 k (8) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 30 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.limit h.pay.pole.1 ut ez ezr erz z0x0 z0x1 d1x3 d2x0
     ·rcases step53 p (87) with d3x0|d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk11 31 ζ h.q.hc h.q.hX h.bi h.pay.pole.1 re un ezr z0x0 z0x1 d0x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 p (86) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 0 ζ h.q.hc h.q.hX h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut erz z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d6x0
        ·rcases step53 r (1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 2 ζ h.q.hc h.q.hX h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut erz z0x0 z0x1 d1x0 d2x0 d5x0 d6x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 3 ζ h.q.hc h.q.hX h.q.hi h.bi h.pay.pole.1 un ue ezr z0x0 z0x1 d0x0 d1x3 d2x0 d4x0
       ·rcases step53 r (1) with d5x0|d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 4 ζ h.q.hc h.q.hX h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ezr z0x0 z0x1 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut erz z0x0 z0x1 d1x0 d2x0 d3x0 d5x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.pos um ut ez az hz.hw z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 6 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hr h.bi h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut av ez erz az z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.floor um rb ez ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 9 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 un uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 12 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 10 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um ut cm hg ie z0x0 z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 13 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 11 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv cm ie gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 12 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um ut cm hg ie z0x0 z0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 14 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.pay.pos h.pay.pole.1 un av cm hg ef gr z0x0 z0x2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 15 ζ h.q.hX h.q.hi h.q.hv.2 h.bi h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 16 ζ h.q.hX h.q.hi h.q.hv.2 h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 17 ζ h.q.hX h.q.hi h.q.hv.2 h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 7 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 18 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hs hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 19 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hs wax0 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 9 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 20 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hs wax0 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 uk ur hs rv g0x0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 10 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hk hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 21 ζ h.q.he.1 h.q.hi h.so h.pay.pos h.pay.pole.1 ut uk ur cm hs rv xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 22 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.pay.pos ut av hg ie la hw high.eq wax0 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 23 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.pay.pos ut av hg la high.eq wax0 wax1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 24 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut av ie high.eq g0x0 wax0 wax1 d0x0
   ·rcases step53 r (25) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 25 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax2 wax3 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 a (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 un av high.eq g0x0 wax0 wax2 wax3 d0x0 d2x0
      ·rcases step53 k (19) with d3x0|d3x0
       ·rcases step53 e (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 h.b0 h.so ie wax0 d0x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 14 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 wax3 d0x0 d1x0 d3x0 d4x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 27 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 wax3 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 28 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax2 wax3 d1x0 d2x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 29 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax2 wax3 d1x1 d1x2
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 30 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 31 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases splitGap53 h.modT (by decide) (6) with d1x0|d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi ie high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d3x0 d4x0
         ·rcases step53 p (94) with d5x0|d5x0
          ·rcases step53 a (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 3 h.q.he.1 high.eq g0x0 wax0 d0x1 d1x0 d3x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d6x0 d7x0
            ·rcases step53 k (34) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 1 ζ h.q.hc h.q.hX h.q.hv.1 h.bi ie high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d3x0 d4x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d5x0 d8x0
          ·rcases step53 k (34) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 3 ζ h.q.hc h.q.hX h.q.hv.1 h.bi ie high.eq high.w5 g0x0 wax0 y7 d0x1 d3x0 d4x0 d5x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
         ·rcases step53 r (22) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.hv.1 h.q.hv.2 hg ie lm d3x2 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 5 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.pay.floor um lm high.eq g0x0 wax0 y7 d0x1 d2x0 d4x0 d5x0
         ·rcases step53 T (25) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (5) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 6 ζ h.q.hc h.q.hX h.q.he.1 h.bi um ie high.eq high.w5 g0x0 wax0 y7 d0x1 d2x0 d4x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 d3x0 d5x0 d6x0
          ·rcases step53 k (34) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 g0x0 wax0 d4x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor um high.eq g0x0 eq7 y7 d2x0 d4x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x4
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 8 ζ h.q.hc h.q.hX h.q.ha h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x0 d2x0
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 k (34) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 9 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.pay.floor ie high.eq high.w5 g0x0 wax0 y7 d1x0 d2x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor high.eq g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d5x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 11 ζ h.q.hc h.q.hX h.bi h.pay.floor um ie lm high.eq g0x0 wax0 y7 d1x0 d3x0 d4x2 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 12 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.pay.floor um ie high.eq high.w5 g0x0 wax0 y7 d1x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 un d1x0 d3x4
     ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi ut high.w2 g0x0 wax0 y7 d0x0 d0x3 d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (239) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 14 ζ h.q.hc h.q.hX h.bi ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut high.eq g0x0 wax0 y7 d0x0 d0x1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 16 ζ h.q.hc h.q.hX h.q.hi h.bi h.pay.pole.1 ie high.eq g0x0 wax0 y7 d0x3 d1x0 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 17 ζ h.q.hc h.q.hX h.q.hi h.bi ut lm high.eq high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 19 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut yn ya high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 20 ζ h.q.hc h.q.hX h.q.hi h.bi ut uv ie high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 21 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 21 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 22 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 23 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 24 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 av lm la high.w2 g0x0 g0x1 y d0x0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 25 ζ h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 26 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos ut av cm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
