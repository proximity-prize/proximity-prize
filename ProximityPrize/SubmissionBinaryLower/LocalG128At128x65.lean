import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1752136721 (.sub (.v 0) (.v 1))) (.mul 1785732728 (.v 1))) (.mul (-1677375912) (.v 2))) (.mul 390810479 (.v 3))) (.mul 995062149 (.sub (.v 4) (.v 5)))) (.mul 311086734 (.v 6))) (.mul (-286522328) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 25213514 (.v 9))) (.mul 188345043 (.v 10))) (.mul 15000010000 (.v 11))) (.mul 51389283 (.v 12))) (.mul 11355087 (.v 13))) (.mul 37565320 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr9:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 128)) (.v 14)


private noncomputable def fr20:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))


private noncomputable def fr23:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr24:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr25:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def fr26:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr27:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr29:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr30:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr31:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fr32:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fr33:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr34:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def fr35:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr37:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr38:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr39:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr42:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr43:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr44:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr45:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr46:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr47:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 128)
private noncomputable def fr48:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr50:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr51:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def fr52:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr53:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def fr54:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr55:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr56:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr57:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr58:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr59:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr60:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr61:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr62:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 128))
private noncomputable def fr63:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 128))
private noncomputable def fr64:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 128))
private noncomputable def fr65:FQ.R:=.le (.mul (-8) (.k 128)) (.v 13)
private noncomputable def fr66:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def fr67:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr68:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr69:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr70:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr71:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr72:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr73:FQ.R:=.le (.mul (-12) (.k 128)) (.v 13)

private noncomputable def fr75:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr76:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr77:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fr78:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr79:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fr80:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fr81:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr82:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1752136721 (.sub (.v 0) (.v 1))) (.mul 1785732728 (.v 1))) (.mul (-1677375912) (.v 2))) (.mul 390810479 (.v 3))) (.mul 995062149 (.sub (.v 4) (.v 5)))) (.mul 311086734 (.v 6))) (.mul (-286522328) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 10 (.v 6))) (.mul 25213514 (.v 9))) (.mul 188345043 (.v 10))) (.mul (-533136835) (.v 11))) (.mul 15000010000 (.v 12))) (.mul 51389283 (.v 13))) (.mul 11355087 (.v 14))) (.mul 37565320 (.v 15))) (.k 0)
private noncomputable def fr83:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def fr84:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr85:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def fr86:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr87:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr88:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr89:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr90:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr91:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)

private noncomputable def fr93:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr94:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr95:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr96:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr97:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def fr98:FQ.R:=.le (.mul 2 (.k 128)) (.v 0)
private noncomputable def fr99:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fr100:FQ.R:=.le (.mul 2 (.k 128)) (.v 11)
private noncomputable def fr101:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr102:FQ.R:=.eq (.v 11) (.mul 3 (.k 128))
private noncomputable def fr103:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr104:FQ.R:=.le (.mul 4 (.k 128)) (.v 11)
private noncomputable def fr105:FQ.R:=.le (.mul 4 (.k 128)) (.v 8)
private noncomputable def fr106:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fr107:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr108:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fr109:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr110:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 128))) (.v 14)
private noncomputable def fr111:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr112:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def fr114:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr115:FQ.R:=.le (.mul 5 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr116:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)

private noncomputable def fr118:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr119:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr120:FQ.R:=.le (.mul (-5) (.k 128)) (.v 14)
private noncomputable def fr121:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr122:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fr123:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def fr124:FQ.R:=.le (.mul 2 (.k 128)) (.v 13)
private noncomputable def fr125:FQ.R:=.le (.mul 0 (.k 128)) (.v 15)
private noncomputable def fr126:FQ.R:=.le (.mul 4 (.k 128)) (.v 13)
private noncomputable def fr127:FQ.R:=.le (.mul 6 (.k 128)) (.v 15)
private noncomputable def fr128:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fr129:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr130:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fr131:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr132:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def fr133:FQ.R:=.le (.v 1) (.mul 2 (.k 128))
private noncomputable def fr134:FQ.R:=.le (.v 1) (.mul 3 (.k 128))
private noncomputable def fr135:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr136:FQ.R:=.le (.mul 2 (.k 128)) (.v 14)
private noncomputable def fr137:FQ.R:=.le (.v 17) (.mul 2 (.k 128))
private noncomputable def fr138:FQ.R:=.le (.v 16) (.mul 2 (.k 128))
private noncomputable def fr139:FQ.R:=.le (.mul 9 (.k 128)) (.v 14)
private noncomputable def fr140:FQ.R:=.le (.v 17) (.mul 3 (.k 128))
private noncomputable def fr141:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 11)) (.k 128))
private noncomputable def fr142:FQ.R:=.le (.v 16) (.mul 3 (.k 128))
private noncomputable def fr143:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def fr144:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 128))
private noncomputable def fr145:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr146:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def fr147:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr148:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr149:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr150:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr151:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr152:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr153:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr154:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 128))
private noncomputable def fr155:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def fr156:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr157:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr158:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr159:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def fr160:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr161:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr162:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr163:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr164:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr165:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr166:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 128))
private noncomputable def fr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 128))


private noncomputable def fr170:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr171:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr172:FQ.R:=.le (.mul (-9) (.k 128)) (.v 14)
private noncomputable def fr173:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 128))



private noncomputable def fr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 128))
private noncomputable def fr178:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fr179:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr180:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fr181:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr182:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr183:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 128))
private noncomputable def fr184:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 57))
private noncomputable def fr185:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 128))
private noncomputable def fr186:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fr187:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr188:FQ.R:=.le (.mul 2 (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr189:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr190:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr191:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr192:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr193:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 8)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr194:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr195:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 128))
private noncomputable def fr196:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 128))
private noncomputable def fr198:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fr199:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fr200:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr201:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr202:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def fr203:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fr204:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr205:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr206:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr207:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 128))
private noncomputable def fr208:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr209:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def fr210:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr211:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 42))
private noncomputable def fr212:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr213:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr214:FQ.R:=.le (.v 9) (.k 399)
private noncomputable def fr215:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 9)
private noncomputable def fr216:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr217:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fr218:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def fr219:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr220:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr221:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 42))
private noncomputable def fr222:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr223:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr224:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr225:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr226:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr227:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr228:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr229:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr230:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def fr231:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))

private noncomputable def fr233:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr234:FQ.R:=.eq (.v 11) (.mul 2 (.k 128))
private noncomputable def fr235:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1802593089 (.sub (.v 0) (.v 1))) (.mul 1768905007 (.v 1))) (.mul (-1743951436) (.v 2))) (.mul 363839649 (.v 3))) (.mul 1008932842 (.sub (.v 4) (.v 5)))) (.mul (-1372765471) (.v 6))) (.mul (-437178894) (.sub (.v 7) (.v 5)))) (.mul 136399384 (.v 8))) (.mul 24975330 (.v 9))) (.mul 164492572 (.v 10))) (.mul 10000 (.v 11))) (.mul 228835 (.v 12))) (.mul 40767809 (.v 13))) (.mul 28639667 (.v 14))) (.k 0)
private noncomputable def fr236:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr237:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr238:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fr239:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr240:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr241:FQ.R:=.le (.add (.sub (.v 2) (.mul 2 (.v 1))) (.k 1)) (.v 0)
private noncomputable def fr242:FQ.R:=.le (.v 0) (.sub (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr243:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr244:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def fr245:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr246:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr247:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1802593089 (.sub (.v 0) (.v 1))) (.mul 1768905007 (.v 1))) (.mul (-1743951436) (.v 2))) (.mul 363839649 (.v 3))) (.mul 1008932842 (.sub (.v 4) (.v 5)))) (.mul (-1372765471) (.v 6))) (.mul (-437178894) (.sub (.v 7) (.v 5)))) (.mul 136399384 (.v 8))) (.mul 1743981446 (.v 6))) (.mul 24975330 (.v 9))) (.mul 164492572 (.v 10))) (.mul (-380967774) (.v 11))) (.mul 10000 (.v 12))) (.mul 228835 (.v 13))) (.mul 40767809 (.v 14))) (.mul 28639667 (.v 15))) (.k 0)
private noncomputable def fr248:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr249:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def fr250:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 128))) (.v 15)
private noncomputable def fr251:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def fr252:FQ.R:=.le (.mul (-5) (.k 128)) (.v 15)
private noncomputable def fr253:FQ.R:=.le (.mul 2 (.k 128)) (.v 15)
private noncomputable def fr254:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fr255:FQ.R:=.le (.mul 9 (.k 128)) (.v 15)
private noncomputable def fr256:FQ.R:=.le (.mul 3 (.k 128)) (.v 14)
private noncomputable def fr257:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 128))) (.v 14)
private noncomputable def fr258:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 17))) (.v 15)
private noncomputable def fr259:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 128))) (.v 14)
private noncomputable def fr260:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 16))) (.v 15)
private noncomputable def fr261:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def fr262:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 4 (.k 128))
private noncomputable def fr263:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 50))
private noncomputable def fr264:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr265:FQ.R:=.le (.v 4) (.k 102)
private noncomputable def fr266:FQ.R:=.le (.mul 2 (.add (.k 50) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr267:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr268:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 4)
private noncomputable def fr269:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 51))
private noncomputable def fr270:FQ.R:=.le (.mul 2 (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr271:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr272:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 1))
private noncomputable def fr273:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 4 (.k 128))
private noncomputable def fr274:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr275:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 51))
private noncomputable def fr276:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 128))
private noncomputable def fr277:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr278:FQ.R:=.le (.mul (-8) (.k 128)) (.v 15)
private noncomputable def fr279:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 24))
private noncomputable def fr280:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr282:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 1))
private noncomputable def fr283:FQ.R:=.eq (.v 7) (.k 128)
private noncomputable def fr284:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 4)))
private noncomputable def fr285:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 0)) (.mul 4 (.v 4))) (.v 8)) (.v 3))) (.mul 18 (.v 6))) (.mul 10 (.v 2))) (.v 5)
private noncomputable def fr286:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 1) (.v 3))
private noncomputable def fr287:FQ.R:=.le (.v 6) (.k 96)
private noncomputable def fr288:FQ.R:=.le (.v 5) (.k 398)
private noncomputable def fr289:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr290:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr291:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr292:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr293:FQ.R:=.le (.v 10) (.k 96)
private noncomputable def fr294:FQ.R:=.le (.v 3) (.k 138)
private noncomputable def fr295:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 128))
private noncomputable def fr296:FQ.R:=.le (.v 9) (.k 398)
private noncomputable def fr297:FQ.R:=.le (.add (.k 138) (.k 1)) (.v 3)
private noncomputable def fr298:FQ.R:=.le (.add (.k 398) (.k 1)) (.v 9)
private noncomputable def fr299:FQ.R:=.le (.add (.k 96) (.k 1)) (.v 10)
private noncomputable def fr300:FQ.R:=.le (.add (.k 96) (.k 1)) (.v 1)
private noncomputable def fr301:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 24))
private noncomputable def fr302:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr303:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr304:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr305:FQ.R:=.le (.v 2) (.k 86)
private noncomputable def fr306:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 43))
private noncomputable def fr307:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 4)
private noncomputable def fr308:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr309:FQ.R:=.le (.v 9) (.k 1039)
private noncomputable def fr310:FQ.R:=.le (.add (.k 1039) (.k 1)) (.v 9)
private noncomputable def fr311:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 128))
private noncomputable def fr312:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 128))
private noncomputable def fr313:FQ.R:=.le (.mul 17 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr314:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1789390868 (.sub (.v 0) (.v 1))) (.mul 1849378115 (.v 1))) (.mul (-1737634197) (.v 2))) (.mul 376005476 (.v 3))) (.mul 1059449653 (.sub (.v 4) (.v 5)))) (.mul (-1435439129) (.v 6))) (.mul (-280149330) (.sub (.v 7) (.v 5)))) (.mul 40367016 (.v 8))) (.mul 26115201 (.v 9))) (.mul 38066788 (.v 10))) (.mul 100 (.v 11))) (.mul 55429383 (.v 12))) (.mul 29017543 (.v 13))) (.mul 14766804 (.v 14))) (.k 0)
private noncomputable def fr315:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr316:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr317:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr318:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr319:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr320:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr321:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1789390868 (.sub (.v 0) (.v 1))) (.mul 1849378115 (.v 1))) (.mul (-1737634197) (.v 2))) (.mul 376005476 (.v 3))) (.mul 1059449653 (.sub (.v 4) (.v 5)))) (.mul (-1435439129) (.v 6))) (.mul (-280149330) (.sub (.v 7) (.v 5)))) (.mul 40367016 (.v 8))) (.mul 1552814539 (.v 6))) (.mul 26115201 (.v 9))) (.mul 38066788 (.v 10))) (.mul (-571470244) (.v 11))) (.mul 100 (.v 12))) (.mul 55429383 (.v 13))) (.mul 29017543 (.v 14))) (.mul 14766804 (.v 15))) (.k 0)
private noncomputable def fr322:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr323:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 127))
private noncomputable def fr324:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr325:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.neg (.k 49)))
private noncomputable def fr326:FQ.R:=.le (.mul 128 (.add (.neg (.k 49)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr327:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr328:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr329:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 13)
private noncomputable def fr330:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr331:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr332:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr333:FQ.R:=.le (.v 7) (.k 141)
private noncomputable def fr334:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 7)
private noncomputable def fr335:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr336:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 46))
private noncomputable def fr337:FQ.R:=.le (.mul 4 (.add (.k 46) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr338:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 2))
private noncomputable def fr339:FQ.R:=.eq (.v 8) (.k 128)
private noncomputable def fr340:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 5))) (.mul 6 (.k 128))
private noncomputable def fr341:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 9)) (.v 4))) (.mul 4 (.v 7))) (.mul 10 (.v 3))) (.mul 48 (.v 0))) (.k 28)) (.v 6)
private noncomputable def fr342:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 2) (.v 4))
private noncomputable def fr343:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 3))) (.mul 4 (.k 42))
private noncomputable def fr344:FQ.R:=.le (.v 6) (.k 146)
private noncomputable def fr345:FQ.R:=.le (.v 9) (.k 1)
private noncomputable def fr346:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr347:FQ.R:=.le (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9))))
private noncomputable def fr348:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def fr349:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr350:FQ.R:=.eq (.v 9) (.k 128)
private noncomputable def fr351:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 128))
private noncomputable def fr352:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 7)
private noncomputable def fr353:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 42))
private noncomputable def fr354:FQ.R:=.le (.v 7) (.k 146)
private noncomputable def fr355:FQ.R:=.le (.v 2) (.k 106)
private noncomputable def fr356:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 42))
private noncomputable def fr357:FQ.R:=.le (.v 9) (.k 146)
private noncomputable def fr358:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fr359:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fr360:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 44))
private noncomputable def fr361:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr362:FQ.R:=.le (.v 1) (.k 180)
private noncomputable def fr363:FQ.R:=.le (.mul 4 (.add (.k 44) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr364:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 10)
private noncomputable def fr365:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr366:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr367:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr368:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 128))
private noncomputable def fr369:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 8))
private noncomputable def fr370:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 6))
private noncomputable def fr371:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 42))
private noncomputable def fr372:FQ.R:=.le (.v 6) (.k 373)
private noncomputable def fr373:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr374:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fr375:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 128))
private noncomputable def fr376:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 128))
private noncomputable def fr377:FQ.R:=.le (.mul 11 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr378:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr379:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1785591692 (.sub (.v 0) (.v 1))) (.mul 1850645180 (.v 1))) (.mul (-1738832886) (.v 2))) (.mul 396746604 (.v 3))) (.mul 1039694916 (.sub (.v 4) (.v 5)))) (.mul (-1436425521) (.v 6))) (.mul (-286540127) (.sub (.v 7) (.v 5)))) (.mul 39194404 (.v 8))) (.mul 26133136 (.v 9))) (.mul 38759511 (.v 10))) (.mul 100 (.v 11))) (.mul 55899316 (.v 12))) (.mul 9947103 (.v 13))) (.mul 41793723 (.v 14))) (.k 0)
private noncomputable def fr380:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1785591692 (.sub (.v 0) (.v 1))) (.mul 1850645180 (.v 1))) (.mul (-1738832886) (.v 2))) (.mul 396746604 (.v 3))) (.mul 1039694916 (.sub (.v 4) (.v 5)))) (.mul (-1436425521) (.v 6))) (.mul (-286540127) (.sub (.v 7) (.v 5)))) (.mul 39194404 (.v 8))) (.mul 1770546081 (.v 6))) (.mul 26133136 (.v 9))) (.mul 38759511 (.v 10))) (.mul (-563877528) (.v 11))) (.mul 100 (.v 12))) (.mul 55899316 (.v 13))) (.mul 9947103 (.v 14))) (.mul 41793723 (.v 15))) (.k 0)
private noncomputable def fr381:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 43))
private noncomputable def fr382:FQ.R:=.le (.v 1) (.k 174)
private noncomputable def fr383:FQ.R:=.le (.mul 4 (.add (.k 43) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr384:FQ.R:=.le (.add (.k 174) (.k 1)) (.v 1)
private noncomputable def fr385:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 43))
private noncomputable def fr386:FQ.R:=.le (.mul 4 (.add (.k 43) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr387:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1834375331 (.sub (.v 0) (.v 1))) (.mul 1834375331 (.v 1))) (.mul (-1723441011) (.v 2))) (.mul 397118013 (.v 3))) (.mul 1026657666 (.sub (.v 4) (.v 5)))) (.mul (-1423759679) (.v 6))) (.mul (-273962957) (.sub (.v 7) (.v 5)))) (.mul 25136404 (.v 8))) (.mul 25902847 (.v 9))) (.mul 81593331 (.v 10))) (.mul 100 (.v 11))) (.mul 55141914 (.v 12))) (.mul 8105292 (.v 13))) (.mul 44174863 (.v 14))) (.k 0)
private noncomputable def fr388:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1834375331 (.sub (.v 0) (.v 1))) (.mul 1834375331 (.v 1))) (.mul (-1723441011) (.v 2))) (.mul 397118013 (.v 3))) (.mul 1026657666 (.sub (.v 4) (.v 5)))) (.mul (-1423759679) (.v 6))) (.mul (-273962957) (.sub (.v 7) (.v 5)))) (.mul 25136404 (.v 8))) (.mul 5000 (.v 6))) (.mul 25902847 (.v 9))) (.mul 81593331 (.v 10))) (.mul (-558558463) (.v 11))) (.mul 100 (.v 12))) (.mul 55141914 (.v 13))) (.mul 8105292 (.v 14))) (.mul 44174863 (.v 15))) (.k 0)
private noncomputable def fr389:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr390:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr391:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr392:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr393:FQ.R:=.le (.v 4) (.k 115)
private noncomputable def fr394:FQ.R:=.le (.v 4) (.k 114)
private noncomputable def fr395:FQ.R:=.le (.add (.k 114) (.k 1)) (.v 4)
private noncomputable def fr396:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def fr397:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def fr398:FQ.R:=.le (.add (.k 115) (.k 1)) (.v 0)
private noncomputable def fr399:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 57))
private noncomputable def fr400:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fr401:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr402:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr403:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr404:FQ.R:=.le (.v 1) (.k 116)
private noncomputable def fr405:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def fr406:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def fr407:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr408:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def fr409:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fr410:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 0)
private noncomputable def fr411:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 42))
private noncomputable def fr412:FQ.R:=.eq (.v 4) (.mul 2 (.k 128))
private noncomputable def fr413:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def fr414:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5))))
private noncomputable def fr415:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr416:FQ.R:=.eq (.v 5) (.mul 2 (.k 128))
private noncomputable def fr417:FQ.R:=.le (.mul 11 (.k 128)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr418:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr419:FQ.R:=.le (.v 1) (.k 181)
private noncomputable def fr420:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr421:FQ.R:=.le (.add (.k 181) (.k 1)) (.v 3)
private noncomputable def fr422:FQ.R:=.le (.v 9) (.k 194)
private noncomputable def fr423:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 9)
private noncomputable def fr424:FQ.R:=.le (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6))))
private noncomputable def fr425:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr426:FQ.R:=.eq (.v 6) (.mul 2 (.k 128))
private noncomputable def fr427:FQ.R:=.le (.mul 11 (.k 128)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr428:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr429:FQ.R:=.le (.v 2) (.k 181)
private noncomputable def fr430:FQ.R:=.eq (.v 7) (.mul 2 (.k 128))
private noncomputable def fr431:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr432:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr433:FQ.R:=.le (.add (.k 181) (.k 1)) (.v 2)
private noncomputable def fr434:FQ.R:=.le (.v 6) (.k 192)
private noncomputable def fr435:FQ.R:=.le (.v 5) (.k 341)
private noncomputable def fr436:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 4)
private noncomputable def fr437:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr438:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr439:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def fr440:FQ.R:=.le (.v 6) (.k 194)
private noncomputable def fr441:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fr442:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def fr443:FQ.R:=.le (.add (.k 192) (.k 1)) (.v 9)
private noncomputable def fr444:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 7)
private noncomputable def fr445:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1834375331 (.sub (.v 0) (.v 1))) (.mul 1834375331 (.v 1))) (.mul (-1723441011) (.v 2))) (.mul 374817038 (.v 3))) (.mul 1048958641 (.sub (.v 4) (.v 5)))) (.mul (-1423759679) (.v 6))) (.mul (-269648316) (.sub (.v 7) (.v 5)))) (.mul 28788253 (.v 8))) (.mul 25902847 (.v 9))) (.mul 94901139 (.v 10))) (.mul 100 (.v 11))) (.mul 54622078 (.v 12))) (.mul 27456196 (.v 13))) (.mul 16688521 (.v 14))) (.k 0)
private noncomputable def fr446:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1834375331 (.sub (.v 0) (.v 1))) (.mul 1834375331 (.v 1))) (.mul (-1723441011) (.v 2))) (.mul 374817038 (.v 3))) (.mul 1048958641 (.sub (.v 4) (.v 5)))) (.mul (-1423759679) (.v 6))) (.mul (-269648316) (.sub (.v 7) (.v 5)))) (.mul 28788253 (.v 8))) (.mul 5000 (.v 6))) (.mul 25902847 (.v 9))) (.mul 94901139 (.v 10))) (.mul (-565719207) (.v 11))) (.mul 100 (.v 12))) (.mul 54622078 (.v 13))) (.mul 27456196 (.v 14))) (.mul 16688521 (.v 15))) (.k 0)
private noncomputable def fr447:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr448:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr449:FQ.R:=.le (.v 4) (.k 116)
private noncomputable def fr450:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1809478829 (.sub (.v 0) (.v 1))) (.mul 1842678572 (.v 1))) (.mul (-1731296182) (.v 2))) (.mul 395033048 (.v 3))) (.mul 1035206584 (.sub (.v 4) (.v 5)))) (.mul (-1430223632) (.v 6))) (.mul (-285302699) (.sub (.v 7) (.v 5)))) (.mul 39025186 (.v 8))) (.mul 26020374 (.v 9))) (.mul 38592290 (.v 10))) (.mul 100 (.v 11))) (.mul 55658002 (.v 12))) (.mul 9904089 (.v 13))) (.mul 41613407 (.v 14))) (.k 0)
private noncomputable def fr451:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1809478829 (.sub (.v 0) (.v 1))) (.mul 1842678572 (.v 1))) (.mul (-1731296182) (.v 2))) (.mul 395033048 (.v 3))) (.mul 1035206584 (.sub (.v 4) (.v 5)))) (.mul (-1430223632) (.v 6))) (.mul (-285302699) (.sub (.v 7) (.v 5)))) (.mul 39025186 (.v 8))) (.mul 1731304182 (.v 6))) (.mul 26020374 (.v 9))) (.mul 38592290 (.v 10))) (.mul (-561443253) (.v 11))) (.mul 100 (.v 12))) (.mul 55658002 (.v 13))) (.mul 9904089 (.v 14))) (.mul 41613407 (.v 15))) (.k 0)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr23,fr24],[1,1]⟩,⟨[fr98,fr99],[1,1]⟩,⟨[fr24,fr23],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr130,fr131,fr132],[4,1,1]⟩,⟨[fr130,fr131,fr133],[4,1,1]⟩,⟨[fr130,fr131,fr134],[4,1,1]⟩,⟨[fr290,fr291,fr292],[1,1,1]⟩,⟨[fr23,fr300,fr301],[2,1,1]⟩,⟨[fr23,fr330,fr331],[2,1,1]⟩,⟨[fr361,fr362,fr363],[2,1,1]⟩,⟨[fr3,fr382,fr383],[2,1,1]⟩,⟨[fr23,fr384,fr385],[2,1,1]⟩,⟨[fr391,fr24,fr292],[1,1,1]⟩,⟨[fr391,fr398,fr399],[1,1,1]⟩,⟨[fr391,fr410,fr411],[1,1,1]⟩,⟨[fr290,fr24,fr292],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr20,fr106],[1,1]⟩,⟨[fr63,fr71],[1,1]⟩,⟨[fr71,fr63],[1,1]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr241,fr242],[1,1]⟩]
private theorem frk4:FQ.allOk 3 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr400,fr401,fr173,fr402,fr403,fr404],[12,(-6),1,(-6),2,10]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr216,fr28,fr217,fr218,fr219,fr220,fr221],[19,6,8,2,3,3,12]⟩,⟨[fr216,fr3,fr224,fr225,fr226,fr227],[2,1,1,1,(-3),1]⟩,⟨[fr271,fr217,fr272,fr273,fr227,fr274,fr275],[10,12,(-6),1,(-6),2,10]⟩,⟨[fr4,fr217,fr302,fr218,fr303,fr304,fr305],[3,4,3,1,2,3,8]⟩,⟨[fr216,fr3,fr224,fr226,fr227,fr225],[2,1,1,(-3),1,1]⟩,⟨[fr302,fr224,fr226,fr227,fr378],[1,1,(-5),1,1]⟩,⟨[fr216,fr28,fr217,fr218,fr219,fr220,fr409],[7,6,8,2,3,3,12]⟩,⟨[fr216,fr4,fr366,fr28,fr218,fr412,fr413],[5,3,3,3,1,(-4),6]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr36,fr4,fr44,fr264,fr276,fr199,fr202,fr56],[28,4,4,12,(-1),4,12,12]⟩,⟨[fr2,fr414,fr415,fr416,fr417,fr418,fr419,fr23],[4,8,28,24,9,8,36,24]⟩,⟨[fr216,fr414,fr415,fr416,fr220,fr219,fr436,fr114],[7,2,12,16,3,3,12,6]⟩,⟨[fr216,fr2,fr414,fr415,fr224,fr416,fr219,fr439],[29,24,7,(-3),3,(-34),12,51]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr28,fr36,fr26,fr4,fr44,fr45,fr46,fr47,fr48],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr28,fr36,fr26,fr4,fr44,fr45,fr46,fr62,fr48],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr28,fr36,fr26,fr4,fr44,fr45,fr46,fr70,fr48],[1,51,43,2,2,1,4,1,1]⟩,⟨[fr36,fr26,fr161,fr4,fr162,fr163,fr164,fr165,fr166],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr36,fr26,fr161,fr4,fr162,fr163,fr164,fr165,fr167],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr36,fr26,fr161,fr4,fr162,fr163,fr165,fr177,fr178],[56,24,4,8,8,8,(-4),(-1),20]⟩,⟨[fr36,fr161,fr4,fr162,fr163,fr165,fr177,fr393,fr23],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[fr36,fr26,fr161,fr4,fr162,fr163,fr165,fr177,fr394],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr36,fr26,fr4,fr162,fr163,fr165,fr177,fr393,fr389],[14,6,2,2,12,(-6),1,10,6]⟩,⟨[fr365,fr424,fr425,fr426,fr427,fr220,fr428,fr429],[14,4,12,8,3,6,6,12]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr179,fr36,fr1,fr4,fr180,fr181,fr182,fr183,fr184,fr23],[8,8,4,4,12,2,(-6),1,10,8]⟩,⟨[fr179,fr36,fr26,fr4,fr44,fr180,fr192,fr182,fr183,fr193],[4,8,2,2,2,4,2,(-2),1,2]⟩,⟨[fr179,fr36,fr26,fr1,fr4,fr44,fr180,fr182,fr262,fr263],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr36,fr1,fr4,fr44,fr180,fr264,fr182,fr262,fr265,fr266],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr281,fr36,fr282,fr283,fr284,fr285,fr286,fr287,fr288,fr289],[105,10,60,120,10,1,100,18,1,55]⟩,⟨[fr365,fr4,fr366,fr367,fr283,fr368,fr369,fr370,fr371,fr372],[20,42,42,25,50,(-10),15,1,5,2]⟩,⟨[fr36,fr26,fr4,fr162,fr396,fr163,fr165,fr177,fr393,fr397],[14,6,2,2,6,12,(-6),1,10,6]⟩,⟨[fr365,fr367,fr430,fr427,fr220,fr431,fr432,fr433,fr434,fr435],[168,(-44),(-88),9,84,4,4,124,8,164]⟩,⟨[fr365,fr367,fr430,fr427,fr220,fr431,fr432,fr433,fr435,fr440],[168,(-44),(-88),9,84,4,4,124,164,8]⟩]
private theorem frk9:FQ.allOk 9 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr37,fr3,fr281,fr338,fr339,fr340,fr341,fr342,fr343,fr344,fr345],[105,48,2,60,120,(-10),1,100,4,1,55]⟩]
private theorem frk10:FQ.allOk 10 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr4,fr37,fr346,fr347,fr348,fr349,fr350,fr351,fr352,fr353,fr354,fr355],[292,16,292,92,316,80,584,(-139),8,32,8,236]⟩]
private theorem frk11:FQ.allOk 11 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[2,30000000040,2250828622,1055238484,91552393,24360379,30000020000,50427028,376690086,361469144,347070677,1281584477,732900200,102778566,22710174,75130640]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[2,30000000040,2250828622,1055238484,91552393,24360379,50427028,376690086,361469144,347070677,1281584477,732900200,102778566,22710174,30000020000,75130640]⟩,⟨[fr0,fr1,fr25,fr2,fr36,fr26,fr37,fr4,fr38,fr30,fr11,fr31,fr32,fr33,fr16,fr17],[12,180000000240,616671396,17912277852,17015938216,8785975072,2451234492,403152084,4856363262,100854056,14179237044,(-2180971997),136261044,5016720090,180000120000,450783840]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr4,fr6,fr7,fr38,fr29,fr75,fr76,fr12,fr77,fr78,fr79],[4,60000000080,205557132,1244346936,1465056372,134384028,60000040000,100854056,753380172,1315213024,12185916,2697145312,2834159284,858801105,45420348,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr4,fr7,fr38,fr29,fr75,fr76,fr12,fr77,fr78,fr16,fr17],[4,60000000080,205557132,1244346936,1465056372,134384028,100854056,753380172,1315213024,12185916,2697145312,2834159284,858801105,45420348,60000040000,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr4,fr6,fr7,fr38,fr29,fr75,fr76,fr12,fr78,fr80,fr81],[4,60000000080,205557132,1244346936,1465056372,134384028,60000040000,100854056,753380172,1315213024,12185916,2697145312,2834159284,45420348,708539825,150261280]⟩,⟨[fr235,fr1,fr3,fr236,fr6,fr7,fr8,fr28,fr147,fr10,fr11,fr12,fr237,fr13,fr14,fr15],[1,136399384,467089691,33688082,10000,24975330,164492572,70950155,500789753,70957175,801018543,7020,(-363832629),228835,40767809,28639667]⟩,⟨[fr235,fr1,fr25,fr238,fr114,fr3,fr236,fr6,fr7,fr38,fr75,fr239,fr76,fr12,fr77,fr246],[2,272798768,457670,81535618,1490627026,2047168948,67376164,20000,49950660,328985144,485537608,1254903916,1116499478,1143507896,332628419,57279334]⟩,⟨[fr314,fr1,fr3,fr4,fr6,fr7,fr8,fr28,fr147,fr10,fr11,fr12,fr237,fr13,fr14,fr15],[2,80734032,1133196063,119974494,200,52230402,76133576,425292585,1133244061,425324585,1312309612,32000,(-751978952),110858766,58035086,29533608]⟩,⟨[fr314,fr1,fr3,fr4,fr7,fr8,fr28,fr147,fr10,fr11,fr12,fr237,fr13,fr14,fr16,fr17],[2,80734032,1133196063,119974494,52230402,76133576,425292585,1133244061,425324585,1312309612,32000,(-751978952),110858766,58035086,200,29533608]⟩,⟨[fr314,fr1,fr25,fr3,fr4,fr6,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr77,fr78,fr79],[12,484404192,665152596,21472498416,719846964,1200,313382412,456801456,1584875800,6853125164,17225269548,1020732508,9351603876,2133717411,348210516,177201648]⟩,⟨[fr314,fr1,fr25,fr3,fr4,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr77,fr78,fr16,fr17],[12,484404192,665152596,21472498416,719846964,313382412,456801456,1584875800,6853125164,17225269548,1020732508,9351603876,2133717411,348210516,1200,177201648]⟩,⟨[fr314,fr1,fr25,fr3,fr4,fr6,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr78,fr80,fr81],[12,484404192,665152596,21472498416,719846964,1200,313382412,456801456,1584875800,6853125164,17225269548,1020732508,9351603876,348210516,1956515763,177201648]⟩,⟨[fr379,fr1,fr3,fr4,fr6,fr7,fr8,fr28,fr147,fr10,fr11,fr12,fr237,fr13,fr14,fr15],[1,39194404,535279884,65053488,100,26133136,38759511,186113713,567009078,186129712,683286731,15999,(-396730605),55899316,9947103,41793723]⟩,⟨[fr379,fr1,fr3,fr4,fr7,fr8,fr28,fr147,fr10,fr11,fr12,fr237,fr13,fr14,fr16,fr17],[1,39194404,535279884,65053488,26133136,38759511,186113713,567009078,186129712,683286731,15999,(-396730605),55899316,9947103,100,41793723]⟩,⟨[fr379,fr1,fr25,fr36,fr26,fr37,fr4,fr240,fr38,fr30,fr11,fr31,fr32,fr33,fr16,fr17],[6,235166424,335395896,8661814810,4623418714,95994,390320928,1382856420,2573061999,52266272,7235696706,(-1117782626),59682618,3594895461,600,250762338]⟩,⟨[fr379,fr1,fr25,fr3,fr4,fr6,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr77,fr78,fr79],[3,117583212,167697948,5356727079,195160464,300,78399408,116278533,287105437,1739801864,4309276563,310058329,2259464367,690247260,29841309,125381169]⟩,⟨[fr379,fr1,fr25,fr3,fr4,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr77,fr78,fr16,fr17],[3,117583212,167697948,5356727079,195160464,78399408,116278533,287105437,1739801864,4309276563,310058329,2259464367,690247260,29841309,300,125381169]⟩,⟨[fr379,fr1,fr25,fr3,fr4,fr6,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr78,fr80,fr81],[3,117583212,167697948,5356727079,195160464,300,78399408,116278533,287105437,1739801864,4309276563,310058329,2259464367,29841309,564866091,125381169]⟩,⟨[fr387,fr1,fr3,fr6,fr7,fr8,fr28,fr147,fr10,fr11,fr12,fr237,fr13,fr14,fr15],[2,50272808,1202478375,200,51805694,163186662,381247071,1124078347,381279071,1342161940,32000,(-794204026),110283828,16210584,88349726]⟩,⟨[fr387,fr1,fr3,fr7,fr8,fr28,fr147,fr10,fr11,fr12,fr237,fr13,fr14,fr16,fr17],[2,50272808,1202478375,51805694,163186662,381247071,1124078347,381279071,1342161940,32000,(-794204026),110283828,16210584,200,88349726]⟩,⟨[fr387,fr1,fr25,fr36,fr26,fr37,fr38,fr30,fr239,fr11,fr31,fr32,fr33,fr16,fr17],[12,301636848,661702968,16174933796,5501454860,2815653228,5137836582,103611388,2815461228,14269654920,(-2227467919),97263504,6645389922,1200,530098356]⟩,⟨[fr387,fr1,fr25,fr3,fr6,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr77,fr78,fr79],[6,150818424,330851484,11006155986,600,155417082,489559986,273070972,3263977310,8542558074,762508510,4516168254,1394091243,48631752,265049178]⟩,⟨[fr387,fr1,fr25,fr3,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr77,fr78,fr16,fr17],[6,150818424,330851484,11006155986,155417082,489559986,273070972,3263977310,8542558074,762508510,4516168254,1394091243,48631752,600,265049178]⟩,⟨[fr387,fr1,fr25,fr3,fr6,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr78,fr80,fr81],[6,150818424,330851484,11006155986,600,155417082,489559986,273070972,3263977310,8542558074,762508510,4516168254,48631752,1129042065,265049178]⟩,⟨[fr445,fr1,fr3,fr6,fr7,fr8,fr28,fr147,fr10,fr11,fr12,fr237,fr13,fr14,fr15],[2,57576506,1255709607,200,51805694,189802278,434478303,1124078347,434510303,1288930708,32000,(-749602076),109244156,54912392,33377042]⟩,⟨[fr445,fr1,fr3,fr7,fr8,fr28,fr147,fr10,fr11,fr12,fr237,fr13,fr14,fr16,fr17],[2,57576506,1255709607,51805694,189802278,434478303,1124078347,434510303,1288930708,32000,(-749602076),109244156,54912392,200,33377042]⟩,⟨[fr445,fr1,fr25,fr3,fr6,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr77,fr78,fr79],[12,345459036,655464936,22012311972,1200,310834164,1138813668,759066872,6315029692,17085116148,1418554556,9351723900,2158452867,329474352,200262252]⟩,⟨[fr445,fr1,fr25,fr3,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr77,fr78,fr16,fr17],[12,345459036,655464936,22012311972,310834164,1138813668,759066872,6315029692,17085116148,1418554556,9351723900,2158452867,329474352,1200,200262252]⟩,⟨[fr445,fr1,fr25,fr3,fr6,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr78,fr80,fr81],[12,345459036,655464936,22012311972,1200,310834164,1138813668,759066872,6315029692,17085116148,1418554556,9351723900,329474352,1958190615,200262252]⟩,⟨[fr450,fr1,fr3,fr4,fr6,fr7,fr8,fr28,fr147,fr10,fr11,fr12,fr237,fr13,fr14,fr15],[1,39025186,564551541,33199743,100,26020374,38592290,185296344,564575541,185312344,680335747,16000,(-395017048),55658002,9904089,41613407]⟩,⟨[fr450,fr1,fr3,fr4,fr7,fr8,fr28,fr147,fr10,fr11,fr12,fr237,fr13,fr14,fr16,fr17],[1,39025186,564551541,33199743,26020374,38592290,185296344,564575541,185312344,680335747,16000,(-395017048),55658002,9904089,100,41613407]⟩]
private theorem frk12:FQ.allOk 15 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr450,fr1,fr25,fr36,fr26,fr37,fr4,fr38,fr30,fr239,fr11,fr31,fr32,fr33,fr16,fr17],[2,78050372,111316004,2811681320,1012339966,458992810,66399486,853985381,17346916,458960810,2401486454,(-370985684),19808178,1193126785,200,83226814]⟩,⟨[fr450,fr1,fr25,fr3,fr4,fr6,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr77,fr78,fr79],[3,117075558,166974006,5428388487,99599229,300,78061122,115776870,285839666,1732318249,4290670896,308688992,2249711655,687268137,29712267,124840221]⟩,⟨[fr450,fr1,fr25,fr3,fr4,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr77,fr78,fr16,fr17],[3,117075558,166974006,5428388487,99599229,78061122,115776870,285839666,1732318249,4290670896,308688992,2249711655,687268137,29712267,300,124840221]⟩,⟨[fr450,fr1,fr25,fr3,fr4,fr6,fr7,fr38,fr29,fr75,fr239,fr76,fr12,fr78,fr80,fr81],[3,117075558,166974006,5428388487,99599229,300,78061122,115776870,285839666,1732318249,4290670896,308688992,2249711655,29712267,562427916,124840221]⟩]
private theorem frk13:FQ.allOk 15 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr0,fr1,fr25,fr2,fr26,fr4,fr6,fr27,fr28,fr29,fr30,fr10,fr31,fr32,fr33,fr34,fr35],[6,90000000120,308335698,3092137650,4392987536,201576042,90000060000,7089618522,814904674,3220033444,50427028,1225617246,(-2862890629),68130522,80178414,225391920,7089618522]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr39],[4,60000000080,205557132,7231434984,668469640,3751861608,817078164,134384028,60000040000,504270280,1417079642,5734952908,(-895080759),45420348,663699470,150261280,50427028]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr27,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr40],[4,60000000080,205557132,4851233900,1677010200,1180198128,134384028,60000040000,1512810840,753380172,473763028,1653961156,1700790668,(-895080759),45420348,150261280,50427028]⟩,⟨[fr0,fr1,fr25,fr2,fr36,fr37,fr41,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr42,fr43],[4,60000000080,205557132,6387093784,3071719768,66508844,668469640,134384028,60000040000,1417079642,4890611708,(-895080759),45420348,663699470,150261280,422170600,50427028]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr27,fr38,fr31,fr32,fr33,fr34,fr49,fr50,fr51],[2,30000000040,102778566,748241038,428224734,912809362,67192014,30000020000,2017081120,708539821,(-487076686),22710174,331849735,75130640,25213514,3354751824,158145226]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr38,fr31,fr32,fr33,fr34,fr49,fr50,fr52,fr53],[54,810000001080,2775021282,19193967466,53920771338,24645852774,1814184378,810000540000,19130575167,3994118998,613174698,8959942845,2028527280,75640542,90578299248,403416224,56242512498]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr4,fr6,fr8,fr30,fr31,fr32,fr34,fr49,fr54,fr55,fr56,fr57],[300,4500000006000,15416784900,111050066505,352246517308,10078802100,4500003000000,52708027476,158145226,(-66340330795),3406526100,11269596000,3544809261,503212773600,283584740880,214459689012,699346529280]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr4,fr6,fr27,fr8,fr28,fr29,fr10,fr11,fr31,fr32,fr34,fr58],[4,60000000080,205557132,4014350908,668469640,134384028,60000040000,3529891960,753380172,2490844148,1673765984,1825618724,692250108,(-895080759),45420348,150261280,50427028]⟩,⟨[fr0,fr1,fr25,fr2,fr36,fr26,fr37,fr4,fr6,fr59,fr60,fr10,fr11,fr31,fr32,fr61,fr34],[4,60000000080,205557132,8246612064,7775789206,749034470,955672232,134384028,60000040000,58999602,268271872,805399564,5928593692,(-927354223),45420348,41854454,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr36,fr26,fr37,fr4,fr59,fr60,fr10,fr11,fr31,fr32,fr61,fr16,fr17],[4,60000000080,205557132,8246612064,7775789206,749034470,955672232,134384028,58999602,268271872,805399564,5928593692,(-927354223),45420348,41854454,60000040000,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr36,fr26,fr37,fr4,fr6,fr59,fr60,fr10,fr11,fr64,fr65,fr61,fr66],[4,60000000080,205557132,8246612064,7775789206,749034470,955672232,134384028,60000040000,58999602,268271872,805399564,5928593692,(-927354223),45420348,41854454,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr36,fr26,fr37,fr4,fr6,fr60,fr10,fr11,fr64,fr65,fr52,fr61,fr66],[4,60000000080,205557132,8403944336,8719782838,1221031286,365676212,134384028,60000040000,504270280,451401952,6400590508,(-1006020359),45420348,19666534,41854454,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr26,fr37,fr4,fr6,fr27,fr38,fr64,fr65,fr52,fr33,fr35,fr50,fr66],[6,90000000120,308335698,2118655544,510106380,2738428086,201576042,90000060000,6333213102,2125619463,(-2862890629),68130522,50427028,995549205,7089618522,9554149092,225391920]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr4,fr6,fr8,fr64,fr65,fr52,fr35,fr54,fr55,fr56,fr57,fr66],[6,90000000120,308335698,2118655544,5823106722,201576042,90000060000,1130070258,(-2862890629),68130522,50427028,7089618522,10064255472,6333213102,4251238926,15404854290,225391920]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr64,fr65,fr33,fr39,fr66],[4,60000000080,205557132,7231434984,668469640,3751861608,817078164,134384028,60000040000,504270280,1417079642,5734952908,(-895080759),45420348,663699470,50427028,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr27,fr8,fr28,fr10,fr11,fr64,fr65,fr40,fr66],[4,60000000080,205557132,4851233900,1677010200,1180198128,134384028,60000040000,1512810840,753380172,473763028,1653961156,1700790668,(-895080759),45420348,50427028,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr4,fr6,fr8,fr38,fr10,fr11,fr67,fr68,fr64,fr65,fr42,fr43,fr66],[4,60000000080,205557132,4851233900,134384028,60000040000,739748654,13631518,1403448124,1951303700,668469640,1602368728,(-895080759),45420348,422170600,50427028,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr27,fr38,fr64,fr65,fr52,fr33,fr49,fr50,fr66],[300,4500000006000,15416784900,111840792635,80838958830,136921404300,10078802100,4500003000000,281212562490,106280973150,(-66340330795),3406526100,158145226,49777460250,3544809261,503212773600,11269596000]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr4,fr6,fr8,fr64,fr65,fr52,fr49,fr54,fr55,fr56,fr57,fr66],[300,4500000006000,15416784900,111840792635,362051521320,10078802100,4500003000000,56503512900,(-66340330795),3406526100,158145226,3544809261,503212773600,281212562490,212561946300,699346529280,11269596000]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr27,fr38,fr11,fr64,fr65,fr33,fr58,fr50,fr66],[4,60000000080,205557132,2188732184,668469640,1825618724,134384028,60000040000,3529891960,1417079642,692250108,(-895080759),45420348,663699470,50427028,5325003432,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr4,fr6,fr8,fr64,fr65,fr58,fr54,fr55,fr56,fr57,fr69,fr66],[4,60000000080,205557132,1496482076,4890611708,134384028,60000040000,753380172,(-895080759),45420348,50427028,6709503648,3529891960,2834159284,9577652752,692250108,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr36,fr26,fr37,fr4,fr6,fr59,fr60,fr10,fr11,fr72,fr73,fr61,fr66],[4,60000000080,205557132,8246612064,7775789206,749034470,955672232,134384028,60000040000,58999602,268271872,805399564,5928593692,927354223,45420348,41854454,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr36,fr26,fr37,fr4,fr6,fr60,fr10,fr11,fr72,fr73,fr52,fr61,fr66],[4,60000000080,205557132,8403944336,8719782838,1221031286,365676212,134384028,60000040000,504270280,451401952,6400590508,1006020359,45420348,19666534,41854454,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr26,fr37,fr4,fr6,fr27,fr38,fr72,fr73,fr52,fr33,fr35,fr50,fr66],[6,90000000120,308335698,2118655544,510106380,2738428086,201576042,90000060000,6333213102,2125619463,2862890629,68130522,50427028,995549205,7089618522,9554149092,225391920]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr4,fr6,fr8,fr72,fr73,fr52,fr35,fr54,fr55,fr56,fr57,fr66],[6,90000000120,308335698,2118655544,5823106722,201576042,90000060000,1130070258,2862890629,68130522,50427028,7089618522,10064255472,6333213102,4251238926,15404854290,225391920]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr36,fr4,fr6,fr27,fr8,fr38,fr10,fr11,fr72,fr73,fr39,fr66],[4,60000000080,205557132,8048513148,668469640,5386017936,134384028,60000040000,504270280,153378694,600001478,817078164,5734952908,895080759,45420348,50427028,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr27,fr8,fr28,fr10,fr11,fr72,fr73,fr40,fr66],[4,60000000080,205557132,4851233900,1677010200,1180198128,134384028,60000040000,1512810840,753380172,473763028,1653961156,1700790668,895080759,45420348,50427028,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr4,fr6,fr8,fr38,fr10,fr11,fr67,fr68,fr72,fr73,fr42,fr43,fr66],[4,60000000080,205557132,4851233900,134384028,60000040000,739748654,13631518,1403448124,1951303700,668469640,1602368728,895080759,45420348,422170600,50427028,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr27,fr38,fr72,fr73,fr52,fr33,fr49,fr50,fr66],[300,4500000006000,15416784900,111840792635,80838958830,136921404300,10078802100,4500003000000,281212562490,106280973150,66340330795,3406526100,158145226,49777460250,3544809261,503212773600,11269596000]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr4,fr6,fr8,fr72,fr73,fr52,fr49,fr54,fr55,fr56,fr57,fr66],[300,4500000006000,15416784900,111840792635,362051521320,10078802100,4500003000000,56503512900,66340330795,3406526100,158145226,3544809261,503212773600,281212562490,212561946300,699346529280,11269596000]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr27,fr38,fr11,fr72,fr73,fr33,fr58,fr50,fr66],[4,60000000080,205557132,2188732184,668469640,1825618724,134384028,60000040000,3529891960,1417079642,692250108,895080759,45420348,663699470,50427028,5325003432,150261280]⟩,⟨[fr0,fr1,fr25,fr2,fr3,fr4,fr6,fr8,fr72,fr73,fr58,fr54,fr55,fr56,fr57,fr69,fr66],[4,60000000080,205557132,1496482076,4890611708,134384028,60000040000,753380172,895080759,45420348,50427028,6709503648,3529891960,2834159284,9577652752,692250108,150261280]⟩]
private theorem frk14:FQ.allOk 16 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr82,fr83,fr3,fr26,fr84,fr4,fr5,fr13,fr7,fr8,fr29,fr85,fr16,fr86,fr87,fr88,fr89],[1,51389283,1335100164,657749331,677332795,33596011,4,15000010000,25213514,188345043,708539821,15000000020,15883942835,311086744,11355087,708539825,37565320]⟩,⟨[fr82,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr85,fr16,fr86,fr87,fr88,fr90,fr91],[12,616671396,5418878816,3112483312,2709331228,180000120000,302562168,787974142,1472166374,5558145104,180000000240,196025976380,3733040928,136261044,11211809080,226548955,450783840]⟩,⟨[fr82,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr85,fr16,fr86,fr31,fr97,fr88,fr91],[12,616671396,5418878816,3112483312,2709331228,180000120000,302562168,787974142,1472166374,5558145104,180000000240,196025976380,3733040928,182234177,136261044,11211809080,450783840]⟩,⟨[fr82,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr86,fr31,fr97,fr88,fr100,fr101,fr91],[12,616671396,5418878816,3112483312,2709331228,180000120000,302562168,787974142,1472166374,5558145104,3733040928,182234177,136261044,11211809080,196025976380,(-180000000240),450783840]⟩,⟨[fr82,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr86,fr31,fr97,fr88,fr102,fr103,fr91],[12,616671396,5418878816,3112483312,2709331228,180000120000,302562168,787974142,1472166374,5558145104,3733040928,182234177,136261044,11211809080,(-136025976300),60000000080,450783840]⟩,⟨[fr82,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr86,fr31,fr97,fr88,fr104,fr105,fr91],[12,616671396,5418878816,3112483312,2709331228,180000120000,302562168,787974142,1472166374,5558145104,3733040928,182234177,136261044,11211809080,16025976140,180000000240,450783840]⟩,⟨[fr82,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr16,fr86,fr107,fr108,fr109,fr110,fr14,fr91],[12,18206636180,3112483312,2709331228,180000120000,302562168,2260140516,3982196820,180000000240,183238219016,5308989212,9635860796,1575948284,226548955,136261044,616671396,450783840]⟩,⟨[fr82,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr9,fr147,fr86,fr119,fr143,fr126,fr139,fr127],[6,90000000120,5488511960,1374007479,1172431437,90000060000,151281084,1130070258,4181497602,2826831988,2779072552,4645593016,182234177,3198821010,308335698,68130522,225391920]⟩,⟨[fr82,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr86,fr143,fr185,fr66,fr123,fr188,fr56,fr189],[12,180000000240,616671396,5653663976,22188833000,3112483312,2709331228,180000120000,302562168,9291186032,6397642020,182234177,136261044,450783840,11211809080,8502477852,2260140516]⟩,⟨[fr235,fr1,fr25,fr238,fr3,fr236,fr6,fr27,fr38,fr29,fr30,fr239,fr10,fr31,fr116,fr33,fr35],[2,272798768,457670,81535618,957011874,67376164,20000,2601050286,228221955,597877234,16650220,2601036246,144494696,(-998684596),57279334,298842091,2601050286]⟩,⟨[fr235,fr1,fr25,fr238,fr2,fr3,fr36,fr37,fr236,fr6,fr27,fr38,fr11,fr31,fr116,fr33,fr39],[4,545597536,915340,163071236,959805188,275098336,4427408600,288989392,134752328,40000,499506600,1143507896,6201113772,(-863346249),114558668,485537608,49950660]⟩,⟨[fr235,fr1,fr25,fr238,fr114,fr3,fr36,fr236,fr6,fr27,fr8,fr28,fr10,fr11,fr31,fr116,fr40],[4,545597536,915340,163071236,749231820,1274111536,2008347784,134752328,40000,1498519800,657970288,2287015792,2287015792,2205060972,(-863346249),114558668,49950660]⟩,⟨[fr235,fr1,fr25,fr238,fr36,fr41,fr236,fr6,fr240,fr38,fr147,fr11,fr31,fr116,fr33,fr42,fr43],[4,545597536,915340,163071236,2429494520,56160,134752328,40000,263616276,1005986808,275042176,4702650132,(-863346249),114558668,348016520,749231820,49950660]⟩,⟨[fr235,fr1,fr25,fr238,fr3,fr37,fr236,fr6,fr27,fr38,fr11,fr31,fr116,fr33,fr49,fr50,fr243],[4,545597536,915340,163071236,774604936,1288002592,134752328,40000,3996052800,1143507896,207034572,(-863346249),114558668,485537608,49950660,6561736600,5034274012]⟩,⟨[fr235,fr1,fr25,fr238,fr114,fr3,fr236,fr6,fr8,fr38,fr147,fr11,fr31,fr116,fr49,fr50,fr244],[4,545597536,915340,163071236,3746271420,3482655144,134752328,40000,158463688,499506600,1288002592,207034572,(-863346249),114558668,49950660,6561736600,3996052800]⟩,⟨[fr235,fr1,fr25,fr238,fr3,fr236,fr6,fr8,fr31,fr116,fr49,fr54,fr55,fr56,fr245,fr57,fr69],[4,545597536,915340,163071236,4977692308,134752328,40000,657970288,(-863346249),114558668,49950660,6975805744,3996052800,2287015792,5241308584,9487142764,207034572]⟩,⟨[fr235,fr1,fr25,fr238,fr114,fr3,fr236,fr6,fr27,fr8,fr28,fr239,fr10,fr11,fr31,fr116,fr58],[4,545597536,915340,163071236,759553204,2262803352,134752328,40000,3496546200,657970288,288989392,1987705016,1288002592,1206047772,(-863346249),114558668,49950660]⟩,⟨[fr235,fr1,fr25,fr238,fr2,fr36,fr26,fr37,fr236,fr6,fr59,fr60,fr10,fr11,fr31,fr116,fr61],[36,4910377824,8238060,1467641124,13536859180,70326173704,9410645584,6398865644,1212770952,360000,570126736,2215052456,5324066660,55417297020,(-7704661753),1031028012,328985144]⟩,⟨[fr235,fr1,fr25,fr238,fr2,fr36,fr236,fr6,fr59,fr179,fr30,fr239,fr10,fr11,fr67,fr64,fr230],[12,1636792608,2746020,489213708,8822583466,21212377492,404256984,120000,52965102,4207322784,82246286,8345813308,1820340012,15076650696,52965102,(-2019912011),343676004]⟩,⟨[fr235,fr1,fr25,fr238,fr2,fr36,fr236,fr6,fr59,fr179,fr30,fr239,fr10,fr11,fr67,fr72,fr97],[12,1636792608,2746020,489213708,8822583466,21212377492,404256984,120000,52965102,4207322784,82246286,8345813308,1820340012,15076650696,52965102,2019912011,343676004]⟩,⟨[fr247,fr83,fr79,fr3,fr26,fr4,fr5,fr13,fr7,fr8,fr29,fr75,fr85,fr16,fr86,fr248,fr88],[1,228835,40767809,1655013509,947479826,59814808,93502890,10000,24975330,164492572,51244075,520509873,136399384,1085945286,371215975,28639667,665256838]⟩,⟨[fr247,fr83,fr79,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr85,fr16,fr86,fr31,fr249,fr88],[4,915340,163071236,2136121568,933272396,1068024724,40000,99901320,123883866,534086422,1218842948,545597536,5731807472,1484863900,170172713,114558668,3355040516]⟩,⟨[fr247,fr83,fr79,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr16,fr86,fr107,fr108,fr109,fr250],[4,915340,163071236,5738929816,933272396,1068024724,40000,99901320,657970288,971075216,545597536,2128999224,1732631632,3107272784,247767732,173503291,114558668]⟩,⟨[fr247,fr1,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr9,fr119,fr145,fr143,fr126,fr256,fr255],[2,272798768,742431950,1001555546,296463485,363839649,20000,49950660,328985144,859679196,1001593546,170172713,675926712,761935548,457670,81535618,57279334]⟩,⟨[fr247,fr1,fr83,fr79,fr2,fr3,fr4,fr5,fr13,fr7,fr86,fr143,fr185,fr91,fr188,fr56,fr189],[4,545597536,915340,163071236,2136197568,6710005032,933272396,1068024724,40000,99901320,2703706848,1523871096,170172713,114558668,3355040516,2287015792,657970288]⟩,⟨[fr247,fr1,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr143,fr195,fr14,fr251,fr209,fr50,fr56,fr270],[4,545597536,4839904416,4006298184,933272396,1068024724,40000,99901320,657970288,1523871096,170172713,915340,163071236,114558668,2703706848,2287015792,3355040516]⟩,⟨[fr247,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr8,fr143,fr197,fr15,fr125,fr199,fr56,fr202,fr277],[4,545597536,915340,2638024064,2268705124,2403457452,40000,99901320,657970288,1523871096,(-163685469),163071236,114558668,4690473244,2287015792,4006298184,1484863900]⟩,⟨[fr314,fr1,fr25,fr3,fr4,fr6,fr27,fr38,fr29,fr30,fr239,fr10,fr31,fr32,fr33,fr34,fr35],[2,80734032,110858766,880178966,119974494,200,2356917652,324569756,90397530,17410134,2356885652,513992606,(-951333491),58035086,666279396,29533608,2356917652]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr39],[2,80734032,110858766,138919419,386177652,1760870930,513992606,119974494,200,261152010,779300323,2879221672,(-449154748),58035086,703166747,29533608,26115201]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr27,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr315],[2,80734032,110858766,433667999,386177652,513992606,119974494,200,261152010,779300323,1998786207,880435465,(-449154748),58035086,703166747,29533608,26115201]⟩,⟨[fr314,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr243,fr316],[2,80734032,110858766,386177652,193958870,1036296626,119974494,200,261152010,779300323,1834613632,(-449154748),58035086,703166747,29533608,252808596,26115201]⟩,⟨[fr314,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr40,fr243,fr317],[4,161468064,221717532,1294659324,387917740,2594897272,239948988,400,1558600646,3669227264,(-898309496),116070172,1406333494,59067216,26115201,636193197,26115201]⟩]
private theorem frk15:FQ.allOk 16 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr314,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr243,fr318],[4,161468064,221717532,772355304,387917740,2072593252,239948988,400,348202680,1558600646,3669227264,(-898309496),116070172,1406333494,59067216,331515852,8705067]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr319],[8,322936128,443435064,33373656,1544710608,2168646200,4145186504,479897976,800,348202680,3117201292,8034859888,(-1796618992),232140344,2812666988,118134432,8705067]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr244,fr315],[2,80734032,110858766,1314103464,647329662,1760870930,513992606,119974494,200,779300323,2879221672,(-449154748),58035086,703166747,29533608,261152010,26115201]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr4,fr6,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr244,fr316],[2,80734032,110858766,783488030,647329662,2266552122,119974494,200,76133576,513992606,1036296626,1834613632,(-449154748),58035086,29533608,261152010,26115201]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr4,fr6,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr40,fr317],[4,161468064,221717532,1958704075,1294659324,5577712284,239948988,400,152267152,2072593252,2594897272,3669227264,(-898309496),116070172,59067216,26115201,26115201]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr4,fr6,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr244,fr318],[4,161468064,221717532,1741077400,1120557984,4533104244,239948988,400,152267152,1027985212,2072593252,3669227264,(-898309496),116070172,59067216,348202680,8705067]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr244,fr319],[8,322936128,443435064,33373656,1892913288,2168646200,4145186504,479897976,800,3117201292,8034859888,(-1796618992),232140344,2812666988,118134432,348202680,8705067]⟩,⟨[fr314,fr1,fr25,fr36,fr41,fr4,fr6,fr240,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr42,fr43],[2,80734032,110858766,716390890,64000,119974494,200,258358959,586243497,386113652,2095829642,(-449154748),58035086,510109921,29533608,391696015,26115201]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr315],[2,80734032,110858766,1314103464,386177652,1760870930,513992606,119974494,200,261152010,779300323,2879221672,(-449154748),58035086,703166747,29533608,26115201]⟩,⟨[fr314,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr316],[2,80734032,110858766,133369056,193958870,783488030,119974494,200,261152010,652896025,252808596,1834613632,(-449154748),58035086,576762449,29533608,26115201]⟩,⟨[fr314,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr49,fr317],[22,888074352,1219446426,5031410202,3255752512,11399262886,1319719434,2200,8572303553,20741852423,1528113609,(-4940702228),638385946,7734834217,324869688,78345603,208921608]⟩,⟨[fr314,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr318],[4,161468064,221717532,440839452,387917740,1741077400,239948988,400,348202680,1392842720,331515852,3669227264,(-898309496),116070172,1240575568,59067216,8705067]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr58,fr317],[20,807340320,1108587660,1780922205,3861776520,7162628900,10362966260,1199744940,2000,7793003230,20957656420,(-4491547480),580350860,7031667470,295336080,78345603,182806407]⟩,⟨[fr314,fr1,fr25,fr3,fr4,fr27,fr38,fr29,fr30,fr239,fr10,fr31,fr32,fr33,fr16,fr17,fr35],[2,80734032,110858766,880178966,119974494,2356917652,324569756,90397530,17410134,2356885652,513992606,(-951333491),58035086,666279396,200,29533608,2356917652]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr27,fr38,fr11,fr31,fr32,fr33,fr16,fr17,fr39],[2,80734032,110858766,138919419,386177652,1760870930,513992606,119974494,261152010,779300323,2879221672,(-449154748),58035086,703166747,200,29533608,26115201]⟩,⟨[fr314,fr1,fr25,fr114,fr3,fr36,fr4,fr27,fr8,fr28,fr10,fr11,fr31,fr32,fr16,fr17,fr40],[2,80734032,110858766,391696015,908481672,1221944082,119974494,783456030,76133576,1558600646,1558600646,790005592,(-449154748),58035086,200,29533608,26115201]⟩,⟨[fr314,fr1,fr25,fr36,fr41,fr4,fr240,fr38,fr147,fr11,fr31,fr32,fr33,fr16,fr17,fr42,fr43],[2,80734032,110858766,716390890,64000,119974494,258358959,586243497,386113652,2095829642,(-449154748),58035086,510109921,200,29533608,391696015,26115201]⟩,⟨[fr314,fr1,fr25,fr114,fr3,fr4,fr27,fr8,fr28,fr30,fr239,fr10,fr31,fr32,fr16,fr17,fr49],[150,6055052400,8314407450,19735508835,145857684412,8998087050,141415059120,2654788824,29383757322,127301224,112838709090,73903210230,(-33050099980),4352631450,15000,2215020600,1767688239]⟩,⟨[fr314,fr1,fr25,fr114,fr3,fr4,fr27,fr8,fr28,fr239,fr10,fr11,fr31,fr32,fr16,fr17,fr58],[2,80734032,110858766,569032057,1253449650,119974494,1828064070,76133576,513992606,867271998,1036296626,267701572,(-449154748),58035086,200,29533608,26115201]⟩,⟨[fr314,fr1,fr25,fr36,fr4,fr6,fr59,fr240,fr60,fr147,fr10,fr11,fr68,fr31,fr32,fr320,fr34],[1,40367016,55429383,210204698,59987247,100,16598504,124128661,64181989,305300026,93143680,848684773,577653901,(-222365347),29017543,9516697,14766804]⟩,⟨[fr314,fr1,fr25,fr36,fr4,fr59,fr240,fr60,fr147,fr10,fr11,fr68,fr31,fr32,fr320,fr16,fr17],[1,40367016,55429383,210204698,59987247,16598504,124128661,64181989,305300026,93143680,848684773,577653901,(-222365347),29017543,9516697,100,14766804]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr41,fr4,fr6,fr59,fr10,fr11,fr64,fr65,fr320,fr66],[2,80734032,110858766,794296421,610600052,3598353008,361011381,128363978,119974494,200,33197008,684133353,2852677348,(-444730694),58035086,19033394,29533608]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr60,fr10,fr11,fr64,fr65,fr52,fr320,fr66],[3,121101048,166288149,1035413713,517535982,5410801674,332380902,179961741,300,391728015,438608007,4677380118,(-733490057),87052629,16598504,28550091,44300412]⟩,⟨[fr314,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr64,fr65,fr52,fr35,fr66],[2,80734032,110858766,344855820,1266548774,119974494,200,2095765642,76133576,513992606,1402675142,1036296626,(-951333491),58035086,17410134,2356917652,29533608]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr64,fr65,fr33,fr39,fr66],[2,80734032,110858766,138919419,386177652,1760870930,513992606,119974494,200,261152010,779300323,2879221672,(-449154748),58035086,703166747,26115201,29533608]⟩,⟨[fr314,fr1,fr25,fr114,fr3,fr36,fr4,fr6,fr27,fr8,fr28,fr10,fr11,fr64,fr65,fr40,fr66],[2,80734032,110858766,391696015,908481672,1221944082,119974494,200,783456030,76133576,1558600646,1558600646,790005592,(-449154748),58035086,26115201,29533608]⟩,⟨[fr314,fr1,fr25,fr36,fr41,fr4,fr6,fr38,fr147,fr10,fr11,fr64,fr65,fr33,fr42,fr43,fr66],[2,80734032,110858766,1233108808,64000,119974494,200,327884538,386113652,258358959,2095829642,(-449154748),58035086,251750962,391696015,26115201,29533608]⟩,⟨[fr314,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr64,fr65,fr52,fr49,fr66],[150,6055052400,8314407450,22918039435,148021805220,8998087050,15000,139505540760,5710018200,38549445450,105200635650,77722246950,(-33050099980),4352631450,127301224,1767688239,2215020600]⟩,⟨[fr314,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr11,fr64,fr65,fr58,fr66],[2,80734032,110858766,569032057,1253449650,119974494,200,1828064070,76133576,513992606,867271998,1036296626,267701572,(-449154748),58035086,26115201,29533608]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr41,fr4,fr6,fr59,fr10,fr11,fr72,fr73,fr320,fr66],[2,80734032,110858766,794296421,610600052,3598353008,361011381,128363978,119974494,200,33197008,684133353,2852677348,444730694,58035086,19033394,29533608]⟩,⟨[fr314,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr60,fr10,fr11,fr72,fr73,fr52,fr320,fr66],[3,121101048,166288149,1035413713,517535982,5410801674,332380902,179961741,300,391728015,438608007,4677380118,733490057,87052629,16598504,28550091,44300412]⟩,⟨[fr314,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr72,fr73,fr52,fr35,fr66],[2,80734032,110858766,344855820,1266548774,119974494,200,2095765642,76133576,513992606,1402675142,1036296626,951333491,58035086,17410134,2356917652,29533608]⟩]
private theorem frk16:FQ.allOk 16 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr314,fr1,fr25,fr3,fr36,fr4,fr6,fr27,fr38,fr10,fr11,fr68,fr72,fr73,fr33,fr39,fr66],[2,80734032,110858766,386177652,1483032092,119974494,200,261152010,265307717,513992606,2226309647,652912025,449154748,58035086,189174141,26115201,29533608]⟩,⟨[fr314,fr1,fr25,fr114,fr3,fr36,fr4,fr6,fr27,fr8,fr28,fr10,fr11,fr72,fr73,fr40,fr66],[2,80734032,110858766,391696015,908481672,1221944082,119974494,200,783456030,76133576,1558600646,1558600646,790005592,449154748,58035086,26115201,29533608]⟩,⟨[fr314,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr240,fr38,fr11,fr72,fr73,fr33,fr42,fr43,fr66],[2,80734032,110858766,386177652,716262890,32000,119974494,200,644536611,779300323,2095765642,449154748,58035086,703166747,391728015,26115201,29533608]⟩,⟨[fr314,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr72,fr73,fr52,fr49,fr66],[150,6055052400,8314407450,22918039435,148021805220,8998087050,15000,139505540760,5710018200,38549445450,105200635650,77722246950,33050099980,4352631450,127301224,1767688239,2215020600]⟩,⟨[fr314,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr11,fr72,fr73,fr58,fr66],[2,80734032,110858766,569032057,1253449650,119974494,200,1828064070,76133576,513992606,867271998,1036296626,267701572,449154748,58035086,26115201,29533608]⟩,⟨[fr321,fr1,fr83,fr26,fr84,fr4,fr13,fr28,fr29,fr86,fr322,fr87,fr89,fr33,fr324,fr143,fr325],[2,80734032,110858766,727963260,2356917652,119974494,200,231039454,1998561708,748743426,17410134,58035086,29533608,341709640,513992606,1142940488,23486469]⟩,⟨[fr321,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr85,fr16,fr86,fr87,fr88,fr90,fr91],[3,166288149,757778641,836116547,656154806,300,78345603,63328448,50871916,2236157137,121101048,4394801866,352126230,87052629,2994055775,215084591,44300412]⟩,⟨[fr321,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr85,fr16,fr86,fr31,fr97,fr88,fr91],[3,166288149,757778641,836116547,656154806,300,78345603,63328448,50871916,2236157137,121101048,4394801866,352126230,46073296,87052629,2994055775,44300412]⟩,⟨[fr321,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr86,fr31,fr97,fr88,fr100,fr101,fr91],[3,166288149,757778641,836116547,656154806,300,78345603,63328448,50871916,2236157137,352126230,46073296,87052629,2994055775,4394801866,(-121101048),44300412]⟩,⟨[fr321,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr86,fr31,fr97,fr88,fr102,fr103,fr91],[3,166288149,757778641,836116547,656154806,300,78345603,63328448,50871916,2236157137,352126230,46073296,87052629,2994055775,(-4354434850),40367016,44300412]⟩,⟨[fr321,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr86,fr31,fr97,fr88,fr104,fr105,fr91],[3,166288149,757778641,836116547,656154806,300,78345603,63328448,50871916,2236157137,352126230,46073296,87052629,2994055775,4273700818,121101048,44300412]⟩,⟨[fr321,fr3,fr4,fr13,fr7,fr38,fr29,fr85,fr16,fr86,fr327,fr107,fr108,fr109,fr110,fr14,fr91],[4,6046194824,896103794,400,104460804,152267152,2812666988,161468064,1261349056,1513250576,656154806,3385761968,387594130,396138589,116070172,221717532,59067216]⟩,⟨[fr321,fr1,fr2,fr3,fr4,fr13,fr7,fr8,fr75,fr9,fr86,fr119,fr145,fr143,fr126,fr139,fr127],[2,80734032,190691344,1907236753,119974494,200,52230402,76133576,752010952,403294847,44059476,186766220,1342072019,1142940488,110858766,58035086,29533608]⟩,⟨[fr321,fr1,fr83,fr3,fr4,fr5,fr13,fr7,fr86,fr143,fr185,fr66,fr123,fr188,fr56,fr332,fr333],[2,80734032,110858766,5760424524,304778152,184803658,200,52230402,2736053762,1142940488,(-95600909),58035086,29533608,2501302942,1406333494,76133576,757898638]⟩,⟨[fr321,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr86,fr143,fr185,fr66,fr123,fr188,fr56,fr332,fr334],[10,403670160,554293830,11520849048,7284315284,6684442814,1000,261152010,2159419762,5714702440,2402207717,290175430,147668040,985665662,7031667470,380667880,13491780382]⟩,⟨[fr379,fr1,fr25,fr3,fr4,fr6,fr27,fr38,fr29,fr30,fr239,fr10,fr31,fr32,fr33,fr34,fr35],[12,470332848,670791792,5224363996,780641856,1200,14471393412,1948727394,862983552,104532544,14471201424,2765904828,(-5853413605),119365236,3992394318,501524676,14471393412]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr39],[2,78388808,111798632,192376260,323024130,1868794752,460984138,130106976,200,261331360,753154789,2934561622,(-459704662),19894206,675635767,83587446,26133136]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr27,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr315],[2,78388808,111798632,433970004,323024130,460984138,130106976,200,261331360,753154789,2000164246,934397376,(-459704662),19894206,675635767,83587446,26133136]⟩,⟨[fr379,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr243,fr316],[2,78388808,111798632,323024130,300806592,983646858,130106976,200,261331360,753154789,1889236182,(-459704662),19894206,675635767,83587446,199620780,26133136]⟩,⟨[fr379,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr40,fr243,fr317],[2,78388808,111798632,584355490,300806592,1244978218,130106976,200,753154789,1889236182,(-459704662),19894206,675635767,83587446,13066568,264953620,13066568]⟩,⟨[fr379,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr243,fr318],[6,235166424,335395896,969072390,902419776,2950940574,390320928,600,522662720,2259464367,5667708546,(-1379113986),59682618,2026907301,250762338,337530980,13066568]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr319],[6,235166424,335395896,185131740,969072390,1947745216,2950940574,390320928,600,261331360,2259464367,6190371266,(-1379113986),59682618,2026907301,250762338,6533284]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr244,fr315],[2,78388808,111798632,1368367380,584355490,1868794752,460984138,130106976,200,753154789,2934561622,(-459704662),19894206,675635767,83587446,261331360,26133136]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr36,fr4,fr6,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr244,fr316],[1,39194404,55899316,392013039,292177745,1134050154,65053488,100,38759511,230492069,491823429,944618091,(-229852331),9947103,41793723,130665680,13066568]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr36,fr4,fr6,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr40,fr317],[1,39194404,55899316,490012299,292177745,1395381514,65053488,100,38759511,491823429,622489109,944618091,(-229852331),9947103,41793723,6533284,6533284]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr36,fr4,fr6,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr244,fr318],[3,117583212,167697948,1306704797,745867555,3402150462,195160464,300,116278533,691476207,1475470287,2833854273,(-689556993),29841309,125381169,261331360,6533284]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr244,fr319],[6,235166424,335395896,185131740,1230403750,1947745216,2950940574,390320928,600,2259464367,6190371266,(-1379113986),59682618,2026907301,250762338,261331360,6533284]⟩,⟨[fr379,fr1,fr25,fr36,fr41,fr4,fr6,fr240,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr42,fr43],[1,39194404,55899316,411798652,31998,65053488,100,134296845,295837361,161480067,1075315769,(-229852331),9947103,257077850,41793723,195982521,13066568]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr315],[2,78388808,111798632,1368367380,323024130,1868794752,460984138,130106976,200,261331360,753154789,2934561622,(-459704662),19894206,675635767,83587446,26133136]⟩,⟨[fr379,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr316],[2,78388808,111798632,123403350,300806592,784026078,130106976,200,261331360,653344399,199620780,1889236182,(-459704662),19894206,575825377,83587446,26133136]⟩,⟨[fr379,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr49,fr317],[22,862276888,1229784952,4337259510,3257896552,10820115438,1431176736,2200,8284702679,20756110022,2116138860,(-5056751282),218836266,7431993437,919461906,78399408,209065088]⟩,⟨[fr379,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr318],[6,235166424,335395896,631541410,902419776,2613409594,390320928,600,522662720,2090698877,337530980,5667708546,(-1379113986),59682618,1858141811,250762338,13066568]⟩]
private theorem frk17:FQ.allOk 16 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr379,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr319],[6,235166424,335395896,969072390,1577481736,2950940574,390320928,600,261331360,2259464367,6005239526,185131740,(-1379113986),59682618,2026907301,250762338,6533284]⟩,⟨[fr379,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr58,fr317],[10,391944040,558993160,1615120650,1801586920,4918234290,650534880,1000,3765773945,9594957890,1157879820,(-2298523310),99471030,3378178835,417937230,39199704,91465976]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr59,fr60,fr9,fr11,fr31,fr32,fr320,fr34],[4,156777616,223597264,361862484,192709152,5000227004,1051180663,260213952,400,65773033,259570588,923156141,5847993980,(-915887780),39788412,38759511,167174892]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr59,fr60,fr9,fr11,fr31,fr32,fr320,fr16,fr17],[4,156777616,223597264,361862484,192709152,5000227004,1051180663,260213952,65773033,259570588,923156141,5847993980,(-915887780),39788412,38759511,400,167174892]⟩,⟨[fr379,fr1,fr25,fr36,fr37,fr4,fr6,fr59,fr9,fr10,fr11,fr67,fr68,fr64,fr65,fr320,fr66],[4,156777616,223597264,4016931448,1180965957,260213952,400,65773033,1115865293,196646730,5289484766,259570588,39368038,(-915887780),39788412,38759511,167174892]⟩,⟨[fr379,fr1,fr25,fr36,fr41,fr4,fr6,fr60,fr9,fr10,fr11,fr68,fr64,fr65,fr52,fr320,fr66],[12,470332848,670791792,12568789706,786900666,780641856,1200,781087494,1769043087,996861741,15329986681,3792548051,(-3010755472),119365236,65773033,116278533,501524676]⟩,⟨[fr379,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr64,fr65,fr52,fr35,fr66],[12,470332848,670791792,1750330048,7864400796,780641856,1200,12903405252,465114132,2765904828,9062232336,5901881148,(-5853413605),119365236,104532544,14471393412,501524676]⟩,⟨[fr379,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr64,fr65,fr33,fr39,fr66],[2,78388808,111798632,192376260,323024130,1868794752,460984138,130106976,200,261331360,753154789,2934561622,(-459704662),19894206,675635767,26133136,83587446]⟩,⟨[fr379,fr1,fr25,fr114,fr3,fr36,fr4,fr6,fr27,fr8,fr28,fr10,fr11,fr64,fr65,fr40,fr66],[1,39194404,55899316,195982521,422843425,611387434,65053488,100,391997040,38759511,753154789,753154789,421955371,(-229852331),9947103,13066568,41793723]⟩,⟨[fr379,fr1,fr25,fr36,fr41,fr4,fr6,fr38,fr147,fr10,fr11,fr64,fr65,fr33,fr42,fr43,fr66],[1,39194404,55899316,680392342,31998,65053488,100,161540516,161480067,134296845,1075315769,(-229852331),9947103,122781005,195982521,13066568,41793723]⟩,⟨[fr379,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr64,fr65,fr52,fr49,fr66],[300,11758321200,16769794800,37728503945,305145470490,19516046400,30000,286406647770,11627853300,69147620700,226555808400,147547028700,(-67948625810),2984130900,201414698,3617848353,12538116900]⟩,⟨[fr379,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr11,fr64,fr65,fr58,fr66],[1,39194404,55899316,284707235,595450071,65053488,100,914659760,38759511,230492069,433938006,491823429,160624011,(-229852331),9947103,13066568,41793723]⟩,⟨[fr379,fr1,fr25,fr2,fr36,fr37,fr41,fr4,fr6,fr59,fr9,fr10,fr11,fr72,fr73,fr320,fr66],[4,156777616,223597264,558509214,5133949876,661824781,259570588,260213952,400,65773033,1115865293,196646730,5847993980,915887780,39788412,38759511,167174892]⟩,⟨[fr379,fr1,fr25,fr2,fr36,fr37,fr41,fr4,fr6,fr60,fr9,fr11,fr72,fr73,fr52,fr320,fr66],[12,470332848,670791792,2795686310,18824736820,996861741,122326172,780641856,1200,1445661988,1769043087,19122534732,3010755472,119365236,65773033,116278533,501524676]⟩,⟨[fr379,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr72,fr73,fr52,fr35,fr66],[12,470332848,670791792,1750330048,7864400796,780641856,1200,12903405252,465114132,2765904828,9062232336,5901881148,5853413605,119365236,104532544,14471393412,501524676]⟩,⟨[fr379,fr1,fr25,fr3,fr36,fr4,fr6,fr27,fr38,fr10,fr11,fr68,fr72,fr73,fr33,fr39,fr66],[2,78388808,111798632,323024130,1484042232,130106976,200,261331360,292170651,460984138,2281201224,653360398,459704662,19894206,214651629,26133136,83587446]⟩,⟨[fr379,fr1,fr25,fr114,fr3,fr36,fr4,fr6,fr27,fr8,fr28,fr10,fr11,fr72,fr73,fr40,fr66],[1,39194404,55899316,195982521,422843425,611387434,65053488,100,391997040,38759511,753154789,753154789,421955371,229852331,9947103,13066568,41793723]⟩,⟨[fr379,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr240,fr38,fr11,fr72,fr73,fr33,fr42,fr43,fr66],[2,78388808,111798632,323024130,823469312,31998,130106976,200,591617820,753154789,2150567542,459704662,19894206,675635767,391997040,26133136,83587446]⟩,⟨[fr379,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr72,fr73,fr52,fr49,fr66],[300,11758321200,16769794800,37728503945,305145470490,19516046400,30000,286406647770,11627853300,69147620700,226555808400,147547028700,67948625810,2984130900,201414698,3617848353,12538116900]⟩,⟨[fr379,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr11,fr72,fr73,fr58,fr66],[1,39194404,55899316,284707235,595450071,65053488,100,914659760,38759511,230492069,433938006,491823429,160624011,229852331,9947103,13066568,41793723]⟩,⟨[fr380,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr16,fr86,fr87,fr88,fr90,fr91],[6,335395896,1091834494,1641216436,1756894390,1366573462,600,156798816,232557066,4053814602,235166424,8622905648,912888866,59682618,5885502196,90881029,250762338]⟩,⟨[fr380,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr16,fr86,fr31,fr97,fr88,fr91],[6,335395896,1091834494,1641216436,1756894390,1366573462,600,156798816,232557066,4053814602,235166424,8622905648,912888866,88166825,59682618,5885502196,250762338]⟩,⟨[fr380,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr86,fr31,fr97,fr88,fr100,fr101,fr91],[6,335395896,1091834494,1641216436,1756894390,1366573462,600,156798816,232557066,4053814602,912888866,88166825,59682618,5885502196,8622905648,(-235166424),250762338]⟩,⟨[fr380,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr86,fr31,fr97,fr88,fr102,fr103,fr91],[6,335395896,1091834494,1641216436,1756894390,1366573462,600,156798816,232557066,4053814602,912888866,88166825,59682618,5885502196,(-8544516840),78388808,250762338]⟩,⟨[fr380,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr86,fr31,fr97,fr88,fr104,fr105,fr91],[6,335395896,1091834494,1641216436,1756894390,1366573462,600,156798816,232557066,4053814602,912888866,88166825,59682618,5885502196,8387739224,235166424,250762338]⟩,⟨[fr380,fr3,fr4,fr13,fr7,fr179,fr38,fr29,fr85,fr16,fr86,fr327,fr107,fr109,fr110,fr14,fr91],[8,12857977630,1887001366,800,209065088,1000254838,310076088,4404831298,313555232,3194346782,4039537942,1366573462,7391811774,348936949,79576824,447194528,334349784]⟩,⟨[fr380,fr1,fr2,fr3,fr4,fr13,fr7,fr8,fr75,fr9,fr86,fr119,fr145,fr143,fr126,fr139,fr127],[6,235166424,1909615926,5639712645,390320928,600,156798816,232557066,2380479624,1069224555,95107434,573080254,4022784433,3383265168,335395896,59682618,250762338]⟩,⟨[fr380,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr86,fr143,fr185,fr66,fr123,fr188,fr56,fr332,fr333],[1,39194404,55899316,31729194,3524424578,65053488,100,26133136,1738832886,563877528,(-99186651),9947103,41793723,1436441520,675635767,38759511,683286731]⟩,⟨[fr380,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr86,fr143,fr185,fr66,fr123,fr188,fr56,fr332,fr334],[5,195972020,279496580,7270953514,3881421212,3556153772,500,130665680,1740502856,2819387640,1282143631,49735515,208968615,69900056,3378178835,193797555,7252027661]⟩,⟨[fr387,fr1,fr25,fr3,fr6,fr27,fr38,fr29,fr30,fr239,fr10,fr31,fr32,fr33,fr34,fr35],[12,301636848,661702968,5952546832,1200,14269654920,1931921976,780522756,103611388,14269462920,2815653228,(-5794881649),97263504,3439475316,530098356,14269654920]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr39],[4,100545616,220567656,356655274,923167476,3655453116,938551076,400,518056940,1505389418,5792665520,(-915174953),32421168,1179016094,176699452,51805694]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr37,fr6,fr27,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr315],[4,100545616,220567656,860184946,923167476,938551076,400,518056940,1505389418,3964938962,1827726558,(-915174953),32421168,1179016094,176699452,51805694]⟩]
private theorem frk18:FQ.allOk 16 frc18=true:=by decide +kernel
@[reducible] private noncomputable def frc19:List FQ.C:=[⟨[fr387,fr1,fr25,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr243,fr316],[4,100545616,220567656,923167476,547111476,1974664956,400,518056940,1505389418,3720437760,(-915174953),32421168,1179016094,176699452,420430136,51805694]⟩,⟨[fr387,fr1,fr25,fr3,fr36,fr37,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr40,fr243,fr317],[4,100545616,220567656,1441224416,547111476,2492721896,400,1505389418,3720437760,(-915174953),32421168,1179016094,176699452,25902847,549944371,25902847]⟩,⟨[fr387,fr1,fr25,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr243,fr318],[12,301636848,661702968,2769502428,1641334428,5923994868,1200,1036113880,4516168254,11161313280,(-2745524859),97263504,3537048282,530098356,743233468,25902847]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr319],[24,603273696,1323405936,585760824,5539004856,7427124376,11847989736,2400,1036113880,9032336508,24394854320,(-5491049718),194527008,7074096564,1060196712,25902847]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr244,fr315],[4,100545616,220567656,2687911504,1441224416,3655453116,938551076,400,1505389418,5792665520,(-915174953),32421168,1179016094,176699452,518056940,51805694]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr6,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr244,fr316],[4,100545616,220567656,1554234820,1441224416,4496441388,400,326373324,938551076,1974664956,3720437760,(-915174953),32421168,176699452,518056940,51805694]⟩,⟨[fr387,fr1,fr25,fr3,fr36,fr37,fr41,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr40,fr317],[500,12568202000,27570957000,136157502320,156380033860,234598025060,32996662260,50000,188173677250,509050269680,(-114396869125),4052646000,147377011750,22087431500,2687911504,3787800246]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr6,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr244,fr318],[12,301636848,661702968,5180761400,3805616308,13489324164,1200,979119972,2815653228,5923994868,11161313280,(-2745524859),97263504,530098356,1036113880,25902847]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr244,fr319],[24,603273696,1323405936,585760824,6575118736,7427124376,11847989736,2400,9032336508,24394854320,(-5491049718),194527008,7074096564,1060196712,1036113880,25902847]⟩,⟨[fr387,fr1,fr25,fr3,fr36,fr41,fr6,fr240,fr38,fr11,fr31,fr32,fr33,fr34,fr42,fr43],[4,100545616,220567656,923039476,1583481356,128000,400,1197387546,1505389418,4238622700,(-915174953),32421168,1179016094,176699452,777021410,51805694]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr315],[4,100545616,220567656,2687911504,923167476,3655453116,938551076,400,518056940,1505389418,5792665520,(-915174953),32421168,1179016094,176699452,51805694]⟩,⟨[fr387,fr1,fr25,fr3,fr36,fr37,fr6,fr27,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr316],[4,100545616,220567656,502737340,547111476,1554234820,400,518056940,1295174350,420430136,3720437760,(-915174953),32421168,968801026,176699452,51805694]⟩,⟨[fr387,fr1,fr25,fr3,fr36,fr37,fr6,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr49,fr317],[44,1106001776,2426244216,11709013056,6460721248,21721314516,4400,16559283598,41146062866,3923208014,(-10066924483),356632848,12969177034,1943693972,155417082,414445552]⟩,⟨[fr387,fr1,fr25,fr3,fr36,fr37,fr6,fr27,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr318],[12,301636848,661702968,2026268960,1641334428,5180761400,1200,1036113880,4144551520,743233468,11161313280,(-2745524859),97263504,3165431548,530098356,25902847]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr58,fr317],[20,502728080,1102838280,2171819075,4615837380,7916126780,9873324780,2000,7526947090,21192473500,(-4575874765),162105840,5895080470,883497260,77708541,181319929]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr37,fr41,fr6,fr59,fr9,fr11,fr31,fr32,fr320,fr34],[4,100545616,220567656,2579086420,1629858258,8794516804,193417225,429984712,400,22018057,1097422763,7844140424,(-1257087437),32421168,81593331,176699452]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr37,fr41,fr59,fr9,fr11,fr31,fr32,fr320,fr16,fr17],[4,100545616,220567656,2579086420,1629858258,8794516804,193417225,429984712,22018057,1097422763,7844140424,(-1257087437),32421168,81593331,400,176699452]⟩,⟨[fr387,fr1,fr25,fr3,fr37,fr6,fr59,fr9,fr147,fr11,fr67,fr68,fr64,fr65,fr320,fr66],[4,100545616,220567656,720772267,144300658,400,22018057,188336772,1818171982,3446882022,429984712,3537288978,(-1257087437),32421168,81593331,176699452]⟩,⟨[fr387,fr1,fr25,fr3,fr36,fr6,fr240,fr9,fr11,fr67,fr68,fr64,fr65,fr52,fr320,fr66],[12,301636848,661702968,4361141406,5557506506,1200,2631726579,3292268289,13119399319,1554170820,7833113681,(-3859334539),97263504,22018057,244779993,530098356]⟩,⟨[fr387,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr64,fr65,fr52,fr35,fr66],[12,301636848,661702968,1809761944,8494463184,1200,12715484100,979119972,2815653228,8833302396,5923994868,(-5794881649),97263504,103611388,14269654920,530098356]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr64,fr65,fr33,fr39,fr66],[4,100545616,220567656,356655274,923167476,3655453116,938551076,400,518056940,1505389418,5792665520,(-915174953),32421168,1179016094,51805694,176699452]⟩,⟨[fr387,fr1,fr25,fr114,fr3,fr36,fr6,fr27,fr8,fr28,fr10,fr11,fr64,fr65,fr40,fr66],[4,100545616,220567656,777021410,1959281356,2424213628,400,1554170820,326373324,3010778836,3010778836,1648210000,(-915174953),32421168,51805694,176699452]⟩,⟨[fr387,fr1,fr25,fr36,fr41,fr6,fr240,fr38,fr147,fr11,fr64,fr65,fr33,fr42,fr43,fr66],[4,100545616,220567656,1583481356,128000,400,274348070,1043869680,923039476,4238622700,(-915174953),32421168,717496356,777021410,51805694,176699452]⟩,⟨[fr387,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr64,fr65,fr52,fr49,fr66],[60,1508184240,3308514840,7859671810,63876798300,6000,56442593040,4895599860,14078266140,44166511980,29619974340,(-13515615415),486317520,42401776,713482746,2650491780]⟩,⟨[fr387,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr11,fr64,fr65,fr58,fr66],[4,100545616,220567656,1129007278,2643409368,400,3626398580,326373324,938551076,1720241892,1974664956,612096120,(-915174953),32421168,51805694,176699452]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr37,fr41,fr6,fr59,fr9,fr11,fr72,fr73,fr320,fr66],[4,100545616,220567656,2579086420,1629858258,8794516804,193417225,429984712,400,22018057,1097422763,7844140424,1257087437,32421168,81593331,176699452]⟩,⟨[fr387,fr1,fr25,fr2,fr3,fr36,fr41,fr6,fr9,fr11,fr67,fr72,fr73,fr52,fr320,fr66],[24,603273696,1323405936,15666227362,8722282812,52974374052,2631726579,2400,6584536578,47168479158,476615061,7718669078,194527008,44036114,489559986,1060196712]⟩,⟨[fr387,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr72,fr73,fr52,fr35,fr66],[12,301636848,661702968,1809761944,8494463184,1200,12715484100,979119972,2815653228,8833302396,5923994868,5794881649,97263504,103611388,14269654920,530098356]⟩,⟨[fr387,fr1,fr25,fr3,fr36,fr6,fr27,fr38,fr10,fr11,fr68,fr72,fr73,fr33,fr39,fr66],[4,100545616,220567656,923167476,2942142568,400,518056940,566838342,938551076,4497459170,1295206350,915174953,32421168,240465018,51805694,176699452]⟩,⟨[fr387,fr1,fr25,fr114,fr3,fr36,fr6,fr27,fr8,fr28,fr10,fr11,fr72,fr73,fr40,fr66],[4,100545616,220567656,777021410,1959281356,2424213628,400,1554170820,326373324,3010778836,3010778836,1648210000,915174953,32421168,51805694,176699452]⟩,⟨[fr387,fr1,fr25,fr3,fr36,fr37,fr6,fr240,fr38,fr11,fr72,fr73,fr33,fr42,fr43,fr66],[4,100545616,220567656,923167476,1583225356,64000,400,1197515546,1505389418,4238494700,915174953,32421168,1179016094,777085410,51805694,176699452]⟩,⟨[fr387,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr72,fr73,fr52,fr49,fr66],[60,1508184240,3308514840,7859671810,63876798300,6000,56442593040,4895599860,14078266140,44166511980,29619974340,13515615415,486317520,42401776,713482746,2650491780]⟩]
private theorem frk19:FQ.allOk 16 frc19=true:=by decide +kernel
@[reducible] private noncomputable def frc20:List FQ.C:=[⟨[fr387,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr11,fr72,fr73,fr58,fr66],[4,100545616,220567656,1129007278,2643409368,400,3626398580,326373324,938551076,1720241892,1974664956,612096120,915174953,32421168,51805694,176699452]⟩,⟨[fr388,fr83,fr114,fr3,fr26,fr4,fr5,fr13,fr7,fr8,fr38,fr75,fr85,fr16,fr87,fr88,fr89],[1,55141914,1423754679,2134040658,1723441007,1,1,100,25902847,40786460,40806871,671080967,25136404,971967361,8105292,752694710,44174863]⟩,⟨[fr388,fr83,fr114,fr3,fr26,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr16,fr87,fr88,fr90,fr91],[12,661702968,17085056148,5112771992,2869900048,2684323880,2684323880,1200,310834164,979119972,7074096564,301636848,17032256068,97263504,11716660388,140982611,530098356]⟩,⟨[fr388,fr83,fr114,fr3,fr26,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr16,fr31,fr97,fr88,fr91],[12,661702968,17085056148,5112771992,2869900048,2684323880,2684323880,1200,310834164,979119972,7074096564,301636848,17032256068,150807901,97263504,11716660388,530098356]⟩,⟨[fr388,fr83,fr114,fr3,fr26,fr4,fr5,fr13,fr7,fr38,fr29,fr31,fr97,fr88,fr100,fr101,fr91],[12,661702968,17085056148,5112771992,2869900048,2684323880,2684323880,1200,310834164,979119972,7074096564,150807901,97263504,11716660388,17032256068,(-301636848),530098356]⟩,⟨[fr388,fr83,fr114,fr3,fr26,fr4,fr5,fr13,fr7,fr38,fr29,fr31,fr97,fr88,fr102,fr103,fr91],[12,661702968,17085056148,5112771992,2869900048,2684323880,2684323880,1200,310834164,979119972,7074096564,150807901,97263504,11716660388,(-16931710452),100545616,530098356]⟩,⟨[fr388,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr86,fr31,fr97,fr88,fr104,fr105,fr91],[12,661702968,19954956196,5112771992,2684323880,2684323880,1200,310834164,979119972,7074096564,2869900048,150807901,97263504,11716660388,16730619220,301636848,530098356]⟩,⟨[fr388,fr114,fr3,fr26,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr107,fr108,fr109,fr110,fr14,fr91],[12,11769460468,16829432380,2869900048,2684323880,2684323880,1200,310834164,979119972,7074096564,301636848,6401064708,5315595680,140982611,97263504,661702968,530098356]⟩,⟨[fr388,fr1,fr3,fr13,fr7,fr8,fr240,fr75,fr147,fr328,fr143,fr126,fr139,fr127,fr50,fr69],[1,25136404,1081680622,100,25902847,81593331,671080970,21000,752673709,(-397097013),558558463,55141914,8105292,44174863,1723441011,671059970]⟩,⟨[fr388,fr1,fr114,fr36,fr4,fr5,fr13,fr7,fr8,fr119,fr143,fr126,fr139,fr127,fr389,fr56,fr23],[2,50272808,2847509358,2248220694,397118013,397118013,200,51805694,163186662,1026657666,1117116926,110283828,16210584,88349726,2929165097,1505389418,602576375]⟩,⟨[fr388,fr1,fr114,fr4,fr5,fr13,fr7,fr8,fr240,fr119,fr143,fr126,fr139,fr127,fr50,fr56,fr187],[6,150818424,2684197880,1191354039,1191354039,600,155417082,489559986,5858330194,150807901,3351350778,330851484,48631752,265049178,4971998306,4516168254,6979766166]⟩,⟨[fr388,fr1,fr114,fr3,fr13,fr7,fr75,fr9,fr328,fr143,fr126,fr139,fr127,fr50,fr390,fr189],[1,25136404,1423754679,410599652,100,25902847,671080970,752694709,273962957,558558463,55141914,8105292,44174863,1723441011,1423775679,81593331]⟩,⟨[fr388,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr119,fr143,fr126,fr139,fr127,fr54,fr56,fr392],[6,150818424,2684197880,6979766166,1191354039,1191354039,600,155417082,489559986,150807901,3351350778,330851484,48631752,265049178,4971998306,4516168254,5858330194]⟩,⟨[fr388,fr1,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr143,fr185,fr66,fr123,fr56,fr50,fr189,fr188],[12,301636848,661702968,5368395760,13959532332,2684323880,2684323880,1200,310834164,6702701556,150807901,97263504,530098356,9032336508,9943996612,979119972,11716660388]⟩,⟨[fr388,fr83,fr114,fr3,fr13,fr38,fr234,fr101,fr34,fr196,fr50,fr33,fr421,fr441,fr442,fr423],[2,110283828,2847509358,3668750662,200,752694709,1066844118,(-50272808),16210584,88349726,3446882022,589508047,794236026,2053315332,547925914,51805694]⟩,⟨[fr445,fr1,fr25,fr3,fr6,fr27,fr38,fr29,fr30,fr239,fr10,fr31,fr32,fr33,fr34,fr35],[3,86364759,163866234,1488136708,300,3487566882,482980494,115283841,25902847,3487518882,783760155,(-1412032969),82368588,819945405,50065563,3487566882]⟩,⟨[fr445,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr39],[2,57576506,109244156,125096405,514814970,1721264094,522506770,200,259028470,779310325,2843101528,(-446436989),54912392,589508047,33377042,25902847]⟩,⟨[fr445,fr1,fr25,fr2,fr3,fr37,fr6,fr27,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr315],[2,57576506,109244156,430092473,514814970,522506770,200,259028470,779310325,1982469481,860632047,(-446436989),54912392,589508047,33377042,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr243,fr316],[2,57576506,109244156,514814970,167093274,1040563710,200,259028470,779310325,1806987648,(-446436989),54912392,589508047,33377042,263446300,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr40,fr243,fr317],[4,115153012,218488312,1547686880,334186548,2599184360,400,1558620650,3613975296,(-892873978),109824784,1179016094,66754084,25902847,656406835,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr243,fr318],[12,345459036,655464936,3088889820,1002559644,6243382260,1200,1036113880,4675861950,10841925888,(-2678621934),329474352,3537048282,200262252,1062620860,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr243,fr319],[24,690918072,1310929872,6177779640,6149574808,12486764520,2400,1036113880,9351723900,23756079536,(-5357243868),658948704,7074096564,400524504,53013960,25902847]⟩,⟨[fr445,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr244,fr315],[2,57576506,109244156,1290724520,773843440,1721264094,522506770,200,779310325,2843101528,(-446436989),54912392,589508047,33377042,259028470,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr244,fr316],[2,57576506,109244156,510397140,167093274,777117410,200,647587175,263446300,1806987648,(-446436989),54912392,457784897,33377042,259028470,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr41,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr40,fr317],[50,1439412650,2731103900,14094831320,14679841210,23300108810,3938441010,5000,19482758125,50425945880,(-11160924725),1372809800,14737701175,834426050,258144904,389426271]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr244,fr318],[12,345459036,655464936,3062382840,1002559644,5180761400,1200,4144551520,1062620860,10841925888,(-2678621934),329474352,3005737852,200262252,1036113880,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr244,fr319],[24,690918072,1310929872,7160879560,6149574808,12433750560,2400,9325216920,53013960,23756079536,(-5357243868),658948704,7047589584,400524504,1036113880,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr41,fr6,fr240,fr38,fr11,fr31,fr32,fr33,fr34,fr42,fr43],[2,57576506,109244156,514750970,685278214,64000,200,651925005,779310325,2066080118,(-446436989),54912392,589508047,33377042,388510705,25902847]⟩,⟨[fr445,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr315],[2,57576506,109244156,1290724520,514814970,1721264094,522506770,200,259028470,779310325,2843101528,(-446436989),54912392,589508047,33377042,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr27,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr316],[2,57576506,109244156,251368670,167093274,777117410,200,259028470,647587175,263446300,1806987648,(-446436989),54912392,457784897,33377042,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr49,fr317],[22,633341566,1201685716,6440050080,3230360624,11446200810,2200,8572413575,20573031433,1376060455,(-4910806879),604036312,6484588517,367147462,77708541,207222776]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr27,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr318],[12,345459036,655464936,2026268960,1002559644,5180761400,1200,1036113880,4144551520,1062620860,10841925888,(-2678621934),329474352,3005737852,200262252,25902847]⟩]
private theorem frk20:FQ.allOk 16 frc20=true:=by decide +kernel
@[reducible] private noncomputable def frc21:List FQ.C:=[⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr27,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr319],[24,690918072,1310929872,6124765680,6149574808,12433750560,2400,1036113880,9325216920,53013960,23756079536,(-5357243868),658948704,7047589584,400524504,25902847]⟩,⟨[fr445,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr58,fr317],[20,575765060,1092441560,1639506755,5148149700,6851502140,10405637100,2000,7793103250,20660161180,(-4464369890),549123920,5895080470,333770420,77708541,181319929]⟩,⟨[fr445,fr1,fr25,fr3,fr27,fr38,fr29,fr30,fr239,fr10,fr31,fr32,fr33,fr16,fr17,fr35],[3,86364759,163866234,1488136708,3487566882,482980494,115283841,25902847,3487518882,783760155,(-1412032969),82368588,819945405,300,50065563,3487566882]⟩,⟨[fr445,fr1,fr25,fr2,fr3,fr36,fr37,fr27,fr38,fr11,fr31,fr32,fr33,fr16,fr17,fr39],[2,57576506,109244156,125096405,514814970,1721264094,522506770,259028470,779310325,2843101528,(-446436989),54912392,589508047,200,33377042,25902847]⟩,⟨[fr445,fr1,fr25,fr114,fr3,fr36,fr27,fr8,fr28,fr10,fr11,fr31,fr32,fr16,fr17,fr40],[2,57576506,109244156,388510705,1032871910,1212106814,777085410,189802278,1558620650,1558620650,770873768,(-446436989),54912392,200,33377042,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr41,fr240,fr38,fr11,fr31,fr32,fr33,fr16,fr17,fr42,fr43],[2,57576506,109244156,514750970,685278214,64000,651925005,779310325,2066080118,(-446436989),54912392,589508047,200,33377042,388510705,25902847]⟩,⟨[fr445,fr1,fr25,fr114,fr3,fr27,fr8,fr28,fr30,fr239,fr10,fr31,fr32,fr16,fr17,fr49],[150,4318237950,8193311700,20392559565,152247409678,139502675280,11052289506,29639363718,132620056,110388798510,74063676570,(-32819673895),4118429400,15000,2503278150,1743783441]⟩,⟨[fr445,fr1,fr25,fr114,fr3,fr27,fr8,fr28,fr239,fr10,fr11,fr31,fr32,fr16,fr17,fr58],[2,57576506,109244156,564503639,1374935916,1813199290,189802278,522506770,860120946,1040563710,252816828,(-446436989),54912392,200,33377042,25902847]⟩,⟨[fr445,fr1,fr25,fr3,fr6,fr59,fr9,fr147,fr11,fr67,fr68,fr31,fr32,fr50,fr320,fr34],[4,115153012,218488312,1095476121,400,8710249,17420498,2133388914,3078433858,483215944,4331586998,(-1341248926),109824784,736896328,94901139,66754084]⟩,⟨[fr445,fr1,fr25,fr3,fr59,fr9,fr147,fr11,fr67,fr68,fr31,fr32,fr50,fr320,fr16,fr17],[4,115153012,218488312,1095476121,8710249,17420498,2133388914,3078433858,483215944,4331586998,(-1341248926),109824784,736896328,94901139,400,66754084]⟩,⟨[fr445,fr1,fr25,fr2,fr3,fr36,fr37,fr41,fr6,fr59,fr9,fr11,fr64,fr65,fr320,fr66],[4,115153012,218488312,3164629972,2162170578,9859141444,100262569,483215944,400,8710249,1084114955,8376452744,(-1341248926),109824784,94901139,66754084]⟩,⟨[fr445,fr1,fr25,fr3,fr37,fr6,fr9,fr147,fr11,fr67,fr68,fr64,fr65,fr52,fr320,fr66],[12,345459036,655464936,3638764882,352336519,1200,613643989,5277401752,10340646066,1554170820,11889416502,(-4058587774),329474352,8710249,284703417,200262252]⟩,⟨[fr445,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr64,fr65,fr52,fr35,fr66],[3,86364759,163866234,532287334,2043768948,300,3099024177,284703417,783760155,2048631903,1560845565,(-1412032969),82368588,25902847,3487566882,50065563]⟩,⟨[fr445,fr1,fr25,fr2,fr3,fr36,fr37,fr6,fr27,fr38,fr11,fr64,fr65,fr33,fr39,fr66],[2,57576506,109244156,125096405,514814970,1721264094,522506770,200,259028470,779310325,2843101528,(-446436989),54912392,589508047,25902847,33377042]⟩,⟨[fr445,fr1,fr25,fr114,fr3,fr36,fr6,fr27,fr8,fr28,fr10,fr11,fr64,fr65,fr40,fr66],[2,57576506,109244156,388510705,1032871910,1212106814,200,777085410,189802278,1558620650,1558620650,770873768,(-446436989),54912392,25902847,33377042]⟩,⟨[fr445,fr1,fr25,fr36,fr41,fr6,fr240,fr38,fr147,fr11,fr64,fr65,fr33,fr42,fr43,fr66],[2,57576506,109244156,685278214,64000,200,137174035,521934840,514750970,2066080118,(-446436989),54912392,332132562,388510705,25902847,33377042]⟩,⟨[fr445,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr64,fr65,fr52,fr49,fr66],[150,4318237950,8193311700,23708060965,154501950630,15000,137513374440,14235170850,39188007750,102431595150,78042278250,(-32819673895),4118429400,132620056,1743783441,2503278150]⟩,⟨[fr445,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr11,fr64,fr65,fr58,fr66],[2,57576506,109244156,564503639,1374935916,200,1813199290,189802278,522506770,860120946,1040563710,252816828,(-446436989),54912392,25902847,33377042]⟩,⟨[fr445,fr1,fr25,fr2,fr3,fr36,fr37,fr41,fr6,fr59,fr9,fr11,fr72,fr73,fr320,fr66],[4,115153012,218488312,3164629972,2162170578,9859141444,100262569,483215944,400,8710249,1084114955,8376452744,1341248926,109824784,94901139,66754084]⟩,⟨[fr445,fr1,fr25,fr2,fr3,fr36,fr41,fr6,fr9,fr11,fr67,fr72,fr73,fr52,fr320,fr66],[24,690918072,1310929872,19206104290,12554931516,59521815588,2991037395,2400,6504689730,50442199926,117304245,8117175548,658948704,17420498,569406834,400524504]⟩,⟨[fr445,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr72,fr73,fr52,fr35,fr66],[3,86364759,163866234,532287334,2043768948,300,3099024177,284703417,783760155,2048631903,1560845565,1412032969,82368588,25902847,3487566882,50065563]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr6,fr27,fr38,fr10,fr11,fr68,fr72,fr73,fr33,fr39,fr66],[2,57576506,109244156,514814970,1471071284,200,259028470,256803555,522506770,2195498353,647603175,446436989,54912392,67001277,25902847,33377042]⟩,⟨[fr445,fr1,fr25,fr114,fr3,fr36,fr6,fr27,fr8,fr28,fr10,fr11,fr72,fr73,fr40,fr66],[2,57576506,109244156,388510705,1032871910,1212106814,200,777085410,189802278,1558620650,1558620650,770873768,446436989,54912392,25902847,33377042]⟩,⟨[fr445,fr1,fr25,fr3,fr36,fr37,fr6,fr240,fr38,fr11,fr72,fr73,fr33,fr42,fr43,fr66],[2,57576506,109244156,514814970,685150214,32000,200,651989005,779310325,2066016118,446436989,54912392,589508047,388542705,25902847,33377042]⟩,⟨[fr445,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr72,fr73,fr52,fr49,fr66],[150,4318237950,8193311700,23708060965,154501950630,15000,137513374440,14235170850,39188007750,102431595150,78042278250,32819673895,4118429400,132620056,1743783441,2503278150]⟩,⟨[fr445,fr1,fr25,fr114,fr3,fr6,fr27,fr8,fr28,fr239,fr10,fr11,fr72,fr73,fr58,fr66],[2,57576506,109244156,564503639,1374935916,200,1813199290,189802278,522506770,860120946,1040563710,252816828,446436989,54912392,25902847,33377042]⟩,⟨[fr446,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr16,fr86,fr87,fr88,fr90,fr91],[6,327732468,10190403026,2822542156,1288930708,1288930708,600,155417082,569406834,3537048282,172729518,8707999592,1647874952,164737176,5964792658,411971731,100131126]⟩,⟨[fr446,fr83,fr114,fr3,fr26,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr16,fr31,fr97,fr88,fr91],[6,327732468,8542528074,2822542156,1647874952,1288930708,1288930708,600,155417082,569406834,3537048282,172729518,8707999592,82239797,164737176,5964792658,100131126]⟩,⟨[fr446,fr83,fr114,fr3,fr26,fr4,fr5,fr13,fr7,fr38,fr29,fr31,fr97,fr88,fr100,fr101,fr91],[6,327732468,8542528074,2822542156,1647874952,1288930708,1288930708,600,155417082,569406834,3537048282,82239797,164737176,5964792658,8707999592,(-172729518),100131126]⟩,⟨[fr446,fr83,fr114,fr3,fr26,fr4,fr5,fr13,fr7,fr38,fr29,fr31,fr97,fr88,fr102,fr103,fr91],[6,327732468,8542528074,2822542156,1647874952,1288930708,1288930708,600,155417082,569406834,3537048282,82239797,164737176,5964792658,(-8650423086),57576506,100131126]⟩,⟨[fr446,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr86,fr31,fr97,fr88,fr104,fr105,fr91],[6,327732468,10190403026,2822542156,1288930708,1288930708,600,155417082,569406834,3537048282,1647874952,82239797,164737176,5964792658,8535270074,172729518,100131126]⟩,⟨[fr446,fr114,fr3,fr26,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr107,fr108,fr109,fr110,fr14,fr91],[6,5799321140,8787334814,1647874952,1288930708,1288930708,600,155417082,569406834,3537048282,172729518,3221585724,2743206934,411971731,164737176,327732468,100131126]⟩]
private theorem frk21:FQ.allOk 16 frc21=true:=by decide +kernel
@[reducible] private noncomputable def frc22:List FQ.C:=[⟨[fr446,fr1,fr3,fr13,fr7,fr8,fr240,fr75,fr147,fr328,fr143,fr126,fr139,fr127,fr50,fr69],[1,28788253,1055065006,100,25902847,94901139,644465354,21000,779289325,(-374796038),565719207,54622078,27456196,16688521,1723441011,644444354]⟩,⟨[fr446,fr1,fr114,fr36,fr4,fr5,fr13,fr7,fr8,fr119,fr143,fr126,fr139,fr127,fr389,fr56,fr23],[2,57576506,2847509358,2248220694,374817038,374817038,200,51805694,189802278,1048958641,1131438414,109244156,54912392,33377042,2982396329,1558620650,602576375]⟩,⟨[fr446,fr1,fr114,fr4,fr5,fr13,fr7,fr8,fr240,fr119,fr143,fr126,fr139,fr127,fr50,fr56,fr187],[3,86364759,1288867708,562225557,562225557,300,77708541,284703417,2982396329,82239797,1697157621,163866234,82368588,50065563,2592461617,2337930975,3569729931]⟩,⟨[fr446,fr1,fr114,fr3,fr13,fr7,fr75,fr9,fr328,fr143,fr126,fr139,fr127,fr50,fr390,fr189],[1,28788253,1423754679,410599652,100,25902847,644465354,779310325,269648316,565719207,54622078,27456196,16688521,1723441011,1423775679,94901139]⟩,⟨[fr446,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr119,fr143,fr126,fr139,fr127,fr54,fr56,fr392],[3,86364759,1288867708,3569729931,562225557,562225557,300,77708541,284703417,82239797,1697157621,163866234,82368588,50065563,2592461617,2337930975,2982396329]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr143,fr185,fr66,fr123,fr56,fr50,fr189,fr188],[6,172729518,327732468,2577735416,7139459862,1288930708,1288930708,600,155417082,3394315242,82239797,164737176,100131126,4675861950,5184923234,569406834,5964792658]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr143,fr185,fr66,fr123,fr56,fr50,fr405],[6,172729518,327732468,8542528074,7139459862,1288930708,1288930708,600,155417082,569406834,3394315242,82239797,164737176,100131126,4675861950,5184923234,5964792658]⟩,⟨[fr446,fr83,fr114,fr3,fr13,fr38,fr234,fr101,fr34,fr196,fr50,fr33,fr421,fr441,fr442,fr423],[2,109244156,2847509358,3668750662,200,779310325,1073861908,(-57576506),54912392,33377042,3446882022,589508047,749634076,2097917282,539296632,51805694]⟩,⟨[fr450,fr1,fr25,fr3,fr4,fr6,fr27,fr38,fr29,fr30,fr239,fr10,fr31,fr32,fr33,fr34,fr35],[4,156100744,222632008,1860307356,132798972,400,4802972908,646832852,286304580,34693832,4802908908,917985620,(-1942714595),39616356,1325115660,166453628,4802972908]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr39],[2,78050372,111316004,191548540,384819236,1860788024,458992810,66399486,200,260203740,749903885,2921893934,(-457720264),19808178,672719305,83226814,26020374]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr37,fr4,fr6,fr27,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr315],[2,78050372,111316004,432071358,384819236,458992810,66399486,200,260203740,749903885,1991499922,930394012,(-457720264),19808178,672719305,83226814,26020374]⟩,⟨[fr450,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr243,fr316],[2,78050372,111316004,384819236,299565584,979400290,66399486,200,260203740,749903885,1881078974,(-457720264),19808178,672719305,83226814,198757070,26020374]⟩,⟨[fr450,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr40,fr243,fr317],[2,78050372,111316004,645022976,299565584,1239604030,66399486,200,749903885,1881078974,(-457720264),19808178,672719305,83226814,13010187,263808005,13010187]⟩,⟨[fr450,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr243,fr318],[2,78050372,111316004,384819236,299565584,979400290,66399486,200,173469160,749903885,1881078974,(-457720264),19808178,672719305,83226814,112022490,4336729]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr319],[4,156100744,222632008,122893340,769638472,1293007808,1958800580,132798972,400,173469160,1499807770,4109096268,(-915440528),39616356,1345438610,166453628,4336729]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr244,fr315],[2,78050372,111316004,1362465370,645022976,1860788024,458992810,66399486,200,749903885,2921893934,(-457720264),19808178,672719305,83226814,260203740,26020374]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr4,fr6,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr244,fr316],[1,39025186,55658002,390321610,322511488,1129183082,33199743,100,38592290,229496405,489700145,940539487,(-228860132),9904089,41613407,130101870,13010187]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr4,fr6,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr40,fr317],[2,78050372,111316004,975796025,645022976,2778773644,66399486,200,77184580,979400290,1239604030,1881078974,(-457720264),19808178,83226814,13010187,13010187]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr4,fr6,fr8,fr28,fr10,fr11,fr31,fr32,fr34,fr244,fr318],[2,78050372,111316004,867377800,558288396,2258366164,66399486,200,77184580,458992810,979400290,1881078974,(-457720264),19808178,83226814,173469160,4336729]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr244,fr319],[4,156100744,222632008,122893340,943107632,1293007808,1958800580,132798972,400,1499807770,4109096268,(-915440528),39616356,1345438610,166453628,173469160,4336729]⟩,⟨[fr450,fr1,fr25,fr36,fr41,fr4,fr6,fr240,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr42,fr43],[2,78050372,111316004,820101064,64000,66399486,200,204243444,557526267,384755236,2141346714,(-457720264),19808178,480341687,83226814,390273610,26020374]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr31,fr32,fr33,fr34,fr315],[2,78050372,111316004,1362465370,384819236,1860788024,458992810,66399486,200,260203740,749903885,2921893934,(-457720264),19808178,672719305,83226814,26020374]⟩,⟨[fr450,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr316],[1,39025186,55658002,93031083,149782792,390321610,33199743,100,130101870,325262675,99378535,940539487,(-228860132),9904089,286670385,41613407,13010187]⟩,⟨[fr450,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr68,fr31,fr32,fr33,fr34,fr49,fr317],[22,858554092,1224476044,5013622816,3244413384,10773403190,730394346,2200,8248942735,20666464694,2107033940,(-5034922904),217889958,7399912355,915494954,78061122,208162992]⟩,⟨[fr450,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr147,fr11,fr31,fr32,fr33,fr34,fr318],[2,78050372,111316004,272796746,299565584,867377800,66399486,200,173469160,693892640,112022490,1881078974,(-457720264),19808178,616708060,83226814,4336729]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr38,fr11,fr31,fr32,fr33,fr34,fr58,fr317],[10,390251860,556580020,1152895505,1924096180,4099865320,4897001450,331997430,1000,3749519425,10706413570,(-2288601320),99040890,3363596525,416134070,39030561,91071309]⟩,⟨[fr450,fr1,fr25,fr2,fr36,fr37,fr41,fr4,fr6,fr59,fr9,fr10,fr11,fr31,fr32,fr320,fr34],[2,78050372,111316004,214862159,2429575826,329483298,129225328,66399486,200,32744603,618714495,34708665,2911375430,(-455967180),19808178,19296145,83226814]⟩,⟨[fr450,fr1,fr25,fr2,fr36,fr37,fr41,fr4,fr59,fr9,fr10,fr11,fr31,fr32,fr320,fr16,fr17],[2,78050372,111316004,214862159,2429575826,329483298,129225328,66399486,32744603,618714495,34708665,2911375430,(-455967180),19808178,19296145,200,83226814]⟩,⟨[fr450,fr1,fr25,fr36,fr37,fr4,fr6,fr59,fr147,fr10,fr11,fr67,fr68,fr64,fr65,fr320,fr66],[4,156100744,222632008,1524845036,557153413,132798972,400,65489206,1237428990,688131825,3536883057,258450656,1768966491,(-911934360),39616356,38592290,166453628]⟩,⟨[fr450,fr1,fr25,fr36,fr4,fr6,fr28,fr147,fr10,fr11,fr67,fr68,fr64,fr65,fr52,fr320,fr66],[6,234151116,333948012,3728030086,199198458,600,885589767,1070273013,1867927857,5189975732,780611220,2768798590,(-1498879952),59424534,32744603,57888435,249680442]⟩,⟨[fr450,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr64,fr65,fr52,fr35,fr66],[4,156100744,222632008,581041220,2736407080,132798972,400,4282565428,154369160,917985620,3007583568,1958800580,(-1942714595),39616356,34693832,4802972908,166453628]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr27,fr38,fr11,fr64,fr65,fr33,fr39,fr66],[2,78050372,111316004,191548540,384819236,1860788024,458992810,66399486,200,260203740,749903885,2921893934,(-457720264),19808178,672719305,26020374,83226814]⟩]
private theorem frk22:FQ.allOk 16 frc22=true:=by decide +kernel
@[reducible] private noncomputable def frc23:List FQ.C:=[⟨[fr450,fr1,fr25,fr114,fr3,fr36,fr4,fr6,fr27,fr8,fr28,fr10,fr11,fr64,fr65,fr40,fr66],[1,39025186,55658002,195136805,452613358,608775602,33199743,100,390305610,38592290,749903885,749903885,420132007,(-228860132),9904089,13010187,41613407]⟩,⟨[fr450,fr1,fr25,fr36,fr41,fr4,fr6,fr38,fr147,fr10,fr11,fr64,fr65,fr33,fr42,fr43,fr66],[2,78050372,111316004,1228587952,64000,66399486,200,353282823,384755236,204243444,2141346714,(-457720264),19808178,276098243,390273610,26020374,83226814]⟩,⟨[fr450,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr64,fr65,fr52,fr49,fr66],[300,11707555800,16697400600,37574375365,313297421430,9959922900,30000,285170110290,11577687000,68848921500,225568767600,146910043500,(-67655284870),2971226700,200550946,3602229681,12484022100]⟩,⟨[fr450,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr11,fr64,fr65,fr58,fr66],[1,39025186,55658002,283504927,624448976,33199743,100,910713090,38592290,229496405,432039358,489700145,159928267,(-228860132),9904089,13010187,41613407]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr37,fr41,fr4,fr6,fr59,fr10,fr11,fr72,fr73,fr320,fr66],[2,78050372,111316004,833576654,618714495,3667004816,329483298,129225328,66399486,200,32744603,653423160,2911375430,455967180,19808178,19296145,83226814]⟩,⟨[fr450,fr1,fr25,fr2,fr3,fr36,fr37,fr4,fr6,fr60,fr10,fr11,fr72,fr73,fr52,fr320,fr66],[6,234151116,333948012,2181172810,1070273013,11011532952,587625780,199198458,600,780611220,789352650,9519996762,1498879952,59424534,32744603,57888435,249680442]⟩,⟨[fr450,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr72,fr73,fr52,fr35,fr66],[4,156100744,222632008,581041220,2736407080,132798972,400,4282565428,154369160,917985620,3007583568,1958800580,1942714595,39616356,34693832,4802972908,166453628]⟩,⟨[fr450,fr1,fr25,fr3,fr36,fr4,fr6,fr27,fr38,fr10,fr11,fr68,fr72,fr73,fr33,fr39,fr66],[2,78050372,111316004,384819236,1477690944,66399486,200,260203740,290911075,458992810,2271352584,650541350,457720264,19808178,213726495,26020374,83226814]⟩,⟨[fr450,fr1,fr25,fr114,fr3,fr36,fr4,fr6,fr27,fr8,fr28,fr10,fr11,fr72,fr73,fr40,fr66],[1,39025186,55658002,195136805,452613358,608775602,33199743,100,390305610,38592290,749903885,749903885,420132007,228860132,9904089,13010187,41613407]⟩,⟨[fr450,fr1,fr25,fr3,fr36,fr37,fr4,fr6,fr240,fr38,fr11,fr72,fr73,fr33,fr42,fr43,fr66],[2,78050372,111316004,384819236,819973064,32000,66399486,200,589062680,749903885,2141282714,457720264,19808178,672719305,390305610,26020374,83226814]⟩,⟨[fr450,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr72,fr73,fr52,fr49,fr66],[300,11707555800,16697400600,37574375365,313297421430,9959922900,30000,285170110290,11577687000,68848921500,225568767600,146910043500,67655284870,2971226700,200550946,3602229681,12484022100]⟩,⟨[fr450,fr1,fr25,fr114,fr3,fr4,fr6,fr27,fr8,fr28,fr239,fr10,fr11,fr72,fr73,fr58,fr66],[1,39025186,55658002,283504927,624448976,33199743,100,910713090,38592290,229496405,432039358,489700145,159928267,228860132,9904089,13010187,41613407]⟩,⟨[fr451,fr83,fr3,fr26,fr84,fr4,fr5,fr13,fr7,fr8,fr29,fr85,fr16,fr86,fr87,fr88,fr89],[1,55658002,1360631479,680311735,680335738,33199746,3,100,26020374,38592290,749903885,39025186,977389709,301080550,9904089,749903888,41613407]⟩,⟨[fr451,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr16,fr86,fr87,fr88,fr90,fr91],[6,333948012,897708014,1823538974,1559869952,1360671494,600,156122244,231553740,4036315830,234151116,8585681206,908775286,59424534,5860094804,90487427,249680442]⟩,⟨[fr451,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr16,fr86,fr31,fr97,fr88,fr91],[6,333948012,897708014,1823538974,1559869952,1360671494,600,156122244,231553740,4036315830,234151116,8585681206,908775286,87786175,59424534,5860094804,249680442]⟩,⟨[fr451,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr86,fr31,fr97,fr88,fr100,fr101,fr91],[6,333948012,897708014,1823538974,1559869952,1360671494,600,156122244,231553740,4036315830,908775286,87786175,59424534,5860094804,8585681206,(-234151116),249680442]⟩,⟨[fr451,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr86,fr31,fr97,fr88,fr102,fr103,fr91],[6,333948012,897708014,1823538974,1559869952,1360671494,600,156122244,231553740,4036315830,908775286,87786175,59424534,5860094804,(-8507630834),78050372,249680442]⟩,⟨[fr451,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr86,fr31,fr97,fr88,fr104,fr105,fr91],[6,333948012,897708014,1823538974,1559869952,1360671494,600,156122244,231553740,4036315830,908775286,87786175,59424534,5860094804,8351530090,234151116,249680442]⟩,⟨[fr451,fr3,fr4,fr13,fr7,fr179,fr38,fr29,fr85,fr16,fr86,fr327,fr107,fr109,fr110,fr14,fr91],[8,12802460550,1626269438,800,208162992,743386854,308738320,4638367586,312201488,3180558038,3769315894,1360671494,7359902574,347428485,79232712,445264016,332907256]⟩,⟨[fr451,fr1,fr2,fr3,fr4,fr13,fr7,fr8,fr75,fr9,fr86,fr119,fr145,fr143,fr126,fr139,fr127],[6,234151116,1711960194,5804769087,199198458,600,156122244,231553740,2370198288,1064612511,94523106,570605398,4005416197,3368659518,333948012,59424534,249680442]⟩,⟨[fr451,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr86,fr143,fr185,fr66,fr123,fr188,fr56,fr332,fr333],[1,39025186,55658002,24000,3540775011,33199743,100,26020374,1731296182,561443253,(-98758262),9904089,41613407,1430239632,672719305,38592290,680335747]⟩,⟨[fr451,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr86,fr143,fr185,fr66,fr123,fr188,fr56,fr332,fr334],[10,390251860,556580020,14163436044,7413595452,7081598022,1000,260203740,3150005776,5614432530,2553216391,99040890,416134070,139200276,6727193050,385922900,14441436596]⟩]
private theorem frk23:FQ.allOk 16 frc23=true:=by decide +kernel
@[reducible] private noncomputable def frc24:List FQ.C:=[⟨[fr82,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr87,fr96,fr89],[12,616671396,3733040928,6170561520,2512420516,3892926164,5354845128,4951693044,180000120000,302562168,2260140516,2834159284,180000000240,187056529116,443848113,136261044,6727085448,450783840]⟩,⟨[fr82,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr87,fr96,fr91],[12,616671396,3733040928,6170561520,2512420516,3892926164,5354845128,4951693044,180000120000,302562168,2260140516,2834159284,180000000240,187056529116,894631953,136261044,6727085448,450783840]⟩,⟨[fr82,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr31,fr97,fr96,fr91],[12,616671396,3733040928,6170561520,2512420516,3892926164,5354845128,4951693044,180000120000,302562168,2260140516,2834159284,180000000240,187056529116,1303415085,136261044,6727085448,450783840]⟩,⟨[fr82,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr100,fr101,fr91],[12,616671396,3733040928,6170561520,2512420516,3892926164,5354845128,4951693044,180000120000,302562168,2260140516,2834159284,1303415085,136261044,6727085448,187056529116,(-180000000240),450783840]⟩,⟨[fr82,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr102,fr103,fr91],[12,616671396,3733040928,6170561520,2512420516,3892926164,5354845128,4951693044,180000120000,302562168,2260140516,2834159284,1303415085,136261044,6727085448,(-127056529036),60000000080,450783840]⟩,⟨[fr82,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr104,fr105,fr91],[12,616671396,3733040928,6170561520,2512420516,3892926164,5354845128,4951693044,180000120000,302562168,2260140516,2834159284,1303415085,136261044,6727085448,7056528876,180000000240,450783840]⟩,⟨[fr82,fr83,fr3,fr26,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr16,fr86,fr108,fr112,fr110,fr72,fr91],[4,205557132,7959123624,301108384,134384028,60000040000,753380172,100854056,2531597116,100854056,60000000080,57867452740,3775944092,2430743060,3919579900,45420348,728779635,150261280]⟩,⟨[fr82,fr83,fr114,fr3,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr16,fr86,fr108,fr112,fr115,fr116,fr91],[4,205557132,301108384,7959123624,134384028,60000040000,753380172,100854056,2531597116,100854056,60000000080,57867452740,4077052476,2430743060,3919579900,592518591,45420348,150261280]⟩,⟨[fr82,fr83,fr114,fr3,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr16,fr86,fr108,fr112,fr118,fr97,fr91],[4,205557132,301108384,7959123624,134384028,60000040000,753380172,100854056,2531597116,100854056,60000000080,57867452740,4077052476,2430743060,3919579900,592518591,45420348,150261280]⟩,⟨[fr82,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr16,fr86,fr119,fr14,fr128,fr120,fr129,fr123],[6,90000000120,2709439408,1374007479,1172431437,90000060000,151281084,393987071,736083187,2779072552,8012988070,1866520464,182234177,308335698,2802952270,68130522,2802952270,225391920]⟩,⟨[fr82,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr16,fr86,fr119,fr14,fr120,fr129,fr128,fr123],[6,90000000120,2709439408,1374007479,1172431437,90000060000,151281084,393987071,736083187,2779072552,8012988070,1866520464,182234177,308335698,68130522,2802952270,2802952270,225391920]⟩,⟨[fr82,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr16,fr86,fr119,fr138,fr124,fr136,fr129,fr125],[6,90000000120,2709439408,1374007479,1172431437,90000060000,151281084,393987071,736083187,2779072552,8012988070,1866520464,182234177,2802952270,308335698,68130522,2802952270,225391920]⟩,⟨[fr82,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr16,fr86,fr119,fr124,fr136,fr129,fr138,fr125],[6,90000000120,2709439408,1374007479,1172431437,90000060000,151281084,393987071,736083187,2779072552,8012988070,1866520464,182234177,308335698,68130522,2802952270,2802952270,225391920]⟩,⟨[fr82,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr86,fr119,fr143,fr124,fr139,fr129,fr144,fr125],[6,90000000120,2709439408,1374007479,1172431437,90000060000,151281084,393987071,736083187,2779072552,1866520464,182234177,3198821010,308335698,68130522,2802952270,2802952270,225391920]⟩,⟨[fr82,fr1,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr86,fr170,fr171,fr64,fr14,fr172,fr91],[12,180000000240,19450264708,5543526572,8656045944,8252893860,180000120000,302562168,2260140516,2834159284,10357729692,3733040928,8253002040,(-8377685856),2954015493,616671396,136261044,450783840]⟩,⟨[fr82,fr1,fr83,fr26,fr93,fr4,fr13,fr7,fr38,fr94,fr16,fr86,fr171,fr185,fr66,fr123,fr186,fr187],[24,360000000480,1233342792,30136142152,5847679972,806304168,360000240000,605124336,4520281032,2654797880,4209671664,7466081856,(-8502477852),3844753431,272522088,901567680,24758465220,79653505312]⟩,⟨[fr82,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr86,fr171,fr143,fr185,fr66,fr123,fr188,fr56,fr190],[4,60000000080,205557132,2787665068,13718050532,134384028,60000040000,100854056,753380172,6709503648,2709331228,7551209796,(-390810479),45420348,150261280,8252821740,2834159284,2709331228]⟩,⟨[fr82,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr185,fr66,fr123,fr56,fr191],[4,60000000080,205557132,1137100720,2164100096,1784948376,1650564348,60000040000,100854056,753380172,2352176292,107246256,(-2242361816),434471695,45420348,150261280,2834159284,2242361816]⟩]
private theorem frk24:FQ.allOk 17 frc24=true:=by decide +kernel
@[reducible] private noncomputable def frc25:List FQ.C:=[⟨[fr82,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr179,fr29,fr16,fr171,fr185,fr66,fr123,fr189,fr194],[4,60000000080,205557132,1244346976,2056853840,1784948376,1650564348,60000040000,100854056,2726913028,107246256,2352176292,(-2242361816),434471695,45420348,150261280,753380172,2242361816]⟩,⟨[fr82,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr171,fr195,fr14,fr34,fr196],[12,180000000240,3733040928,6170561520,2512420516,3892926164,5354845128,4951693044,180000120000,302562168,2260140516,2834159284,7056528876,(-6727085448),1303415085,616671396,136261044,450783840]⟩,⟨[fr82,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr16,fr86,fr171,fr197,fr17,fr125,fr198],[4,60000000080,205557132,11082264440,2885348648,2750964620,60000040000,100854056,753380172,13796528612,5543562632,8954577924,1244346976,(-5543562632),984671831,45420348,150261280,5502001360]⟩,⟨[fr82,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr171,fr143,fr197,fr17,fr125,fr199,fr50,fr56,fr200],[4,60000000080,205557132,1244346976,7008546884,134384028,60000040000,100854056,753380172,2709331228,7551209796,(-390810479),45420348,150261280,8252821740,6709503648,2834159284,2709331228]⟩,⟨[fr82,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr17,fr125,fr199,fr56,fr201,fr202],[1,15000000020,51389283,1384675452,721337162,687741155,15000010000,25213514,188345043,269300819,311086744,(-401218827),11355087,37565320,593843322,708539821,401218827,984671831]⟩,⟨[fr82,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr16,fr171,fr197,fr17,fr125,fr50,fr56,fr201,fr203],[8,120000000160,411114264,2488693952,14017093768,268768056,120000080000,201708112,1506760344,1403223888,(-2834159284),1281584477,90840696,300522560,13419007296,5668318568,2834159284,8252821740]⟩,⟨[fr82,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr179,fr16,fr171,fr197,fr17,fr125,fr50,fr189,fr194],[4,60000000080,205557132,1244346976,2056853840,1784948376,1650564348,60000040000,100854056,2834159284,2352176292,(-2242361816),434471695,45420348,150261280,107246256,753380172,2242361816]⟩,⟨[fr82,fr1,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr197,fr17,fr125,fr54,fr204,fr56],[4,60000000080,205557132,3301200816,1784948376,1650564348,60000040000,100854056,753380172,2352176292,1244346976,(-2242361816),434471695,45420348,150261280,(-1137100720),(-2242361816),2834159284]⟩,⟨[fr82,fr1,fr2,fr3,fr4,fr13,fr111,fr94,fr86,fr205,fr171,fr206,fr143,fr207,fr14,fr116,fr208,fr209],[12,180000000240,849749896,5608525134,403152084,180000120000,176998806,2415614744,9466427672,5778321024,15724163944,2061617132,14732685812,(-2782062669),616671396,136261044,125563362,450783840]⟩,⟨[fr82,fr1,fr114,fr36,fr93,fr4,fr13,fr38,fr171,fr206,fr143,fr207,fr14,fr116,fr33,fr210,fr209,fr211],[4,60000000080,3157585288,12852943184,668469640,134384028,60000040000,1417079642,(-164199360),4890611708,1804148620,(-895080759),205557132,45420348,663699470,50427028,150261280,4401932264]⟩,⟨[fr82,fr1,fr4,fr13,fr38,fr86,fr171,fr143,fr207,fr14,fr116,fr33,fr212,fr210,fr209,fr213,fr50,fr214],[124,1860000002480,4165904868,1860001240000,43929468902,15563162620,180582798334,427274564208,(-67550390569),6372271092,1408030788,20574683570,125147532614,5543526572,4658099680,102135938978,192431450468,7960577408]⟩,⟨[fr82,fr1,fr2,fr3,fr4,fr13,fr38,fr171,fr143,fr207,fr14,fr116,fr33,fr212,fr209,fr213,fr50,fr215],[4,60000000080,4078506260,7008546884,134384028,60000040000,1417079642,1354665614,4841878568,(-390810479),205557132,45420348,663699470,1354665614,150261280,4188824898,6709503648,100854056]⟩,⟨[fr82,fr1,fr3,fr4,fr13,fr8,fr86,fr171,fr143,fr207,fr14,fr116,fr210,fr209,fr213,fr54,fr204,fr56],[4,60000000080,16404861544,134384028,60000040000,753380172,11514249836,4726412348,11585372036,(-895080759),205557132,45420348,50427028,150261280,10269902860,(-4804746188),4222142068,2834159284]⟩,⟨[fr82,fr1,fr3,fr4,fr13,fr38,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr222,fr223,fr209,fr50,fr213],[36,540000000720,18760737256,1209456252,540000360000,12753716778,18717669564,51614576172,47551400148,(-8055726831),1850014188,408783132,5973295230,6372255248,453843252,1352351520,75834653120,7353703476]⟩,⟨[fr82,fr1,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr228,fr229,fr209],[12,180000000240,12169135432,922279200,403152084,180000120000,4251238926,21050790144,11907541756,31758579936,22284634868,(-4198053117),616671396,136261044,1991098410,5476856172,302562168,450783840]⟩,⟨[fr82,fr1,fr83,fr2,fr3,fr4,fr13,fr111,fr94,fr86,fr205,fr171,fr206,fr143,fr118,fr230,fr208,fr91],[12,180000000240,616671396,849749896,5608525134,403152084,180000120000,176998806,2415614744,9466427672,5778321024,15724163944,2061617132,14732685812,2782062669,136261044,125563362,450783840]⟩,⟨[fr82,fr1,fr83,fr2,fr3,fr36,fr4,fr13,fr38,fr171,fr206,fr143,fr118,fr230,fr33,fr212,fr210,fr91],[12,180000000240,616671396,1336517584,6798455608,11365007120,403152084,180000120000,4251238926,3909334184,7873379516,14216310388,2685242277,136261044,1991098410,2396523344,151281084,450783840]⟩,⟨[fr82,fr1,fr83,fr3,fr4,fr13,fr38,fr86,fr205,fr171,fr206,fr231,fr143,fr118,fr230,fr33,fr223,fr91],[12,180000000240,616671396,5109351512,403152084,180000120000,4251238926,3103942592,299518992,(-614253864),5012547508,2561313016,14216310388,2685242277,136261044,1991098410,151281084,450783840]⟩,⟨[fr82,fr1,fr83,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr118,fr230,fr33,fr228,fr229,fr91],[12,180000000240,616671396,12169135432,922279200,403152084,180000120000,4251238926,21050790144,11907541756,31758579936,22284634868,4198053117,136261044,1991098410,5476856172,302562168,450783840]⟩,⟨[fr82,fr1,fr83,fr2,fr3,fr4,fr13,fr111,fr94,fr86,fr205,fr171,fr206,fr143,fr97,fr233,fr208,fr91],[12,180000000240,616671396,849749896,5608525134,403152084,180000120000,176998806,2415614744,9466427672,5778321024,15724163944,2061617132,14732685812,136261044,2782062669,125563362,450783840]⟩,⟨[fr82,fr1,fr83,fr2,fr3,fr36,fr4,fr13,fr38,fr171,fr206,fr143,fr97,fr233,fr33,fr212,fr210,fr91],[12,180000000240,616671396,1336517584,6798455608,11365007120,403152084,180000120000,4251238926,3909334184,7873379516,14216310388,136261044,2685242277,1991098410,2396523344,151281084,450783840]⟩,⟨[fr82,fr1,fr83,fr3,fr4,fr13,fr38,fr86,fr171,fr206,fr231,fr143,fr97,fr233,fr33,fr222,fr223,fr91],[12,180000000240,616671396,4959592016,403152084,180000120000,4251238926,2654664104,(-1512810840),5162307004,2711072512,14216310388,136261044,2685242277,1991098410,149759496,151281084,450783840]⟩,⟨[fr82,fr1,fr83,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr97,fr233,fr33,fr228,fr229,fr91],[12,180000000240,616671396,12169135432,922279200,403152084,180000120000,4251238926,21050790144,11907541756,31758579936,22284634868,136261044,4198053117,1991098410,5476856172,302562168,450783840]⟩,⟨[fr82,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr205,fr171,fr206,fr234,fr101,fr34,fr196],[42,2158349886,18006203368,28821612660,9618052353,8207020059,630000420000,1058967588,7910491806,19201782702,16320151728,4940560120,(-1498471368),5325389085,(-630367436986),(-630000000840),476913654,1577743440]⟩,⟨[fr82,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr205,fr171,fr206,fr102,fr103,fr34,fr196],[42,2158349886,18006203368,28821612660,9618052353,8207020059,630000420000,1058967588,7910491806,19201782702,16320151728,4940560120,(-1498471368),5325389085,(-420367436706),210000000280,476913654,1577743440]⟩,⟨[fr82,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr205,fr171,fr206,fr104,fr105,fr34,fr196],[42,2158349886,18006203368,28821612660,9618052353,8207020059,630000420000,1058967588,7910491806,19201782702,16320151728,4940560120,(-1498471368),5325389085,367436146,630000000840,476913654,1577743440]⟩,⟨[fr247,fr83,fr79,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr248,fr96],[60,13730100,2446068540,22272958500,29899108116,11139962432,18760285684,24064207488,26085492408,600000,1498519800,9869554320,11435078960,8183963040,45716625888,2430011409,1718380020,30195364644]⟩,⟨[fr247,fr83,fr79,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr31,fr249,fr96],[60,13730100,2446068540,22272958500,29899108116,11139962432,18760285684,24064207488,26085492408,600000,1498519800,9869554320,11435078960,8183963040,45716625888,7585151469,1718380020,30195364644]⟩,⟨[fr247,fr83,fr79,fr3,fr26,fr236,fr13,fr111,fr38,fr29,fr94,fr85,fr86,fr107,fr108,fr112,fr115,fr123],[4,915340,163071236,10183212276,3710630996,134752328,40000,99901320,657970288,671371256,99901320,545597536,2493902172,978273560,909136952,4402890012,563642289,114558668]⟩,⟨[fr247,fr83,fr79,fr3,fr26,fr236,fr13,fr111,fr38,fr29,fr94,fr85,fr86,fr107,fr108,fr112,fr118,fr249],[4,915340,163071236,10183212276,3710630996,134752328,40000,99901320,657970288,671371256,99901320,545597536,2493902172,978273560,909136952,4402890012,563642289,114558668]⟩,⟨[fr247,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr16,fr86,fr119,fr14,fr251,fr128,fr252,fr129],[2,272798768,1068060784,296463485,363839649,20000,49950660,61941933,267043211,609421474,2593104968,742431950,170172713,457670,81535618,838760129,57279334,838760129]⟩,⟨[fr247,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr16,fr86,fr119,fr138,fr124,fr15,fr253,fr129],[2,272798768,1068060784,296463485,363839649,20000,49950660,61941933,267043211,609421474,2593104968,742431950,170172713,838760129,457670,81535618,57279334,838760129]⟩]
private theorem frk25:FQ.allOk 17 frc25=true:=by decide +kernel
@[reducible] private noncomputable def frc26:List FQ.C:=[⟨[fr247,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr16,fr86,fr119,fr142,fr124,fr254,fr255,fr129],[2,272798768,1068060784,296463485,363839649,20000,49950660,61941933,267043211,609421474,2593104968,742431950,170172713,838760129,457670,81535618,57279334,838760129]⟩,⟨[fr247,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr9,fr85,fr86,fr119,fr145,fr155,fr259,fr100,fr260,fr129],[2,586785986,1079378528,296463485,363839649,20000,49950660,328985144,571753948,272798768,155645964,170172713,598103730,457670,81535618,526188380,57279334,253831290]⟩,⟨[fr247,fr1,fr79,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr86,fr170,fr171,fr64,fr14,fr261],[12,1636792608,489213708,20595135284,5491126024,8290979272,8695236256,120000,299703960,1973910864,2287015792,10984670344,4454591700,8695344436,(-7778141816),3256099181,2746020,343676004]⟩,⟨[fr247,fr1,fr83,fr79,fr26,fr93,fr236,fr13,fr7,fr38,fr94,fr16,fr86,fr171,fr185,fr91,fr186,fr187],[3,409198152,686505,122303427,3875437579,614862118,101064246,30000,74925990,493477716,242768804,572358522,1113647925,(-857630922),542291901,85919001,3260686551,10295800525]⟩,⟨[fr247,fr1,fr83,fr79,fr2,fr3,fr236,fr13,fr7,fr8,fr86,fr171,fr143,fr185,fr91,fr188,fr56,fr190],[4,545597536,915340,163071236,3204222292,14051425772,134752328,40000,99901320,657970288,6975805744,3204074172,7932019440,(-363839649),114558668,8695164136,2287015792,3204074172]⟩,⟨[fr247,fr1,fr83,fr79,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr185,fr91,fr56,fr191],[20,2727987680,4576700,815356180,7325947324,10064741548,8021402496,8695164136,200000,499506600,3289851440,12510887616,98372176,(-10065121548),2528383823,572793340,11435078960,10065121548]⟩,⟨[fr247,fr1,fr83,fr79,fr2,fr3,fr4,fr5,fr13,fr7,fr179,fr29,fr16,fr171,fr185,fr91,fr189,fr194],[20,2727987680,4576700,815356180,7424319500,9966369372,8021402496,8695164136,200000,499506600,11336706784,98372176,12510887616,(-10065121548),2528383823,572793340,3289851440,10065121548]⟩,⟨[fr247,fr1,fr3,fr4,fr13,fr7,fr8,fr16,fr267,fr171,fr195,fr14,fr251,fr209,fr268,fr50,fr56,fr269],[2,272798768,401112006,1534660922,20000,49950660,328985144,840101538,801018543,(-801018543),218589447,457670,81535618,57279334,1885939846,283828700,1143507896,1543450493]⟩,⟨[fr247,fr1,fr2,fr3,fr4,fr5,fr13,fr7,fr179,fr16,fr171,fr195,fr14,fr251,fr209,fr50,fr189,fr194],[20,2727987680,7424319500,9966369372,8021402496,8695164136,200000,499506600,11435078960,12510887616,(-10065121548),2528383823,4576700,815356180,572793340,98372176,3289851440,10065121548]⟩,⟨[fr247,fr1,fr3,fr236,fr13,fr8,fr111,fr86,fr171,fr143,fr195,fr14,fr251,fr209,fr54,fr204,fr56,fr270],[4,545597536,16256634864,134752328,40000,657970288,99901320,12277955756,4402890012,10329651120,(-563642289),915340,163071236,114558668,(-5302150012),4302988692,2287015792,10693190536]⟩,⟨[fr247,fr1,fr83,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr86,fr171,fr197,fr15,fr125,fr198],[12,1636792608,2746020,20595135284,14186470460,8290979272,8695236256,120000,299703960,1973910864,2287015792,28375359216,4454591700,(-16473486252),3256099181,489213708,343676004,17390688872]⟩,⟨[fr247,fr1,fr83,fr2,fr3,fr236,fr13,fr7,fr8,fr171,fr143,fr197,fr15,fr125,fr199,fr50,fr56,fr200],[4,545597536,915340,1484863900,7075620028,134752328,40000,99901320,657970288,3204074172,7932019440,(-363839649),163071236,114558668,8695164136,6975805744,2287015792,3204074172]⟩,⟨[fr247,fr1,fr83,fr2,fr3,fr236,fr13,fr7,fr8,fr16,fr171,fr197,fr15,fr125,fr50,fr56,fr201,fr203],[1,136399384,228835,371215975,1768905007,33688082,10000,24975330,164492572,190786174,(-285876974),180763967,40767809,28639667,1743951436,571753948,285876974,1086895517]⟩,⟨[fr247,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr179,fr16,fr171,fr197,fr15,fr125,fr50,fr189,fr194],[20,2727987680,4576700,7424319500,9966369372,8021402496,8695164136,200000,499506600,11435078960,12510887616,(-10065121548),2528383823,815356180,572793340,98372176,3289851440,10065121548]⟩,⟨[fr247,fr1,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr197,fr15,fr125,fr54,fr204,fr56],[20,2727987680,4576700,17390688872,8021402496,8695164136,200000,499506600,3289851440,12510887616,7424319500,(-10065121548),2528383823,815356180,572793340,(-7325947324),(-10065121548),11435078960]⟩,⟨[fr247,fr1,fr83,fr79,fr114,fr36,fr236,fr13,fr94,fr86,fr205,fr206,fr143,fr118,fr278,fr208,fr211,fr279],[36,4910377824,8238060,1467641124,97985859304,304369567608,1212770952,360000,10705528608,25312769304,2069989736,82783380348,5434880920,12265675641,1031028012,899111880,92602414236,10262281248]⟩,⟨[fr247,fr1,fr83,fr79,fr114,fr36,fr236,fr13,fr111,fr94,fr86,fr205,fr206,fr143,fr118,fr278,fr211,fr280],[36,4910377824,8238060,1467641124,17565296704,104467026288,1212770952,360000,899111880,2913225648,5832011904,671371256,39626010108,11029354840,5072780601,1031028012,26667543036,5921732592]⟩,⟨[fr247,fr1,fr83,fr79,fr36,fr236,fr13,fr86,fr171,fr231,fr143,fr118,fr278,fr208,fr213,fr56,fr293,fr294],[1,136399384,228835,40767809,2954639257,33688082,10000,4698590693,124876650,1293499140,5804717634,1413921714,28639667,24975330,1615499788,322000648,285063368,4292834007]⟩,⟨[fr247,fr1,fr83,fr79,fr2,fr3,fr236,fr13,fr171,fr143,fr295,fr278,fr208,fr50,fr293,fr296,fr297],[5,681996920,1144175,203839045,3285464745,8844525035,168440410,50000,1429384870,4763608610,1618512270,143198335,285876974,8719757180,4323322672,161000324,19728326285]⟩,⟨[fr247,fr1,fr83,fr79,fr36,fr236,fr13,fr86,fr171,fr231,fr143,fr118,fr278,fr208,fr213,fr56,fr298,fr294],[18,2455188912,4119030,733820562,56746798726,606385476,180000,88137924574,822462860,23995642940,104484917412,27410401507,515514006,164492572,32642288284,8646645344,285063368,96512789466]⟩,⟨[fr247,fr1,fr83,fr79,fr2,fr3,fr236,fr13,fr171,fr143,fr295,fr278,fr208,fr50,fr213,fr56,fr293,fr297],[1,136399384,228835,40767809,818093273,1768905007,33688082,10000,124876650,630721074,202952211,28639667,24975330,1743951436,322000648,322000648,285063368,2174661693]⟩,⟨[fr247,fr1,fr83,fr79,fr36,fr236,fr13,fr111,fr86,fr171,fr231,fr143,fr118,fr278,fr213,fr56,fr299,fr294],[4,545597536,915340,163071236,8172158848,134752328,40000,99901320,15147964592,99901320,3825328740,17024988696,4269556041,114558668,5912541892,2287015792,657970288,14823655008]⟩,⟨[fr247,fr1,fr83,fr79,fr2,fr3,fr236,fr13,fr111,fr171,fr143,fr295,fr278,fr50,fr213,fr56,fr297,fr280],[1,136399384,228835,40767809,917994593,994669777,33688082,10000,24975330,24975330,430918434,128026221,28639667,1743951436,521803288,242768804,1075747173,164492572]⟩,⟨[fr247,fr1,fr83,fr79,fr26,fr236,fr13,fr111,fr179,fr205,fr171,fr143,fr118,fr278,fr208,fr50,fr306,fr307],[108,14731133472,24714180,4402923372,21586779384,3638312856,1080000,1710380208,51879872064,53202244564,166251891060,160839323456,23113985259,3093084036,986955432,166759975704,99938727232,148397838880]⟩,⟨[fr247,fr1,fr83,fr79,fr2,fr236,fr13,fr111,fr179,fr86,fr171,fr231,fr143,fr118,fr278,fr208,fr50,fr308],[180,24551889120,41190300,7338205620,282288091912,6063854760,1800000,2850633680,86466453440,35977965640,11075262280,53202244564,303533702136,38523308765,5155140060,1644925720,277933292840,133967430644]⟩,⟨[fr247,fr1,fr83,fr79,fr114,fr36,fr26,fr93,fr236,fr13,fr38,fr206,fr143,fr118,fr278,fr33,fr210,fr211],[4,545597536,915340,163071236,3428247280,14057004808,224408264,499506600,134752328,40000,1143507896,5202100572,1523871096,863346249,114558668,485537608,49950660,4913111180]⟩,⟨[fr247,fr1,fr83,fr79,fr236,fr13,fr38,fr86,fr171,fr143,fr118,fr278,fr33,fr212,fr210,fr213,fr50,fr309],[124,16913523616,28375540,5055208316,4177322168,1240000,35448744776,8453273252,185256896166,417753796308,65516527719,3551318708,15051665848,131019397566,5423749860,93441889918,207796704812,7750558800]⟩,⟨[fr247,fr1,fr83,fr79,fr2,fr3,fr236,fr13,fr38,fr171,fr143,fr118,fr278,fr33,fr212,fr213,fr50,fr310],[4,545597536,915340,163071236,3771879692,7075620028,134752328,40000,1143507896,1602037086,4727945268,363839649,114558668,485537608,1602037086,3889052878,6975805744,99901320]⟩,⟨[fr247,fr1,fr83,fr79,fr3,fr236,fr13,fr8,fr86,fr171,fr143,fr118,fr278,fr210,fr213,fr54,fr204,fr56],[4,545597536,915340,163071236,17155746744,134752328,40000,657970288,12178054436,5202100572,11928072240,863346249,114558668,49950660,10693190536,(-5202248692),4702593972,2287015792]⟩,⟨[fr247,fr1,fr83,fr79,fr3,fr236,fr13,fr38,fr205,fr171,fr143,fr118,fr278,fr33,fr222,fr223,fr50,fr213],[12,1636792608,2746020,489213708,4844029040,404256984,120000,3430523688,6700620372,18603341316,14975814432,2590038747,343676004,1456612824,2009367016,149851980,25933823848,866968176]⟩,⟨[fr247,fr1,fr83,fr79,fr2,fr3,fr236,fr13,fr38,fr86,fr205,fr171,fr143,fr118,fr278,fr33,fr228,fr229],[12,1636792608,2746020,489213708,10653992600,2036538288,404256984,120000,3430523688,20927417232,11274651956,31458467892,22389941248,4088558547,343676004,1456612824,3864007776,299703960]⟩,⟨[fr247,fr1,fr83,fr79,fr3,fr236,fr13,fr111,fr29,fr94,fr86,fr205,fr171,fr206,fr143,fr249,fr233,fr208],[972,132580201248,222427620,39626310348,559790195688,32744815704,9720000,15393421872,43453087824,141155253584,895226463728,474598119716,1342445521876,153821497664,1156799241216,27837756324,208025867331,8882598888]⟩]
private theorem frk26:FQ.allOk 17 frc26=true:=by decide +kernel
@[reducible] private noncomputable def frc27:List FQ.C:=[⟨[fr247,fr1,fr83,fr79,fr2,fr3,fr36,fr236,fr13,fr38,fr171,fr206,fr143,fr249,fr233,fr33,fr212,fr210],[12,1636792608,2746020,489213708,1040000320,7654477768,8186979392,404256984,120000,3430523688,4913111180,7278599156,14397835648,343676004,2590038747,1456612824,3414591380,149851980]⟩,⟨[fr247,fr1,fr83,fr79,fr3,fr236,fr13,fr38,fr29,fr86,fr171,fr206,fr231,fr143,fr249,fr233,fr33,fr223],[12,1636792608,2746020,489213708,5697438488,404256984,120000,2049934344,2761178688,4872143480,(-1498519800),4072783666,3205815490,14397835648,343676004,2590038747,76023480,149851980]⟩,⟨[fr247,fr1,fr83,fr79,fr2,fr3,fr236,fr13,fr38,fr86,fr205,fr171,fr143,fr249,fr233,fr33,fr228,fr229],[12,1636792608,2746020,489213708,10653992600,2036538288,404256984,120000,3430523688,20927417232,11274651956,31458467892,22389941248,343676004,4088558547,1456612824,3864007776,299703960]⟩,⟨[fr247,fr83,fr79,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr205,fr206,fr234,fr101,fr209],[6,1373010,244606854,2725710553,4514203167,1172092736,351736213,889390455,1091518947,60000,149851980,986955432,1143507896,498414703,1531554417,(-526248472),(-818396304),171838002]⟩,⟨[fr247,fr83,fr79,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr171,fr102,fr103,fr209,fr311],[60,13730100,2446068540,22272958500,29899108116,11139962432,18760285684,24064207488,26085492408,600000,1498519800,9869554320,11435078960,(-30195364644),(-42988638208),2727987680,1718380020,7585151469]⟩,⟨[fr247,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr205,fr206,fr102,fr103,fr209,fr312,fr14,fr251],[72,34740298568,48075122208,13720343358,16145885262,720000,1798223760,11843465184,30948451056,24038245104,8012748368,9235679310,(-11168484176),3273585216,2062056024,1523828949,16476120,2935282248]⟩,⟨[fr247,fr83,fr79,fr2,fr3,fr236,fr13,fr111,fr38,fr94,fr86,fr205,fr171,fr206,fr102,fr103,fr209,fr313],[12,2746020,489213708,5262760496,734381952,404256984,120000,299703960,1973910864,971075216,2678385920,3186850756,8889181012,4319489024,8511377216,545597536,343676004,1690926867]⟩,⟨[fr247,fr83,fr79,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr205,fr206,fr105,fr209],[6,1373010,244606854,2725710553,4514203167,1172092736,351736213,889390455,1091518947,60000,149851980,986955432,1143507896,292147832,498414703,1531554417,526248472,171838002]⟩,⟨[fr321,fr83,fr114,fr26,fr93,fr84,fr4,fr13,fr111,fr38,fr85,fr16,fr322,fr87,fr88,fr89,fr33,fr323],[4,221717532,3321662979,6950536788,70459407,4150160048,239948988,400,70459407,1626603440,161468064,9909506588,11333799,116070172,6016959750,59067216,1746347464,3861624026]⟩,⟨[fr321,fr1,fr83,fr3,fr84,fr4,fr13,fr8,fr111,fr28,fr29,fr94,fr86,fr87,fr89,fr324,fr143,fr326],[2,80734032,110858766,1657225098,1939074436,119974494,200,76133576,52230402,384468292,1786377732,52230402,1636660260,58035086,29533608,1349679038,1142940488,11333799]⟩,⟨[fr321,fr83,fr26,fr84,fr4,fr13,fr111,fr28,fr29,fr94,fr86,fr322,fr87,fr88,fr89,fr33,fr234,fr101],[4,221717532,2548951715,4150160048,239948988,400,70459407,749335960,3791164619,70459407,539961047,11333799,116070172,2155335724,59067216,119744024,(-2186258536),(-161468064)]⟩,⟨[fr321,fr83,fr26,fr84,fr4,fr13,fr111,fr28,fr29,fr94,fr86,fr322,fr87,fr88,fr89,fr33,fr102,fr103],[4,221717532,2548951715,4150160048,239948988,400,70459407,749335960,3791164619,70459407,539961047,11333799,116070172,2155335724,59067216,119744024,(-2132435848),53822688]⟩,⟨[fr321,fr83,fr26,fr84,fr4,fr13,fr111,fr28,fr29,fr94,fr86,fr322,fr87,fr88,fr89,fr33,fr104,fr105],[4,221717532,2548951715,4150160048,239948988,400,70459407,749335960,3791164619,70459407,539961047,11333799,116070172,2155335724,59067216,119744024,2024790472,161468064]⟩,⟨[fr321,fr83,fr26,fr93,fr84,fr4,fr13,fr7,fr111,fr75,fr85,fr16,fr86,fr87,fr88,fr89,fr50,fr208],[18,997728894,7355003920,572077809,5028982282,1079770446,1800,50262961,381743869,13646737934,726606288,13918331052,2684835189,522315774,11739094578,265802472,21237576437,38066788]⟩,⟨[fr321,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr87,fr96,fr89],[6,332576298,704252460,3206549442,1172523152,2034266284,2869855404,2509931922,600,156691206,228400728,1558600646,242202096,3999114492,80041149,174105258,3592866930,88600824]⟩,⟨[fr321,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr87,fr96,fr91],[6,332576298,704252460,3206549442,1172523152,2034266284,2869855404,2509931922,600,156691206,228400728,1558600646,242202096,3999114492,168641973,174105258,3592866930,88600824]⟩,⟨[fr321,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr31,fr97,fr96,fr91],[6,332576298,704252460,3206549442,1172523152,2034266284,2869855404,2509931922,600,156691206,228400728,1558600646,242202096,3999114492,690957747,174105258,3592866930,88600824]⟩,⟨[fr321,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr100,fr101,fr91],[6,332576298,704252460,3206549442,1172523152,2034266284,2869855404,2509931922,600,156691206,228400728,1558600646,690957747,174105258,3592866930,3999114492,(-242202096),88600824]⟩,⟨[fr321,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr102,fr103,fr91],[6,332576298,704252460,3206549442,1172523152,2034266284,2869855404,2509931922,600,156691206,228400728,1558600646,690957747,174105258,3592866930,(-3918380460),80734032,88600824]⟩,⟨[fr321,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr104,fr105,fr91],[6,332576298,704252460,3206549442,1172523152,2034266284,2869855404,2509931922,600,156691206,228400728,1558600646,690957747,174105258,3592866930,3756912396,242202096,88600824]⟩,⟨[fr321,fr83,fr3,fr26,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr86,fr107,fr108,fr112,fr110,fr72,fr91],[1,55429383,1990383913,723337374,59987247,100,38066788,26115201,700954720,26115201,40367016,287226902,531103228,143736291,969537218,29017543,233284400,14766804]⟩,⟨[fr321,fr83,fr3,fr26,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr86,fr107,fr108,fr112,fr115,fr116,fr91],[1,55429383,1990383913,723337374,59987247,100,38066788,26115201,700954720,26115201,40367016,287226902,531103228,143736291,969537218,146231771,29017543,14766804]⟩,⟨[fr321,fr83,fr3,fr26,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr86,fr107,fr108,fr112,fr118,fr97,fr91],[1,55429383,1990383913,723337374,59987247,100,38066788,26115201,700954720,26115201,40367016,287226902,531103228,143736291,969537218,146231771,29017543,14766804]⟩,⟨[fr321,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr16,fr86,fr119,fr14,fr128,fr120,fr129,fr123],[6,242202096,1515557282,1487939910,1128016428,600,156691206,126656896,101743832,4472314274,8547401636,704252460,184293184,332576298,2994055775,174105258,2994055775,88600824]⟩,⟨[fr321,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr16,fr86,fr119,fr14,fr120,fr129,fr128,fr123],[6,242202096,1515557282,1487939910,1128016428,600,156691206,126656896,101743832,4472314274,8547401636,704252460,184293184,332576298,174105258,2994055775,2994055775,88600824]⟩,⟨[fr321,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr16,fr86,fr119,fr138,fr124,fr136,fr129,fr125],[6,242202096,1515557282,1487939910,1128016428,600,156691206,126656896,101743832,4472314274,8547401636,704252460,184293184,2994055775,332576298,174105258,2994055775,88600824]⟩,⟨[fr321,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr16,fr86,fr119,fr124,fr136,fr129,fr138,fr125],[6,242202096,1515557282,1487939910,1128016428,600,156691206,126656896,101743832,4472314274,8547401636,704252460,184293184,332576298,174105258,2994055775,2994055775,88600824]⟩]
private theorem frk27:FQ.allOk 17 frc27=true:=by decide +kernel
@[reducible] private noncomputable def frc28:List FQ.C:=[⟨[fr321,fr1,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr86,fr119,fr143,fr124,fr139,fr129,fr144,fr125],[6,242202096,1515557282,1487939910,1128016428,600,156691206,126656896,101743832,4472314274,704252460,184293184,3428821464,332576298,174105258,2994055775,2994055775,88600824]⟩,⟨[fr321,fr1,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr86,fr267,fr170,fr171,fr64,fr14,fr172,fr91],[6,242202096,9777244749,6859522639,1127465955,600,156691206,228400728,1558600646,5060513030,3390319061,2686066601,3259001585,(-4244667247),1342758064,332576298,174105258,88600824]⟩,⟨[fr321,fr1,fr83,fr26,fr93,fr4,fr13,fr7,fr38,fr94,fr16,fr86,fr171,fr185,fr66,fr123,fr186,fr187],[24,968808384,1330305192,33260876912,3726269900,1439693928,2400,626764824,913602912,5625333976,4987921896,2817009840,(-9351603876),4018796949,696421032,354403296,25099319220,79023267584]⟩,⟨[fr321,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr86,fr171,fr143,fr185,fr66,fr123,fr188,fr56,fr190],[1,40367016,55429383,471351148,3527025065,59987247,100,26115201,38066788,1737634197,656154806,1883779856,(-94001369),29017543,14766804,2091609935,779300323,656154806]⟩,⟨[fr321,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr185,fr66,fr123,fr56,fr191],[2,80734032,110858766,106058322,1197542312,956618468,836643974,200,52230402,76133576,1252304132,128692498,(-1197622310),230319249,58035086,29533608,1558600646,1197622310]⟩,⟨[fr321,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr179,fr29,fr16,fr171,fr185,fr66,fr123,fr189,fr194],[2,80734032,110858766,234750820,1068849814,956618468,836643974,200,52230402,1429908148,128692498,1252304132,(-1197622310),230319249,58035086,29533608,76133576,1197622310]⟩,⟨[fr321,fr1,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr267,fr171,fr195,fr14,fr34,fr196],[6,242202096,2738518744,1172283158,1172523152,4904121688,475665638,600,156691206,228400728,1558600646,3756912396,2034266284,(-3592866930),690957747,332576298,174105258,88600824]⟩,⟨[fr321,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr16,fr86,fr171,fr197,fr17,fr125,fr198],[3,121101048,166288149,6518123167,2086728019,1906766278,300,78345603,114200364,8917602279,3751834416,5789258100,352126230,(-3751834416),671379032,87052629,44300412,3259001585]⟩,⟨[fr321,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr171,fr143,fr197,fr17,fr125,fr199,fr50,fr56,fr200],[1,40367016,55429383,117375410,1789390868,59987247,100,26115201,38066788,656154806,1883779856,(-94001369),29017543,14766804,2091609935,1737634197,779300323,656154806]⟩,⟨[fr321,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr17,fr125,fr199,fr56,fr201,fr202],[3,121101048,166288149,2766288751,2086728019,1906766278,300,78345603,114200364,418225844,352126230,(-1066318288),87052629,44300412,2112030671,2337900969,1066318288,2685516128]⟩,⟨[fr321,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr16,fr171,fr197,fr17,fr125,fr50,fr56,fr201,fr203],[8,322936128,443435064,939003280,14315126944,479897976,800,208921608,304534304,1662640632,(-3117201292),1339598983,232140344,118134432,13901073576,6234402584,3117201292,8366439740]⟩,⟨[fr321,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr179,fr16,fr171,fr197,fr17,fr125,fr50,fr189,fr194],[2,80734032,110858766,234750820,1068849814,956618468,836643974,200,52230402,1558600646,1252304132,(-1197622310),230319249,58035086,29533608,128692498,76133576,1197622310]⟩,⟨[fr321,fr1,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr197,fr17,fr125,fr54,fr204,fr56],[2,80734032,110858766,1303600634,956618468,836643974,200,52230402,76133576,1252304132,234750820,(-1197622310),230319249,58035086,29533608,(-106058322),(-1197622310),1558600646]⟩,⟨[fr321,fr1,fr114,fr36,fr4,fr13,fr28,fr94,fr16,fr171,fr206,fr207,fr14,fr116,fr335,fr209,fr211,fr336],[1,40367016,4177680098,11384477522,59987247,100,2200352620,950429655,1068237056,(-819853650),3042920516,(-355153379),55429383,29017543,26115201,14766804,4425631513,66394016]⟩,⟨[fr321,fr1,fr114,fr36,fr26,fr4,fr13,fr111,fr94,fr171,fr206,fr143,fr207,fr14,fr116,fr209,fr211,fr337],[3,121101048,2328084696,10217969235,593973887,179961741,300,78345603,703166747,(-624821144),3533432798,464768444,(-438695313),166288149,87052629,44300412,2758556529,114200364]⟩,⟨[fr321,fr1,fr2,fr3,fr4,fr13,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr50,fr56,fr356,fr357,fr358],[40,1614680640,20281022860,221201296736,2399489880,4000,15586006460,54030822680,14490998145,2217175320,1160701720,3117201292,590672160,69505367880,21892267296,10946133648,2072593252,197692263300]⟩,⟨[fr321,fr1,fr36,fr4,fr13,fr86,fr171,fr231,fr143,fr207,fr14,fr116,fr335,fr209,fr213,fr56,fr356,fr359],[4,161468064,18967983588,239948988,400,25918520376,522304020,7618040488,33802650968,(-8850673265),221717532,116070172,104460804,59067216,9690633740,2603745380,265576064,29720238996]⟩,⟨[fr321,fr1,fr2,fr3,fr4,fr13,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr50,fr213,fr56,fr356,fr358],[4,161468064,3064398912,12171682064,239948988,400,522304020,3330489016,671877345,221717532,116070172,104460804,59067216,6950536788,2072593252,2603745380,265576064,8369963444]⟩,⟨[fr321,fr1,fr36,fr4,fr13,fr111,fr86,fr171,fr231,fr143,fr207,fr14,fr116,fr335,fr209,fr213,fr56,fr359],[4,161468064,11764232852,239948988,400,66394016,18714769640,256727956,5128264888,23312396440,(-5937635813),221717532,116070172,38066788,59067216,7732010268,2736533412,20192697700]⟩,⟨[fr321,fr1,fr2,fr3,fr4,fr13,fr111,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr50,fr213,fr56,fr358],[4,161468064,3329974976,6926554800,239948988,400,66394016,256727956,2799336888,472695297,221717532,116070172,38066788,59067216,6950536788,2603745380,2736533412,5448626740]⟩,⟨[fr321,fr1,fr4,fr13,fr111,fr179,fr205,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr50,fr194,fr306,fr360],[143,5772483288,8578176321,14300,361358230,93806613795,135530111206,300553366798,140706533664,(-47896067357),7926401769,4149508649,3373115513,2111652972,248481690171,123263902615,169541730631,8048911368]⟩,⟨[fr321,fr1,fr3,fr4,fr13,fr111,fr179,fr205,fr171,fr143,fr207,fr14,fr116,fr209,fr50,fr306,fr364,fr307],[3,121101048,109192860,179961741,300,78345603,2337900969,943422017,2908611654,3757945972,(-438695313),166288149,87052629,44300412,5212902591,1373893850,114200364,3555103613]⟩,⟨[fr321,fr1,fr2,fr3,fr4,fr13,fr111,fr179,fr171,fr231,fr143,fr207,fr14,fr116,fr335,fr209,fr50,fr308],[1,40367016,1649787755,369482015,59987247,100,16598504,684133353,64181989,272431337,1789559570,(-222365347),55429383,29017543,9516697,14766804,1737634197,923367682]⟩]
private theorem frk28:FQ.allOk 17 frc28=true:=by decide +kernel
@[reducible] private noncomputable def frc29:List FQ.C:=[⟨[fr321,fr1,fr93,fr4,fr13,fr38,fr16,fr205,fr171,fr206,fr207,fr14,fr116,fr33,fr373,fr209,fr211,fr374],[16,645872256,18131776992,959795952,1600,6234402584,5904164510,2492667781,(-2538508645),4921720537,(-1504021904),886870128,464280688,5625333976,8115265004,236268864,20601204349,417843216]⟩,⟨[fr321,fr1,fr2,fr3,fr4,fr13,fr38,fr171,fr143,fr207,fr14,fr116,fr33,fr212,fr210,fr209,fr213,fr50],[2,80734032,1271047446,2481943294,119974494,200,779300323,1309034831,3761010150,(-449154748),110858766,58035086,703166747,1047882821,26115201,29533608,2084179447,3475268394]⟩,⟨[fr321,fr1,fr3,fr4,fr13,fr8,fr86,fr171,fr143,fr207,fr14,fr116,fr210,fr209,fr213,fr54,fr204,fr56],[2,80734032,7944522024,119974494,200,76133576,5462578730,2356917652,5856775792,(-449154748),110858766,58035086,26115201,29533608,5227827910,(-1987310336),2095765642,1558600646]⟩,⟨[fr321,fr1,fr3,fr4,fr13,fr38,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr222,fr223,fr50,fr209,fr213],[18,726606288,7981158548,1079770446,1800,7013702907,9421121046,25912995048,24427970304,(-4042392732),997728894,522315774,6328500723,2252779840,235036809,38230931566,265802472,4625933454]⟩,⟨[fr321,fr1,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr228,fr229,fr209],[6,242202096,5011470512,901089858,359923482,600,2337900969,11326895040,6257574974,16447291074,11293103716,(-2130920274),332576298,174105258,2109500241,3108889878,156691206,88600824]⟩,⟨[fr321,fr1,fr83,fr114,fr36,fr93,fr4,fr13,fr111,fr94,fr205,fr206,fr143,fr118,fr230,fr335,fr91,fr211],[3,121101048,166288149,3693126854,12587294850,424312692,179961741,300,49795512,684133353,305300026,4279016022,493210628,667096041,87052629,28550091,44300412,4543099077]⟩,⟨[fr321,fr1,fr83,fr2,fr3,fr4,fr13,fr111,fr94,fr205,fr171,fr143,fr118,fr230,fr335,fr91,fr50,fr213],[3,121101048,166288149,2719415662,424312692,179961741,300,49795512,684133353,1590201136,4279016022,3911638232,667096041,87052629,28550091,44300412,4528769238,584542329]⟩,⟨[fr321,fr1,fr83,fr3,fr36,fr4,fr13,fr38,fr205,fr171,fr206,fr143,fr118,fr230,fr33,fr212,fr210,fr91],[6,242202096,332576298,2922254432,5537197282,359923482,600,2337900969,177608278,2198141602,3990750616,7114671556,1347464244,174105258,2109500241,881860738,78345603,88600824]⟩,⟨[fr321,fr1,fr83,fr3,fr93,fr4,fr13,fr38,fr205,fr171,fr143,fr118,fr230,fr33,fr222,fr223,fr50,fr91],[18,726606288,997728894,3098228791,2312966727,1079770446,1800,7013702907,10192109955,25912995048,21344014668,4042392732,522315774,6328500723,967798325,235036809,36945950051,265802472]⟩,⟨[fr321,fr1,fr83,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr118,fr230,fr33,fr228,fr229,fr91],[6,242202096,332576298,5011470512,901089858,359923482,600,2337900969,11326895040,6257574974,16447291074,11293103716,2130920274,174105258,2109500241,3108889878,156691206,88600824]⟩,⟨[fr321,fr1,fr83,fr3,fr4,fr13,fr111,fr29,fr94,fr86,fr205,fr171,fr206,fr143,fr97,fr233,fr335,fr91],[27,1089909432,1496593341,21279047238,1619655669,2700,448159608,751722096,5906626145,17209658978,12307609205,32749115173,5762029025,31697490114,783473661,6003864369,256950819,398703708]⟩,⟨[fr321,fr1,fr83,fr3,fr36,fr4,fr13,fr38,fr205,fr171,fr206,fr143,fr97,fr233,fr33,fr212,fr210,fr91],[6,242202096,332576298,2922254432,5537197282,359923482,600,2337900969,177608278,2198141602,3990750616,7114671556,174105258,1347464244,2109500241,881860738,78345603,88600824]⟩,⟨[fr321,fr1,fr83,fr3,fr93,fr4,fr13,fr38,fr205,fr171,fr143,fr97,fr233,fr33,fr222,fr223,fr50,fr91],[18,726606288,997728894,3098228791,2312966727,1079770446,1800,7013702907,10192109955,25912995048,21344014668,522315774,4042392732,6328500723,967798325,235036809,36945950051,265802472]⟩,⟨[fr321,fr1,fr83,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr97,fr233,fr33,fr228,fr229,fr91],[6,242202096,332576298,5011470512,901089858,359923482,600,2337900969,11326895040,6257574974,16447291074,11293103716,174105258,2130920274,2109500241,3108889878,156691206,88600824]⟩,⟨[fr321,fr83,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr267,fr171,fr234,fr101,fr34,fr196,fr375],[6,332576298,2738518744,1172283158,1172523152,4904121688,475665638,600,156691206,228400728,1558600646,2034266284,(-3592866930),(-3999114492),(-242202096),174105258,88600824,690957747]⟩,⟨[fr321,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr267,fr171,fr234,fr101,fr34,fr196,fr376,fr14],[6,2738518744,1172283158,1172523152,4904121688,475665638,600,156691206,228400728,1558600646,2034266284,(-3592866930),(-3999114492),(-242202096),174105258,88600824,690957747,332576298]⟩,⟨[fr321,fr83,fr2,fr3,fr4,fr13,fr111,fr94,fr205,fr171,fr206,fr234,fr101,fr34,fr196,fr377,fr50,fr335],[3,166288149,1940025890,424312692,179961741,300,49795512,684133353,1395353693,3694473693,584542329,3400842298,(-121101048),87052629,44300412,667096041,2190599922,28550091]⟩,⟨[fr321,fr83,fr3,fr36,fr4,fr13,fr38,fr205,fr171,fr206,fr234,fr101,fr34,fr196,fr377,fr33,fr212,fr210],[6,332576298,2922254432,5537197282,359923482,600,2337900969,177608278,2198141602,3990750616,6872469460,(-242202096),174105258,88600824,1347464244,2109500241,881860738,78345603]⟩,⟨[fr321,fr83,fr3,fr93,fr4,fr13,fr38,fr205,fr171,fr234,fr101,fr34,fr196,fr377,fr50,fr33,fr222,fr223],[18,997728894,3098228791,2312966727,1079770446,1800,7013702907,10192109955,25912995048,20617408380,(-726606288),522315774,265802472,4042392732,36945950051,6328500723,967798325,235036809]⟩,⟨[fr321,fr83,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr234,fr101,fr34,fr196,fr377,fr33,fr228,fr229],[6,332576298,5011470512,901089858,359923482,600,2337900969,11326895040,6257574974,16447291074,11050901620,(-242202096),174105258,88600824,2130920274,2109500241,3108889878,156691206]⟩,⟨[fr321,fr83,fr3,fr4,fr13,fr8,fr86,fr171,fr206,fr234,fr101,fr34,fr196,fr377,fr54,fr204,fr56,fr210],[6,332576298,2922254432,359923482,600,228400728,704252460,1842925046,5227827910,6872469460,(-242202096),174105258,88600824,1347464244,(-11189758918),1059469016,4675801938,78345603]⟩,⟨[fr321,fr83,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr267,fr171,fr102,fr103,fr34,fr196,fr311],[6,332576298,2738518744,1172283158,1172523152,4904121688,475665638,600,156691206,228400728,1558600646,2034266284,(-3592866930),(-3918380460),80734032,174105258,88600824,690957747]⟩,⟨[fr321,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr205,fr206,fr102,fr103,fr34,fr196,fr312,fr14],[24,5839079336,18131457000,5233925070,3794231142,2400,626764824,913602912,8495417712,9066208488,3022069496,4365021918,981135616,322936128,696421032,354403296,(-358917285),1330305192]⟩,⟨[fr321,fr83,fr3,fr4,fr13,fr111,fr38,fr29,fr94,fr86,fr205,fr171,fr206,fr102,fr103,fr34,fr196,fr313],[27,1496593341,6804151101,1619655669,2700,705110427,1027803276,180720276,6268260631,12089675992,8215429495,19083138281,7094366605,20007648882,363303144,783473661,398703708,3948257817]⟩,⟨[fr321,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr171,fr206,fr104,fr105,fr34,fr196],[3,166288149,352126230,2524551717,2428815568,95856146,743969955,564008214,300,78345603,114200364,779300323,(-875156469),1151596245,35902206,121101048,87052629,44300412]⟩,⟨[fr380,fr83,fr3,fr26,fr4,fr13,fr7,fr8,fr111,fr29,fr94,fr75,fr85,fr16,fr86,fr87,fr88,fr89],[4,223597264,8072459975,5339377085,260213952,400,104532543,155038044,1,279472217,1,2733146936,156777616,3926505808,1336482241,39788412,3012619152,167174892]⟩,⟨[fr380,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr87,fr96,fr89],[30,1676979480,10023616800,15412642242,6240039334,10124958698,14669974146,12718369506,3000,783994080,1162785330,7531547890,1175832120,19572519456,1234534263,298413090,17656506588,1253811690]⟩,⟨[fr380,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr87,fr96,fr91],[30,1676979480,10023616800,15412642242,6240039334,10124958698,14669974146,12718369506,3000,783994080,1162785330,7531547890,1175832120,19572519456,2488345953,298413090,17656506588,1253811690]⟩,⟨[fr380,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr31,fr97,fr96,fr91],[30,1676979480,10023616800,15412642242,6240039334,10124958698,14669974146,12718369506,3000,783994080,1162785330,7531547890,1175832120,19572519456,3383585223,298413090,17656506588,1253811690]⟩,⟨[fr380,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr100,fr101,fr91],[30,1676979480,10023616800,15412642242,6240039334,10124958698,14669974146,12718369506,3000,783994080,1162785330,7531547890,3383585223,298413090,17656506588,19572519456,(-1175832120),1253811690]⟩,⟨[fr380,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr102,fr103,fr91],[30,1676979480,10023616800,15412642242,6240039334,10124958698,14669974146,12718369506,3000,783994080,1162785330,7531547890,3383585223,298413090,17656506588,(-19180575416),391944040,1253811690]⟩,⟨[fr380,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr104,fr105,fr91],[30,1676979480,10023616800,15412642242,6240039334,10124958698,14669974146,12718369506,3000,783994080,1162785330,7531547890,3383585223,298413090,17656506588,18396687336,1175832120,1253811690]⟩]
private theorem frk29:FQ.allOk 17 frc29=true:=by decide +kernel
@[reducible] private noncomputable def frc30:List FQ.C:=[⟨[fr380,fr83,fr3,fr26,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr86,fr107,fr108,fr112,fr110,fr72,fr91],[1,55899316,2013408845,553751552,65053488,100,38759511,26133136,674755381,26133136,39194404,484192817,524683124,123939121,996884363,9947103,181294232,41793723]⟩,⟨[fr380,fr83,fr3,fr26,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr86,fr107,fr108,fr112,fr115,fr116,fr91],[1,55899316,2013408845,553751552,65053488,100,38759511,26133136,674755381,26133136,39194404,484192817,524683124,123939121,996884363,151452923,9947103,41793723]⟩,⟨[fr380,fr83,fr3,fr26,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr86,fr107,fr108,fr112,fr118,fr97,fr91],[1,55899316,2013408845,553751552,65053488,100,38759511,26133136,674755381,26133136,39194404,484192817,524683124,123939121,996884363,151452923,9947103,41793723]⟩,⟨[fr380,fr1,fr3,fr4,fr5,fr13,fr7,fr179,fr38,fr29,fr16,fr86,fr119,fr14,fr128,fr120,fr129,fr123],[3,117583212,1366525465,790280370,595119906,300,78399408,545917247,116278533,1480990054,4193869612,1002361680,88166825,167697948,1471375549,29841309,1471375549,125381169]⟩,⟨[fr380,fr1,fr3,fr4,fr5,fr13,fr7,fr179,fr38,fr29,fr16,fr86,fr119,fr14,fr120,fr129,fr128,fr123],[3,117583212,1366525465,790280370,595119906,300,78399408,545917247,116278533,1480990054,4193869612,1002361680,88166825,167697948,29841309,1471375549,1471375549,125381169]⟩,⟨[fr380,fr1,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr16,fr86,fr119,fr14,fr120,fr129,fr128,fr123],[3,117583212,545917247,820608218,790280370,595119906,300,78399408,116278533,2026907301,4193869612,456444433,88166825,167697948,29841309,1471375549,1471375549,125381169]⟩,⟨[fr380,fr1,fr3,fr4,fr5,fr13,fr7,fr179,fr38,fr29,fr16,fr86,fr119,fr138,fr124,fr136,fr129,fr125],[3,117583212,1366525465,790280370,595119906,300,78399408,545917247,116278533,1480990054,4193869612,1002361680,88166825,1471375549,167697948,29841309,1471375549,125381169]⟩,⟨[fr380,fr1,fr3,fr4,fr5,fr13,fr7,fr179,fr38,fr29,fr16,fr86,fr119,fr124,fr136,fr129,fr138,fr125],[3,117583212,1366525465,790280370,595119906,300,78399408,545917247,116278533,1480990054,4193869612,1002361680,88166825,167697948,29841309,1471375549,1471375549,125381169]⟩,⟨[fr380,fr1,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr16,fr86,fr119,fr124,fr136,fr129,fr138,fr125],[3,117583212,545917247,820608218,790280370,595119906,300,78399408,116278533,2026907301,4193869612,456444433,88166825,167697948,29841309,1471375549,1471375549,125381169]⟩,⟨[fr380,fr1,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr86,fr119,fr143,fr124,fr139,fr129,fr144,fr125],[3,117583212,545917247,820608218,790280370,595119906,300,78399408,116278533,2026907301,456444433,88166825,1691632584,167697948,29841309,1471375549,1471375549,125381169]⟩,⟨[fr380,fr1,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr86,fr267,fr170,fr171,fr64,fr14,fr172,fr91],[6,235166424,12908600679,7502612473,1366557463,600,156798816,232557066,1506309578,5375088070,4877590401,2872867041,4239376507,(-4379176619),1524592346,335395896,59682618,250762338]⟩,⟨[fr380,fr1,fr83,fr26,fr93,fr4,fr13,fr7,fr38,fr94,fr16,fr86,fr171,fr185,fr66,fr123,fr186,fr187],[24,940665696,1341583584,28308009688,3632771332,1561283712,2400,627195264,930228264,5405086136,4542654264,8018893440,(-9037857468),3978705129,238730472,1003049352,25436739012,79181103736]⟩,⟨[fr380,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr86,fr171,fr143,fr185,fr66,fr123,fr188,fr56,fr190],[1,39194404,55899316,715015925,3524424578,65053488,100,26133136,38759511,1738832886,683286731,1930450990,(-99186651),9947103,41793723,2119728251,753154789,683286731]⟩]
private theorem frk30:FQ.allOk 17 frc30=true:=by decide +kernel
@[reducible] private noncomputable def frc31:List FQ.C:=[⟨[fr380,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr185,fr66,fr123,fr56,fr191],[10,391944040,558993160,2910702748,5568050266,4889991382,4239456502,1000,261331360,387595110,6132229112,430502852,(-5885502196),1127861741,99471030,417937230,7531547890,5885502196]⟩,⟨[fr380,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr179,fr29,fr16,fr171,fr185,fr66,fr123,fr189,fr194],[10,391944040,558993160,3341205600,5137547414,4889991382,4239456502,1000,261331360,7101045038,430502852,6132229112,(-5885502196),1127861741,99471030,417937230,387595110,5885502196]⟩,⟨[fr380,fr1,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr267,fr171,fr195,fr14,fr34,fr196],[30,1175832120,20148575498,5287683544,6240039334,24794932844,2593410808,3000,783994080,1162785330,7531547890,18396687336,10124958698,(-17656506588),3383585223,1676979480,298413090,1253811690]⟩,⟨[fr380,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr16,fr86,fr171,fr197,fr17,fr125,fr198],[3,117583212,167697948,8573988593,2314872716,2119712252,300,78399408,116278533,10668365322,4309276563,6926920542,1002361680,(-4309276563),762296173,29841309,125381169,4239376507]⟩,⟨[fr380,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr171,fr143,fr197,fr17,fr125,fr199,fr56,fr50,fr200],[1,39194404,55899316,334120560,1785591692,65053488,100,26133136,38759511,683286731,1930450990,(-99186651),9947103,41793723,2119728251,753154789,1738832886,683286731]⟩,⟨[fr380,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr17,fr125,fr199,fr56,fr201,fr202],[3,117583212,167697948,4264712030,2314872716,2119712252,300,78399408,116278533,828551158,1002361680,(-1260091871),29841309,125381169,1858992877,2259464367,1260091871,3049184692]⟩,⟨[fr380,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr16,fr171,fr197,fr17,fr125,fr56,fr50,fr201,fr203],[8,313555232,447194528,2672964480,14284733536,520427904,800,209065088,310076088,1514218088,(-3012619156),1326235043,79576824,334349784,6025238312,13910663088,3012619156,8478913004]⟩,⟨[fr380,fr1,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr197,fr17,fr125,fr56,fr54,fr204],[10,391944040,558993160,8478753014,4889991382,4239456502,1000,261331360,387595110,6132229112,3341205600,(-5885502196),1127861741,99471030,417937230,7531547890,(-2910702748),(-5885502196)]⟩,⟨[fr380,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr179,fr29,fr16,fr171,fr197,fr17,fr125,fr189,fr194],[10,391944040,558993160,3341205600,5137547414,4889991382,4239456502,1000,261331360,7101045038,430502852,6132229112,(-5885502196),1127861741,99471030,417937230,387595110,5885502196]⟩,⟨[fr380,fr1,fr114,fr36,fr93,fr4,fr13,fr111,fr94,fr205,fr206,fr143,fr207,fr14,fr116,fr335,fr209,fr211],[12,470332848,12412139509,51934957174,1501283597,780641856,1200,197319099,2625024046,1115865293,17543981940,2303069164,(-2747663340),670791792,119365236,116278533,501524676,18316163286]⟩,⟨[fr380,fr1,fr2,fr3,fr4,fr13,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr50,fr56,fr356,fr357,fr358],[40,1567776160,28427918180,216029387168,2602139520,4000,15063095780,52681292680,14162723105,2235972640,397884120,3012619156,1671748920,69553315440,21000192368,10500096184,1967293716,193025522820]⟩,⟨[fr380,fr1,fr36,fr4,fr13,fr86,fr171,fr231,fr143,fr207,fr14,fr116,fr335,fr209,fr213,fr56,fr356,fr359],[8,313555232,41701316932,520427904,800,55611980020,1045325440,15986367556,70547141328,(-18625885111),447194528,79576824,209065088,334349784,19920954988,4986955960,526184264,62966964092]⟩,⟨[fr380,fr1,fr2,fr3,fr4,fr13,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr213,fr50,fr56,fr356,fr358],[4,156777616,3826438676,12159928880,260213952,400,522662720,3300835552,678537167,223597264,39788412,104532544,167174892,1967293716,6955331544,2493477980,263092132,8482436844]⟩,⟨[fr380,fr1,fr36,fr4,fr13,fr111,fr86,fr171,fr231,fr143,fr207,fr14,fr116,fr335,fr209,fr213,fr56,fr359],[32,1254220928,109714275084,2081711616,3200,526184264,165356927436,2076564704,44213560324,199051451600,(-51417205861),1788778112,318307296,310076088,1337399136,64161384164,21000192368,176360414484]⟩,⟨[fr380,fr1,fr2,fr3,fr4,fr13,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr213,fr50,fr56,fr358,fr381],[4,156777616,3826438676,12159928880,260213952,400,522662720,3300835552,678537167,223597264,39788412,104532544,167174892,1967293716,6955331544,2493477980,8482436844,263092132]⟩,⟨[fr380,fr1,fr2,fr3,fr4,fr13,fr111,fr171,fr143,fr207,fr14,fr116,fr209,fr213,fr50,fr56,fr358,fr386],[4,156777616,4244568852,3901857904,260213952,400,104532544,104532544,2464575200,364939535,223597264,39788412,167174892,2803554068,6955331544,2702543068,3883004908,155038044]⟩,⟨[fr380,fr1,fr4,fr13,fr179,fr86,fr205,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr50,fr194,fr306,fr360],[8,313555232,520427904,800,4986955960,393573173,8237810311,18010199128,7580177236,(-2884144088),447194528,79576824,209065088,334349784,13517089915,7748557245,11562527058,526184264]⟩,⟨[fr380,fr1,fr3,fr4,fr13,fr111,fr179,fr205,fr171,fr143,fr207,fr14,fr116,fr209,fr50,fr306,fr364,fr307],[3,117583212,14139747,195160464,300,78399408,2259464367,970751227,2990653089,3789933854,(-454358769),167697948,29841309,125381169,5216498658,2051512315,116278533,4154177866]⟩,⟨[fr380,fr1,fr2,fr3,fr4,fr13,fr111,fr179,fr171,fr231,fr143,fr207,fr14,fr116,fr335,fr209,fr50,fr308],[20,783888080,37212924216,6877179405,1301069760,2000,328865165,13125120230,1297852940,5588423392,36226950008,(-4579438900),1117986320,198942060,193797555,835874460,34776657720,18055813292]⟩,⟨[fr380,fr1,fr93,fr4,fr13,fr38,fr16,fr205,fr171,fr206,fr207,fr14,fr116,fr33,fr373,fr209,fr211,fr374],[32,1254220928,35273758752,2081711616,3200,12050476624,12667106194,6697185555,(-1961222435),10605418175,(-3173972832),1788778112,318307296,10810172272,13220979652,1337399136,43831002779,836260352]⟩,⟨[fr380,fr1,fr4,fr13,fr38,fr86,fr171,fr143,fr207,fr14,fr116,fr33,fr212,fr210,fr209,fr213,fr50,fr214],[62,2430053048,4033316256,6200,23347798459,9953730818,93003564686,220967536108,(-34878242772),3465757592,616720386,20944708777,64274894276,2872867041,2591210826,53513150374,97853908114,4125479650]⟩,⟨[fr380,fr1,fr2,fr3,fr4,fr13,fr38,fr171,fr143,fr207,fr14,fr116,fr33,fr212,fr209,fr213,fr50,fr215],[2,78388808,2174550698,3571183384,130106976,200,753154789,683286731,2494328518,(-198373302),111798632,19894206,675635767,683286731,83587446,2189596309,3477665772,52266272]⟩,⟨[fr380,fr1,fr3,fr4,fr13,fr8,fr86,fr171,fr143,fr207,fr14,fr116,fr210,fr209,fr213,fr54,fr204,fr56],[1,39194404,4213307367,65053488,100,38759511,2976511531,1205949451,2975776430,(-229852331),55899316,9947103,13066568,41793723,2642390971,(-1237678645),1075283771,753154789]⟩,⟨[fr380,fr1,fr3,fr4,fr13,fr38,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr222,fr223,fr209,fr50,fr213],[18,705499272,9802402042,1170962784,1800,6778393101,9587678946,26411054598,24621188916,(-4137341958),1006187688,179047854,6080721903,3447592436,235198224,752287014,39450548864,4148857242]⟩,⟨[fr380,fr1,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr228,fr229,fr209],[2,78388808,2077122438,257254694,130106976,200,753154789,3734920466,2069504046,5486196640,3822132152,(-721036022),111798632,19894206,675635767,983646858,52266272,83587446]⟩,⟨[fr380,fr1,fr83,fr2,fr3,fr4,fr13,fr111,fr94,fr86,fr205,fr171,fr206,fr143,fr118,fr230,fr335,fr91],[12,470332848,670791792,1188700748,10820710791,780641856,1200,197319099,2625024046,9319427194,5719969458,15313596092,2230385848,14513844688,2747663340,119365236,116278533,501524676]⟩,⟨[fr380,fr1,fr83,fr2,fr3,fr36,fr4,fr13,fr38,fr171,fr206,fr143,fr118,fr230,fr33,fr212,fr210,fr91],[6,235166424,335395896,837802676,3302913758,6038447716,390320928,600,2259464367,1950914764,4117861258,7285094696,1379113986,59682618,2026907301,1166920684,78399408,250762338]⟩,⟨[fr380,fr1,fr83,fr3,fr4,fr13,fr38,fr86,fr205,fr206,fr231,fr143,fr118,fr230,fr33,fr222,fr223,fr91],[6,235166424,335395896,2552319516,390320928,600,2259464367,1542429610,261331360,2619741156,1236788742,7285094696,1379113986,59682618,2026907301,20408758,78399408,250762338]⟩,⟨[fr380,fr1,fr83,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr118,fr230,fr33,fr228,fr229,fr91],[2,78388808,111798632,2077122438,257254694,130106976,200,753154789,3734920466,2069504046,5486196640,3822132152,721036022,19894206,675635767,983646858,52266272,83587446]⟩,⟨[fr380,fr1,fr83,fr2,fr3,fr4,fr13,fr111,fr94,fr86,fr205,fr171,fr206,fr143,fr97,fr233,fr335,fr91],[12,470332848,670791792,1188700748,10820710791,780641856,1200,197319099,2625024046,9319427194,5719969458,15313596092,2230385848,14513844688,119365236,2747663340,116278533,501524676]⟩,⟨[fr380,fr1,fr83,fr2,fr3,fr36,fr4,fr13,fr38,fr171,fr206,fr143,fr97,fr233,fr33,fr212,fr210,fr91],[6,235166424,335395896,837802676,3302913758,6038447716,390320928,600,2259464367,1950914764,4117861258,7285094696,59682618,1379113986,2026907301,1166920684,78399408,250762338]⟩,⟨[fr380,fr1,fr83,fr3,fr4,fr13,fr38,fr86,fr205,fr206,fr231,fr143,fr97,fr233,fr33,fr222,fr223,fr91],[6,235166424,335395896,2552319516,390320928,600,2259464367,1542429610,261331360,2619741156,1236788742,7285094696,59682618,1379113986,2026907301,20408758,78399408,250762338]⟩]
private theorem frk31:FQ.allOk 17 frc31=true:=by decide +kernel
@[reducible] private noncomputable def frc32:List FQ.C:=[⟨[fr380,fr1,fr83,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr97,fr233,fr33,fr228,fr229,fr91],[2,78388808,111798632,2077122438,257254694,130106976,200,753154789,3734920466,2069504046,5486196640,3822132152,19894206,721036022,675635767,983646858,52266272,83587446]⟩,⟨[fr380,fr83,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr267,fr171,fr234,fr101,fr34,fr196,fr375],[30,1676979480,20148575498,5287683544,6240039334,24794932844,2593410808,3000,783994080,1162785330,7531547890,10124958698,(-17656506588),(-19572519456),(-1175832120),298413090,1253811690,3383585223]⟩,⟨[fr380,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr267,fr171,fr234,fr101,fr34,fr196,fr376,fr14],[30,20148575498,5287683544,6240039334,24794932844,2593410808,3000,783994080,1162785330,7531547890,10124958698,(-17656506588),(-19572519456),(-1175832120),298413090,1253811690,3383585223,1676979480]⟩,⟨[fr380,fr83,fr2,fr3,fr4,fr13,fr111,fr94,fr86,fr205,fr171,fr206,fr234,fr101,fr34,fr196,fr377,fr335],[12,670791792,1188700748,10820710791,780641856,1200,197319099,2625024046,9319427194,5719969458,15313596092,2230385848,14043511840,(-470332848),119365236,501524676,2747663340,116278533]⟩,⟨[fr380,fr83,fr2,fr3,fr36,fr4,fr13,fr38,fr171,fr206,fr234,fr101,fr34,fr196,fr377,fr33,fr212,fr210],[6,335395896,837802676,3302913758,6038447716,390320928,600,2259464367,1950914764,4117861258,7049928272,(-235166424),59682618,250762338,1379113986,2026907301,1166920684,78399408]⟩,⟨[fr380,fr83,fr3,fr4,fr13,fr38,fr86,fr205,fr206,fr231,fr234,fr101,fr34,fr196,fr377,fr33,fr222,fr223],[6,335395896,2552319516,390320928,600,2259464367,1542429610,261331360,2619741156,1236788742,7049928272,(-235166424),59682618,250762338,1379113986,2026907301,20408758,78399408]⟩,⟨[fr380,fr83,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr234,fr101,fr34,fr196,fr377,fr33,fr228,fr229],[2,111798632,2077122438,257254694,130106976,200,753154789,3734920466,2069504046,5486196640,3743743344,(-78388808),19894206,83587446,721036022,675635767,983646858,52266272]⟩,⟨[fr380,fr83,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr267,fr171,fr102,fr103,fr34,fr196,fr311],[30,1676979480,20148575498,5287683544,6240039334,24794932844,2593410808,3000,783994080,1162785330,7531547890,10124958698,(-17656506588),(-19180575416),391944040,298413090,1253811690,3383585223]⟩,⟨[fr380,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr205,fr206,fr102,fr103,fr34,fr196,fr312,fr14],[12,5521513592,8691458916,2839137990,2058496134,1200,313597632,465114132,4570744380,4536200616,1512066872,2023952370,404707616,156777616,119365236,501524676,(-160991745),670791792]⟩,⟨[fr380,fr83,fr2,fr3,fr4,fr13,fr111,fr38,fr94,fr86,fr205,fr171,fr206,fr102,fr103,fr34,fr196,fr313],[3,167697948,490972742,873790803,195160464,300,78399408,116278533,675635767,1535286823,945498477,2239259072,751394017,2309768012,39194404,29841309,125381169,454358769]⟩,⟨[fr380,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr171,fr206,fr104,fr105,fr34,fr196],[3,167697948,1002361680,2443553617,2428582719,110206477,790280370,595119906,300,78399408,116278533,753154789,(-863361266),1127861741,35089948,117583212,29841309,125381169]⟩,⟨[fr388,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr87,fr96,fr89],[60,3308514840,85425280740,34647680496,12200552672,20096086984,25138279788,25138279788,6000,1554170820,4895599860,15053894180,1508184240,38294638788,2502925359,486317520,35149981164,2650491780]⟩,⟨[fr388,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr87,fr96,fr91],[60,3308514840,85425280740,34647680496,12200552672,20096086984,25138279788,25138279788,6000,1554170820,4895599860,15053894180,1508184240,38294638788,5153417139,486317520,35149981164,2650491780]⟩,⟨[fr388,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr31,fr97,fr96,fr91],[60,3308514840,85425280740,34647680496,12200552672,20096086984,25138279788,25138279788,6000,1554170820,4895599860,15053894180,1508184240,38294638788,6612369699,486317520,35149981164,2650491780]⟩,⟨[fr388,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr100,fr101,fr91],[60,3308514840,85425280740,34647680496,12200552672,20096086984,25138279788,25138279788,6000,1554170820,4895599860,15053894180,6612369699,486317520,35149981164,38294638788,(-1508184240),2650491780]⟩,⟨[fr388,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr102,fr103,fr91],[60,3308514840,85425280740,34647680496,12200552672,20096086984,25138279788,25138279788,6000,1554170820,4895599860,15053894180,6612369699,486317520,35149981164,(-37791910708),502728080,2650491780]⟩,⟨[fr388,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr104,fr105,fr91],[60,3308514840,85425280740,34647680496,12200552672,20096086984,25138279788,25138279788,6000,1554170820,4895599860,15053894180,6612369699,486317520,35149981164,36786454548,1508184240,2650491780]⟩,⟨[fr388,fr83,fr114,fr3,fr26,fr13,fr111,fr38,fr29,fr94,fr85,fr107,fr108,fr112,fr110,fr72,fr91],[4,220567656,5128762280,8868502928,4742954632,400,103611388,326373324,2047198024,103611388,100545616,2133688236,462645048,3927660536,32421168,701604293,176699452]⟩,⟨[fr388,fr83,fr114,fr3,fr26,fr13,fr111,fr38,fr29,fr94,fr85,fr107,fr108,fr112,fr115,fr116,fr91],[4,220567656,5128762280,8868502928,4742954632,400,103611388,326373324,2047198024,103611388,100545616,2133688236,462645048,3927660536,604340789,32421168,176699452]⟩,⟨[fr388,fr83,fr114,fr3,fr26,fr13,fr111,fr38,fr29,fr94,fr85,fr107,fr108,fr112,fr118,fr97,fr91],[4,220567656,5128762280,8868502928,4742954632,400,103611388,326373324,2047198024,103611388,100545616,2133688236,462645048,3927660536,604340789,32421168,176699452]⟩,⟨[fr388,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr16,fr119,fr14,fr128,fr120,fr129,fr123],[6,150818424,8542528074,1121435972,1191354039,1191354039,600,155417082,489559986,455830052,4971998306,8365309610,150807901,330851484,2929165097,48631752,2929165097,265049178]⟩,⟨[fr388,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr16,fr119,fr14,fr120,fr129,fr128,fr123],[6,150818424,8542528074,1121435972,1191354039,1191354039,600,155417082,489559986,455830052,4971998306,8365309610,150807901,330851484,48631752,2929165097,2929165097,265049178]⟩,⟨[fr388,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr16,fr119,fr138,fr124,fr136,fr129,fr125],[6,150818424,8542528074,1121435972,1191354039,1191354039,600,155417082,489559986,455830052,4971998306,8365309610,150807901,2929165097,330851484,48631752,2929165097,265049178]⟩,⟨[fr388,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr16,fr119,fr124,fr136,fr129,fr138,fr125],[6,150818424,8542528074,1121435972,1191354039,1191354039,600,155417082,489559986,455830052,4971998306,8365309610,150807901,330851484,48631752,2929165097,2929165097,265049178]⟩]
private theorem frk32:FQ.allOk 17 frc32=true:=by decide +kernel
@[reducible] private noncomputable def frc33:List FQ.C:=[⟨[fr388,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr119,fr143,fr124,fr139,fr129,fr144,fr125],[6,150818424,8542528074,1121435972,1191354039,1191354039,600,155417082,489559986,455830052,4971998306,150807901,3351350778,330851484,48631752,2929165097,2929165097,265049178]⟩,⟨[fr388,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr119,fr143,fr126,fr139,fr129,fr127,fr54,fr56,fr144],[6,150818424,8542528074,1121435972,1191354039,1191354039,600,155417082,489559986,150807901,3351350778,330851484,48631752,2929165097,265049178,4971998306,4516168254,2929165097]⟩,⟨[fr388,fr1,fr114,fr36,fr4,fr5,fr13,fr7,fr38,fr94,fr16,fr267,fr170,fr171,fr64,fr14,fr172,fr91],[84,2111457936,84634072668,30572123640,74670056180,4747415444,8400,2175839148,6853839804,16506225316,56016180476,34961320368,11287860272,(-51467545684),11514889633,4631920776,680844528,3710688492]⟩,⟨[fr388,fr1,fr83,fr114,fr13,fr7,fr8,fr28,fr94,fr171,fr143,fr66,fr185,fr123,fr187,fr395,fr200],[4,100545616,220567656,5695018716,400,103611388,326373324,17670513296,6893764044,2684323880,7602881612,32421168,(-397118013),176699452,7337501324,8379426596,9578087924]⟩,⟨[fr388,fr1,fr83,fr2,fr3,fr13,fr7,fr8,fr171,fr143,fr185,fr66,fr123,fr56,fr50,fr190,fr188],[4,100545616,220567656,2684407880,7337501324,400,103611388,326373324,2684323880,7602881612,(-397118013),32421168,176699452,3010778836,6893764044,2684323880,8379426596]⟩,⟨[fr388,fr1,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr16,fr171,fr185,fr66,fr123,fr56,fr50,fr191],[20,502728080,1102838280,28475093580,11549226832,8379426596,8379426596,2000,518056940,1631866620,12262151516,(-11716660388),2204123233,162105840,883497260,15053894180,951113836,11716660388]⟩,⟨[fr388,fr1,fr83,fr114,fr3,fr13,fr7,fr8,fr171,fr143,fr185,fr66,fr123,fr56,fr54,fr204,fr405],[4,100545616,220567656,5695018716,7337501324,400,103611388,326373324,2684323880,7602881612,(-397118013),32421168,176699452,3010778836,6893764044,2684323880,8379426596]⟩,⟨[fr388,fr1,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr179,fr29,fr16,fr171,fr185,fr66,fr123,fr189,fr194],[20,502728080,1102838280,28475093580,11549226832,8379426596,8379426596,2000,518056940,14102780344,951113836,12262151516,(-11716660388),2204123233,162105840,883497260,1631866620,11716660388]⟩,⟨[fr388,fr1,fr114,fr3,fr36,fr4,fr5,fr13,fr7,fr38,fr94,fr16,fr267,fr171,fr195,fr14,fr34,fr196],[60,1508184240,62065460516,11287860272,8936819432,48498100012,1778459564,6000,1554170820,4895599860,11790160940,36786454548,23359820224,(-35149981164),6612369699,3308514840,486317520,2650491780]⟩,⟨[fr388,fr1,fr83,fr114,fr36,fr93,fr4,fr13,fr7,fr8,fr16,fr267,fr171,fr197,fr17,fr125,fr56,fr406],[8,201091232,441135312,9306186888,887474560,1968853564,7337501324,800,207222776,652746648,6806740748,3668750662,(-5637604226),1040139305,64842336,353398904,6021557672,1584900118]⟩,⟨[fr388,fr1,fr83,fr114,fr3,fr4,fr13,fr7,fr8,fr94,fr16,fr267,fr171,fr197,fr17,fr125,fr56,fr407],[6,150818424,330851484,5551476104,1428164062,4789043962,600,155417082,489559986,762558142,2962809468,2394521981,(-3157080123),601583971,48631752,265049178,2228493828,596529989]⟩,⟨[fr388,fr1,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr179,fr29,fr16,fr171,fr197,fr17,fr125,fr189,fr194],[20,502728080,1102838280,28475093580,11549226832,8379426596,8379426596,2000,518056940,14102780344,951113836,12262151516,(-11716660388),2204123233,162105840,883497260,1631866620,11716660388]⟩,⟨[fr388,fr1,fr114,fr3,fr13,fr111,fr29,fr94,fr205,fr171,fr206,fr143,fr207,fr14,fr116,fr335,fr209],[12,301636848,9360459973,8300501460,1200,66054171,3070649361,1171295739,6434642039,19422584514,4109836758,19809302428,(-3771262311),661702968,97263504,244779993,530098356]⟩,⟨[fr388,fr1,fr36,fr26,fr13,fr38,fr171,fr143,fr207,fr14,fr116,fr33,fr212,fr373,fr210,fr209,fr408],[60,1508184240,636441602016,639368047756,6000,22580841270,346602987300,726719482380,(-136544993475),3308514840,486317520,17685241410,115534749100,100480014920,13058822328,2650491780,24563473836]⟩,⟨[fr388,fr1,fr93,fr13,fr38,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr373,fr210,fr209,fr50,fr23],[36,904910544,20745221272,3600,13548504762,3818252564,19090506820,43016108052,(-8236574577),1985108904,291790512,10611144846,23718457940,466251246,1590295068,38325418456,12436713988]⟩,⟨[fr388,fr1,fr114,fr93,fr13,fr38,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr209,fr374,fr50,fr187],[12,301636848,12895342850,4516168254,1200,4516168254,4189713298,8052971640,6049791644,(-1191354039),661702968,97263504,3537048282,530098356,310834164,20681292132,9443364078]⟩,⟨[fr388,fr1,fr114,fr3,fr13,fr8,fr171,fr206,fr143,fr207,fr14,fr116,fr210,fr209,fr54,fr204,fr56],[12,301636848,17085056148,5033332172,1200,979119972,3818000564,10451654356,14338702684,(-2745524859),661702968,97263504,155417082,530098356,(-21125325292),2263829744,9032336508]⟩,⟨[fr388,fr1,fr114,fr3,fr13,fr38,fr205,fr231,fr143,fr207,fr14,fr116,fr33,fr223,fr50,fr209,fr213],[12,301636848,9541231324,2769502428,1200,4516168254,518056940,3475599312,18532871044,(-2745524859),661702968,97263504,3537048282,155417082,23789633772,530098356,6291252540]⟩,⟨[fr388,fr1,fr114,fr36,fr13,fr38,fr86,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr228,fr229,fr209],[4,100545616,2635756152,276853912,400,1505389418,7170617956,4110760044,10875672116,7542537908,(-1433231893),220567656,32421168,1179016094,1974664956,103611388,176699452]⟩,⟨[fr388,fr1,fr36,fr26,fr13,fr38,fr86,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr228,fr229,fr209],[4,100545616,276853912,2635756152,400,1505389418,4534861804,4110760044,10875672116,7542537908,(-1433231893),220567656,32421168,1179016094,1974664956,103611388,176699452]⟩,⟨[fr388,fr1,fr83,fr114,fr3,fr13,fr111,fr29,fr94,fr205,fr171,fr206,fr143,fr118,fr230,fr335,fr91],[12,301636848,661702968,9360459973,8300501460,1200,66054171,3070649361,1171295739,6434642039,19422584514,4109836758,19809302428,3771262311,97263504,244779993,530098356]⟩,⟨[fr388,fr1,fr83,fr114,fr36,fr93,fr13,fr38,fr171,fr206,fr143,fr118,fr230,fr33,fr373,fr210,fr91],[12,301636848,661702968,7018391804,6025328776,2769502428,1200,4516168254,3818000564,5418322184,14338702684,2745524859,97263504,3537048282,5033332172,155417082,530098356]⟩,⟨[fr388,fr1,fr83,fr114,fr3,fr93,fr13,fr38,fr205,fr171,fr143,fr118,fr230,fr33,fr223,fr50,fr91],[12,301636848,661702968,16521741430,1361675814,1407826614,1200,4516168254,6779997998,17377996560,14338702684,2745524859,97263504,3537048282,155417082,23789633772,530098356]⟩,⟨[fr388,fr1,fr83,fr36,fr26,fr13,fr38,fr86,fr205,fr171,fr143,fr118,fr230,fr33,fr228,fr229,fr91],[4,100545616,220567656,276853912,2635756152,400,1505389418,4534861804,4110760044,10875672116,7542537908,1433231893,32421168,1179016094,1974664956,103611388,176699452]⟩,⟨[fr388,fr1,fr83,fr114,fr36,fr13,fr38,fr86,fr205,fr171,fr143,fr118,fr230,fr33,fr228,fr229,fr91],[4,100545616,220567656,2635756152,276853912,400,1505389418,7170617956,4110760044,10875672116,7542537908,1433231893,32421168,1179016094,1974664956,103611388,176699452]⟩,⟨[fr388,fr1,fr83,fr114,fr3,fr13,fr111,fr29,fr94,fr205,fr171,fr206,fr143,fr97,fr233,fr335,fr91],[12,301636848,661702968,9360459973,8300501460,1200,66054171,3070649361,1171295739,6434642039,19422584514,4109836758,19809302428,97263504,3771262311,244779993,530098356]⟩]
private theorem frk33:FQ.allOk 17 frc33=true:=by decide +kernel
@[reducible] private noncomputable def frc34:List FQ.C:=[⟨[fr388,fr1,fr83,fr114,fr36,fr93,fr13,fr38,fr171,fr206,fr143,fr97,fr233,fr33,fr373,fr210,fr91],[12,301636848,661702968,7018391804,6025328776,2769502428,1200,4516168254,3818000564,5418322184,14338702684,97263504,2745524859,3537048282,5033332172,155417082,530098356]⟩,⟨[fr388,fr1,fr83,fr114,fr3,fr93,fr13,fr38,fr205,fr171,fr143,fr97,fr233,fr33,fr223,fr50,fr91],[12,301636848,661702968,16521741430,1361675814,1407826614,1200,4516168254,6779997998,17377996560,14338702684,97263504,2745524859,3537048282,155417082,23789633772,530098356]⟩,⟨[fr388,fr1,fr83,fr114,fr36,fr13,fr38,fr86,fr205,fr171,fr143,fr97,fr233,fr33,fr228,fr229,fr91],[4,100545616,220567656,2635756152,276853912,400,1505389418,7170617956,4110760044,10875672116,7542537908,32421168,1433231893,1179016094,1974664956,103611388,176699452]⟩,⟨[fr388,fr83,fr114,fr3,fr36,fr4,fr5,fr13,fr7,fr38,fr94,fr267,fr171,fr234,fr101,fr34,fr196,fr375],[60,3308514840,62065460516,11287860272,8936819432,48498100012,1778459564,6000,1554170820,4895599860,11790160940,23359820224,(-35149981164),(-38294638788),(-1508184240),486317520,2650491780,6612369699]⟩,⟨[fr388,fr114,fr3,fr36,fr4,fr5,fr13,fr7,fr38,fr94,fr267,fr171,fr234,fr101,fr34,fr196,fr376,fr14],[60,62065460516,11287860272,8936819432,48498100012,1778459564,6000,1554170820,4895599860,11790160940,23359820224,(-35149981164),(-38294638788),(-1508184240),486317520,2650491780,6612369699,3308514840]⟩,⟨[fr388,fr83,fr114,fr3,fr93,fr13,fr111,fr94,fr205,fr171,fr234,fr101,fr34,fr196,fr377,fr50,fr335],[12,661702968,7305541594,6245583081,1031368592,1200,66054171,2194845526,8489560418,23532421272,19507665580,(-301636848),97263504,530098356,3771262311,18486446606,244779993]⟩,⟨[fr388,fr83,fr114,fr13,fr38,fr171,fr234,fr101,fr34,fr196,fr377,fr50,fr33,fr212,fr210,fr420,fr187],[4,220567656,3720353760,400,1505389418,2637304290,7408296816,(-100545616),32421168,176699452,915174953,6893764044,1179016094,2119247350,51805694,4093912306,5161662176]⟩,⟨[fr388,fr83,fr114,fr13,fr38,fr171,fr234,fr101,fr34,fr196,fr377,fr50,fr33,fr373,fr210,fr421,fr422],[82,4521636948,106599225994,8200,30860483069,38471976332,120684561502,(-2061185128),664633944,3622338766,5270335675,136247834060,24169829927,5074328842,3339764749,145072924326,4555496044]⟩,⟨[fr388,fr83,fr114,fr3,fr93,fr13,fr38,fr171,fr234,fr101,fr34,fr196,fr50,fr33,fr373,fr421,fr423],[6,330851484,3340045582,5803769494,3558704750,600,2258084127,(-957463504),1285605346,(-150818424),48631752,265049178,7739404820,1768524141,2601241246,2382708078,155417082]⟩,⟨[fr388,fr83,fr114,fr13,fr38,fr171,fr234,fr101,fr34,fr196,fr377,fr50,fr33,fr421,fr191,fr373,fr437],[8,441135312,1066713080,800,3010778836,1642280012,7551936496,(-201091232),64842336,353398904,1153059633,8625865912,2358032188,2709161092,4555496044,5161662176,103611388]⟩,⟨[fr388,fr83,fr114,fr3,fr13,fr38,fr205,fr171,fr234,fr101,fr34,fr196,fr50,fr33,fr421,fr191,fr438],[2,110283828,3363740207,2057295875,200,752694709,519883031,1065982854,1119277702,(-50272808),16210584,88349726,3964938962,589508047,1830349906,234637769,25902847]⟩,⟨[fr388,fr83,fr114,fr3,fr13,fr38,fr205,fr171,fr234,fr101,fr34,fr196,fr50,fr33,fr421,fr443,fr444],[2,110283828,2163070914,1615435330,200,752694709,684438444,2053315332,2435721006,(-50272808),16210584,88349726,3446882022,589508047,794236026,51805694,1505389418]⟩,⟨[fr388,fr83,fr36,fr26,fr13,fr38,fr86,fr205,fr171,fr234,fr101,fr34,fr196,fr377,fr33,fr228,fr229],[4,220567656,276853912,2635756152,400,1505389418,4534861804,4110760044,10875672116,7441992292,(-100545616),32421168,176699452,1433231893,1179016094,1974664956,103611388]⟩,⟨[fr388,fr83,fr114,fr3,fr13,fr8,fr171,fr206,fr234,fr101,fr34,fr196,fr377,fr54,fr204,fr56,fr210],[12,661702968,17085056148,5033332172,1200,979119972,3818000564,10451654356,14037065836,(-301636848),97263504,530098356,2745524859,(-21125325292),2263829744,9032336508,155417082]⟩,⟨[fr388,fr83,fr114,fr3,fr36,fr4,fr5,fr13,fr7,fr38,fr94,fr267,fr171,fr102,fr103,fr34,fr196,fr311],[60,3308514840,62065460516,11287860272,8936819432,48498100012,1778459564,6000,1554170820,4895599860,11790160940,23359820224,(-35149981164),(-37791910708),502728080,486317520,2650491780,6612369699]⟩,⟨[fr388,fr114,fr3,fr4,fr5,fr13,fr7,fr38,fr94,fr205,fr267,fr171,fr102,fr103,fr34,fr196,fr312,fr14],[36,36792435338,8113239078,27088075635,396814281,3600,932502492,2937359916,7074096564,1117102429,13345630677,(-17068419954),(-19100418652),301636848,291790512,1590295068,3297160362,1985108904]⟩,⟨[fr388,fr83,fr114,fr26,fr13,fr111,fr38,fr29,fr94,fr205,fr171,fr206,fr102,fr103,fr34,fr196,fr313],[12,661702968,13628064484,1221166968,1200,310834164,979119972,697103328,2125664412,3146157500,7623642252,4159339356,9164264828,100545616,97263504,530098356,1813022367]⟩,⟨[fr388,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr38,fr94,fr205,fr267,fr171,fr206,fr104,fr105,fr34,fr196],[12,661702968,13729549718,7100626842,4633144729,132271427,1200,310834164,979119972,2358032188,1105069779,2250436651,(-1293259502),2198106908,304096564,301636848,97263504,530098356]⟩,⟨[fr446,fr83,fr114,fr26,fr84,fr13,fr8,fr111,fr94,fr75,fr85,fr16,fr322,fr87,fr88,fr89,fr323],[2,109244156,4807807374,3412302877,524622017,200,51989886,34579145,34579145,1523789411,57576506,5067438594,5742183,54912392,3070650251,33377042,1994877161]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr26,fr13,fr111,fr28,fr94,fr75,fr322,fr87,fr89,fr324,fr143,fr325],[8,230306024,436976624,7390542523,11563407581,13675206451,800,112321637,2124483011,112321637,8401605256,31633713,219649568,133508168,3887173272,4525753656,17329962]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr26,fr84,fr13,fr8,fr111,fr94,fr75,fr87,fr89,fr324,fr143,fr326],[1,28788253,54622078,722152895,1773625720,1697538164,253697734,100,94901139,25902847,25902847,701601784,27456196,16688521,675698937,565719207,5742183]⟩,⟨[fr446,fr83,fr114,fr3,fr26,fr13,fr8,fr111,fr28,fr94,fr75,fr322,fr87,fr88,fr89,fr234,fr101],[2,109244156,2812930213,1994877161,3412302877,200,51989886,34579145,524622017,34579145,2048411428,5742183,54912392,1075773090,33377042,(-1077684272),(-57576506)]⟩,⟨[fr446,fr83,fr114,fr3,fr26,fr13,fr8,fr111,fr28,fr94,fr75,fr322,fr87,fr88,fr89,fr102,fr103],[6,327732468,8438790639,5984631483,10236908631,600,155969658,103737435,1573866051,103737435,6145234284,17226549,164737176,3227319270,100131126,(-3175476310),57576506]⟩,⟨[fr446,fr83,fr114,fr3,fr26,fr84,fr13,fr8,fr111,fr94,fr75,fr322,fr87,fr88,fr89,fr104,fr105],[2,109244156,2812930213,1994877161,3412302877,524622017,200,51989886,34579145,34579145,1523789411,5742183,54912392,1075773090,33377042,1020107766,57576506]⟩,⟨[fr446,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr87,fr96,fr89],[15,819331170,21356320185,8901460668,2863828856,5050637362,6204723099,6204723099,1500,388542705,1423517085,3896551625,431823795,9840413664,210941022,411842940,8947188987,250327815]⟩,⟨[fr446,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr87,fr96,fr91],[15,819331170,21356320185,8901460668,2863828856,5050637362,6204723099,6204723099,1500,388542705,1423517085,3896551625,431823795,9840413664,461268837,411842940,8947188987,250327815]⟩,⟨[fr446,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr31,fr97,fr96,fr91],[15,819331170,21356320185,8901460668,2863828856,5050637362,6204723099,6204723099,1500,388542705,1423517085,3896551625,431823795,9840413664,1696797657,411842940,8947188987,250327815]⟩,⟨[fr446,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr100,fr101,fr91],[15,819331170,21356320185,8901460668,2863828856,5050637362,6204723099,6204723099,1500,388542705,1423517085,3896551625,1696797657,411842940,8947188987,9840413664,(-431823795),250327815]⟩,⟨[fr446,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr102,fr103,fr91],[15,819331170,21356320185,8901460668,2863828856,5050637362,6204723099,6204723099,1500,388542705,1423517085,3896551625,1696797657,411842940,8947188987,(-9696472399),143941265,250327815]⟩,⟨[fr446,fr83,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr104,fr105,fr91],[15,819331170,21356320185,8901460668,2863828856,5050637362,6204723099,6204723099,1500,388542705,1423517085,3896551625,1696797657,411842940,8947188987,9408589869,431823795,250327815]⟩,⟨[fr446,fr83,fr114,fr3,fr26,fr13,fr111,fr38,fr29,fr94,fr85,fr107,fr108,fr112,fr110,fr72,fr91],[2,109244156,2518167698,4434251464,2371477316,200,51805694,189802278,1023599012,51805694,57576506,1073861908,277535966,1910599036,54912392,455757083,33377042]⟩,⟨[fr446,fr83,fr114,fr3,fr26,fr13,fr111,fr38,fr29,fr94,fr85,fr107,fr108,fr112,fr115,fr116,fr91],[2,109244156,2518167698,4434251464,2371477316,200,51805694,189802278,1023599012,51805694,57576506,1073861908,277535966,1910599036,291019907,54912392,33377042]⟩]
private theorem frk34:FQ.allOk 17 frc34=true:=by decide +kernel
@[reducible] private noncomputable def frc35:List FQ.C:=[⟨[fr446,fr83,fr114,fr3,fr26,fr13,fr111,fr38,fr29,fr94,fr85,fr107,fr108,fr112,fr118,fr97,fr91],[2,109244156,2518167698,4434251464,2371477316,200,51805694,189802278,1023599012,51805694,57576506,1073861908,277535966,1910599036,291019907,54912392,33377042]⟩,⟨[fr446,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr16,fr119,fr14,fr128,fr120,fr129,fr123],[6,172729518,8542528074,1174667204,1124451114,1124451114,600,155417082,569406834,509061284,5184923234,8535270074,164479594,327732468,2982396329,164737176,2982396329,100131126]⟩,⟨[fr446,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr16,fr119,fr14,fr120,fr129,fr128,fr123],[6,172729518,8542528074,1174667204,1124451114,1124451114,600,155417082,569406834,509061284,5184923234,8535270074,164479594,327732468,164737176,2982396329,2982396329,100131126]⟩,⟨[fr446,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr16,fr119,fr138,fr124,fr136,fr129,fr125],[6,172729518,8542528074,1174667204,1124451114,1124451114,600,155417082,569406834,509061284,5184923234,8535270074,164479594,2982396329,327732468,164737176,2982396329,100131126]⟩,⟨[fr446,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr16,fr119,fr124,fr136,fr129,fr138,fr125],[6,172729518,8542528074,1174667204,1124451114,1124451114,600,155417082,569406834,509061284,5184923234,8535270074,164479594,327732468,164737176,2982396329,2982396329,100131126]⟩,⟨[fr446,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr119,fr143,fr124,fr139,fr129,fr144,fr125],[6,172729518,8542528074,1174667204,1124451114,1124451114,600,155417082,569406834,509061284,5184923234,164479594,3394315242,327732468,164737176,2982396329,2982396329,100131126]⟩,⟨[fr446,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr119,fr143,fr126,fr139,fr129,fr127,fr54,fr56,fr144],[6,172729518,8542528074,1174667204,1124451114,1124451114,600,155417082,569406834,164479594,3394315242,327732468,164737176,2982396329,100131126,5184923234,4675861950,2982396329]⟩,⟨[fr446,fr1,fr114,fr36,fr4,fr5,fr13,fr7,fr38,fr94,fr16,fr267,fr170,fr171,fr64,fr14,fr172,fr91],[21,604553313,20918977623,7323643518,18827207741,867466469,2100,543959787,1992923919,4126556329,14332750583,8979870636,2901811916,(-13106426965),2955879103,1147063638,576580116,350458941]⟩,⟨[fr446,fr1,fr83,fr114,fr13,fr7,fr8,fr28,fr94,fr171,fr143,fr66,fr185,fr123,fr187,fr395,fr200],[2,57576506,109244156,2847509358,200,51805694,189802278,8782025416,3446882022,1288930708,3709299830,54912392,(-187408519),33377042,3668750662,4136482066,4735812730]⟩,⟨[fr446,fr1,fr83,fr2,fr3,fr13,fr7,fr8,fr171,fr143,fr185,fr66,fr123,fr56,fr50,fr190,fr188],[2,57576506,109244156,1288972708,3668750662,200,51805694,189802278,1288930708,3709299830,(-187408519),54912392,33377042,1558620650,3446882022,1288930708,4136482066]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr13,fr7,fr8,fr171,fr143,fr185,fr66,fr123,fr56,fr54,fr204,fr405],[2,57576506,109244156,2847509358,3668750662,200,51805694,189802278,1288930708,3709299830,(-187408519),54912392,33377042,1558620650,3446882022,1288930708,4136482066]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr179,fr29,fr16,fr171,fr185,fr66,fr123,fr189,fr194],[5,143941265,273110390,7118773395,2967153556,2068241033,2068241033,500,129514235,3552310702,344240923,3136196623,(-2982396329),565599219,137280980,83442605,474505695,2982396329]⟩,⟨[fr446,fr1,fr114,fr3,fr36,fr4,fr5,fr13,fr7,fr38,fr94,fr16,fr267,fr171,fr195,fr14,fr34,fr196],[15,431823795,15356671433,2901811916,1914817466,12204371851,205074347,1500,388542705,1423517085,2947540235,9408589869,5999648752,(-8947188987),1696797657,819331170,411842940,250327815]⟩,⟨[fr446,fr1,fr83,fr114,fr36,fr93,fr4,fr13,fr7,fr8,fr16,fr267,fr171,fr197,fr17,fr125,fr56,fr406],[8,230306024,436976624,9519111816,887474560,2181778492,7337501324,800,207222776,759209112,7175304652,3668750662,(-5850529154),1084741255,219649568,133508168,6234482600,1797825046]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr4,fr13,fr7,fr8,fr94,fr16,fr267,fr171,fr197,fr17,fr125,fr56,fr407],[12,345459036,655464936,11209414672,3069253052,9471625460,1200,310834164,1138813668,1738041212,6159077400,4735812730,(-6473853942),1243455251,329474352,200262252,4137600264,1139828746]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr4,fr5,fr13,fr7,fr179,fr29,fr16,fr171,fr197,fr17,fr125,fr189,fr194],[5,143941265,273110390,7118773395,2967153556,2068241033,2068241033,500,129514235,3552310702,344240923,3136196623,(-2982396329),565599219,137280980,83442605,474505695,2982396329]⟩,⟨[fr446,fr1,fr114,fr3,fr13,fr111,fr29,fr94,fr205,fr171,fr206,fr143,fr207,fr14,fr116,fr335,fr209],[60,1727295180,43648349369,50125966884,6000,130653735,15073782837,5816555271,34528692211,105017760522,20629030638,105863904620,(-20118733890),3277324680,1647371760,1423517085,1001311260]⟩,⟨[fr446,fr1,fr36,fr26,fr13,fr38,fr171,fr143,fr207,fr14,fr116,fr33,fr212,fr373,fr210,fr209,fr408],[30,863647590,322372837104,323569903814,3000,11689654875,174898430610,366768437430,(-68903707905),1638662340,823685880,8842620705,58299686870,50506163620,6609258012,500655630,12441430614]⟩]
private theorem frk35:FQ.allOk 17 frc35=true:=by decide +kernel
@[reducible] private noncomputable def frc36:List FQ.C:=[⟨[fr446,fr1,fr93,fr13,fr38,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr373,fr210,fr209,fr50,fr23],[18,518188554,10638766796,1800,7013792925,1802663818,9012941090,20998172634,(-4017932901),983197404,494211528,5305572423,11912460202,233125623,300393378,19109477996,6005432066]⟩,⟨[fr446,fr1,fr114,fr93,fr13,fr38,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr209,fr374,fr50,fr187],[6,172729518,6474287041,2337930975,600,2337930975,2068241033,3866792124,2854935358,(-562225557),327732468,164737176,1768524141,100131126,155417082,10340646066,4801528887]⟩,⟨[fr446,fr1,fr114,fr3,fr13,fr8,fr171,fr206,fr143,fr207,fr14,fr116,fr210,fr209,fr54,fr204,fr56],[6,172729518,8542528074,2569897318,600,569406834,1802537818,5172595946,6999390878,(-1339310967),327732468,164737176,77708541,100131126,(-10349737718),1025452408,4675861950]⟩,⟨[fr446,fr1,fr114,fr3,fr13,fr38,fr205,fr231,fr143,fr207,fr14,fr116,fr33,fr223,fr50,fr209,fr213],[30,863647590,23533690918,7722224550,3000,11689654875,1295142350,8529304584,45908225146,(-6696554835),1638662340,823685880,8842620705,388542705,59474084430,500655630,16366906134]⟩,⟨[fr446,fr1,fr114,fr36,fr13,fr38,fr86,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr228,fr229,fr209],[2,57576506,1300134332,191658188,200,779310325,3638540210,2073123766,5437836058,3714615466,(-705465459),109244156,54912392,589508047,1040563710,51805694,33377042]⟩,⟨[fr446,fr1,fr36,fr26,fr13,fr38,fr86,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr228,fr229,fr209],[2,57576506,191658188,1300134332,200,779310325,2338405878,2073123766,5437836058,3714615466,(-705465459),109244156,54912392,589508047,1040563710,51805694,33377042]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr13,fr111,fr29,fr94,fr205,fr171,fr206,fr143,fr118,fr230,fr335,fr91],[60,1727295180,3277324680,43648349369,50125966884,6000,130653735,15073782837,5816555271,34528692211,105017760522,20629030638,105863904620,20118733890,1647371760,1423517085,1001311260]⟩,⟨[fr446,fr1,fr83,fr114,fr36,fr93,fr13,fr38,fr171,fr206,fr143,fr118,fr230,fr33,fr373,fr210,fr91],[6,172729518,327732468,3402733438,2640045764,1544444910,600,2337930975,1802537818,2602698628,6999390878,1339310967,164737176,1768524141,2569897318,77708541,100131126]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr93,fr13,fr38,fr205,fr171,fr143,fr118,fr230,fr33,fr223,fr50,fr91],[6,172729518,327732468,8287486331,760684755,783760155,600,2337930975,3363383383,8529304584,6999390878,1339310967,164737176,1768524141,77708541,11894816886,100131126]⟩,⟨[fr446,fr1,fr83,fr36,fr26,fr13,fr38,fr86,fr205,fr171,fr143,fr118,fr230,fr33,fr228,fr229,fr91],[2,57576506,109244156,191658188,1300134332,200,779310325,2338405878,2073123766,5437836058,3714615466,705465459,54912392,589508047,1040563710,51805694,33377042]⟩,⟨[fr446,fr1,fr83,fr114,fr36,fr13,fr38,fr86,fr205,fr171,fr143,fr118,fr230,fr33,fr228,fr229,fr91],[2,57576506,109244156,1300134332,191658188,200,779310325,3638540210,2073123766,5437836058,3714615466,705465459,54912392,589508047,1040563710,51805694,33377042]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr13,fr111,fr29,fr94,fr205,fr171,fr206,fr143,fr97,fr233,fr335,fr91],[60,1727295180,3277324680,43648349369,50125966884,6000,130653735,15073782837,5816555271,34528692211,105017760522,20629030638,105863904620,1647371760,20118733890,1423517085,1001311260]⟩,⟨[fr446,fr1,fr83,fr114,fr36,fr93,fr13,fr38,fr171,fr206,fr143,fr97,fr233,fr33,fr373,fr210,fr91],[6,172729518,327732468,3402733438,2640045764,1544444910,600,2337930975,1802537818,2602698628,6999390878,164737176,1339310967,1768524141,2569897318,77708541,100131126]⟩,⟨[fr446,fr1,fr83,fr114,fr3,fr93,fr13,fr38,fr205,fr171,fr143,fr97,fr233,fr33,fr223,fr50,fr91],[6,172729518,327732468,8287486331,760684755,783760155,600,2337930975,3363383383,8529304584,6999390878,164737176,1339310967,1768524141,77708541,11894816886,100131126]⟩,⟨[fr446,fr1,fr83,fr114,fr36,fr13,fr38,fr86,fr205,fr171,fr143,fr97,fr233,fr33,fr228,fr229,fr91],[2,57576506,109244156,1300134332,191658188,200,779310325,3638540210,2073123766,5437836058,3714615466,54912392,705465459,589508047,1040563710,51805694,33377042]⟩,⟨[fr446,fr83,fr114,fr3,fr36,fr4,fr5,fr13,fr7,fr38,fr94,fr267,fr171,fr234,fr101,fr34,fr196,fr375],[15,819331170,15356671433,2901811916,1914817466,12204371851,205074347,1500,388542705,1423517085,2947540235,5999648752,(-8947188987),(-9840413664),(-431823795),411842940,250327815,1696797657]⟩,⟨[fr446,fr114,fr3,fr36,fr4,fr5,fr13,fr7,fr38,fr94,fr267,fr171,fr234,fr101,fr34,fr196,fr376,fr14],[15,15356671433,2901811916,1914817466,12204371851,205074347,1500,388542705,1423517085,2947540235,5999648752,(-8947188987),(-9840413664),(-431823795),411842940,250327815,1696797657,819331170]⟩,⟨[fr446,fr83,fr114,fr3,fr93,fr13,fr111,fr94,fr205,fr171,fr234,fr101,fr34,fr196,fr377,fr50,fr335],[12,655464936,6666766810,7962290313,1057984208,1200,26130747,2168229910,8968641506,25129358232,20827321888,(-345459036),329474352,200262252,4023746778,18513062222,284703417]⟩,⟨[fr446,fr83,fr114,fr13,fr38,fr171,fr234,fr101,fr34,fr196,fr377,fr50,fr33,fr212,fr210,fr420,fr187],[2,109244156,1806945648,200,779310325,1292036529,3657934966,(-57576506),54912392,33377042,446436989,3446882022,589508047,1033008059,25902847,2073571769,2580831088]⟩,⟨[fr446,fr83,fr114,fr13,fr38,fr171,fr234,fr101,fr34,fr196,fr377,fr50,fr33,fr373,fr210,fr421,fr422],[164,8958020792,217669875476,16400,63903446650,75772865560,239602407576,(-4721273492),4502816144,2736917444,9865871919,274731379864,48339659854,7912945940,6785991962,293446185036,9323917016]⟩,⟨[fr446,fr83,fr114,fr3,fr93,fr13,fr38,fr171,fr234,fr101,fr34,fr196,fr50,fr33,fr373,fr421,fr423],[6,327732468,3268100246,5731824158,3656537932,600,2337930975,(-1019324018),1182937688,(-172729518),164737176,100131126,7703432152,1768524141,2637213914,2248902228,155417082]⟩,⟨[fr446,fr83,fr114,fr13,fr38,fr171,fr234,fr101,fr34,fr196,fr377,fr50,fr33,fr421,fr191,fr373,fr437],[8,436976624,1066713080,800,3117241300,1535817548,7367082728,(-230306024),219649568,133508168,1135073299,8625865912,2358032188,2602698628,4661958508,5161662176,103611388]⟩,⟨[fr446,fr83,fr114,fr3,fr13,fr38,fr205,fr171,fr234,fr101,fr34,fr196,fr50,fr33,fr421,fr191,fr438],[6,327732468,10073234287,6117928623,600,2337930975,1577635427,3172060716,3255165448,(-172729518),164737176,100131126,11894816886,1768524141,5357243868,783760155,77708541]⟩,⟨[fr446,fr83,fr114,fr3,fr13,fr38,fr205,fr171,fr234,fr101,fr34,fr196,fr50,fr33,fr421,fr443,fr444],[6,327732468,6444610792,4712500140,600,2337930975,2097917282,6293751846,7417420288,(-172729518),164737176,100131126,10340646066,1768524141,2248902228,155417082,4675861950]⟩,⟨[fr446,fr83,fr36,fr26,fr13,fr38,fr86,fr205,fr171,fr234,fr101,fr34,fr196,fr377,fr33,fr228,fr229],[2,109244156,191658188,1300134332,200,779310325,2338405878,2073123766,5437836058,3657038960,(-57576506),54912392,33377042,705465459,589508047,1040563710,51805694]⟩,⟨[fr446,fr83,fr114,fr3,fr13,fr8,fr171,fr206,fr234,fr101,fr34,fr196,fr377,fr54,fr204,fr56,fr210],[6,327732468,8542528074,2569897318,600,569406834,1802537818,5172595946,6826661360,(-172729518),164737176,100131126,1339310967,(-10349737718),1025452408,4675861950,77708541]⟩,⟨[fr446,fr83,fr114,fr3,fr36,fr4,fr5,fr13,fr7,fr38,fr94,fr267,fr171,fr102,fr103,fr34,fr196,fr311],[15,819331170,15356671433,2901811916,1914817466,12204371851,205074347,1500,388542705,1423517085,2947540235,5999648752,(-8947188987),(-9696472399),143941265,411842940,250327815,1696797657]⟩,⟨[fr446,fr114,fr3,fr36,fr4,fr13,fr7,fr38,fr94,fr205,fr267,fr171,fr102,fr103,fr34,fr196,fr312,fr14],[9,9131973121,1987176366,164533614,6953489286,900,233125623,854110251,1768524141,205074347,3476744643,(-4630045743),(-5161645529),86364759,247105764,150196689,895033986,491598702]⟩,⟨[fr446,fr83,fr114,fr26,fr13,fr111,fr38,fr29,fr94,fr205,fr171,fr206,fr102,fr103,fr34,fr196,fr313],[6,327732468,6867263474,504121020,600,155417082,569406834,188857968,1116063438,1519847518,3598896198,2132900910,4397564554,57576506,164737176,100131126,873059721]⟩,⟨[fr446,fr83,fr114,fr3,fr4,fr13,fr7,fr8,fr38,fr94,fr205,fr267,fr171,fr206,fr104,fr105,fr34,fr196],[1,54622078,1144649663,615978612,374817038,100,25902847,3917467,90983672,199114327,91696497,187408519,(-111433355),193673152,23933491,28788253,27456196,16688521]⟩,⟨[fr451,fr83,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr86,fr95,fr87,fr96,fr89],[30,1669740060,25326424548,15246378986,10081245562,13659444564,12663452274,3000,780611220,1157768700,7499038850,1170755580,19488026814,9032416500,1229208057,297122670,17580284412,1248402210]⟩,⟨[fr451,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr95,fr87,fr96,fr91],[30,1669740060,9032416500,16294008048,6213962486,10081245562,13659444564,12663452274,3000,780611220,1157768700,7499038850,1170755580,19488026814,2477610267,297122670,17580284412,1248402210]⟩]
private theorem frk36:FQ.allOk 17 frc36=true:=by decide +kernel
@[reducible] private noncomputable def frc37:List FQ.C:=[⟨[fr451,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr16,fr31,fr97,fr96,fr91],[30,1669740060,9032416500,16294008048,6213962486,10081245562,13659444564,12663452274,3000,780611220,1157768700,7499038850,1170755580,19488026814,3368978277,297122670,17580284412,1248402210]⟩,⟨[fr451,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr100,fr101,fr91],[30,1669740060,9032416500,16294008048,6213962486,10081245562,13659444564,12663452274,3000,780611220,1157768700,7499038850,3368978277,297122670,17580284412,19488026814,(-1170755580),1248402210]⟩,⟨[fr451,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr102,fr103,fr91],[30,1669740060,9032416500,16294008048,6213962486,10081245562,13659444564,12663452274,3000,780611220,1157768700,7499038850,3368978277,297122670,17580284412,(-19097774954),390251860,1248402210]⟩,⟨[fr451,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr31,fr97,fr96,fr104,fr105,fr91],[30,1669740060,9032416500,16294008048,6213962486,10081245562,13659444564,12663452274,3000,780611220,1157768700,7499038850,3368978277,297122670,17580284412,18317271234,1170755580,1248402210]⟩,⟨[fr451,fr83,fr3,fr26,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr86,fr107,fr108,fr112,fr110,fr72,fr91],[1,55658002,2036280280,582927799,33199743,100,38592290,26020374,671842763,26020374,39025186,450505246,522418067,123404322,992580235,9904089,180511277,41613407]⟩,⟨[fr451,fr83,fr3,fr26,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr86,fr107,fr108,fr112,fr115,fr116,fr91],[1,55658002,2036280280,582927799,33199743,100,38592290,26020374,671842763,26020374,39025186,450505246,522418067,123404322,992580235,150799010,9904089,41613407]⟩,⟨[fr451,fr83,fr3,fr26,fr4,fr13,fr8,fr111,fr29,fr94,fr85,fr86,fr107,fr108,fr112,fr118,fr97,fr91],[1,55658002,2036280280,582927799,33199743,100,38592290,26020374,671842763,26020374,39025186,450505246,522418067,123404322,992580235,150799010,9904089,41613407]⟩,⟨[fr451,fr1,fr3,fr4,fr5,fr13,fr7,fr179,fr38,fr29,fr16,fr86,fr119,fr14,fr128,fr120,fr129,fr123],[3,117075558,1360623494,692148801,592549572,300,78061122,448854007,115776870,1569303908,4175765045,903241650,87786175,166974006,1465023701,29712267,1465023701,124840221]⟩,⟨[fr451,fr1,fr3,fr4,fr5,fr13,fr7,fr179,fr38,fr29,fr16,fr86,fr119,fr14,fr120,fr129,fr128,fr123],[3,117075558,1360623494,692148801,592549572,300,78061122,448854007,115776870,1569303908,4175765045,903241650,87786175,166974006,29712267,1465023701,1465023701,124840221]⟩,⟨[fr451,fr1,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr16,fr86,fr119,fr14,fr120,fr129,fr128,fr123],[3,117075558,448854007,911769487,692148801,592549572,300,78061122,115776870,2018157915,4175765045,454387643,87786175,166974006,29712267,1465023701,1465023701,124840221]⟩,⟨[fr451,fr1,fr3,fr4,fr5,fr13,fr7,fr179,fr38,fr29,fr16,fr86,fr119,fr138,fr124,fr136,fr129,fr125],[3,117075558,1360623494,692148801,592549572,300,78061122,448854007,115776870,1569303908,4175765045,903241650,87786175,1465023701,166974006,29712267,1465023701,124840221]⟩,⟨[fr451,fr1,fr3,fr4,fr5,fr13,fr7,fr179,fr38,fr29,fr16,fr86,fr119,fr124,fr136,fr129,fr138,fr125],[3,117075558,1360623494,692148801,592549572,300,78061122,448854007,115776870,1569303908,4175765045,903241650,87786175,166974006,29712267,1465023701,1465023701,124840221]⟩,⟨[fr451,fr1,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr16,fr86,fr119,fr124,fr136,fr129,fr138,fr125],[3,117075558,448854007,911769487,692148801,592549572,300,78061122,115776870,2018157915,4175765045,454387643,87786175,166974006,29712267,1465023701,1465023701,124840221]⟩,⟨[fr451,fr1,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr86,fr119,fr143,fr124,fr139,fr129,fr144,fr125],[3,117075558,448854007,911769487,692148801,592549572,300,78061122,115776870,2018157915,454387643,87786175,1684329759,166974006,29712267,1465023701,1465023701,124840221]⟩]
private theorem frk37:FQ.allOk 17 frc37=true:=by decide +kernel
@[reducible] private noncomputable def frc38:List FQ.C:=[⟨[fr451,fr1,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr86,fr267,fr170,fr171,fr64,fr14,fr172,fr91],[6,234151116,12663452274,7280780480,1360655494,600,156122244,231553740,1499807770,5351882550,4666946564,2860463264,4221070758,(-4360271034),1518009807,333948012,59424534,249680442]⟩,⟨[fr451,fr1,fr83,fr26,fr93,fr4,fr13,fr7,fr38,fr94,fr16,fr86,fr171,fr185,fr66,fr123,fr186,fr187],[24,936604464,1335792048,28943420728,3617092180,796793832,2400,624488976,926214960,5381754440,4523055168,7225933200,(-8998846620),3961527849,237698136,998721768,25326904548,79596845824]⟩,⟨[fr451,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr86,fr171,fr143,fr185,fr66,fr123,fr188,fr56,fr190],[1,39025186,55658002,680359747,3540775011,33199743,100,26020374,38592290,1731296182,680335747,1922114747,(-98758262),9904089,41613407,2110575379,749903885,680335747]⟩,⟨[fr451,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr185,fr66,fr123,fr56,fr191],[10,390251860,556580020,2582446712,5859694804,4553148188,4221150758,1000,260203740,385922900,6105757078,428358788,(-5860094804),1122992759,99040890,416134070,7499038850,5860094804]⟩,⟨[fr451,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr179,fr29,fr16,fr171,fr185,fr66,fr123,fr189,fr194],[10,390251860,556580020,3010805500,5431336016,4553148188,4221150758,1000,260203740,7070680062,428358788,6105757078,(-5860094804),1122992759,99040890,416134070,385922900,5860094804]⟩,⟨[fr451,fr1,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr267,fr171,fr195,fr14,fr34,fr196],[30,1170755580,19113662062,6212762486,6213962486,23740690126,2582206712,3000,780611220,1157768700,7499038850,18317271234,10081245562,(-17580284412),3368978277,1669740060,297122670,1248402210]⟩,⟨[fr451,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr16,fr86,fr171,fr197,fr17,fr125,fr198],[2,78050372,111316004,5628174344,1473439072,1407039586,200,52040748,77184580,7081534022,2860447264,4598008022,602161100,(-2860447264),506003269,19808178,83226814,2814047172]⟩,⟨[fr451,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr171,fr143,fr197,fr17,fr125,fr199,fr56,fr50,fr200],[1,39025186,55658002,301080550,1809478829,33199743,100,26020374,38592290,680335747,1922114747,(-98758262),9904089,41613407,2110575379,749903885,1731296182,680335747]⟩,⟨[fr451,fr1,fr83,fr36,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr17,fr125,fr199,fr56,fr201,fr202],[1,39025186,55658002,1383863540,736719536,703519793,100,26020374,38592290,274990935,301080550,(-418217094),9904089,41613407,616989490,749903885,418217094,1012006538]⟩,⟨[fr451,fr1,fr83,fr2,fr3,fr4,fr13,fr7,fr8,fr16,fr171,fr197,fr17,fr125,fr56,fr50,fr201,fr203],[8,312201488,445264016,2408644400,14475830632,265597944,800,208162992,308738320,1507685056,(-2999615540),1320509283,79232712,332907256,5999231080,13850369456,2999615540,8442301516]⟩,⟨[fr451,fr1,fr83,fr3,fr4,fr5,fr13,fr7,fr8,fr16,fr86,fr171,fr197,fr17,fr125,fr56,fr54,fr204],[10,390251860,556580020,8442141516,4553148188,4221150758,1000,260203740,385922900,6105757078,3010805500,(-5860094804),1122992759,99040890,416134070,7499038850,(-2582446712),(-5860094804)]⟩,⟨[fr451,fr1,fr83,fr2,fr3,fr4,fr5,fr13,fr7,fr179,fr29,fr16,fr171,fr197,fr17,fr125,fr189,fr194],[10,390251860,556580020,3010805500,5431336016,4553148188,4221150758,1000,260203740,7070680062,428358788,6105757078,(-5860094804),1122992759,99040890,416134070,385922900,5860094804]⟩,⟨[fr451,fr1,fr114,fr36,fr93,fr4,fr13,fr111,fr94,fr205,fr206,fr143,fr207,fr14,fr116,fr335,fr209,fr211],[2,78050372,2228273369,8618524796,312324383,66399486,200,32744603,435615440,206238165,2911375430,297933846,(-455967180),111316004,19808178,19296145,83226814,3165897962]⟩,⟨[fr451,fr1,fr2,fr3,fr4,fr13,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr50,fr56,fr356,fr357,fr358],[8,312201488,5408259940,43272139816,265597944,800,2999615540,10490777104,2820317053,445264016,79232712,599923108,332907256,13850369456,4181908224,2090954112,391760116,38438456916]⟩,⟨[fr451,fr1,fr36,fr4,fr13,fr86,fr171,fr231,fr143,fr207,fr14,fr116,fr335,fr209,fr213,fr56,fr356,fr359],[1,39025186,5158595402,33199743,100,6889891584,130101870,1989669673,8780325685,(-2318185014),55658002,9904089,26020374,41613407,2479369818,620678557,65489206,7836892048]⟩,⟨[fr451,fr1,fr2,fr3,fr4,fr13,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr213,fr50,fr56,fr356,fr358],[4,156100744,3683530260,12233827124,132798972,400,520407480,3286587972,675608309,222632008,39616356,104081496,166453628,1958800580,6925184728,2482714228,261956824,8445825268]⟩,⟨[fr451,fr1,fr36,fr4,fr13,fr111,fr86,fr171,fr231,fr143,fr207,fr14,fr116,fr335,fr209,fr213,fr56,fr359],[16,624402976,54115211028,531195888,1600,261956824,81815949940,1033802624,22011333868,99096032768,(-25597604571),890528032,158465424,154369160,665814512,31942190780,10454770560,87799468524]⟩,⟨[fr451,fr1,fr2,fr3,fr4,fr13,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr213,fr50,fr56,fr358,fr381],[4,156100744,3683530260,12233827124,132798972,400,520407480,3286587972,675608309,222632008,39616356,104081496,166453628,1958800580,6925184728,2482714228,8445825268,261956824]⟩,⟨[fr451,fr1,fr2,fr3,fr4,fr13,fr111,fr171,fr143,fr207,fr14,fr116,fr209,fr213,fr50,fr56,fr358,fr386],[4,156100744,4099856244,4011388940,132798972,400,104081496,104081496,2453936004,363363821,222632008,39616356,166453628,2791452548,6925184728,2690877220,3866239444,154369160]⟩,⟨[fr451,fr1,fr4,fr13,fr179,fr86,fr205,fr171,fr143,fr207,fr14,fr116,fr335,fr209,fr50,fr194,fr306,fr360],[2,78050372,66399486,200,1241357114,34775423,2050562995,4483116374,1886867274,(-717924004),111316004,19808178,52040748,83226814,3427816941,1928776351,2878152412,130978412]⟩,⟨[fr451,fr1,fr3,fr4,fr13,fr111,fr179,fr205,fr171,fr143,fr207,fr14,fr116,fr209,fr50,fr306,fr364,fr307],[3,117075558,108862122,99599229,300,78061122,2249711655,966559861,2977740705,3773571725,(-452397030),166974006,29712267,124840221,5193888546,1947862633,115776870,4041452044]⟩,⟨[fr451,fr1,fr2,fr3,fr4,fr13,fr111,fr179,fr171,fr231,fr143,fr207,fr14,fr116,fr335,fr209,fr50,fr308],[10,390251860,18210168016,3739699115,331997430,1000,163723015,6534231600,646126640,2782150102,18035286218,(-2279835900),556580020,99040890,96480725,416134070,17312961820,8988935672]⟩,⟨[fr451,fr1,fr93,fr4,fr13,fr38,fr16,fr205,fr171,fr206,fr207,fr14,fr116,fr33,fr373,fr209,fr211,fr374],[8,312201488,9033144656,265597944,800,2999615540,3279482326,1603907941,(-677698293),2576661729,(-790066096),445264016,79232712,2690877220,3543722540,332907256,11099997421,208162992]⟩,⟨[fr451,fr1,fr4,fr13,fr38,fr86,fr171,fr143,fr207,fr14,fr116,fr33,fr212,fr210,fr209,fr213,fr50,fr214],[62,2419561532,2058384066,6200,23247020435,7951769690,92601989757,220013461200,(-34727644884),3450796124,614053518,20854298455,63997357117,2860463264,2580031234,53282132707,99388593594,4107663340]⟩,⟨[fr451,fr1,fr2,fr3,fr4,fr13,fr38,fr171,fr143,fr207,fr14,fr116,fr33,fr212,fr209,fr213,fr50,fr215],[2,78050372,2101968870,3618957658,66399486,200,749903885,680335747,2483558000,(-197516524),111316004,19808178,672719305,680335747,83226814,2180143517,3462592364,52040748]⟩,⟨[fr451,fr1,fr3,fr4,fr13,fr8,fr86,fr171,fr143,fr207,fr14,fr116,fr210,fr209,fr213,fr54,fr204,fr56],[1,39025186,4195114384,33199743,100,38592290,2932063409,1200743227,2962929707,(-228860132),55658002,9904089,13010187,41613407,2630982859,(-1200767227),1070641357,749903885]⟩,⟨[fr451,fr1,fr3,fr4,fr13,fr38,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr222,fr223,fr209,fr50,fr213],[18,702453348,9949602172,597595374,1800,6749134965,9546293022,26297045406,24514897278,(-4119482376),1001844036,178273602,6054473745,3243114524,234183366,749041326,39090113120,4130935290]⟩,⟨[fr451,fr1,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr207,fr14,fr116,fr33,fr228,fr229,fr209],[6,234151116,6204453352,579056700,199198458,600,2249711655,10966833792,6181713214,16387549992,11416906646,(-2153772012),333948012,59424534,2018157915,2938200870,156122244,249680442]⟩,⟨[fr451,fr1,fr83,fr2,fr3,fr4,fr13,fr111,fr94,fr86,fr205,fr171,fr206,fr143,fr118,fr230,fr335,fr91],[6,234151116,333948012,402382628,5576389113,199198458,600,98233809,1306846320,4639415964,2847639308,7623747588,1110378702,7225597462,1367901540,59424534,57888435,249680442]⟩,⟨[fr451,fr1,fr83,fr2,fr3,fr36,fr4,fr13,fr38,fr171,fr206,fr143,fr118,fr230,fr33,fr212,fr210,fr91],[6,234151116,333948012,644600876,3478222556,6012556084,199198458,600,2249711655,1942493644,4100083294,7253646806,1373160792,59424534,2018157915,1161882424,78061122,249680442]⟩,⟨[fr451,fr1,fr83,fr3,fr4,fr13,fr38,fr86,fr205,fr171,fr206,fr231,fr143,fr118,fr230,fr33,fr223,fr91],[6,234151116,333948012,2561600992,199198458,600,2249711655,1407143284,206133600,(-162210420),2635464062,1258485632,7253646806,1373160792,59424534,2018157915,78061122,249680442]⟩]
private theorem frk38:FQ.allOk 17 frc38=true:=by decide +kernel
@[reducible] private noncomputable def frc39:List FQ.C:=[⟨[fr451,fr1,fr83,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr118,fr230,fr33,fr228,fr229,fr91],[6,234151116,333948012,6204453352,579056700,199198458,600,2249711655,10966833792,6181713214,16387549992,11416906646,2153772012,59424534,2018157915,2938200870,156122244,249680442]⟩,⟨[fr451,fr1,fr83,fr2,fr3,fr4,fr13,fr111,fr94,fr86,fr205,fr171,fr206,fr143,fr97,fr233,fr335,fr91],[6,234151116,333948012,402382628,5576389113,199198458,600,98233809,1306846320,4639415964,2847639308,7623747588,1110378702,7225597462,59424534,1367901540,57888435,249680442]⟩,⟨[fr451,fr1,fr83,fr2,fr3,fr36,fr4,fr13,fr38,fr171,fr206,fr143,fr97,fr233,fr33,fr212,fr210,fr91],[6,234151116,333948012,644600876,3478222556,6012556084,199198458,600,2249711655,1942493644,4100083294,7253646806,59424534,1373160792,2018157915,1161882424,78061122,249680442]⟩,⟨[fr451,fr1,fr83,fr3,fr4,fr13,fr38,fr86,fr205,fr171,fr206,fr231,fr143,fr97,fr233,fr33,fr223,fr91],[6,234151116,333948012,2561600992,199198458,600,2249711655,1407143284,206133600,(-162210420),2635464062,1258485632,7253646806,59424534,1373160792,2018157915,78061122,249680442]⟩,⟨[fr451,fr1,fr83,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr143,fr97,fr233,fr33,fr228,fr229,fr91],[6,234151116,333948012,6204453352,579056700,199198458,600,2249711655,10966833792,6181713214,16387549992,11416906646,59424534,2153772012,2018157915,2938200870,156122244,249680442]⟩,⟨[fr451,fr83,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr267,fr171,fr234,fr101,fr34,fr196,fr375],[30,1669740060,19113662062,6212762486,6213962486,23740690126,2582206712,3000,780611220,1157768700,7499038850,10081245562,(-17580284412),(-19488026814),(-1170755580),297122670,1248402210,3368978277]⟩,⟨[fr451,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr267,fr171,fr234,fr101,fr34,fr196,fr376,fr14],[30,19113662062,6212762486,6213962486,23740690126,2582206712,3000,780611220,1157768700,7499038850,10081245562,(-17580284412),(-19488026814),(-1170755580),297122670,1248402210,3368978277,1669740060]⟩,⟨[fr451,fr83,fr2,fr3,fr4,fr13,fr111,fr94,fr86,fr205,fr171,fr206,fr234,fr101,fr34,fr196,fr377,fr335],[6,333948012,402382628,5576389113,199198458,600,98233809,1306846320,4639415964,2847639308,7623747588,1110378702,6991446346,(-234151116),59424534,249680442,1367901540,57888435]⟩,⟨[fr451,fr83,fr2,fr3,fr36,fr4,fr13,fr38,fr171,fr206,fr234,fr101,fr34,fr196,fr377,fr33,fr212,fr210],[6,333948012,644600876,3478222556,6012556084,199198458,600,2249711655,1942493644,4100083294,7019495690,(-234151116),59424534,249680442,1373160792,2018157915,1161882424,78061122]⟩,⟨[fr451,fr83,fr3,fr4,fr13,fr38,fr86,fr205,fr171,fr206,fr231,fr234,fr101,fr34,fr196,fr377,fr33,fr223],[6,333948012,2561600992,199198458,600,2249711655,1407143284,206133600,(-162210420),2635464062,1258485632,7019495690,(-234151116),59424534,249680442,1373160792,2018157915,78061122]⟩,⟨[fr451,fr83,fr2,fr36,fr4,fr13,fr38,fr86,fr205,fr171,fr234,fr101,fr34,fr196,fr377,fr33,fr228,fr229],[6,333948012,6204453352,579056700,199198458,600,2249711655,10966833792,6181713214,16387549992,11182755530,(-234151116),59424534,249680442,2153772012,2018157915,2938200870,156122244]⟩,⟨[fr451,fr83,fr2,fr3,fr36,fr4,fr5,fr13,fr7,fr8,fr94,fr267,fr171,fr102,fr103,fr34,fr196,fr311],[30,1669740060,19113662062,6212762486,6213962486,23740690126,2582206712,3000,780611220,1157768700,7499038850,10081245562,(-17580284412),(-19097774954),390251860,297122670,1248402210,3368978277]⟩,⟨[fr451,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr205,fr206,fr102,fr103,fr34,fr196,fr312,fr14],[36,15355632128,27098953968,7344175998,6148985250,3600,936733464,1389322440,13654051092,13550196984,4516732328,6045131142,1208423332,468302232,356547204,1498082652,(-480804807),2003688072]⟩,⟨[fr451,fr83,fr2,fr3,fr4,fr13,fr111,fr38,fr94,fr86,fr205,fr171,fr206,fr102,fr103,fr34,fr196,fr313],[3,166974006,394152764,964708854,99599229,300,78061122,115776870,672719305,1528566037,941416029,2229589904,748150801,2299795079,39025186,29712267,124840221,452397030]⟩,⟨[fr451,fr83,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr171,fr206,fr104,fr105,fr34,fr196],[3,166974006,903241650,2527795012,2418184663,109730349,692148801,592549572,300,78061122,115776870,749903885,(-859634234),1122992759,34938709,117075558,29712267,124840221]⟩]
private theorem frk39:FQ.allOk 17 frc39=true:=by decide +kernel
@[reducible] private noncomputable def frc40:List FQ.C:=[⟨[fr82,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr14,fr120,fr121,fr122,fr123],[6,90000000120,1866520464,3085280760,1256210258,1946463082,1374007479,1172431437,90000060000,151281084,1130070258,1417079642,3528264438,1303415085,308335698,68130522,840885681,840885681,225391920]⟩,⟨[fr82,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr136,fr121,fr137,fr125],[6,90000000120,1866520464,3085280760,1256210258,1946463082,1374007479,1172431437,90000060000,151281084,1130070258,1417079642,3528264438,1303415085,308335698,68130522,840885681,840885681,225391920]⟩,⟨[fr82,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr139,fr121,fr140,fr125],[6,90000000120,1866520464,3085280760,1256210258,1946463082,1374007479,1172431437,90000060000,151281084,1130070258,1417079642,3528264438,1303415085,308335698,68130522,840885681,840885681,225391920]⟩,⟨[fr82,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr139,fr121,fr141,fr125],[6,90000000120,1866520464,3085280760,1256210258,1946463082,1374007479,1172431437,90000060000,151281084,1130070258,1417079642,164721714,1303415085,308335698,68130522,840885681,840885681,225391920]⟩,⟨[fr82,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr140,fr124,fr139,fr121,fr125],[6,90000000120,1866520464,3085280760,1256210258,1946463082,1374007479,1172431437,90000060000,151281084,1130070258,1417079642,3528264438,1303415085,840885681,308335698,68130522,840885681,225391920]⟩,⟨[fr82,fr1,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr9,fr119,fr145,fr146,fr143,fr139,fr121,fr127],[6,90000000120,1866520464,2549044056,1374007479,1172431437,90000060000,151281084,1130070258,4781662722,1233342792,2666436636,593348441,883896584,308335698,732135426,68130522,308335698,225391920]⟩,⟨[fr82,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr85,fr86,fr119,fr155,fr100,fr156,fr153,fr129,fr144,fr157],[6,2709439408,1374007479,1172431437,90000060000,151281084,393987071,736083187,2779072552,90000000120,1866520464,182234177,308335698,90655223526,225391920,68130522,2598560704,1839441166,204391566]⟩,⟨[fr82,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr9,fr147,fr85,fr86,fr119,fr100,fr156,fr153,fr135,fr160,fr157],[6,5488511960,1374007479,1172431437,90000060000,151281084,1130070258,3363931338,2418048856,2779072552,90000000120,4645593016,182234177,90655223526,225391920,68130522,308335698,450783840,204391566]⟩,⟨[fr247,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr14,fr251,fr122,fr252,fr121],[60,8183963040,22272958500,29899108116,11139962432,18760285684,8893904550,10915189470,600000,1498519800,9869554320,11435078960,37532662848,15170302938,13730100,2446068540,7548841161,1718380020,7548841161]⟩,⟨[fr247,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr137,fr124,fr15,fr253,fr121],[60,8183963040,22272958500,29899108116,11139962432,18760285684,8893904550,10915189470,600000,1498519800,9869554320,11435078960,37532662848,15170302938,7548841161,13730100,2446068540,1718380020,7548841161]⟩,⟨[fr247,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr140,fr124,fr254,fr255,fr121],[60,8183963040,22272958500,29899108116,11139962432,18760285684,8893904550,10915189470,600000,1498519800,9869554320,11435078960,37532662848,15170302938,7548841161,13730100,2446068540,1718380020,7548841161]⟩,⟨[fr247,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr119,fr14,fr251,fr257,fr100,fr258,fr121],[60,22272958500,29899108116,11139962432,18760285684,8893904550,10915189470,600000,1498519800,9869554320,11435078960,8183963040,15170302938,13730100,52367439,2393701101,45716625888,1718380020,7548841161]⟩,⟨[fr321,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr14,fr120,fr121,fr122,fr123],[12,484404192,1408504920,6413098884,2345046304,4068532568,2975879820,2256032856,1200,313382412,456801456,3117201292,7513824792,2763830988,665152596,348210516,1796433465,1796433465,177201648]⟩]
private theorem frk40:FQ.allOk 18 frc40=true:=by decide +kernel
@[reducible] private noncomputable def frc41:List FQ.C:=[⟨[fr321,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr136,fr121,fr137,fr125],[12,484404192,1408504920,6413098884,2345046304,4068532568,2975879820,2256032856,1200,313382412,456801456,3117201292,7513824792,2763830988,665152596,348210516,1796433465,1796433465,177201648]⟩,⟨[fr321,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr139,fr121,fr140,fr125],[12,484404192,1408504920,6413098884,2345046304,4068532568,2975879820,2256032856,1200,313382412,456801456,3117201292,7513824792,2763830988,665152596,348210516,1796433465,1796433465,177201648]⟩,⟨[fr321,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr140,fr124,fr139,fr121,fr125],[12,484404192,1408504920,6413098884,2345046304,4068532568,2975879820,2256032856,1200,313382412,456801456,3117201292,7513824792,2763830988,1796433465,665152596,348210516,1796433465,177201648]⟩,⟨[fr321,fr1,fr2,fr3,fr37,fr4,fr13,fr7,fr8,fr28,fr94,fr75,fr119,fr145,fr146,fr143,fr139,fr121,fr127],[2,80734032,234750820,1823037060,159547577,119974494,200,52230402,76133576,523715498,443435064,752010952,334577908,846760849,110858766,256070360,58035086,110858766,29533608]⟩,⟨[fr321,fr3,fr4,fr5,fr13,fr7,fr8,fr38,fr29,fr85,fr86,fr119,fr155,fr100,fr156,fr153,fr129,fr144,fr157],[6,1515557282,1487939910,1128016428,600,156691206,126656896,101743832,4472314274,242202096,704252460,184293184,332576298,941755512,88600824,174105258,2471740001,1961962055,522315774]⟩,⟨[fr321,fr3,fr4,fr5,fr13,fr7,fr8,fr75,fr9,fr85,fr86,fr119,fr145,fr100,fr156,fr153,fr135,fr160,fr157],[6,4490558211,1118518014,758594532,600,156691206,228400728,738843792,1968479073,242202096,704252460,307433816,2728719665,941755512,88600824,174105258,332576298,177201648,522315774]⟩,⟨[fr380,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr14,fr120,fr121,fr122,fr123],[30,1175832120,10023616800,15412642242,6240039334,10124958698,7902803700,5951199060,3000,783994080,1162785330,7531547890,18396687336,6767170446,1676979480,298413090,4414126647,4414126647,1253811690]⟩,⟨[fr380,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr136,fr121,fr137,fr125],[30,1175832120,10023616800,15412642242,6240039334,10124958698,7902803700,5951199060,3000,783994080,1162785330,7531547890,18396687336,6767170446,1676979480,298413090,4414126647,4414126647,1253811690]⟩,⟨[fr380,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr139,fr121,fr140,fr125],[30,1175832120,10023616800,15412642242,6240039334,10124958698,7902803700,5951199060,3000,783994080,1162785330,7531547890,18396687336,6767170446,1676979480,298413090,4414126647,4414126647,1253811690]⟩,⟨[fr380,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr140,fr124,fr139,fr121,fr125],[30,1175832120,10023616800,15412642242,6240039334,10124958698,7902803700,5951199060,3000,783994080,1162785330,7531547890,18396687336,6767170446,4414126647,1676979480,298413090,4414126647,1253811690]⟩]
private theorem frk41:FQ.allOk 18 frc41=true:=by decide +kernel
@[reducible] private noncomputable def frc42:List FQ.C:=[⟨[fr380,fr1,fr2,fr3,fr37,fr4,fr13,fr7,fr8,fr28,fr94,fr75,fr119,fr145,fr146,fr143,fr139,fr121,fr127],[1,39194404,334120560,878707697,58479841,65053488,100,26133136,38759511,314383607,223597264,396746604,170045797,417526217,55899316,116683000,9947103,55899316,41793723]⟩,⟨[fr380,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr86,fr119,fr155,fr100,fr156,fr153,fr129,fr144,fr157],[3,545917247,820608218,790280370,595119906,300,78399408,116278533,2026907301,117583212,456444433,88166825,167697948,457887480,125381169,29841309,1381851622,963391336,89523927]⟩,⟨[fr380,fr2,fr3,fr4,fr13,fr7,fr8,fr75,fr9,fr85,fr86,fr119,fr145,fr100,fr156,fr153,fr135,fr160,fr157],[6,1193424510,5997808353,390320928,600,156798816,232557066,2380479624,1069224555,235166424,811298850,573080254,3664688725,915774960,250762338,59682618,335395896,501524676,179047854]⟩,⟨[fr388,fr1,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr14,fr120,fr121,fr122,fr123],[60,1508184240,85425280740,34647680496,12200552672,20096086984,11913540390,11913540390,6000,1554170820,4895599860,15053894180,36786454548,13224739398,3308514840,486317520,8787495291,8787495291,2650491780]⟩,⟨[fr388,fr1,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr136,fr121,fr137,fr125],[60,1508184240,85425280740,34647680496,12200552672,20096086984,11913540390,11913540390,6000,1554170820,4895599860,15053894180,36786454548,13224739398,3308514840,486317520,8787495291,8787495291,2650491780]⟩,⟨[fr388,fr1,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr139,fr121,fr140,fr125],[60,1508184240,85425280740,34647680496,12200552672,20096086984,11913540390,11913540390,6000,1554170820,4895599860,15053894180,36786454548,13224739398,3308514840,486317520,8787495291,8787495291,2650491780]⟩,⟨[fr388,fr1,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr140,fr124,fr139,fr121,fr125],[60,1508184240,85425280740,34647680496,12200552672,20096086984,11913540390,11913540390,6000,1554170820,4895599860,15053894180,36786454548,13224739398,8787495291,3308514840,486317520,8787495291,2650491780]⟩,⟨[fr388,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr147,fr119,fr145,fr146,fr143,fr139,fr121,fr127],[6,150818424,5831900001,2945732157,1191354039,1191354039,600,155417082,489559986,2164677627,1323405936,2710628073,591943213,942025561,330851484,704538906,48631752,330851484,265049178]⟩,⟨[fr388,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr85,fr119,fr155,fr100,fr156,fr153,fr129,fr144,fr157],[6,8542528074,1121435972,1191354039,1191354039,600,155417082,489559986,455830052,4971998306,150818424,150807901,330851484,826848030,265049178,48631752,2783269841,1922320001,145895256]⟩,⟨[fr388,fr114,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr147,fr85,fr119,fr145,fr100,fr156,fr153,fr135,fr160,fr157],[6,5309818294,3455265874,1191354039,1191354039,600,155417082,489559986,304338502,3232709780,150818424,150807901,2333829902,826848030,265049178,48631752,330851484,530098356,145895256]⟩,⟨[fr446,fr1,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr14,fr120,fr121,fr122,fr123],[60,1727295180,85425280740,35605842672,11455315424,20202549448,11244511140,11244511140,6000,1554170820,5694068340,15586206500,37634359476,13574381256,3277324680,1647371760,8947188987,8947188987,1001311260]⟩,⟨[fr446,fr1,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr136,fr121,fr137,fr125],[60,1727295180,85425280740,35605842672,11455315424,20202549448,11244511140,11244511140,6000,1554170820,5694068340,15586206500,37634359476,13574381256,3277324680,1647371760,8947188987,8947188987,1001311260]⟩]
private theorem frk42:FQ.allOk 18 frc42=true:=by decide +kernel
@[reducible] private noncomputable def frc43:List FQ.C:=[⟨[fr446,fr1,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr139,fr121,fr140,fr125],[60,1727295180,85425280740,35605842672,11455315424,20202549448,11244511140,11244511140,6000,1554170820,5694068340,15586206500,37634359476,13574381256,3277324680,1647371760,8947188987,8947188987,1001311260]⟩,⟨[fr446,fr1,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr140,fr124,fr139,fr121,fr125],[60,1727295180,85425280740,35605842672,11455315424,20202549448,11244511140,11244511140,6000,1554170820,5694068340,15586206500,37634359476,13574381256,8947188987,3277324680,1647371760,8947188987,1001311260]⟩,⟨[fr446,fr1,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr147,fr119,fr145,fr146,fr143,fr139,fr121,fr127],[2,57576506,1941887323,1037221295,374817038,374817038,200,51805694,189802278,657931257,436976624,905622035,200485406,354347811,109244156,257485166,54912392,109244156,33377042]⟩,⟨[fr446,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr29,fr85,fr119,fr155,fr100,fr156,fr153,fr129,fr144,fr157],[6,8542528074,1174667204,1124451114,1124451114,600,155417082,569406834,509061284,5184923234,172729518,164479594,327732468,867239268,100131126,164737176,2488184801,1960190081,494211528]⟩,⟨[fr446,fr114,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr147,fr85,fr119,fr145,fr100,fr156,fr153,fr135,fr160,fr157],[3,2887119995,1691374361,562225557,562225557,300,77708541,284703417,384380099,1384144042,86364759,82239797,1104040759,433619634,50065563,82368588,163866234,100131126,247105764]⟩,⟨[fr446,fr1,fr83,fr114,fr36,fr4,fr5,fr13,fr7,fr8,fr447,fr16,fr171,fr185,fr66,fr123,fr56,fr448,fr449],[3,86364759,163866234,4271264037,2167178291,1834375331,1834375331,300,77708541,284703417,3569729931,5442302241,(-3569729931),636074887,82368588,50065563,2337930975,3569729931,2967153556]⟩,⟨[fr451,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr14,fr120,fr121,fr122,fr123],[30,1170755580,9032416500,16294008048,6213962486,10081245562,6921488010,5925495720,3000,780611220,1157768700,7499038850,18317271234,6737956554,1669740060,297122670,4395071103,4395071103,1248402210]⟩,⟨[fr451,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr136,fr121,fr137,fr125],[30,1170755580,9032416500,16294008048,6213962486,10081245562,6921488010,5925495720,3000,780611220,1157768700,7499038850,18317271234,6737956554,1669740060,297122670,4395071103,4395071103,1248402210]⟩,⟨[fr451,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr124,fr139,fr121,fr140,fr125],[30,1170755580,9032416500,16294008048,6213962486,10081245562,6921488010,5925495720,3000,780611220,1157768700,7499038850,18317271234,6737956554,1669740060,297122670,4395071103,4395071103,1248402210]⟩,⟨[fr451,fr1,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr16,fr119,fr140,fr124,fr139,fr121,fr125],[30,1170755580,9032416500,16294008048,6213962486,10081245562,6921488010,5925495720,3000,780611220,1157768700,7499038850,18317271234,6737956554,4395071103,1669740060,297122670,4395071103,1248402210]⟩]
private theorem frk43:FQ.allOk 18 frc43=true:=by decide +kernel
@[reducible] private noncomputable def frc44:List FQ.C:=[⟨[fr451,fr1,fr2,fr3,fr37,fr4,fr13,fr7,fr8,fr28,fr94,fr75,fr119,fr145,fr146,fr143,fr139,fr121,fr127],[1,39025186,301080550,906511074,58242489,33199743,100,26020374,38592290,313025187,222632008,395033048,169311569,415708949,55658002,116179237,9904089,55658002,41613407]⟩,⟨[fr451,fr2,fr3,fr4,fr5,fr13,fr7,fr38,fr29,fr85,fr86,fr119,fr155,fr100,fr156,fr153,fr129,fr144,fr157],[3,448854007,911769487,692148801,592549572,300,78061122,115776870,2018157915,117075558,454387643,87786175,166974006,455910795,124840221,29712267,1375886900,959232452,89136801]⟩,⟨[fr451,fr2,fr3,fr4,fr13,fr7,fr8,fr75,fr9,fr85,fr86,fr119,fr145,fr100,fr156,fr153,fr135,fr160,fr157],[6,998865786,6161316291,199198458,600,156122244,231553740,2370198288,1064612511,234151116,807617514,570605398,3648868993,911821590,249680442,59424534,333948012,499360884,178273602]⟩]
private theorem frk44:FQ.allOk 18 frc44=true:=by decide +kernel
@[reducible] private noncomputable def frc45:List FQ.C:=[⟨[fr82,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr119,fr14,fr146,fr100,fr148,fr149,fr121,fr150],[6,1866520464,3085280760,1256210258,1946463082,1374007479,1172431437,90000060000,151281084,1130070258,1417079642,90000000120,1303415085,122625423,185710275,93528264558,225391920,68130522,636494115,204391566]⟩,⟨[fr82,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr9,fr85,fr119,fr146,fr100,fr148,fr149,fr121,fr151],[2,622173488,955745904,243080390,570093834,458002493,390810479,30000020000,50427028,376690086,442065550,45441496,30000000040,398131187,102778566,31230567226,75130640,22710174,253039846,68130522]⟩,⟨[fr82,fr2,fr3,fr93,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr85,fr119,fr146,fr100,fr152,fr153,fr151,fr154,fr121],[6,1866520464,2210191648,139861448,1374007479,1172431437,90000060000,151281084,1130070258,1481903898,1911047608,90000000120,865870529,308335698,92706132582,225391920,68130522,1093861390,643077550,512727264]⟩,⟨[fr82,fr3,fr158,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr9,fr85,fr86,fr119,fr146,fr100,fr152,fr153,fr159,fr121],[6,4327509851,250797739,872412001,670835959,90000060000,151281084,1130070258,5775338324,2050909056,1936925041,90000000120,1866520464,865870529,308335698,92706132582,225391920,68130522,450783840,512727264]⟩,⟨[fr321,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr119,fr14,fr146,fr100,fr148,fr149,fr121,fr150],[12,1408504920,6413098884,2345046304,4068532568,2975879820,2256032856,1200,313382412,456801456,3117201292,484404192,2763830988,267753975,397398621,7998228984,177201648,348210516,751801917,1044631548]⟩,⟨[fr321,fr2,fr3,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr147,fr85,fr86,fr119,fr146,fr100,fr148,fr149,fr121,fr151],[9,1252613488,5377274762,1493246888,2231909865,1692024642,900,235036809,342601092,1565420788,2317440543,363303144,2121205745,1295995668,498864447,4471300944,132901236,261157887,764666919,783473661]⟩,⟨[fr321,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr328,fr146,fr329,fr100,fr148,fr149,fr157,fr150],[42,4929767220,21374830194,6065630264,12633340138,19553479878,17034015504,4200,1096838442,1598805096,10910204522,1695414672,18275801016,98358339,2229675747,30135833244,620205768,1218736806,1338769875,5885886165]⟩,⟨[fr321,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr9,fr85,fr119,fr146,fr100,fr152,fr153,fr159,fr121],[9,1056378690,4636525521,1123356374,3080282533,2231909865,1692024642,900,235036809,342601092,2049069899,433246605,363303144,1986223920,498864447,6541985700,132901236,261157887,265802472,1282338108]⟩,⟨[fr380,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr328,fr14,fr146,fr100,fr148,fr149,fr121,fr150],[30,10023616800,15412642242,6240039334,10124958698,14669974146,12718369506,3000,783994080,1162785330,7531547890,1175832120,13534340892,665715483,1011263997,19572519456,1253811690,298413090,3518887377,895239270]⟩,⟨[fr380,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr328,fr146,fr329,fr100,fr148,fr149,fr121,fr151],[21,7016531760,10256277183,3302882761,6288612509,10002695709,8636572461,2100,548795856,813949731,5272083523,823082484,8941466238,1134837642,39047994,14765908392,877668183,208889163,2890174008,665715483]⟩,⟨[fr380,fr2,fr3,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr86,fr328,fr146,fr100,fr152,fr153,fr151,fr154,fr121],[3,644014735,1408435730,275732711,1221409695,1026249231,300,78399408,116278533,753154789,117583212,358346945,862258650,167697948,1486774980,125381169,29841309,613969299,363206961,257221875]⟩,⟨[fr380,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr147,fr85,fr86,fr119,fr146,fr100,fr152,fr153,fr151,fr121],[1,548720456,377567673,263426790,198373302,100,26133136,38759511,517870685,342962500,242137974,39194404,27538078,143709775,55899316,495591660,41793723,9947103,83587446,85740625]⟩,⟨[fr388,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr119,fr14,fr146,fr100,fr148,fr149,fr121,fr150],[60,85425280740,34647680496,12200552672,20096086984,11913540390,11913540390,6000,1554170820,4895599860,15053894180,1508184240,13224739398,1280955669,2027559171,38294638788,2650491780,486317520,7328542731,1458952560]⟩,⟨[fr388,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr119,fr146,fr329,fr100,fr148,fr149,fr121,fr151],[6,8542528074,3318373116,927265400,1790016298,1191354039,1191354039,600,155417082,489559986,1505389418,150818424,1249276473,293753073,37098411,4122253746,265049178,48631752,823851429,182993667]⟩,⟨[fr388,fr114,fr3,fr26,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr85,fr119,fr146,fr100,fr152,fr153,fr151,fr154,fr121],[6,8542528074,2915122678,522362066,1191354039,1191354039,600,155417082,489559986,1204792626,1906986960,150818424,786470221,330851484,2733834990,265049178,48631752,1340009297,809910941,476746740]⟩,⟨[fr388,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr147,fr85,fr119,fr145,fr146,fr100,fr152,fr153,fr159,fr121],[6,6123690513,2653941645,1191354039,1191354039,600,155417082,489559986,3623630187,1906986960,2418837561,150818424,786470221,261181033,330851484,2733834990,265049178,48631752,530098356,476746740]⟩,⟨[fr446,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr119,fr14,fr146,fr100,fr148,fr149,fr121,fr150],[60,85425280740,35605842672,11455315424,20202549448,11244511140,11244511140,6000,1554170820,5694068340,15586206500,1727295180,13574381256,1274873493,2002451187,39361654656,1001311260,1647371760,4005073707,4942115280]⟩,⟨[fr446,fr114,fr3,fr4,fr5,fr13,fr7,fr8,fr240,fr28,fr94,fr85,fr119,fr145,fr146,fr100,fr148,fr149,fr121,fr151],[6,7214609529,4039057926,1124451114,1124451114,600,155417082,569406834,1327918545,1660074690,2111978880,172729518,868472554,128486257,327732468,2979218148,100131126,164737176,527994720,494211528]⟩,⟨[fr446,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr119,fr146,fr100,fr152,fr153,fr151,fr154,fr121],[6,8542528074,3366517860,757398728,1729155334,1124451114,1124451114,600,155417082,569406834,1558620650,172729518,1260404922,327732468,4155015252,100131126,164737176,242583009,42320757,821943996]⟩,⟨[fr446,fr114,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr240,fr94,fr85,fr119,fr146,fr100,fr152,fr153,fr159,fr121],[3,4028681028,1925841939,378699364,864577667,562225557,562225557,300,77708541,284703417,242583009,779310325,86364759,630202461,163866234,2077507626,50065563,82368588,100131126,410971998]⟩,⟨[fr451,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr328,fr14,fr146,fr100,fr148,fr149,fr121,fr150],[30,9032416500,16294008048,6213962486,10081245562,13659444564,12663452274,3000,780611220,1157768700,7499038850,1170755580,13475913108,662841387,1006898673,19488026814,1248402210,297122670,3503703093,891368010]⟩,⟨[fr451,fr2,fr3,fr36,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr328,fr146,fr329,fr100,fr148,fr149,fr121,fr151],[21,6322691550,10875532524,3289227521,6261462229,9296474640,8599280037,2100,546427854,810438090,5249327195,819528906,8902866066,1129934262,38883780,14702164989,873881547,207985869,2877697356,662841387]⟩,⟨[fr451,fr2,fr3,fr93,fr4,fr5,fr13,fr7,fr8,fr94,fr85,fr86,fr328,fr146,fr100,fr152,fr153,fr151,fr154,fr121],[3,546524281,1497061365,274539343,1121416052,1021816823,300,78061122,115776870,749903885,117075558,356717369,858534502,166974006,1480354023,124840221,29712267,611321011,361640569,256110807]⟩,⟨[fr451,fr2,fr3,fr4,fr5,fr13,fr7,fr8,fr28,fr94,fr147,fr85,fr86,fr119,fr146,fr100,fr152,fr153,fr151,fr121],[3,1544344762,1222522022,692148801,592549572,300,78061122,115776870,1546899167,1024443228,723281138,117075558,82178026,429267251,166974006,1480354023,124840221,29712267,249680442,256110807]⟩]
private theorem frk45:FQ.allOk 19 frc45=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG128At128x65_1:MixRules62 .psi 128 ⟨1752136721,1785732728,-1677375912,390810479,995062149,311086734,-286522328,0,15000000020,10,25213514,188345043,-533136835,15000010000,51389283,0,11355087⟩ 37565320:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ezr erz kwz z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ur ezr erz kwz z0x1 z0x3 d0x3 d0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit un uv rb ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.noGPay with d4x0|⟨d4x0,d4x1⟩|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·rcases step53 k (35) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz ut z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d4x0 d5x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d1x1 d2x3 d3x0 d3x1 d3x5 vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un uv ezr erz z0x0 z0x1 d1x1 d2x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 ut rb erz z0x0 z0x1 d0x0 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x2 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.pay.floor av ezr erz z0x0 z0x1 d0x2 d1x1 d1x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz av ezr erz z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut z0x0 z0x1 d0x0 d1x0 d1x1 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x1 d2x0 d2x1 d2x5 vr d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 16 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 ut ezr erz az hz.hw z0x0 z0x1 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 vr vw d3x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz av ezr erz z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut z0x0 z0x1 d0x0 d1x0 d1x1 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x1 d2x0 d2x1 d2x5 vr d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 27 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 ut ezr erz az hz.hw z0x0 z0x1 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk14 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 vr vw d3x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv uk kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.pay.pos ut uv uk kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv uk kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 0 ζ h.q.hL h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 1 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 2 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 3 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 4 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 5 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 6 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm hg ie her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 7 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm hg ie her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 8 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm hg ie her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 9 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 10 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 10 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 11 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 12 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 12 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 13 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 7 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ue ie hs g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 1 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 2 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 3 ζ h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur cm ie hs lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 7 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ue cm ie hs g0x0 y2 y d1x0 d1x1 d2x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 14 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
    ·rcases step53 k (69) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 15 ζ h.q.hc h.q.hL h.q.hv.2 h.q.ha h.b0 h.cz h.pay.pos ut av hg ie high.eq wax0 wax1 d0x1 d2x0 d3x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk24 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d0x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d2x1 d2x2
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 2 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax2 d0x2 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 k (83) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 4 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax2 d0x2 d1x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 d0x2 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d0x2 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax2 d0x2 d2x0 d2x1 d2x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (399) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 10 ζ h.q.hc h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 12 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 h.q.ha hg lm d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 13 ζ h.q.hc h.q.hi h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 14 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 14 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 21 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 23 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 24 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 25 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG128At128x65_2:MixRules62 .skip 128 ⟨1802593089,1768905007,-1743951436,363839649,1008932842,-1372765471,-437178894,0,136399384,1743981446,24975330,164492572,-380967774,10000,228835,40767809,28639667⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 6 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x2 z0x3
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz re ut ue erz z0x0 z0x1 d0x0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ue erz z0x0 z0x1 d1x3 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 20 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 26 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 21 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 27 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 22 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 28 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 29 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 30 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 9 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 31 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 10 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 23 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 11 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 1 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur cm ie hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 2 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·rcases step53 k (69) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d0x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos ut av hg ie high.eq wax0 wax1 d1x0 d2x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d1x1 d1x2
   ·rcases step53 r (102) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (50) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 3 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 7 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 wax3 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 25 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 9 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 wax3 d1x0 d1x1 d1x5 d2x0
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases step53 k (83) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hv.1 h.b0 h.so ie wax0 d0x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 26 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d1x0 d1x1 d1x5
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
       ·rcases splitGap53 h.modT (by decide) (24) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz av ie lm high.w2 g0x0 wax0 y7 d0x1 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor av ie lm high.w2 g0x0 wax0 y7 d2x0 d3x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 T (96) with d4x0|d4x0
         ·rcases step53 p (398) with d5x0|d5x0
          ·rcases step53 a (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 4 h.q.he.1 un high.eq g0x0 wax0 d0x1 d2x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d6x0 d7x0
            ·rcases step53 k (138) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 17 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 y7 d0x1 d2x0 d3x0 d4x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz high.eq g0x0 eq7 y7 d0x1 d1x0 d4x0 d5x0 d8x0
          ·rcases step53 k (138) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 y7 d0x1 d2x0 d3x0 d5x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0
         ·rcases step53 k (138) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 21 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 y7 d2x0 d3x0 d4x0 d5x0
          ·rcases splitGap53 h.modT (by decide) (24) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 d3x0 d4x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor high.eq g0x0 eq7 y7 d1x0 d2x0 d3x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d4x0|d4x0
         ·rcases step53 r (86) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.hv.1 hg ie lm d2x0 d3x2 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 23 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.floor um lm high.eq g0x0 wax0 y7 d0x1 d1x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x4
     ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut high.w2 g0x0 wax0 y7 d0x0 d0x3 d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (1039) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 26 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 y7 d0x0 d0x1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 28 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 y7 d0x3 d1x0 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 29 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 31 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut uv ie high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 5 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm lm high.w2 g0x1 y
theorem cLocalG128At128x65_6:MixRules62 .psi 128 ⟨1789390868,1849378115,-1737634197,376005476,1059449653,-1435439129,-280149330,0,40367016,1552814539,26115201,38066788,-571470244,100,55429383,0,29017543⟩ 14766804:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 8 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 9 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 27 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d2x3
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 30 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk15 31 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 9 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 10 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 11 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 9 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 11 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 13 ζ h.q.hc h.q.hL h.q.hi h.b0 h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1 d1x2 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d0x0 d1x1 d1x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d1x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 16 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 re ut ue erz z0x0 z0x1 d0x0 d1x1 d1x2 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d1x1 d1x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x1 d1x2 d2x3
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 19 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.floor re av ue ezr erz hz.hw z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 20 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.pay.floor re av ue ezr erz hz.hw z0x0 z0x1 d1x1 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz av ezr erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 26 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz ut ue ezr erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz av ezr erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 2 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 11 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 12 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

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
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 8 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.ha h.q.hK h.b0 h.cz h.pay.floor ut cm hg lf z0x1 d0x0 d1x1 d2x0 d3x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 5 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hK h.b0 h.cz un uv ie lf z0x1 d1x1 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 9 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pole.1 h.pay.floor un uv av ie z0x1 d1x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 10 ζ h.q.hL h.q.hv.2 h.q.hK h.b0 h.cz h.pay.floor un uv av ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 11 ζ h.q.hL h.q.hv.2 h.q.hK h.b0 h.cz h.pay.floor un uv av ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 12 ζ h.q.hL h.q.hv.2 h.q.hK h.b0 h.cz h.pay.floor un uv av ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 13 ζ h.q.hL h.q.hv.2 h.q.ha h.q.hK h.b0 h.cz h.pay.pos h.pay.floor uk cm hg ie z0x1 d0x0 d1x1 d2x1 d2x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 6 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 14 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 15 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 7 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 8 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 9 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 10 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 16 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 17 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 18 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 19 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 11 ζ h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr her z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 20 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 21 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 22 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 23 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 24 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 24 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 25 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 26 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 26 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 12 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 uk ur ie hs rv g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 4 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 5 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm ie hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 6 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 lmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 4 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 7 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm hs lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 5 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uk ur cm ie hs rv g0x0 y2 y d1x0 d1x1 d2x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 1 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
    ·rcases step53 k (69) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 2 ζ h.q.hc h.q.hL h.q.hv.2 h.q.ha h.b0 h.cz h.pay.pos ut av hg ie high.eq wax0 wax1 d0x1 d2x0 d3x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 d2x0 d3x0 d4x0
       ·rcases step53 w (141) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 13 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 d0x1 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 14 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 d0x1 d1x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d0x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d2x1 d2x2
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 7 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax2 d0x2 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 k (83) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 9 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax2 d0x2 d1x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 d0x2 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d0x2 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 12 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax2 d0x2 d2x0 d2x1 d2x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
       ·rcases splitGap53 h.modT (by decide) (46) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz un av hg high.eq high.w2 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av high.eq high.w2 g0x0 wax0 wax1 wax2 d2x2 d4x0 d5x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (42) with d6x0|d6x0
         ·rcases step53 p (146) with d7x0|d7x0
          ·rcases step53 a (1) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d1x1 d4x0 d6x0 d7x0 d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d8x0 d9x0
            ·rcases step53 k (106) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 0 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d6x0 d7x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d10x0
          ·rcases step53 k (106) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 16 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 17 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d8x0
         ·rcases step53 k (106) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 18 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 19 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
         ·rcases step53 T (180) with d7x0|d7x0
          ·rcases splitGap53 h.modT (by decide) (44) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 20 ζ h.q.hc h.b0 h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x2 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 d5x0 d7x0 d8x0
          ·rcases step53 r (86) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.hv.1 hg ie lm d4x0 d5x2 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 21 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 22 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d3x4
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 5 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 0 ζ h.q.hc h.q.ha h.b0 h.cz ut hg lm high.eq high.w2 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 2 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 3 ζ h.q.hc h.q.hi h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.floor av lm high.w2 g0x0 wax0 y7 d1x1 d2x1 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 y7 d1x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d3x4
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 7 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz ut lm high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 8 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 11 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz ut lm high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 12 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 14 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 15 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 16 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 17 ζ h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz ut lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 18 ζ h.q.hL h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 19 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 19 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d2x0 d2x1 d2x3
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x4 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 20 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x5 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 ie high.w2 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 ie high.w2 d1x0 d1x1 d2x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 21 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 22 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 23 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor ut uv av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 24 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG128At128x65_7:MixRules62 .psi 128 ⟨1785591692,1850645180,-1738832886,396746604,1039694916,-1436425521,-286540127,0,39194404,1770546081,26133136,38759511,-563877528,100,55899316,0,9947103⟩ 41793723:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 13 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 14 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 15 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d2x3
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 18 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 19 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 20 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 27 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 29 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 30 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 31 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d4x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 29 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 31 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 re ut rb erz z0x0 z0x1 d0x0 d1x1 d1x2
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ur erz z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.pay.floor av ur erz z0x0 z0x1 d1x1 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor ur ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz av ur ezr erz hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz ut ue ezr erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ur ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz av ur erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 15 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 17 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 16 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 18 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 25 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 h.pay.floor uv av uk cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 20 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 26 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 27 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 21 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 22 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 23 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 24 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 28 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 29 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 30 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 31 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 25 ζ h.q.hi h.b0 h.cz h.pay.pos um ut uv cm hg ie ef gr z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 0 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 1 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 2 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 3 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 7 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 6 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 7 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 9 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 26 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 uk ur ie hs rv g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 8 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 9 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 10 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hk lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 1 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 11 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm ie hs lmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 2 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 uk ur cm ie hs rv g0x0 y2 y d1x0 d1x1 d2x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 10 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
    ·rcases step53 k (69) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 11 ζ h.q.hc h.q.hL h.q.hv.2 h.q.ha h.b0 h.cz h.pay.pos ut av hg ie high.eq wax0 wax1 d0x1 d2x0 d3x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 d2x0 d3x0 d4x0
       ·rcases step53 w (141) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ie g0x0 wax0 wax1 d0x1 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 28 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 d0x1 d1x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d0x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d2x1 d2x2
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 3 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax2 d0x2 d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 k (83) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 5 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax2 d0x2 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 d0x2 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax2 d0x2 d2x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.floor av lm high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (42) with d6x0|d6x0
         ·rcases step53 p (146) with d7x0|d7x0
          ·rcases step53 a (1) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d1x1 d3x0 d6x0 d7x0 d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d8x0 d9x0
            ·rcases step53 k (106) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 0 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d6x0 d7x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 10 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0 d10x0
          ·rcases step53 k (106) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 11 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 12 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d8x0
         ·rcases step53 k (106) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 13 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d7x0
          ·rcases step53 T (174) with d8x0|d8x0
           ·rcases splitGap53 h.modT (by decide) (43) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 7 un d8x0 d9x0
           ·rcases splitGap53 h.modT (by decide) (43) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 8 d5x0 d8x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d4x0 d5x0 d7x0 d9x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
         ·rcases step53 T (180) with d7x0|d7x0
          ·rcases splitGap53 h.modT (by decide) (44) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 16 ζ h.q.hc h.b0 h.cz um ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x2 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 d5x0 d7x0 d8x0
          ·rcases step53 r (86) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.hv.1 hg ie lm d3x0 d5x2 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 17 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 wax2 d2x2 d4x0 d6x0 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 18 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d4x4
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 5 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 19 ζ h.q.hc h.q.ha h.b0 h.cz ut hg lm high.eq high.w2 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (399) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 20 ζ h.q.hc h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 21 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 22 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 h.q.ha hg lm d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 23 ζ h.q.hc h.q.hi h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 24 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 24 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 27 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 31 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 2 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 3 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 5 ζ h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 6 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 6 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 7 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 8 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 9 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG128At128x65_8:MixRules62 .psi 128 ⟨1834375331,1834375331,-1723441011,397118013,1026657666,-1423759679,-273962957,0,25136404,5000,25902847,81593331,-558558463,100,55141914,0,8105292⟩ 44174863:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 19 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 20 ζ h.q.hc h.q.hi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 29 ζ h.q.hc h.q.hL h.q.hi h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d2x3
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 2 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 6 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.q.ha h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 9 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.cz re ut erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 11 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 12 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 11 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 21 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr ut rb ez erz z0x0 z0x1 d0x0 d1x1 d1x2
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor ur erz z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.pay.floor ur erz z0x0 z0x1 d1x1 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 17 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.cz h.pay.floor ur ue erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 18 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.cz re ur erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 22 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor ur erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz ur erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 28 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.cz h.limit ut ezr erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 30 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 22 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 23 ζ h.q.hc h.q.hL h.q.hi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 24 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 11 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 12 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 6 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 13 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 14 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 15 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 16 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 7 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 17 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 18 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 19 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 20 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 21 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 21 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 22 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 23 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 23 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 8 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 re uk ue hk g0x0 wax0 wax2 d2x2 d3x0 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 10 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax2 d2x2 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 11 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos uk ur hk g0x0 wax0 wax2 d2x2 d3x0 d5x0 d5x1
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 9 h.q.he.2 vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d3x0 d3x5 d5x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 12 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 13 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 14 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 15 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs rv lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hs rv g0x0 y2 y d1x0 d1x1 d2x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (115) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d2x0 d3x0
      ·rcases step53 r (114) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 a (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 3 ζ h.q.hc h.q.hL h.q.he.2 h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 wax1 d0x0 d0x1 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 8 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 6 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d2x0 d5x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (57) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 10 h.q.he.2 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 d0x1 d1x0 d3x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (57) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 10 h.q.he.2 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 d0x1 d1x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 d0x1 d1x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d4x2
      ·rcases step53 r (116) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 hg high.eq wax0 d3x1 d3x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 d0x1 d1x0 d3x0 d3x1 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d1x1 d1x2
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax2 d0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax2 d0x2 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d0x2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 12 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 13 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 14 ζ h.q.hc h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 15 ζ h.q.hc h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 16 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 r (85) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 6 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 11 h.q.he.2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 17 ζ h.q.hc h.q.he.2 h.q.hi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x2 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 18 ζ h.q.hc h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 19 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 23 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz h.pay.floor av lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·rcases step53 k (181) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 1 h.q.ha lm high.eq g0x0 d0x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 6 ζ h.q.hL h.q.he.2 h.cz ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x1 d2x3 d3x0 d5x0
       ·rcases step53 p (194) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 7 ζ h.q.hL h.q.he.2 h.cz ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x2 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 g0x1 y y2 d1x0 d2x0 d2x2 d4x0 d5x0
     ·rcases step53 k (181) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 9 h.q.he.2 lm high.eq g0x0 d0x0 d1x0 d2x1 d3x0
      ·rcases step53 p (192) with d4x0|d4x0
       ·rcases step53 w (341) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 7 h.q.he.2 high.eq g0x0 d0x0 d1x0 d2x2 d2x3 d3x0 d4x0 d5x0
        ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.he.2 lm high.eq g0x0 d1x0 d2x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 9 ζ h.q.hL h.q.he.2 h.cz ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d3x0 d6x1 d6x2 d6x3
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 10 ζ h.q.hL h.q.he.2 h.q.hi h.cz ut lm high.eq g0x0 g0x1 y y2 d1x0 d2x0 d3x0 d6x1 d6x3
       ·rcases step53 r (170) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d2x1 d5x0
        ·rcases step53 w (341) with d6x0|d6x0
         ·rcases step53 p (194) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 8 h.q.he.2 high.eq g0x0 d0x0 d1x0 d2x2 d2x3 d3x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 14 ζ h.q.hL h.q.he.2 h.q.hi h.cz ut g0x0 g0x1 y y2 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 11 ζ h.q.hL h.q.he.2 h.q.hi h.cz ut lm high.eq g0x0 g0x1 y y2 d1x0 d2x0 d3x0 d4x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 12 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 12 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d2x0 d2x1 d2x3
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x4 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 13 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x5 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 ie high.w2 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 ie high.w2 d1x0 d1x1 d2x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 14 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 15 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 16 ζ h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.floor ut uv av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 17 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG128At128x65_9:MixRules62 .psi 128 ⟨1834375331,1834375331,-1723441011,374817038,1048958641,-1423759679,-269648316,0,28788253,5000,25902847,94901139,-565719207,100,54622078,0,27456196⟩ 16688521:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 25 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 26 ζ h.q.hc h.q.hi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 15 ζ h.q.hc h.q.hL h.q.hi h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d2x3
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 18 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 19 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 20 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 21 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 23 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut ue erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 24 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.q.ha h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 25 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut ue erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 26 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut ue erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 27 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.cz re ut erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 29 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 30 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 31 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d4x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 29 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 31 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d3x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 2 ζ h.q.hc h.q.hL h.q.hi h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1 d1x2 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.limit ut erz z0x0 z0x1 d0x0 d1x1 d1x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d1x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha re ut erz z0x0 z0x1 d0x0 d1x1 d1x2 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d1x1 d1x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x1 d1x2 d2x3
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 8 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.floor ur ue erz az hz.hw z0x0 z0x1 d0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 9 ζ h.q.hc h.q.hL h.q.hi h.pay.floor ur ue erz az hz.hw z0x0 z0x1 d0x1 d1x1 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor ur erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 11 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.cz ur ue erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor ur erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.cz ur erz az z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 21 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.cz h.limit ut ezr erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 23 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 27 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 28 ζ h.q.hc h.q.hL h.q.hi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 29 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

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
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 18 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.cz h.pay.pole.1 h.pay.floor av uk cm hg lf z0x1 d0x0 d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor un av uk lf z0x1 d1x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.cz h.pay.pole.1 h.pay.floor av uk z0x1 d1x1 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 21 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor un av uk lf z0x1 d0x0 d1x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 22 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor un av uk lf z0x1 d0x0 d1x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 23 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.cz h.pay.pole.1 h.pay.floor av uk lf z0x1 d0x0 d1x1 d3x0 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 26 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 24 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 25 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 27 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 28 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 29 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 30 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 26 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 27 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 28 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 29 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 31 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 30 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 31 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 0 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 re uk ue hk g0x0 wax0 wax2 d2x2 d3x0 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 2 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax2 d2x2 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 3 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos uk ur hk g0x0 wax0 wax2 d2x2 d3x0 d5x0 d5x1
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 9 h.q.he.2 vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d3x0 d3x5 d5x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 16 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 17 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re un av cm hs rv lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 18 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 3 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 19 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re av cm hs lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 4 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hs rv g0x0 y2 y d1x0 d1x1 d2x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (115) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d2x0 d3x0
      ·rcases step53 r (114) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 a (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 8 ζ h.q.hc h.q.hL h.q.he.2 h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 wax1 d0x0 d0x1 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 8 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 6 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d2x0 d5x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (57) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 10 h.q.he.2 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 d0x1 d1x0 d3x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (57) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 10 h.q.he.2 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 d0x1 d1x0 d3x0 d4x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 12 ay d4x1 d5x0
        ·rcases step53 r (116) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ya hg high.eq wax0 wax1 d0x1 d1x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x1 d1x0 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d4x2
      ·rcases step53 r (116) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 hg high.eq wax0 d3x1 d3x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 d0x1 d1x0 d3x0 d3x1 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d1x1 d1x2
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax2 d0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax2 d0x2 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d0x2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 16 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 17 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 0 ζ h.q.hc h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 1 ζ h.q.hc h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 2 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 r (85) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 6 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 11 h.q.he.2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 3 ζ h.q.hc h.q.he.2 h.q.hi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x2 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 15 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 16 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 17 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz h.pay.floor av lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·rcases step53 k (181) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 1 h.q.ha lm high.eq g0x0 d0x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 18 ζ h.q.hL h.q.he.2 h.cz ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x1 d2x3 d3x0 d5x0
       ·rcases step53 p (194) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 19 ζ h.q.hL h.q.he.2 h.cz ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x2 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 20 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 g0x1 y y2 d1x0 d2x0 d2x2 d4x0 d5x0
     ·rcases step53 k (181) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 9 h.q.he.2 lm high.eq g0x0 d0x0 d1x0 d2x1 d3x0
      ·rcases step53 p (192) with d4x0|d4x0
       ·rcases step53 w (341) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 7 h.q.he.2 high.eq g0x0 d0x0 d1x0 d2x2 d2x3 d3x0 d4x0 d5x0
        ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.he.2 lm high.eq g0x0 d1x0 d2x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 21 ζ h.q.hL h.q.he.2 h.cz ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d3x0 d6x1 d6x2 d6x3
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 22 ζ h.q.hL h.q.he.2 h.q.hi h.cz ut lm high.eq g0x0 g0x1 y y2 d1x0 d2x0 d3x0 d6x1 d6x3
       ·rcases step53 r (170) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d2x1 d5x0
        ·rcases step53 w (341) with d6x0|d6x0
         ·rcases step53 p (194) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 8 h.q.he.2 high.eq g0x0 d0x0 d1x0 d2x2 d2x3 d3x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 7 ζ h.q.hL h.q.he.2 h.q.hi h.cz ut g0x0 g0x1 y y2 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 23 ζ h.q.hL h.q.he.2 h.q.hi h.cz ut lm high.eq g0x0 g0x1 y y2 d1x0 d2x0 d3x0 d4x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 24 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 24 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d2x0 d2x1 d2x3
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x4 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 25 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x5 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 ie high.w2 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 ie high.w2 d1x0 d1x1 d2x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 26 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 27 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av lm la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 28 ζ h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.floor ut uv av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 29 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG128At128x65_10:MixRules62 .psi 128 ⟨1809478829,1842678572,-1731296182,395033048,1035206584,-1430223632,-285302699,0,39025186,1731304182,26020374,38592290,-561443253,100,55658002,0,9904089⟩ 41613407:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 30 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 31 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d2x3
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 11 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 12 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 20 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d0x0 d1x1 d2x2 d2x3
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 22 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 23 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x1 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 24 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d4x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 22 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d0x0 d1x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 24 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d1x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.b0 ut rb ez erz z0x0 z0x1 d0x0 d1x1 d1x2
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ur ezr erz z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.pay.floor ur ezr erz z0x0 z0x1 d1x1 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 28 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor ue ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 29 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz un ue ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz ut ue ezr erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz av ezr erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 7 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 9 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 12 ζ h.q.hL h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 13 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 30 ζ h.q.hL h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 31 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 14 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 15 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 16 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 17 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 18 ζ h.q.hi h.b0 h.cz h.pay.pos um ut uv cm hg ie ef gr z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 4 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 5 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 6 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 7 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 8 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 7 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 10 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 11 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 12 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 9 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 19 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 uk ur ie hs rv g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 20 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 21 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 22 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hk lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 1 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk45 23 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm ie hs lmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 2 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 uk ur cm ie hs rv g0x0 y2 y d1x0 d1x1 d2x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 0 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
    ·rcases step53 k (69) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 1 ζ h.q.hc h.q.hL h.q.hv.2 h.q.ha h.b0 h.cz h.pay.pos ut av hg ie high.eq wax0 wax1 d0x1 d2x0 d3x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 d2x0 d3x0 d4x0
       ·rcases step53 w (141) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ie g0x0 wax0 wax1 d0x1 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 21 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 d0x1 d1x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d0x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d2x1 d2x2
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 6 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax2 d0x2 d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 k (83) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 8 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax2 d0x2 d1x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 d0x2 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax2 d0x2 d2x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.floor av lm high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (42) with d6x0|d6x0
         ·rcases step53 p (146) with d7x0|d7x0
          ·rcases step53 a (1) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d1x1 d3x0 d6x0 d7x0 d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d8x0 d9x0
            ·rcases step53 k (106) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 0 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d6x0 d7x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0 d10x0
          ·rcases step53 k (106) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 14 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d8x0
         ·rcases step53 k (106) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 16 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d7x0
          ·rcases step53 T (174) with d8x0|d8x0
           ·rcases splitGap53 h.modT (by decide) (43) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 17 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 7 un d8x0 d9x0
           ·rcases splitGap53 h.modT (by decide) (43) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 8 d5x0 d8x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 18 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d4x0 d5x0 d7x0 d9x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
         ·rcases step53 T (180) with d7x0|d7x0
          ·rcases splitGap53 h.modT (by decide) (44) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 19 ζ h.q.hc h.b0 h.cz um ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x2 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 d5x0 d7x0 d8x0
          ·rcases step53 r (86) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.hv.1 hg ie lm d3x0 d5x2 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 20 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 wax2 d2x2 d4x0 d6x0 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 21 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d4x4
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 5 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 22 ζ h.q.hc h.q.ha h.b0 h.cz ut hg lm high.eq high.w2 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (399) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 23 ζ h.q.hc h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 24 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 25 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 h.q.ha hg lm d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 26 ζ h.q.hc h.q.hi h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 27 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 27 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 30 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 6 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 7 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 8 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 9 ζ h.q.hL h.q.hi h.b0 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 10 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 10 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 11 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 12 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 13 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 14 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
