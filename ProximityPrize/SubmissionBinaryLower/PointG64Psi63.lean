import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18158463 (.sub (.v 0) (.v 1))) (.mul 17644949 (.v 1))) (.mul (-16572994) (.v 2))) (.mul 4170276 (.v 3))) (.mul 9523559 (.sub (.v 4) (.v 5)))) (.mul (-13693234) (.v 6))) (.mul (-3174463) (.sub (.v 7) (.v 5)))) (.mul 297784 (.v 8))) (.mul 249133 (.v 9))) (.mul 2077499 (.v 10))) (.mul 20 (.v 11))) (.mul 377374 (.v 12))) (.mul 171865 (.v 13))) (.mul 278021 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)

private noncomputable def fr19:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fr20:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))


private noncomputable def fr23:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr26:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr27:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr28:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr29:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr30:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr31:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fr32:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def fr33:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr35:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr36:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr37:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr38:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr39:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr40:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr41:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr42:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr43:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr47:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr48:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr50:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr52:FQ.R:=.le (.v 9) (.k 219)
private noncomputable def fr53:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr54:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def fr55:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def fr56:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr57:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 64)
private noncomputable def fr58:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr59:FQ.R:=.le (.v 6) (.k 219)
private noncomputable def fr60:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr61:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr62:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr63:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 9)
private noncomputable def fr64:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr65:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr66:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr67:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr69:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr70:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr71:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr72:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 64))
private noncomputable def fr73:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr74:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr75:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def fr76:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fr77:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr78:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr79:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def fr80:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr81:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr82:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr83:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr84:FQ.R:=.le (.k 2) (.v 4)

private noncomputable def fr86:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr87:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr88:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr89:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr90:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr91:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr92:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr93:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18158463 (.sub (.v 0) (.v 1))) (.mul 17644949 (.v 1))) (.mul (-16572994) (.v 2))) (.mul 4170276 (.v 3))) (.mul 9523559 (.sub (.v 4) (.v 5)))) (.mul (-13693234) (.v 6))) (.mul (-3174463) (.sub (.v 7) (.v 5)))) (.mul 297784 (.v 8))) (.mul 50 (.v 6))) (.mul 249133 (.v 9))) (.mul 2077499 (.v 10))) (.mul (-4724355) (.v 16))) (.mul 20 (.v 11))) (.mul 377374 (.v 12))) (.mul 171865 (.v 13))) (.mul 278021 (.v 14))) (.k 0)
private noncomputable def fr94:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 8)
private noncomputable def fr95:FQ.R:=.le (.k 64) (.v 16)
private noncomputable def fr96:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr97:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr98:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18158463 (.sub (.v 0) (.v 1))) (.mul 17644949 (.v 1))) (.mul (-16572994) (.v 2))) (.mul 4170276 (.v 3))) (.mul 9523559 (.sub (.v 4) (.v 5)))) (.mul (-13693234) (.v 6))) (.mul (-3174463) (.sub (.v 7) (.v 5)))) (.mul 297784 (.v 8))) (.mul 50 (.v 6))) (.mul 249133 (.v 9))) (.mul 2077499 (.v 10))) (.mul (-4724355) (.v 15))) (.mul 20 (.v 11))) (.mul 377374 (.v 12))) (.mul 171865 (.v 13))) (.mul 278021 (.v 14))) (.k 0)
private noncomputable def fr99:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr100:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr101:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 8)
private noncomputable def fr102:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def fr103:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr104:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr105:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr106:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fr107:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr108:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr109:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr110:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr111:FQ.R:=.le (.mul 2 (.k 64)) (.v 15)
private noncomputable def fr112:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr113:FQ.R:=.eq (.v 15) (.mul 3 (.k 64))
private noncomputable def fr114:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr115:FQ.R:=.le (.mul 4 (.k 64)) (.v 15)
private noncomputable def fr116:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr117:FQ.R:=.le (.mul 2 (.k 64)) (.v 16)
private noncomputable def fr118:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr119:FQ.R:=.eq (.v 16) (.mul 3 (.k 64))
private noncomputable def fr120:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr121:FQ.R:=.le (.mul 4 (.k 64)) (.v 16)
private noncomputable def fr122:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fr123:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr124:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr126:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 13)
private noncomputable def fr127:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr128:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr129:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr130:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr131:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr132:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr133:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr134:FQ.R:=.le (.mul (-5) (.k 64)) (.v 13)
private noncomputable def fr135:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr136:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr137:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr138:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def fr139:FQ.R:=.le (.mul 4 (.k 64)) (.v 12)
private noncomputable def fr140:FQ.R:=.le (.mul 6 (.k 64)) (.v 14)
private noncomputable def fr141:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr142:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr143:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fr144:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr145:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def fr146:FQ.R:=.le (.v 1) (.mul 2 (.k 64))
private noncomputable def fr147:FQ.R:=.le (.v 1) (.mul 3 (.k 64))

private noncomputable def fr149:FQ.R:=.le (.mul 4 (.v 15)) (.v 12)
private noncomputable def fr150:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr151:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr152:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr153:FQ.R:=.le (.mul 9 (.k 64)) (.v 13)
private noncomputable def fr154:FQ.R:=.le (.v 17) (.mul 3 (.k 64))

private noncomputable def fr156:FQ.R:=.eq (.v 15) (.k 64)
private noncomputable def fr157:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 15)) (.k 64))
private noncomputable def fr158:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr159:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 12)
private noncomputable def fr160:FQ.R:=.eq (.v 16) (.k 64)
private noncomputable def fr161:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr162:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr163:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr164:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr165:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr166:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr167:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr168:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr169:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr170:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr171:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr172:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr173:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr174:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr175:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr176:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr177:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr178:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 18))) (.v 13)
private noncomputable def fr179:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr180:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 19))
private noncomputable def fr181:FQ.R:=.le (.sub (.v 15) (.v 19)) (.v 15)
private noncomputable def fr182:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr183:FQ.R:=.le (.sub (.v 18) (.k 64)) (.v 12)
private noncomputable def fr184:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr185:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.k 64))
private noncomputable def fr186:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 12)
private noncomputable def fr187:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr188:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def fr189:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr190:FQ.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def fr191:FQ.R:=.le (.mul 4 (.v 15)) (.v 16)
private noncomputable def fr192:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr193:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr194:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr195:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr196:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))


private noncomputable def fr200:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr201:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr202:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr203:FQ.R:=.le (.mul (-9) (.k 64)) (.v 13)



private noncomputable def fr207:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 6 (.k 64))
private noncomputable def fr208:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr209:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fr210:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 28))
private noncomputable def fr211:FQ.R:=.le (.mul 2 (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr212:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr213:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fr214:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr215:FQ.R:=.le (.mul 0 (.k 64)) (.v 13)
private noncomputable def fr216:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr217:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr218:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr219:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr220:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr221:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr222:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr224:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr225:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr226:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr227:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr228:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr229:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def fr230:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fr231:FQ.R:=.le (.v 0) (.k 53)
private noncomputable def fr232:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 1)
private noncomputable def fr233:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr234:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr235:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr236:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr237:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr238:FQ.R:=.le (.v 9) (.k 194)
private noncomputable def fr239:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 9)
private noncomputable def fr240:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr241:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr242:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr243:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr244:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr245:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr246:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr247:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr248:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def fr249:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr250:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 7)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr251:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 7))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr252:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def fr253:FQ.R:=.le (.v 6) (.k 194)
private noncomputable def fr254:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr255:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr256:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr257:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr258:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr260:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)

private noncomputable def fr262:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr263:FQ.R:=.eq (.v 16) (.mul 2 (.k 64))
private noncomputable def fr264:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def fr265:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def fr266:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr267:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def fr268:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def fr269:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr270:FQ.R:=.eq (.v 5) (.mul 2 (.k 64))
private noncomputable def fr271:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr272:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fr273:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 0)
private noncomputable def fr274:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 42))
private noncomputable def fr275:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr276:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr277:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr278:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr279:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr280:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def fr281:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def fr282:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 17)))
private noncomputable def fr283:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def fr284:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr285:FQ.R:=.le (.sub (.v 15) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr286:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr287:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 7)))
private noncomputable def fr288:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr289:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr290:FQ.R:=.le (.sub (.v 5) (.v 7)) (.mul 2 (.k 0))
private noncomputable def fr291:FQ.R:=.le (.sub (.v 15) (.v 17)) (.v 15)
private noncomputable def fr292:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 17))
private noncomputable def fr293:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def fr294:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def fr295:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr296:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr109,fr110],[1,1]⟩,⟨[fr165,fr174],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr143,fr144,fr145],[4,1,1]⟩,⟨[fr143,fr144,fr146],[4,1,1]⟩,⟨[fr143,fr144,fr147],[4,1,1]⟩,⟨[fr173,fr174,fr175],[1,1,1]⟩,⟨[fr173,fr273,fr274],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr106,fr67],[1,(-1)]⟩,⟨[fr106,fr77],[1,1]⟩,⟨[fr19,fr106],[(-1),1]⟩,⟨[fr19,fr67],[1,(-1)]⟩,⟨[fr19,fr77],[1,1]⟩,⟨[fr20,fr122],[1,1]⟩,⟨[fr20,fr106],[1,1]⟩,⟨[fr67,fr77],[1,1]⟩,⟨[fr77,fr106],[1,1]⟩,⟨[fr77,fr122],[1,1]⟩,⟨[fr77,fr67],[1,1]⟩,⟨[fr129,fr106],[1,1]⟩,⟨[fr129,fr122],[1,1]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr129,fr67],[1,1]⟩,⟨[fr131,fr106],[1,1]⟩,⟨[fr131,fr122],[1,1]⟩,⟨[fr131,fr67],[1,1]⟩]
private theorem frk3:FQ.allOk 3 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr25,fr68,fr163,fr164,fr165,fr166],[4,1,1,1,3,2]⟩,⟨[fr223,fr224,fr225,fr226,fr227,fr228],[2,2,(-1),1,1,4]⟩,⟨[fr229,fr230,fr207,fr231,fr166,fr232],[4,8,(-1),4,4,8]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr219,fr68,fr56,fr34,fr220,fr221,fr222],[5,3,3,3,4,1,6]⟩,⟨[fr219,fr2,fr255,fr256,fr60,fr257],[2,1,1,1,(-3),1]⟩,⟨[fr219,fr34,fr221,fr270,fr246,fr271,fr272],[7,6,2,(-8),3,3,12]⟩,⟨[fr219,fr2,fr255,fr60,fr257,fr256],[2,1,1,(-3),1,1]⟩,⟨[fr277,fr255,fr60,fr257,fr278],[1,1,(-5),1,1]⟩,⟨[fr219,fr68,fr56,fr34,fr221,fr280,fr281],[5,3,3,3,1,(-4),6]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr34,fr56,fr57,fr58,fr7,fr59,fr60,fr61,fr62],[5,42,(-10),1,60,2,(-42),80,80]⟩,⟨[fr7,fr25,fr38,fr68,fr69,fr70,fr71,fr72,fr73],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr25,fr38,fr24,fr68,fr192,fr193,fr194,fr195,fr196],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr25,fr38,fr24,fr68,fr192,fr193,fr194,fr195,fr197],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr240,fr241,fr242,fr243,fr244,fr245,fr246,fr247],[14,4,12,8,(-3),6,6,12]⟩,⟨[fr68,fr287,fr277,fr288,fr289,fr290,fr278],[3,1,3,1,2,1,2]⟩]
private theorem frk7:FQ.allOk 8 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr240,fr248,fr249,fr244,fr250,fr251,fr246,fr252,fr253,fr162],[336,76,152,23,8,8,168,412,16,164]⟩]
private theorem frk8:FQ.allOk 9 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[1,297784,4892872,513514,20,249133,2077499,941157,5406737,941758,7344739,601,(-4169675),377374,171865,278021]⟩,⟨[fr0,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[1,297784,4892872,513514,249133,2077499,941157,5406737,941758,7344739,601,(-4169675),377374,171865,20,278021]⟩,⟨[fr0,fr1,fr23,fr40,fr2,fr3,fr4,fr5,fr27,fr86,fr28,fr87,fr11,fr88,fr89,fr90],[4,1191136,1509496,29686088,40891304,2054056,80,996532,8309996,8776392,25086848,20602564,25396384,7461179,687460,1112084]⟩,⟨[fr0,fr1,fr23,fr40,fr2,fr3,fr5,fr27,fr86,fr28,fr87,fr11,fr88,fr89,fr16,fr17],[4,1191136,1509496,29686088,40891304,2054056,996532,8309996,8776392,25086848,20602564,25396384,7461179,687460,80,1112084]⟩,⟨[fr0,fr1,fr23,fr40,fr2,fr3,fr4,fr5,fr27,fr86,fr28,fr87,fr11,fr89,fr91,fr92],[4,1191136,1509496,29686088,40891304,2054056,80,996532,8309996,8776392,25086848,20602564,25396384,687460,6349095,1112084]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr23,fr24,fr25,fr3,fr4,fr5,fr26,fr27,fr28,fr10,fr29,fr30,fr31,fr32,fr33],[1,297784,377374,154776887,187812798,513514,20,249133,2194098,2077499,126205354,39090219,3174548,(-7391665),171865,278021,3174548]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr34,fr3,fr4,fr35,fr36,fr28,fr9,fr10,fr30,fr31,fr32,fr37],[18,5360112,6792732,122359589,383824675,35543384,9243252,360,2406895,12794390,42742645,27562784,285737982,(-44355022),3093570,5004378,2077499]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr38,fr34,fr3,fr4,fr36,fr9,fr10,fr30,fr31,fr32,fr39,fr37],[54,16080336,20378196,258105992,1267004985,185993415,34423302,27729756,1080,67265910,39364242,914979426,(-142692646),9280710,15013134,2406895,6232497]⟩,⟨[fr0,fr1,fr23,fr40,fr2,fr3,fr4,fr41,fr6,fr7,fr28,fr9,fr30,fr31,fr32,fr39,fr42],[12,3573408,4528488,6753412,92370648,6162168,240,132980808,24929988,16397232,106289544,46293192,(-59458345),2062380,3336252,996532,147928788]⟩,⟨[fr0,fr1,fr23,fr24,fr2,fr25,fr34,fr3,fr4,fr41,fr27,fr10,fr30,fr31,fr32,fr43,fr44],[2,595568,754748,3496655,2662844,21146268,2732872,1027028,40,2491330,6349096,29637458,(-4576468),343730,556042,2194098,249133]⟩,⟨[fr0,fr1,fr23,fr40,fr2,fr3,fr4,fr41,fr6,fr7,fr8,fr9,fr10,fr30,fr31,fr32,fr45],[2,595568,754748,3735793,1813488,1027028,40,7473990,4154998,6866176,5832016,6866176,9706818,(-4576468),343730,556042,249133]⟩,⟨[fr0,fr1,fr23,fr25,fr46,fr3,fr4,fr47,fr27,fr8,fr10,fr30,fr31,fr32,fr43,fr48,fr49],[2,595568,754748,11185756,2404,1027028,40,1314491,5018876,2660440,22165872,(-4576468),343730,556042,863878,3735793,249133]⟩,⟨[fr0,fr1,fr23,fr3,fr4,fr41,fr27,fr28,fr30,fr31,fr32,fr43,fr50,fr51,fr52,fr53,fr54],[174,51814416,65663076,89351436,3480,3150664885,552371352,2137710061,(-671232316),29904510,48375654,190886526,48982531,1660967274,54615920,745990895,767937595]⟩,⟨[fr0,fr1,fr23,fr40,fr2,fr3,fr4,fr41,fr27,fr30,fr31,fr32,fr39,fr43,fr50,fr53,fr55],[300,89335200,113212200,3921766705,182828610,154054200,6000,3533363130,952364400,(-685177690),51559500,83406300,258502,329114700,36982197,4971898200,578664900]⟩,⟨[fr0,fr1,fr23,fr2,fr25,fr3,fr4,fr41,fr27,fr10,fr30,fr31,fr32,fr43,fr50,fr51,fr63],[75,22333800,28303050,296308308,811004540,38513550,1500,48080,238091100,1026989545,(-78198685),12889875,20851575,82278675,601,476170180,18683773]⟩,⟨[fr0,fr1,fr23,fr2,fr3,fr4,fr41,fr6,fr7,fr8,fr9,fr30,fr31,fr32,fr39,fr50,fr64],[295,87846280,111325330,1225946525,151486630,5900,417460045,612862205,4474011170,1457961260,2444516615,(-581610165),50700175,82016195,18683773,8721458,2764436905]⟩,⟨[fr0,fr1,fr23,fr40,fr2,fr3,fr4,fr41,fr6,fr7,fr28,fr9,fr10,fr30,fr31,fr32,fr65],[2,595568,754748,5434505,10929452,1027028,40,17439310,4154998,2732872,8266608,7715532,4724158,(-4576468),343730,556042,249133]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr3,fr35,fr27,fr66,fr28,fr9,fr10,fr29,fr30,fr31,fr16,fr17],[84,25013856,31699416,503518867,1458561970,43135176,6665829,60419172,4753781,443475922,234765546,968843226,6665829,(-148445264),14436660,1680,23353764]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr34,fr3,fr4,fr35,fr36,fr28,fr9,fr10,fr74,fr75,fr76,fr37],[18,5360112,6792732,122359589,383824675,35543384,9243252,360,2406895,12794390,42742645,27562784,285737982,(-44355022),3093570,5004378,2077499]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr34,fr3,fr4,fr6,fr36,fr28,fr9,fr10,fr74,fr75,fr76,fr39],[6,1786704,2264244,16566061,86070858,362313,3081084,120,12464994,7473990,14433438,7836303,73964394,(-11238074),1031190,1668126,498266]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr38,fr34,fr3,fr4,fr35,fr36,fr9,fr10,fr78,fr79,fr37,fr76],[18,5360112,6792732,79616944,383824675,42742645,35543384,9243252,360,2406895,12794390,27562784,285737982,44355022,3093570,2077499,5004378]⟩,⟨[fr0,fr1,fr23,fr40,fr3,fr4,fr41,fr27,fr8,fr66,fr28,fr78,fr79,fr43,fr42,fr53,fr76],[12,3573408,4528488,40872484,6162168,240,147928788,35875152,16397232,996532,107049092,59458345,2062380,34861932,147928788,91826836,3336252]⟩,⟨[fr0,fr1,fr23,fr2,fr3,fr4,fr6,fr66,fr78,fr79,fr42,fr80,fr81,fr82,fr83,fr84,fr76],[12,3573408,4528488,57276928,6162168,240,1013220,996532,59458345,2062380,147928788,198875928,147928788,88147536,164318808,312254808,3336252]⟩,⟨[fr0,fr1,fr23,fr24,fr2,fr25,fr34,fr3,fr4,fr41,fr27,fr10,fr78,fr79,fr43,fr44,fr76],[2,595568,754748,3496655,2662844,21146268,2732872,1027028,40,2491330,6349096,29637458,4576468,343730,2194098,249133,556042]⟩,⟨[fr0,fr1,fr23,fr40,fr2,fr25,fr3,fr4,fr41,fr6,fr7,fr9,fr10,fr78,fr79,fr45,fr76],[2,595568,754748,3735793,7645504,11664032,1027028,40,7473990,4154998,12698192,12698192,9706818,4576468,343730,249133,556042]⟩,⟨[fr0,fr1,fr23,fr25,fr46,fr3,fr4,fr47,fr27,fr8,fr10,fr78,fr79,fr43,fr48,fr49,fr76],[2,595568,754748,11185756,2404,1027028,40,1314491,5018876,2660440,22165872,4576468,343730,863878,3735793,249133,556042]⟩,⟨[fr0,fr1,fr23,fr40,fr2,fr3,fr4,fr41,fr6,fr7,fr66,fr28,fr9,fr78,fr79,fr50,fr76],[300,89335200,113212200,100735755,3414337576,154054200,6000,2958575760,617045652,391318656,258502,2672748720,1149574740,685177690,51559500,36982197,83406300]⟩,⟨[fr0,fr1,fr23,fr40,fr2,fr3,fr4,fr41,fr6,fr7,fr28,fr9,fr10,fr78,fr79,fr65,fr76],[2,595568,754748,5434505,10929452,1027028,40,17439310,4154998,2732872,8266608,7715532,4724158,4576468,343730,249133,556042]⟩,⟨[fr98,fr23,fr40,fr2,fr68,fr99,fr4,fr5,fr27,fr100,fr101,fr102,fr103,fr96,fr104,fr105,fr76],[6,2264244,109674568,39613754,11608394,14689478,120,1494798,12464994,13164588,1786704,79008682,27515464,1031190,52784054,2004245,1668126]⟩,⟨[fr98,fr23,fr40,fr2,fr38,fr68,fr99,fr4,fr5,fr27,fr100,fr101,fr102,fr30,fr79,fr76,fr104],[6,2264244,82159104,39613754,27515464,11608394,14689478,120,1494798,12464994,13164588,1786704,79008682,1089325,1031190,1668126,52784054]⟩,⟨[fr98,fr23,fr40,fr2,fr68,fr99,fr4,fr5,fr27,fr100,fr103,fr30,fr79,fr111,fr104,fr112,fr76],[6,2264244,109674568,39613754,11608394,14689478,120,1494798,12464994,13164588,27515464,1089325,1031190,79008682,52784054,(-1786704),1668126]⟩,⟨[fr98,fr23,fr40,fr2,fr68,fr99,fr4,fr5,fr27,fr100,fr103,fr30,fr79,fr104,fr113,fr114,fr76],[6,2264244,109674568,39613754,11608394,14689478,120,1494798,12464994,13164588,27515464,1089325,1031190,52784054,(-78413114),595568,1668126]⟩,⟨[fr98,fr23,fr40,fr2,fr68,fr99,fr4,fr5,fr27,fr100,fr103,fr30,fr79,fr104,fr115,fr116,fr76],[6,2264244,109674568,39613754,11608394,14689478,120,1494798,12464994,13164588,27515464,1089325,1031190,52784054,77221978,1786704,1668126]⟩,⟨[fr98,fr40,fr2,fr38,fr68,fr99,fr4,fr5,fr27,fr100,fr101,fr123,fr124,fr125,fr126,fr13,fr76],[6,55934476,92397808,27515464,11608394,14689478,120,1494798,12464994,13164588,1786704,26559426,26224628,2004245,1031190,2264244,1668126]⟩,⟨[fr98,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr86,fr8,fr161,fr156,fr139,fr153,fr140,fr53,fr162],[1,297784,3951114,513514,20,249133,2077499,7344739,651,13693184,(-4169625),4724355,377374,171865,278021,16572994,7344088]⟩,⟨[fr98,fr1,fr40,fr2,fr3,fr4,fr5,fr6,fr161,fr156,fr139,fr153,fr140,fr53,fr167,fr82,fr168],[1,297784,13693184,17644949,513514,20,249133,2077499,9523559,4724355,377374,171865,278021,16572994,6349096,6349096,13693835]⟩,⟨[fr98,fr1,fr40,fr68,fr99,fr4,fr5,fr6,fr47,fr133,fr156,fr139,fr153,fr140,fr53,fr82,fr169],[3,893352,14687525,4714872,6255414,60,747399,6232497,26392027,1089325,14173065,1132122,515595,834063,20340026,19047288,32441172]⟩]
private theorem frk10:FQ.allOk 16 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr98,fr1,fr40,fr2,fr3,fr4,fr5,fr86,fr170,fr161,fr156,fr139,fr153,fr140,fr53,fr171,fr172],[1,297784,13693184,3951114,513514,20,249133,7344739,6349096,3174463,4724355,377374,171865,278021,16572994,13693835,2077499]⟩,⟨[fr98,fr1,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr133,fr156,fr139,fr153,fr140,fr80,fr82,fr176],[3,893352,14687525,32441172,4714872,6255414,60,747399,6232497,1089325,14173065,1132122,515595,834063,20340026,19047288,26392027]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr93,fr23,fr40,fr2,fr38,fr3,fr4,fr5,fr6,fr35,fr7,fr36,fr86,fr94,fr95,fr96,fr97,fr92],[4,1509496,54772735,82096392,66291975,2054056,80,996531,8309996,1,3982587,1,29378968,1191136,33086476,687460,25396380,1112084]⟩,⟨[fr93,fr23,fr40,fr2,fr25,fr46,fr68,fr99,fr4,fr5,fr6,fr36,fr94,fr95,fr107,fr96,fr108,fr92],[15,5660610,205397760,83029779,35613458,47430601,55413012,63115722,300,3736995,31162485,31745480,4466760,91953597,4015086,2577975,79176081,4170315]⟩,⟨[fr93,fr23,fr40,fr2,fr25,fr46,fr68,fr99,fr4,fr5,fr6,fr36,fr94,fr95,fr107,fr96,fr108,fr76],[15,5660610,205397760,83029779,35613458,47430601,55413012,63115722,300,3736995,31162485,31745480,4466760,91953597,8185401,2577975,79176081,4170315]⟩,⟨[fr93,fr23,fr40,fr2,fr25,fr46,fr68,fr99,fr4,fr5,fr6,fr36,fr94,fr95,fr30,fr79,fr76,fr108],[15,5660610,205397760,83029779,35613458,47430601,55413012,63115722,300,3736995,31162485,31745480,4466760,91953597,15919326,2577975,4170315,79176081]⟩,⟨[fr93,fr23,fr40,fr2,fr25,fr46,fr68,fr99,fr4,fr5,fr6,fr36,fr30,fr79,fr117,fr108,fr118,fr76],[15,5660610,205397760,83029779,35613458,47430601,55413012,63115722,300,3736995,31162485,31745480,15919326,2577975,91953597,79176081,(-4466760),4170315]⟩,⟨[fr93,fr23,fr40,fr2,fr25,fr46,fr68,fr99,fr4,fr5,fr6,fr36,fr30,fr79,fr108,fr119,fr120,fr76],[15,5660610,205397760,83029779,35613458,47430601,55413012,63115722,300,3736995,31162485,31745480,15919326,2577975,79176081,(-90464677),1488920,4170315]⟩,⟨[fr93,fr23,fr40,fr2,fr25,fr46,fr68,fr99,fr4,fr5,fr6,fr36,fr30,fr79,fr108,fr121,fr116,fr76],[15,5660610,205397760,83029779,35613458,47430601,55413012,63115722,300,3736995,31162485,31745480,15919326,2577975,79176081,87486837,4466760,4170315]⟩,⟨[fr93,fr23,fr40,fr2,fr38,fr3,fr4,fr35,fr27,fr100,fr36,fr94,fr127,fr124,fr128,fr126,fr78,fr76],[1,377374,12518058,24798988,14877162,513514,20,249133,2077499,1446699,249133,297784,4426571,925993,10334335,171865,2056430,278021]⟩,⟨[fr93,fr23,fr40,fr2,fr3,fr4,fr35,fr27,fr100,fr36,fr94,fr103,fr127,fr124,fr128,fr130,fr31,fr76],[1,377374,27395220,24798988,513514,20,249133,2077499,1446699,249133,297784,14877162,4426571,925993,10334335,1540835,171865,278021]⟩,⟨[fr93,fr23,fr40,fr2,fr3,fr4,fr35,fr27,fr100,fr36,fr94,fr103,fr127,fr124,fr128,fr132,fr79,fr76],[1,377374,27395220,24798988,513514,20,249133,2077499,1446699,249133,297784,14877162,4426571,925993,10334335,1540835,171865,278021]⟩,⟨[fr98,fr1,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr7,fr100,fr102,fr133,fr13,fr141,fr134,fr142,fr137],[6,1786704,82159104,12098290,9429744,12510828,120,1494798,12464994,2585476,40680052,77221978,2178650,2264244,26392027,1031190,26392027,1668126]⟩,⟨[fr98,fr1,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr7,fr100,fr102,fr133,fr13,fr134,fr142,fr141,fr137],[6,1786704,82159104,12098290,9429744,12510828,120,1494798,12464994,2585476,40680052,77221978,2178650,2264244,1031190,26392027,26392027,1668126]⟩,⟨[fr98,fr1,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr7,fr100,fr102,fr133,fr152,fr138,fr150,fr142,fr17],[6,1786704,82159104,12098290,9429744,12510828,120,1494798,12464994,2585476,40680052,77221978,2178650,26392027,2264244,1031190,26392027,1668126]⟩,⟨[fr98,fr1,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr7,fr100,fr102,fr133,fr138,fr150,fr142,fr152,fr17],[6,1786704,82159104,12098290,9429744,12510828,120,1494798,12464994,2585476,40680052,77221978,2178650,2264244,1031190,26392027,26392027,1668126]⟩,⟨[fr98,fr1,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr7,fr100,fr133,fr156,fr138,fr153,fr142,fr157,fr17],[6,1786704,82159104,12098290,9429744,12510828,120,1494798,12464994,2585476,40680052,2178650,28346130,2264244,1031190,26392027,26392027,1668126]⟩,⟨[fr98,fr1,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr133,fr156,fr139,fr153,fr142,fr140,fr53,fr82,fr157],[6,1786704,82159104,12098290,9429744,12510828,120,1494798,12464994,2178650,28346130,2264244,1031190,26392027,1668126,40680052,38094576,26392027]⟩,⟨[fr98,fr1,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr133,fr156,fr139,fr153,fr142,fr140,fr80,fr82,fr157],[6,1786704,82159104,12098290,9429744,12510828,120,1494798,12464994,2178650,28346130,2264244,1031190,26392027,1668126,40680052,38094576,26392027]⟩,⟨[fr93,fr1,fr40,fr25,fr68,fr4,fr5,fr6,fr27,fr36,fr95,fr200,fr201,fr202,fr74,fr13,fr203,fr76],[16,4764544,146457092,39843346,137051480,320,3986128,4160979,29079005,14475842,98629708,72633852,13276038,(-87109694),19635822,6037984,2749840,4448336]⟩]
private theorem frk12:FQ.allOk 17 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr93,fr1,fr23,fr40,fr25,fr68,fr99,fr4,fr5,fr6,fr36,fr95,fr200,fr202,fr208,fr209,fr137,fr210],[18,5360112,6792732,203800262,71215492,151891678,4582474,360,4484394,37394982,38094576,147703218,78276228,(-116370804),22663109,3093570,5004378,35599178]⟩,⟨[fr93,fr1,fr23,fr40,fr2,fr68,fr99,fr4,fr5,fr27,fr36,fr95,fr200,fr202,fr208,fr209,fr137,fr211],[2,595568,754748,17303058,4944252,14504018,310582,40,498266,4154998,1462732,8697218,7610232,(-9072964),1875269,343730,556042,2473078]⟩,⟨[fr93,fr1,fr40,fr2,fr25,fr68,fr4,fr5,fr6,fr27,fr36,fr95,fr200,fr202,fr212,fr13,fr213,fr90],[10,2977840,94854692,13276038,13285558,79019156,200,2491330,5089869,15685121,10706906,58324558,42077148,(-52784054),10612884,3773740,1718650,2780210]⟩,⟨[fr93,fr1,fr23,fr40,fr2,fr25,fr68,fr4,fr5,fr6,fr27,fr36,fr95,fr200,fr202,fr214,fr215,fr17],[10,2977840,3773740,94854692,13276038,13285558,79019156,200,2491330,5089869,15685121,10706906,58324558,42077148,(-52784054),10612884,1718650,2780210]⟩,⟨[fr93,fr1,fr40,fr38,fr3,fr4,fr35,fr100,fr36,fr216,fr202,fr217,fr160,fr218,fr13,fr31,fr32,fr37],[162,48241008,1370477473,449457188,83189268,3240,21662055,301809963,179922893,732668825,2133233092,438408746,2101136394,(-399195198),61134588,27842130,45039402,18697491]⟩,⟨[fr93,fr1,fr40,fr3,fr4,fr27,fr202,fr160,fr218,fr13,fr31,fr32,fr43,fr233,fr234,fr235,fr53,fr236],[6,1786704,22483168,3081084,120,19047288,21921926,72189982,(-13729404),2264244,1031190,1668126,6582294,14803000,37239468,747399,62198496,37594532]⟩,⟨[fr93,fr1,fr40,fr3,fr4,fr27,fr202,fr160,fr218,fr13,fr31,fr32,fr43,fr234,fr235,fr53,fr237,fr238],[82,24418288,950367192,42108148,1640,260312936,389668358,1166733826,(-53899835),30944668,14092930,22797722,89958018,86236948,30343141,1272748560,1340088932,40257376]⟩,⟨[fr93,fr1,fr40,fr2,fr46,fr3,fr4,fr27,fr202,fr160,fr13,fr31,fr32,fr43,fr234,fr53,fr237,fr239],[1,297784,5227836,9179601,5290885,513514,20,3174548,(-1058211),2607933,377374,171865,278021,1097049,4232674,12340320,4170276,249133]⟩,⟨[fr93,fr1,fr40,fr2,fr3,fr4,fr6,fr202,fr217,fr160,fr218,fr13,fr31,fr32,fr235,fr80,fr81,fr82],[6,1786704,82159104,22436468,3081084,120,12464994,21921926,52042468,72189982,(-13729404),2264244,1031190,1668126,747399,(-108731908),14447936,38094576]⟩,⟨[fr93,fr1,fr40,fr2,fr3,fr4,fr27,fr202,fr160,fr218,fr13,fr31,fr32,fr43,fr254,fr53,fr237,fr236],[2,595568,37351688,34791632,1027028,40,6349096,(-3857766),1733178,3797338,754748,343730,556042,2194098,249133,38128648,33495224,1366436]⟩,⟨[fr93,fr1,fr40,fr2,fr46,fr3,fr4,fr27,fr95,fr202,fr218,fr13,fr31,fr32,fr43,fr53,fr237,fr239],[4,1191136,54772736,70579796,12698192,2054056,80,12698192,6498964,(-12698192),6349011,1509496,687460,1112084,4388196,66291976,42077148,996532]⟩,⟨[fr93,fr1,fr40,fr3,fr4,fr27,fr103,fr216,fr202,fr160,fr218,fr13,fr31,fr32,fr43,fr258,fr259,fr260],[3,893352,19672434,1540542,60,9523644,49495418,28762586,78451455,56025631,(-10601697),1132122,515595,834063,3291147,11573298,223564,747399]⟩,⟨[fr93,fr1,fr23,fr40,fr38,fr3,fr4,fr35,fr100,fr36,fr216,fr202,fr217,fr160,fr132,fr75,fr37,fr76],[162,48241008,61134588,1370477473,449457188,83189268,3240,21662055,301809963,179922893,732668825,2133233092,438408746,2101136394,399195198,27842130,18697491,45039402]⟩,⟨[fr93,fr1,fr23,fr40,fr25,fr46,fr3,fr4,fr27,fr202,fr217,fr160,fr132,fr75,fr43,fr234,fr235,fr76],[6,1786704,2264244,37286168,41422504,7988532,3081084,120,19047288,21921926,29606000,72189982,13729404,1031190,6582294,22436468,747399,1668126]⟩,⟨[fr93,fr1,fr23,fr40,fr2,fr46,fr3,fr4,fr27,fr216,fr202,fr160,fr132,fr75,fr43,fr254,fr53,fr76],[6,1786704,2264244,78559840,3889224,4099308,3081084,120,19047288,33495224,88912374,72189982,13729404,1031190,6582294,747399,114385944,1668126]⟩,⟨[fr93,fr1,fr23,fr40,fr3,fr4,fr27,fr103,fr216,fr202,fr160,fr132,fr75,fr43,fr258,fr259,fr260,fr76],[3,893352,1132122,19672434,1540542,60,9523644,49495418,28762586,78451455,56025631,10601697,515595,3291147,11573298,223564,747399,834063]⟩,⟨[fr93,fr1,fr23,fr40,fr3,fr4,fr35,fr100,fr36,fr103,fr216,fr202,fr217,fr160,fr79,fr262,fr37,fr76],[162,48241008,61134588,1819934661,83189268,3240,21662055,301809963,179922893,449457188,732668825,2133233092,438408746,2101136394,27842130,399195198,18697491,45039402]⟩,⟨[fr93,fr1,fr23,fr40,fr25,fr46,fr3,fr4,fr27,fr202,fr217,fr160,fr79,fr262,fr43,fr234,fr235,fr76],[6,1786704,2264244,37286168,41422504,7988532,3081084,120,19047288,21921926,29606000,72189982,1031190,13729404,6582294,22436468,747399,1668126]⟩,⟨[fr93,fr1,fr23,fr40,fr2,fr46,fr3,fr4,fr27,fr216,fr202,fr160,fr79,fr262,fr43,fr254,fr53,fr76],[6,1786704,2264244,78559840,3889224,4099308,3081084,120,19047288,33495224,88912374,72189982,1031190,13729404,6582294,747399,114385944,1668126]⟩,⟨[fr93,fr1,fr23,fr40,fr3,fr4,fr27,fr103,fr216,fr202,fr160,fr79,fr262,fr43,fr258,fr259,fr260,fr76],[3,893352,1132122,19672434,1540542,60,9523644,49495418,28762586,78451455,56025631,515595,10601697,3291147,11573298,223564,747399,834063]⟩,⟨[fr93,fr1,fr23,fr38,fr3,fr4,fr27,fr103,fr216,fr202,fr160,fr79,fr262,fr43,fr258,fr259,fr260,fr76],[3,893352,1132122,19672434,1540542,60,9523644,29822984,28762586,78451455,56025631,515595,10601697,3291147,11573298,223564,747399,834063]⟩,⟨[fr93,fr23,fr40,fr2,fr25,fr46,fr68,fr4,fr5,fr27,fr36,fr200,fr202,fr263,fr118,fr213,fr90,fr264],[5,1886870,47427346,6638019,4946156,1696623,39509578,100,1245665,10387495,3656830,21038574,(-26392027),(-30651199),(-1488920),859325,1390105,5306442]⟩,⟨[fr93,fr40,fr2,fr25,fr46,fr68,fr4,fr5,fr27,fr36,fr200,fr202,fr263,fr118,fr213,fr90,fr265,fr13],[5,47427346,6638019,4946156,1696623,39509578,100,1245665,10387495,3656830,21038574,(-26392027),(-30651199),(-1488920),859325,1390105,5306442,1886870]⟩,⟨[fr93,fr23,fr40,fr46,fr3,fr4,fr5,fr35,fr36,fr216,fr202,fr263,fr118,fr213,fr90,fr53,fr266,fr37],[2214,835506036,16699910177,1843768231,1136919996,44280,222887187,73160898,3833858258,12265976416,32471125542,25678773614,(-659293776),380509110,615538494,32858750458,5009893332,255532377]⟩,⟨[fr93,fr23,fr25,fr38,fr3,fr4,fr27,fr202,fr263,fr118,fr213,fr90,fr266,fr43,fr233,fr234,fr235,fr267],[30,11321220,2921769516,2944659836,15405420,600,95236440,1613390910,3359578950,(-8933520),5155950,8340630,632565000,32911470,537803480,474299500,60128793,112783596]⟩,⟨[fr93,fr23,fr46,fr4,fr27,fr216,fr202,fr263,fr118,fr213,fr90,fr53,fr266,fr43,fr234,fr235,fr268,fr246],[538,203027212,3067936544,10760,1707906824,399121352,1995256522,4775522834,(-160207792),92463370,149575298,5432364952,942825312,590212362,3483905820,38192319,57648916,276270532]⟩,⟨[fr93,fr23,fr40,fr46,fr3,fr4,fr27,fr216,fr202,fr263,fr118,fr213,fr90,fr53,fr266,fr43,fr268,fr269],[1,377374,10186755,3174548,7639176,20,3174548,3506429,7344739,5090333,(-297784),171865,278021,16572994,1042569,1097049,249133,7125662]⟩,⟨[fr93,fr23,fr40,fr2,fr3,fr4,fr27,fr216,fr275,fr263,fr118,fr213,fr90,fr53,fr266,fr43,fr254,fr276],[30,11321220,240088468,39942660,15405420,600,95236440,12456650,88912374,438620026,(-8933520),5155950,8340630,571929720,68647020,32911470,3736995,129905454]⟩,⟨[fr93,fr23,fr38,fr3,fr4,fr27,fr103,fr216,fr202,fr263,fr118,fr213,fr90,fr53,fr266,fr43,fr258,fr260],[3,1132122,19895998,1540542,60,9523644,29152292,28762586,78451455,55132279,(-893352),515595,834063,670692,10601697,3291147,11573298,747399]⟩,⟨[fr93,fr23,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr202,fr263,fr118,fr213,fr90,fr80,fr81,fr82,fr264],[5,1886870,68465920,27676593,18471004,21038574,100,1245665,10387495,(-26392027),(-30651199),(-1488920),859325,1390105,(-1289326),(-26392027),31745480,5306442]⟩,⟨[fr93,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr202,fr263,fr118,fr213,fr90,fr80,fr81,fr82,fr265,fr13],[5,68465920,27676593,18471004,21038574,100,1245665,10387495,(-26392027),(-30651199),(-1488920),859325,1390105,(-1289326),(-26392027),31745480,5306442,1886870]⟩,⟨[fr93,fr23,fr40,fr2,fr3,fr4,fr6,fr202,fr217,fr263,fr118,fr213,fr90,fr80,fr81,fr82,fr266,fr235],[6,2264244,82159104,22436468,3081084,120,12464994,21921926,52042468,70403278,(-1786704),1031190,1668126,(-108731908),14447936,38094576,13729404,747399]⟩]
private theorem frk13:FQ.allOk 17 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr93,fr23,fr40,fr2,fr25,fr68,fr4,fr5,fr6,fr27,fr36,fr200,fr202,fr119,fr120,fr213,fr90,fr279],[30,11321220,284564076,39828114,39856674,237057468,600,7473990,15269607,47055363,32120718,126231444,(-158352162),(-180929354),2977840,5155950,8340630,31838652]⟩,⟨[fr93,fr2,fr68,fr99,fr4,fr5,fr6,fr202,fr119,fr120,fr213,fr90,fr283,fr13,fr284,fr53,fr82,fr234],[42,454176408,22508658,44076246,840,10463586,87254958,88125150,366335258,4168976,7218330,11676882,(-21749775),15849708,398863428,431635614,266662032,88125150]⟩,⟨[fr93,fr40,fr2,fr25,fr68,fr99,fr4,fr5,fr26,fr202,fr119,fr120,fr213,fr90,fr283,fr13,fr172,fr295],[15,205397760,83029779,3867978,55413012,63115722,300,3736995,95236440,(-79176081),(-90464677),1488920,2577975,4170315,15919326,5660610,31162485,79176081]⟩,⟨[fr93,fr40,fr2,fr3,fr4,fr5,fr6,fr202,fr217,fr119,fr120,fr213,fr90,fr283,fr13,fr80,fr81,fr82],[3,41079552,31896273,1540542,60,747399,6232497,995643,21038574,15568783,297784,515595,834063,(-3127707),1132122,(-34435314),995643,19047288]⟩,⟨[fr93,fr23,fr40,fr38,fr3,fr4,fr6,fr35,fr27,fr36,fr216,fr202,fr217,fr119,fr120,fr213,fr90,fr296],[6,2264244,65201860,7973958,3081084,120,3908259,1494798,8556735,6993702,15462446,40888434,21117576,47082078,595568,1031190,1668126,9245010]⟩,⟨[fr93,fr23,fr40,fr2,fr68,fr4,fr5,fr6,fr27,fr36,fr216,fr200,fr202,fr217,fr121,fr116,fr213,fr90],[7,2641618,74975087,37680746,25597334,140,1743931,5555742,8986751,8823390,6281235,14595966,(-4575651),12200926,1205757,2084488,1203055,1946147]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr93,fr1,fr40,fr2,fr25,fr46,fr68,fr99,fr4,fr5,fr6,fr36,fr95,fr133,fr13,fr134,fr135,fr136,fr137],[60,17867040,821591040,332119116,142453832,189722404,94297440,125108280,1200,14947980,124649940,126981920,349947348,127354608,22642440,10311900,79176081,79176081,16681260]⟩,⟨[fr93,fr1,fr40,fr2,fr25,fr46,fr68,fr99,fr4,fr5,fr6,fr36,fr95,fr133,fr138,fr150,fr135,fr151,fr17],[60,17867040,821591040,332119116,142453832,189722404,94297440,125108280,1200,14947980,124649940,126981920,349947348,127354608,22642440,10311900,79176081,79176081,16681260]⟩,⟨[fr93,fr1,fr40,fr2,fr25,fr46,fr68,fr99,fr4,fr5,fr6,fr36,fr95,fr133,fr138,fr153,fr135,fr154,fr17],[60,17867040,821591040,332119116,142453832,189722404,94297440,125108280,1200,14947980,124649940,126981920,349947348,127354608,22642440,10311900,79176081,79176081,16681260]⟩,⟨[fr93,fr1,fr40,fr2,fr25,fr46,fr68,fr99,fr4,fr5,fr6,fr36,fr95,fr133,fr154,fr138,fr153,fr135,fr17],[60,17867040,821591040,332119116,142453832,189722404,94297440,125108280,1200,14947980,124649940,126981920,349947348,127354608,79176081,22642440,10311900,79176081,16681260]⟩,⟨[fr93,fr1,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr7,fr36,fr8,fr133,fr158,fr159,fr160,fr153,fr135,fr140],[3,893352,27121782,13954914,4714872,6255414,60,747399,6232497,8495946,4528488,13957770,2598821,4886777,1132122,5116089,515595,1132122,834063]⟩,⟨[fr98,fr40,fr2,fr68,fr99,fr4,fr5,fr7,fr27,fr100,fr101,fr133,fr186,fr111,fr187,fr188,fr142,fr157,fr189],[6,82159104,12098290,9429744,12510828,120,1494798,27515464,12464994,40680052,1786704,2178650,2264244,8216838,1668126,1031190,23298457,17697961,3093570]⟩,⟨[fr98,fr40,fr2,fr68,fr99,fr4,fr5,fr6,fr27,fr8,fr101,fr133,fr158,fr111,fr187,fr188,fr149,fr191,fr189],[3,27951108,16219158,4714872,6255414,60,747399,3273075,2959422,13128444,893352,1089325,10170013,4108419,834063,515595,1132122,1668126,1546785]⟩,⟨[fr93,fr2,fr68,fr99,fr4,fr5,fr282,fr202,fr119,fr120,fr213,fr90,fr283,fr13,fr284,fr53,fr82,fr285,fr172],[3,41253687,2866692,4407234,60,747399,8812515,8812515,31202527,297784,515595,834063,(-924090),1132122,41079552,32090046,19047288,8812515,6232497]⟩,⟨[fr93,fr2,fr3,fr4,fr5,fr6,fr282,fr202,fr119,fr120,fr213,fr90,fr283,fr13,fr284,fr53,fr82,fr285,fr286],[3,67625627,1540542,60,747399,6232497,22034217,22034217,57645931,297784,515595,834063,(-3127707),1132122,63115722,57064372,19047288,22034217,7345390]⟩,⟨[fr93,fr40,fr25,fr68,fr99,fr4,fr5,fr6,fr291,fr216,fr119,fr120,fr213,fr90,fr283,fr13,fr82,fr292,fr293],[84,1001404452,46324344,316478784,359613960,1680,20927172,174509916,446469012,148823004,(-215122100),8337952,14436660,23353764,(-23239767),31699416,533324064,446469012,461883804]⟩,⟨[fr93,fr40,fr2,fr3,fr4,fr5,fr6,fr291,fr202,fr119,fr120,fr213,fr90,fr283,fr13,fr53,fr82,fr292,fr294],[12,164318208,211739388,6162168,240,2989596,24929988,38094576,(-38094576),(-21879164),1191136,2062380,3336252,19047033,4528488,198875928,76189152,38094576,126231444]⟩]
private theorem frk15:FQ.allOk 18 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr93,fr40,fr2,fr25,fr46,fr3,fr4,fr5,fr27,fr36,fr94,fr161,fr133,fr13,fr159,fr117,fr177,fr178,fr135,fr179],[20,273863680,100436092,19784624,90940788,10270280,400,4982660,41549980,14627320,5955680,(-83405520),84154296,2588193,4959287,122604796,5560420,3437300,16080127,10311900]⟩,⟨[fr93,fr40,fr2,fr25,fr46,fr3,fr4,fr5,fr6,fr36,fr94,fr161,fr133,fr183,fr117,fr177,fr178,fr184,fr185,fr179],[6,82159104,23304710,593148,8733064,3081084,120,1494798,12464994,12698192,1786704,(-25021656),21833230,2264244,29648094,1668126,1031190,8532647,5196395,5357814]⟩,⟨[fr93,fr40,fr2,fr25,fr68,fr99,fr4,fr5,fr6,fr7,fr36,fr8,fr94,fr133,fr183,fr117,fr177,fr178,fr190,fr179],[3,32546905,13192897,4663106,4714872,6255414,60,747399,6232497,21632243,10715628,8532647,893352,4661201,1132122,14824047,834063,515595,1668126,2678907]⟩]
private theorem frk16:FQ.allOk 19 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr93,fr40,fr2,fr3,fr4,fr5,fr6,fr7,fr36,fr8,fr180,fr181,fr94,fr161,fr133,fr159,fr117,fr177,fr178,fr135,fr182],[1,12149805,3991977,513514,20,249133,2077499,599653,1801790,1543379,1931874,1931874,297784,(-4170276),3692801,377374,5103137,278021,171865,933416,515595]⟩]
private theorem frk17:FQ.allOk 20 frc17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG64_psi_2_63:MixRules62 .psi 64 ⟨18158463,17644949,-16572994,4170276,9523559,-13693234,-3174463,0,297784,50,249133,2077499,-4724355,20,377374,0,171865⟩ 278021:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos um ut ez erz az z0x0 z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz av ezr erz z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz re ut ue erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases step53 p (219) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 a (3) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 7 ζ h.q.hc h.q.hL h.bi h.cz h.limit ut ez z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit ut z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.he.1 h.q.hv.2 z0x0 d2x3 d3x0 d4x0 d5x0 d5x1 vr
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 9 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.pay.floor ut rb ez ezr erz az z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz z0x0 z0x1 d0x1 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 av ez ezr erz z0x0 z0x1 d0x1 d1x0
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 16 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 20 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz re ut ue erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have nhp:=hp
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor un av uk cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 23 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d1x0
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 24 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d1x0
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 25 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 26 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 27 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 5 z0x0 d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 6 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 5 z0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 28 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 7 d0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 8 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 9 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 10 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x2 d0x0 d1x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 11 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 12 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 0 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 1 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 2 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 3 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1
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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 14 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 29 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un uk ue hk g0x0 wax0 wax2 d2x2 d3x0 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·rcases nearDiv53 nuq2 with d7x0|⟨d7x0,d7x1⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d0x0 d2x2 d3x0 d5x0 d7x0
          ·rcases step53 k (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 h.q.hv.1 h.b0 h.so d4x0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 30 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax2 d2x2 d3x0 d4x0 d5x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 31 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax2 d2x2 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk ur hk g0x0 wax0 wax2 d2x2 d3x0 d5x0 d5x1
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 h.q.he.2 vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d3x0 d3x5 d5x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos ut av cm hk hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk17 0 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un av ue yn ya cm hk hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm hk hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv cm hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 6 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hs rv g0x0 y2 y d1x0 d1x1 d2x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 17 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (28) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x1 d1x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax2 d0x2
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (53) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·rcases step53 r (42) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 1 h.q.ha hg high.eq d1x1 d2x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 2 high.eq g0x0 wax0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 5 ζ h.q.hc h.q.he.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x2 d1x3 d3x0 d5x0
       ·rcases step53 p (194) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 6 ζ h.q.hc h.q.he.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d1x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 wax2 d0x2 d1x0 d1x2 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (53) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.he.2 lm high.eq g0x0 wax0 d1x1 d2x0 d3x0
      ·rcases step53 p (194) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.2 high.eq g0x0 wax0 d1x2 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 11 ζ h.q.hc h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 11 ζ h.q.hc h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x2 d1x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 15 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 15 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 16 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 19 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 20 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 21 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 22 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d1x0 d1x1
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 23 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz h.pay.pos h.pay.floor av lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x1
     ·rcases step53 p (53) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 24 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 g0x1 y y2 d1x0 d2x0 d2x1 d2x2 d2x3 d3x0
      ·rcases step53 b (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 25 ζ h.q.hL h.q.ha h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x2 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 26 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d3x0 d4x0
     ·rcases step53 r (85) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.ha lm g0x0 d0x0 d2x1 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (42) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 h.q.he.2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 27 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x3 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 28 ζ h.q.hL h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 28 ζ h.q.hL h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x1 d2x3
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 29 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 30 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0 d1x1
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x4 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 31 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 ie high.w2 d0x0 d0x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 ie high.w2 d0x0 d0x1 d2x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·rcases splitGap53 h.q.hp (by decide) (63) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 7 ζ h.q.hi h.b0 h.so h.cz h.pay.pos ay high.eq g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d2x0 d3x0 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 8 ζ h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ay high.eq g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d2x0 d3x0 d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 5 h.q.hv.1 ay ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 5 h.q.hv.1 ay ie lm high.eq d4x0 d5x1
       ·rcases step53 k (128) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 9 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ya lm g0x0 g0x1 y y2 d0x0 d0x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 10 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ya high.eq g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um high.eq g0x0 g0x1 y y2 d0x0 d0x1 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d2x1 d2x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 5 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
