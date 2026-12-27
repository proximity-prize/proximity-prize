import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsPointG64Psi63
set_option linter.all false
set_option Elab.async false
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
end ProofsPointG64Psi63

section ProofsPointG64Aux63
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18168937 (.sub (.v 0) (.v 1))) (.mul 17641456 (.v 1))) (.mul (-16569690) (.v 2))) (.mul 5183502 (.v 3))) (.mul 8507612 (.sub (.v 4) (.v 5)))) (.mul (-13690515) (.v 6))) (.mul (-532528) (.sub (.v 7) (.v 5)))) (.mul 4117170 (.v 8))) (.mul 249083 (.v 9))) (.mul 2899739 (.v 10))) (.mul 2116351 (.v 11))) (.mul 351873 (.v 12))) (.mul 97315 (.v 13))) (.mul 352725 (.v 14))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr4:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def Bfr16:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def Bfr17:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)

private noncomputable def Bfr19:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def Bfr20:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))


private noncomputable def Bfr23:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def Bfr24:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr25:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr26:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr27:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr28:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr29:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def Bfr30:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def Bfr31:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def Bfr32:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def Bfr33:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def Bfr34:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr35:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr36:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def Bfr37:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def Bfr38:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def Bfr39:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def Bfr40:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr41:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr42:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def Bfr43:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def Bfr44:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def Bfr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr46:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def Bfr47:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr48:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def Bfr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr50:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr51:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr52:FQ.R:=.le (.v 9) (.k 219)
private noncomputable def Bfr53:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr54:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def Bfr55:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def Bfr56:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def Bfr57:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def Bfr58:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr59:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 64)
private noncomputable def Bfr60:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def Bfr61:FQ.R:=.le (.v 6) (.k 219)
private noncomputable def Bfr62:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr63:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def Bfr64:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def Bfr65:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 9)
private noncomputable def Bfr66:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr67:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def Bfr68:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def Bfr69:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def Bfr70:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def Bfr71:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def Bfr72:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def Bfr73:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr74:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)

private noncomputable def Bfr76:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr77:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr78:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def Bfr79:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 64))
private noncomputable def Bfr80:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def Bfr81:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr82:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr83:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def Bfr84:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def Bfr85:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr86:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def Bfr87:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr88:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr89:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr90:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr91:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def Bfr92:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr93:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def Bfr94:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def Bfr95:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18168937 (.sub (.v 0) (.v 1))) (.mul 17641456 (.v 1))) (.mul (-16569690) (.v 2))) (.mul 5183502 (.v 3))) (.mul 8507612 (.sub (.v 4) (.v 5)))) (.mul (-13690515) (.v 6))) (.mul (-532528) (.sub (.v 7) (.v 5)))) (.mul 4117170 (.v 8))) (.mul 9782528 (.v 6))) (.mul 249083 (.v 9))) (.mul 2899739 (.v 10))) (.mul (-7574152) (.v 16))) (.mul 2116351 (.v 11))) (.mul 351873 (.v 12))) (.mul 97315 (.v 13))) (.mul 352725 (.v 14))) (.k 0)
private noncomputable def Bfr96:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 8)
private noncomputable def Bfr97:FQ.R:=.le (.k 64) (.v 16)
private noncomputable def Bfr98:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def Bfr99:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def Bfr100:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18168937 (.sub (.v 0) (.v 1))) (.mul 17641456 (.v 1))) (.mul (-16569690) (.v 2))) (.mul 5183502 (.v 3))) (.mul 8507612 (.sub (.v 4) (.v 5)))) (.mul (-13690515) (.v 6))) (.mul (-532528) (.sub (.v 7) (.v 5)))) (.mul 4117170 (.v 8))) (.mul 9782528 (.v 6))) (.mul 249083 (.v 9))) (.mul 2899739 (.v 10))) (.mul (-7574152) (.v 15))) (.mul 2116351 (.v 11))) (.mul 351873 (.v 12))) (.mul 97315 (.v 13))) (.mul 352725 (.v 14))) (.k 0)
private noncomputable def Bfr101:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr102:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 8)
private noncomputable def Bfr103:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def Bfr104:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def Bfr105:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr106:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def Bfr107:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr108:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def Bfr109:FQ.R:=.le (.v 4) (.k 70)
private noncomputable def Bfr110:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 4)
private noncomputable def Bfr111:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def Bfr112:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def Bfr113:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def Bfr114:FQ.R:=.le (.mul 2 (.k 64)) (.v 15)
private noncomputable def Bfr115:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def Bfr116:FQ.R:=.eq (.v 15) (.mul 3 (.k 64))
private noncomputable def Bfr117:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def Bfr118:FQ.R:=.le (.mul 4 (.k 64)) (.v 15)
private noncomputable def Bfr119:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def Bfr120:FQ.R:=.le (.mul 2 (.k 64)) (.v 16)
private noncomputable def Bfr121:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def Bfr122:FQ.R:=.eq (.v 16) (.mul 3 (.k 64))
private noncomputable def Bfr123:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def Bfr124:FQ.R:=.le (.mul 4 (.k 64)) (.v 16)
private noncomputable def Bfr125:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def Bfr126:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr127:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 13)
private noncomputable def Bfr128:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr129:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def Bfr130:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def Bfr131:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def Bfr132:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def Bfr133:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr134:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def Bfr135:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr136:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr137:FQ.R:=.le (.mul (-5) (.k 64)) (.v 13)
private noncomputable def Bfr138:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def Bfr139:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def Bfr140:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def Bfr141:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def Bfr142:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def Bfr143:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def Bfr144:FQ.R:=.le (.mul 4 (.k 64)) (.v 12)
private noncomputable def Bfr145:FQ.R:=.le (.mul 15 (.k 64)) (.v 14)
private noncomputable def Bfr146:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr147:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def Bfr148:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def Bfr149:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def Bfr150:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def Bfr151:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def Bfr152:FQ.R:=.le (.v 1) (.mul 2 (.k 64))
private noncomputable def Bfr153:FQ.R:=.le (.v 1) (.mul 3 (.k 64))

private noncomputable def Bfr155:FQ.R:=.le (.mul 4 (.v 15)) (.v 12)
private noncomputable def Bfr156:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def Bfr157:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def Bfr158:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def Bfr159:FQ.R:=.le (.mul 9 (.k 64)) (.v 13)
private noncomputable def Bfr160:FQ.R:=.le (.v 17) (.mul 3 (.k 64))

private noncomputable def Bfr162:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr163:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 5))
private noncomputable def Bfr164:FQ.R:=.le (.sub (.mul 4 (.v 6)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 7)
private noncomputable def Bfr165:FQ.R:=.le (.v 7) (.sub (.mul 4 (.v 6)) (.k 64))
private noncomputable def Bfr166:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def Bfr167:FQ.R:=.eq (.v 15) (.k 64)
private noncomputable def Bfr168:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 15)) (.k 64))
private noncomputable def Bfr169:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 15))
private noncomputable def Bfr170:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def Bfr171:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr172:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr173:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def Bfr174:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def Bfr175:FQ.R:=.eq (.v 16) (.k 64)
private noncomputable def Bfr176:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr177:FQ.R:=.eq (.v 2) (.sub (.v 3) (.v 5))
private noncomputable def Bfr178:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr179:FQ.R:=.le (.v 2) (.k 12)
private noncomputable def Bfr180:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 2)) (.v 5))
private noncomputable def Bfr181:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 3)
private noncomputable def Bfr182:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr183:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr184:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 12)
private noncomputable def Bfr185:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def Bfr186:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 18))) (.v 13)
private noncomputable def Bfr187:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def Bfr188:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def Bfr189:FQ.R:=.le (.sub (.v 18) (.k 64)) (.v 12)
private noncomputable def Bfr190:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def Bfr191:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.k 64))
private noncomputable def Bfr192:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 12)
private noncomputable def Bfr193:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def Bfr194:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def Bfr195:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def Bfr196:FQ.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def Bfr197:FQ.R:=.le (.mul 4 (.v 15)) (.v 16)
private noncomputable def Bfr198:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def Bfr199:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr200:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr201:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def Bfr202:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))


private noncomputable def Bfr205:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def Bfr206:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr207:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def Bfr208:FQ.R:=.le (.mul (-9) (.k 64)) (.v 13)




private noncomputable def Bfr213:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def Bfr214:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def Bfr215:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def Bfr216:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def Bfr217:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def Bfr218:FQ.R:=.le (.mul 0 (.k 64)) (.v 13)
private noncomputable def Bfr219:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def Bfr220:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def Bfr222:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def Bfr223:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr224:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr225:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def Bfr226:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def Bfr227:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def Bfr228:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def Bfr229:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def Bfr230:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def Bfr231:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def Bfr232:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def Bfr233:FQ.R:=.le (.v 9) (.k 194)
private noncomputable def Bfr234:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 9)
private noncomputable def Bfr235:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def Bfr236:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr237:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr238:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr239:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def Bfr240:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def Bfr241:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def Bfr242:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr243:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr244:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def Bfr245:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def Bfr246:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def Bfr247:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 7)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr248:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 7))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def Bfr249:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def Bfr250:FQ.R:=.le (.v 6) (.k 194)
private noncomputable def Bfr251:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr252:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr253:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def Bfr254:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr255:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr256:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr257:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr258:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def Bfr259:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr260:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))

private noncomputable def Bfr262:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr263:FQ.R:=.eq (.v 16) (.mul 2 (.k 64))
private noncomputable def Bfr264:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 15))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def Bfr265:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 16))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def Bfr266:FQ.R:=.le (.mul (-2) (.k 64)) (.v 16)
private noncomputable def Bfr267:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr268:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 17))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def Bfr269:FQ.R:=.le (.mul (-2) (.k 64)) (.v 17)
private noncomputable def Bfr270:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def Bfr271:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr272:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def Bfr273:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def Bfr274:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def Bfr275:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def Bfr276:FQ.R:=.le (.neg (.k 64)) (.v 15)
private noncomputable def Bfr277:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr278:FQ.R:=.le (.neg (.k 64)) (.v 17)
private noncomputable def Bfr279:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def Bfr280:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr281:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr282:FQ.R:=.le (.neg (.k 64)) (.v 16)
private noncomputable def Bfr283:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr284:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr285:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr286:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def Bfr287:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def Bfr288:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 15))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 16))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def Bfr289:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 16))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 17))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def Bfr290:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def Bfr291:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def Bfr292:FQ.R:=.le (.v 3) (.k 32)
private noncomputable def Bfr293:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 3)
private noncomputable def Bfr294:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def Bfr295:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def Bfr296:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def Bfr297:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def Bfr298:FQ.R:=.le (.v 1) (.k 65)
private noncomputable def Bfr299:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr300:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 0)
private noncomputable def Bfr301:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 32))
private noncomputable def Bfr302:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr303:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 16))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 18))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def Bfr304:FQ.R:=.le (.neg (.k 64)) (.v 18)
private noncomputable def Bfr305:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def Bfr306:FQ.R:=.le (.k 64) (.v 18)

private noncomputable def Bfr308:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 15))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 17))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def Bfr309:FQ.R:=.le (.k 64) (.v 17)
private noncomputable def Bfr310:FQ.R:=.le (.mul 3 (.k 64)) (.v 17)
private noncomputable def Bfr311:FQ.R:=.le (.v 3) (.k 12)
private noncomputable def Bfr312:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 18)
private noncomputable def Bfr313:FQ.R:=.le (.mul 3 (.k 64)) (.v 16)
private noncomputable def Bfr314:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr315:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr316:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr317:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 16))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 19))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def Bfr318:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 19)
private noncomputable def Bfr319:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 64))) (.v 19)
private noncomputable def Bfr320:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 15))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 18))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def Bfr321:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 18)
private noncomputable def Bfr322:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 15)) (.k 64))
private noncomputable def Bfr323:FQ.R:=.le (.mul 4 (.v 15)) (.v 17)
private noncomputable def Bfr324:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 64))
private noncomputable def Bfr325:FQ.R:=.le (.v 4) (.k 63)
private noncomputable def Bfr326:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 0)
private noncomputable def Bfr327:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 31))
private noncomputable def Bfr328:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr329:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def Bfr330:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 64))
private noncomputable def Bfr331:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr332:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def Bfr333:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def Bfr334:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr335:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def Bfr336:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr337:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def Bfr338:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def Bfr339:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def Bfr340:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 15))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def Bfr341:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 16))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def Bfr342:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def Bfr343:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 15))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 16))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def Bfr344:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 16))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 17))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def Bfr345:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 16))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 18))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def Bfr346:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 15))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 17))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def Bfr347:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def Bfr348:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 10)
private noncomputable def Bfr349:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr350:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 16))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 19))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def Bfr351:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 15))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 18))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def Bfr352:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def Bfr353:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def Bfr354:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def Bfr355:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def Bfr356:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr357:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 17))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 18))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def Bfr358:FQ.R:=.le (.mul (-2) (.k 64)) (.v 18)
private noncomputable def Bfr359:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 15)) (.v 4))
private noncomputable def Bfr360:FQ.R:=.eq (.v 17) (.k 64)
private noncomputable def Bfr361:FQ.R:=.le (.v 9) (.k 184)
private noncomputable def Bfr362:FQ.R:=.le (.add (.k 184) (.k 1)) (.v 9)
private noncomputable def Bfr363:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr364:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr112,Bfr113],[1,1]⟩,⟨[Bfr284,Bfr285],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr149,Bfr150,Bfr151],[4,1,1]⟩,⟨[Bfr149,Bfr150,Bfr152],[4,1,1]⟩,⟨[Bfr149,Bfr150,Bfr153],[4,1,1]⟩,⟨[Bfr299,Bfr300,Bfr301],[1,1,1]⟩,⟨[Bfr299,Bfr284,Bfr315],[1,1,1]⟩,⟨[Bfr299,Bfr326,Bfr327],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr106,Bfr69],[1,(-1)]⟩,⟨[Bfr106,Bfr72],[1,1]⟩,⟨[Bfr19,Bfr106],[(-1),1]⟩,⟨[Bfr19,Bfr69],[1,(-1)]⟩,⟨[Bfr19,Bfr72],[1,1]⟩,⟨[Bfr20,Bfr125],[1,1]⟩,⟨[Bfr20,Bfr106],[1,1]⟩,⟨[Bfr69,Bfr72],[1,1]⟩,⟨[Bfr72,Bfr106],[1,1]⟩,⟨[Bfr72,Bfr125],[1,1]⟩,⟨[Bfr72,Bfr69],[1,1]⟩,⟨[Bfr132,Bfr106],[1,1]⟩,⟨[Bfr132,Bfr125],[1,1]⟩]
private theorem Bfrk2:FQ.allOk 3 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr132,Bfr69],[1,1]⟩,⟨[Bfr134,Bfr106],[1,1]⟩,⟨[Bfr134,Bfr125],[1,1]⟩,⟨[Bfr134,Bfr69],[1,1]⟩]
private theorem Bfrk3:FQ.allOk 3 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr294,Bfr69,Bfr295,Bfr296,Bfr297,Bfr298],[12,1,6,(-6),2,10]⟩]
private theorem Bfrk5:FQ.allOk 5 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr76,Bfr77,Bfr78,Bfr79,Bfr80],[4,4,4,1,4]⟩,⟨[Bfr2,Bfr176,Bfr177,Bfr178,Bfr179,Bfr62,Bfr180],[1,1,(-1),1,3,(-1),1]⟩,⟨[Bfr254,Bfr2,Bfr255,Bfr256,Bfr62,Bfr257],[2,1,1,1,(-3),1]⟩,⟨[Bfr254,Bfr76,Bfr58,Bfr35,Bfr333,Bfr334,Bfr335],[5,3,3,3,4,1,6]⟩,⟨[Bfr254,Bfr76,Bfr58,Bfr333,Bfr334,Bfr337,Bfr338],[5,3,3,4,1,3,6]⟩]
private theorem Bfrk6:FQ.allOk 6 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr76,Bfr58,Bfr7,Bfr222,Bfr223,Bfr224,Bfr225,Bfr226],[3,3,5,6,1,(-1),1,9]⟩,⟨[Bfr25,Bfr34,Bfr76,Bfr271,Bfr328,Bfr329,Bfr330,Bfr331],[14,4,2,2,2,6,1,2]⟩,⟨[Bfr254,Bfr58,Bfr222,Bfr224,Bfr255,Bfr338,Bfr62,Bfr257],[3,1,2,(-1),1,3,(-5),(-1)]⟩]
private theorem Bfrk7:FQ.allOk 7 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr35,Bfr58,Bfr59,Bfr60,Bfr7,Bfr61,Bfr62,Bfr63,Bfr64],[5,42,(-10),1,60,2,(-42),80,80]⟩,⟨[Bfr25,Bfr34,Bfr76,Bfr162,Bfr163,Bfr164,Bfr165,Bfr166],[16,8,2,2,(-2),1,1,6]⟩,⟨[Bfr25,Bfr34,Bfr24,Bfr76,Bfr162,Bfr198,Bfr199,Bfr200,Bfr201],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr25,Bfr34,Bfr24,Bfr76,Bfr162,Bfr198,Bfr199,Bfr200,Bfr202],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr237,Bfr238,Bfr239,Bfr240,Bfr241,Bfr242,Bfr243,Bfr244],[14,4,12,8,(-3),6,6,12]⟩,⟨[Bfr7,Bfr25,Bfr34,Bfr76,Bfr271,Bfr272,Bfr273,Bfr274,Bfr275],[1,51,43,2,2,1,4,1,1]⟩,⟨[Bfr25,Bfr34,Bfr24,Bfr76,Bfr162,Bfr198,Bfr200,Bfr324,Bfr325],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr25,Bfr34,Bfr76,Bfr162,Bfr198,Bfr199,Bfr200,Bfr324,Bfr332],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[Bfr25,Bfr34,Bfr24,Bfr76,Bfr162,Bfr198,Bfr200,Bfr352,Bfr353],[14,6,6,2,2,12,(-6),1,10]⟩]
private theorem Bfrk8:FQ.allOk 8 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr237,Bfr245,Bfr246,Bfr241,Bfr247,Bfr248,Bfr243,Bfr249,Bfr250,Bfr251],[336,76,152,23,8,8,168,412,16,164]⟩]
private theorem Bfrk9:FQ.allOk 9 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr15],[1,4117170,6519157,527481,2116351,249083,2899739,2568815,5406269,2568815,5715431,599,(-5182903),351873,97315,352725]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr16,Bfr17],[1,4117170,6519157,527481,249083,2899739,2568815,5406269,2568815,5715431,599,(-5182903),351873,97315,2116351,352725]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr25,Bfr3,Bfr4,Bfr26,Bfr27,Bfr68,Bfr28,Bfr9,Bfr10,Bfr70,Bfr71,Bfr17],[6,24703020,2111238,35556728,100428362,3164886,12698106,7022508,5442450,498166,35553134,17960544,64186140,(-12756913),583890,2116350]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr82,Bfr83,Bfr84,Bfr32,Bfr85,Bfr53],[3,12351510,1055619,13605869,37358721,1957981,3540424,6349053,747249,8699217,6526818,291945,(-1361545),1058175,27465676,35547374]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr86,Bfr83,Bfr32,Bfr87,Bfr88,Bfr89,Bfr90,Bfr51],[1,4117170,351873,17641456,527481,2116351,249083,2899739,1834958,97315,352725,16569690,6845557,7975084,13690515,14820641]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr11,Bfr86,Bfr83,Bfr32,Bfr87,Bfr89,Bfr90,Bfr91],[1,4117170,351873,11925426,527481,2116351,249083,2899739,5716030,1834958,97315,352725,(-2837454),7975084,13690515,7975084]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr41,Bfr2,Bfr3,Bfr5,Bfr27,Bfr82,Bfr28,Bfr11,Bfr92,Bfr86,Bfr83,Bfr16,Bfr17],[1,4117170,351873,4201673,13439184,527481,249083,2899739,2175606,9488842,3540424,7975084,1834958,97315,2116351,352725]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr41,Bfr2,Bfr3,Bfr4,Bfr5,Bfr27,Bfr82,Bfr28,Bfr11,Bfr92,Bfr83,Bfr93,Bfr94],[1,4117170,351873,4201673,13439184,527481,2116351,249083,2899739,2175606,9488842,3540424,7975084,97315,1834958,352725]⟩]
private theorem Bfrk10:FQ.allOk 15 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr25,Bfr3,Bfr4,Bfr5,Bfr26,Bfr27,Bfr28,Bfr10,Bfr29,Bfr30,Bfr31,Bfr32,Bfr33],[2,8234340,703746,390854714,468304180,1054962,4232702,498166,4351212,5799478,319077760,91182900,7975084,(-18541919),194630,705450,7975084]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr25,Bfr34,Bfr35,Bfr3,Bfr4,Bfr36,Bfr37,Bfr9,Bfr10,Bfr30,Bfr31,Bfr32,Bfr38],[18,74109060,6333714,98684506,403318819,27428137,46068326,9494658,38094318,1583755,16082450,33153386,295877940,(-55490659),1751670,6349050,2899739]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr25,Bfr39,Bfr3,Bfr4,Bfr37,Bfr28,Bfr9,Bfr10,Bfr30,Bfr31,Bfr32,Bfr40,Bfr38],[54,222327180,19001142,519710417,1406899801,60461552,28483974,114282954,6790858,120294531,161644896,925643940,(-172806997),5255010,19047150,1583755,8699217]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr41,Bfr2,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr28,Bfr9,Bfr30,Bfr31,Bfr32,Bfr40,Bfr43],[3,12351510,1055619,6569822,18206370,1582443,6349053,28356825,8699217,8980272,16803546,16452762,(-14401724),291945,1058175,249083,32093070]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr2,Bfr25,Bfr35,Bfr3,Bfr4,Bfr42,Bfr27,Bfr10,Bfr30,Bfr31,Bfr32,Bfr44,Bfr45],[2,8234340,703746,241425,5916876,14633040,5986848,1054962,4232702,2490830,7975084,26377040,(-5082581),194630,705450,2175606,249083]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr41,Bfr2,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr30,Bfr31,Bfr32,Bfr46],[2,8234340,703746,3735047,5067658,1054962,4232702,7472490,5799478,10119290,5830878,10119290,6450400,(-5082581),194630,705450,249083]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr25,Bfr39,Bfr3,Bfr4,Bfr6,Bfr47,Bfr27,Bfr8,Bfr10,Bfr30,Bfr31,Bfr32,Bfr48,Bfr49],[2,8234340,703746,4674512,2396,1054962,4232702,781634,1314189,5017844,5914480,18906946,(-5082581),194630,705450,3735047,249083]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr3,Bfr4,Bfr42,Bfr27,Bfr28,Bfr30,Bfr31,Bfr32,Bfr44,Bfr50,Bfr51,Bfr52,Bfr53,Bfr54],[58,238795860,20408634,30593898,122748358,1050013346,231277436,712428490,(-238403539),5644270,20458050,63092574,16324276,647926820,18201738,248613530,255928734]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr25,Bfr3,Bfr4,Bfr42,Bfr27,Bfr10,Bfr30,Bfr31,Bfr32,Bfr44,Bfr50,Bfr51,Bfr65],[150,617575500,52780950,592500984,1621689020,79122150,317452650,95840,598131300,2053571260,(-194393305),14597250,52908750,163170450,1198,1196238640,37360054]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr25,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr9,Bfr30,Bfr31,Bfr32,Bfr40,Bfr50,Bfr66],[590,2429130300,207605070,5366767540,5830696020,311213790,1248647090,834751510,1710846010,10901513560,7803406560,(-1312561125),57415850,208107750,37360054,17439404,4567696700]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr3,Bfr4,Bfr42,Bfr6,Bfr47,Bfr7,Bfr28,Bfr9,Bfr10,Bfr30,Bfr31,Bfr32,Bfr67],[4,16468680,1407492,39230486,2109924,8465404,34871620,11598956,5433483,1106730,27396734,16503533,2937480,(-10165162),389260,1410900,498166]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr25,Bfr3,Bfr36,Bfr27,Bfr68,Bfr28,Bfr9,Bfr10,Bfr29,Bfr30,Bfr31,Bfr16,Bfr17],[28,115280760,9852444,154422287,461253042,14769468,585209,30079772,2129705,149138634,94349634,293683230,585209,(-58751982),2724820,59257828,9876300]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr25,Bfr35,Bfr3,Bfr4,Bfr36,Bfr37,Bfr28,Bfr9,Bfr10,Bfr73,Bfr74,Bfr38,Bfr17],[18,74109060,6333714,126112643,403318819,46068326,9494658,38094318,1583755,16082450,27428137,33153386,295877940,55490659,1751670,2899739,6349050]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr41,Bfr2,Bfr3,Bfr4,Bfr42,Bfr27,Bfr68,Bfr28,Bfr9,Bfr73,Bfr74,Bfr44,Bfr43,Bfr17],[3,12351510,1055619,342747,13971959,1582443,6349053,32093070,4476852,249083,31748526,8980272,14401724,291945,1755627,32093070,1058175]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr2,Bfr25,Bfr35,Bfr3,Bfr4,Bfr42,Bfr27,Bfr10,Bfr73,Bfr74,Bfr44,Bfr45,Bfr17],[2,8234340,703746,241425,5916876,14633040,5986848,1054962,4232702,2490830,7975084,26377040,5082581,194630,2175606,249083,705450]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr41,Bfr2,Bfr25,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr9,Bfr10,Bfr73,Bfr74,Bfr46,Bfr17],[2,8234340,703746,3735047,10898536,11661756,1054962,4232702,7472490,5799478,15950168,15950168,6450400,5082581,194630,249083,705450]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr25,Bfr39,Bfr3,Bfr4,Bfr6,Bfr47,Bfr27,Bfr8,Bfr10,Bfr73,Bfr74,Bfr48,Bfr49,Bfr17],[2,8234340,703746,4674512,2396,1054962,4232702,781634,1314189,5017844,5914480,18906946,5082581,194630,3735047,249083,705450]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr41,Bfr2,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr68,Bfr28,Bfr9,Bfr73,Bfr74,Bfr50,Bfr17],[30,123515100,10556190,51567075,272370946,15824430,63490530,256744560,78561162,64509696,351292,189112980,153988860,74482255,2919450,3209307,10581750]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr41,Bfr2,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr28,Bfr9,Bfr10,Bfr73,Bfr74,Bfr67,Bfr17],[2,8234340,703746,5433483,14181760,1054962,4232702,17435810,5799478,5986848,8264884,10968508,1468740,5082581,194630,249083,705450]⟩,⟨[Bfr100,Bfr23,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr102,Bfr103,Bfr98,Bfr104,Bfr105,Bfr17],[6,2111238,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,24703020,97823236,583890,59282564,3810893,2116350]⟩,⟨[Bfr100,Bfr23,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr102,Bfr103,Bfr30,Bfr74,Bfr17,Bfr104],[6,2111238,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,24703020,97823236,(-2059223),583890,2116350,59282564]⟩,⟨[Bfr100,Bfr23,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr30,Bfr74,Bfr114,Bfr104,Bfr115,Bfr17],[6,2111238,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,(-2059223),583890,97823236,59282564,(-24703020),2116350]⟩,⟨[Bfr100,Bfr23,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr30,Bfr74,Bfr104,Bfr116,Bfr117,Bfr17],[6,2111238,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,(-2059223),583890,59282564,(-89588896),8234340,2116350]⟩,⟨[Bfr100,Bfr23,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr30,Bfr74,Bfr104,Bfr118,Bfr119,Bfr17],[6,2111238,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,(-2059223),583890,59282564,73120216,24703020,2116350]⟩,⟨[Bfr100,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr102,Bfr103,Bfr126,Bfr127,Bfr13,Bfr17,Bfr104],[6,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,24703020,97823236,3810893,583890,2111238,2116350,59282564]⟩,⟨[Bfr100,Bfr1,Bfr25,Bfr76,Bfr81,Bfr4,Bfr5,Bfr26,Bfr27,Bfr171,Bfr146,Bfr167,Bfr141,Bfr159,Bfr143,Bfr172,Bfr173],[1,4117170,43087492,10590536,11118017,2116351,249083,2175606,2899739,15185114,(-10585489),7574152,351873,97315,352725,19093101,27638021]⟩,⟨[Bfr100,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr27,Bfr146,Bfr167,Bfr141,Bfr159,Bfr143,Bfr172,Bfr53,Bfr174,Bfr44],[1,4117170,4067097,17641456,527481,2116351,249083,3987542,532528,7574152,351873,97315,352725,7975084,16569690,5716030,1087803]⟩,⟨[Bfr100,Bfr1,Bfr2,Bfr34,Bfr3,Bfr4,Bfr5,Bfr27,Bfr101,Bfr171,Bfr146,Bfr167,Bfr141,Bfr159,Bfr143,Bfr172,Bfr181],[1,4117170,32035540,10326987,527481,2116351,249083,2899739,2175606,4067097,532528,7574152,351873,97315,352725,7975084,5716030]⟩,⟨[Bfr100,Bfr1,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr27,Bfr82,Bfr8,Bfr146,Bfr183,Bfr167,Bfr144,Bfr159,Bfr145],[2,8234340,17089840,1756870,2811832,4232702,498166,3230663,2568815,2996564,7815974,(-1746776),10946026,15148304,703746,194630,705450]⟩,⟨[Bfr264,Bfr1,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr12,Bfr13,Bfr39,Bfr14,Bfr15],[1,2926915,5191484,377273,300,1591914,252285,1835159,1568608,5475368,1568308,6822935,(-5817582),372559,276335,83804,265316]⟩,⟨[Bfr264,Bfr1,Bfr2,Bfr76,Bfr81,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr12,Bfr13,Bfr39,Bfr14,Bfr16,Bfr17],[1,2926915,5191484,377273,300,252285,1835159,1568608,5475368,1568308,6822935,(-5817582),372559,276335,83804,1591914,265316]⟩,⟨[Bfr264,Bfr1,Bfr23,Bfr270,Bfr25,Bfr34,Bfr35,Bfr76,Bfr4,Bfr27,Bfr68,Bfr28,Bfr10,Bfr70,Bfr71,Bfr44,Bfr17],[2,5853830,745118,552670,28737914,10832994,3995352,753946,3183828,8052516,168190,3994152,23739070,(-4590991),167608,8418758,530632]⟩]
private theorem Bfrk11:FQ.allOk 16 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr264,Bfr1,Bfr23,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr83,Bfr84,Bfr276,Bfr32,Bfr85,Bfr53,Bfr89,Bfr277],[3,8780745,1117677,13645870,32000556,7954754,6823835,4775742,756855,251412,(-1705955),829005,795948,27953963,23055718,21130128,5505477]⟩,⟨[Bfr264,Bfr1,Bfr23,Bfr2,Bfr280,Bfr76,Bfr4,Bfr5,Bfr6,Bfr83,Bfr84,Bfr276,Bfr32,Bfr85,Bfr53,Bfr89,Bfr251],[2,5853830,745118,34980174,1200,753946,3183828,504570,3670318,167608,(-3411615),552670,530632,27733222,33567372,14086752,13646470]⟩,⟨[Bfr264,Bfr1,Bfr23,Bfr41,Bfr25,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr28,Bfr86,Bfr83,Bfr276,Bfr32,Bfr89,Bfr281],[4,11707660,1490236,42225926,57043462,29242314,27734422,6367656,1009140,7340636,13240518,7043381,335216,1105340,1061264,28173504,55907926]⟩,⟨[Bfr264,Bfr1,Bfr23,Bfr2,Bfr76,Bfr4,Bfr5,Bfr6,Bfr11,Bfr86,Bfr83,Bfr276,Bfr32,Bfr85,Bfr87,Bfr89,Bfr90],[4,11707660,1490236,42667408,1507892,6367656,1009140,7340636,27295340,5,335216,1105340,1061264,28173504,12544064,28173504,27292940]⟩,⟨[Bfr264,Bfr1,Bfr23,Bfr270,Bfr41,Bfr2,Bfr76,Bfr5,Bfr27,Bfr82,Bfr28,Bfr11,Bfr92,Bfr86,Bfr83,Bfr16,Bfr17],[4,11707660,1490236,1105340,15937916,54022432,1507892,1009140,7340636,13492232,39528528,13803108,28173504,7043381,335216,6367656,1061264]⟩,⟨[Bfr264,Bfr1,Bfr23,Bfr270,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr27,Bfr82,Bfr28,Bfr11,Bfr92,Bfr83,Bfr93,Bfr94],[4,11707660,1490236,1105340,15937916,54022432,1507892,6367656,1009140,7340636,13492232,39528528,13803108,28173504,335216,7043381,1061264]⟩,⟨[Bfr340,Bfr1,Bfr2,Bfr25,Bfr3,Bfr81,Bfr4,Bfr5,Bfr6,Bfr47,Bfr9,Bfr10,Bfr12,Bfr13,Bfr39,Bfr14,Bfr15],[2,7435868,22965877,6748436,145831,599,3849174,501384,4730098,7507729,7507130,12543061,(-10709886),724526,249634,152814,641522]⟩,⟨[Bfr340,Bfr1,Bfr2,Bfr25,Bfr3,Bfr81,Bfr5,Bfr6,Bfr47,Bfr9,Bfr10,Bfr12,Bfr13,Bfr39,Bfr14,Bfr16,Bfr17],[2,7435868,22965877,6748436,145831,599,501384,4730098,7507729,7507130,12543061,(-10709886),724526,249634,152814,3849174,641522]⟩,⟨[Bfr340,Bfr1,Bfr23,Bfr270,Bfr25,Bfr3,Bfr4,Bfr26,Bfr27,Bfr68,Bfr28,Bfr9,Bfr10,Bfr267,Bfr70,Bfr71,Bfr17],[2,7435868,724526,249634,8794256,146430,3849174,5608584,719026,167128,12967242,4986580,9604098,12968440,(-4349051),152814,641522]⟩,⟨[Bfr340,Bfr1,Bfr23,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr82,Bfr83,Bfr84,Bfr276,Bfr32,Bfr85,Bfr53],[3,11153802,1086789,15320093,34667562,3275752,3495397,5773761,752076,7095147,8331096,229221,(-873847),374451,962283,26016787,36049925]⟩,⟨[Bfr340,Bfr1,Bfr23,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr11,Bfr86,Bfr83,Bfr276,Bfr32,Bfr85,Bfr87,Bfr89,Bfr90],[4,14871736,1449052,45930556,292860,7698348,1002768,9460196,25089716,3,305628,499268,1283044,30028520,16529252,30028520,25087320]⟩,⟨[Bfr340,Bfr1,Bfr23,Bfr270,Bfr41,Bfr2,Bfr3,Bfr5,Bfr27,Bfr82,Bfr28,Bfr11,Bfr92,Bfr86,Bfr83,Bfr16,Bfr17],[4,14871736,1449052,499268,16370332,54647544,292860,1002768,9460196,11108128,38745508,13981588,30028520,7507133,305628,7698348,1283044]⟩,⟨[Bfr340,Bfr1,Bfr23,Bfr270,Bfr41,Bfr2,Bfr3,Bfr4,Bfr5,Bfr27,Bfr82,Bfr28,Bfr11,Bfr92,Bfr83,Bfr93,Bfr94],[4,14871736,1449052,499268,16370332,54647544,292860,7698348,1002768,9460196,11108128,38745508,13981588,30028520,305628,7507133,1283044]⟩]
private theorem Bfrk12:FQ.allOk 16 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr23,Bfr41,Bfr3,Bfr4,Bfr42,Bfr55,Bfr27,Bfr56,Bfr30,Bfr31,Bfr32,Bfr40,Bfr44,Bfr50,Bfr53,Bfr57],[30,123515100,10556190,392912455,15824430,63490530,305695350,28043640,119626260,28043640,(-74482255),2919450,10581750,351292,32634090,3209307,497090700,82263810]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr34,Bfr3,Bfr4,Bfr5,Bfr6,Bfr36,Bfr7,Bfr37,Bfr82,Bfr96,Bfr97,Bfr98,Bfr99,Bfr94],[1,351873,3749174,14167512,16410877,527481,2116351,90270,2899739,158813,123141,158813,7621786,4117170,11222682,97315,7339832,352725]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr96,Bfr97,Bfr107,Bfr98,Bfr108,Bfr94],[30,10556190,117239610,195739518,48431596,98096852,100618434,116442864,63490530,7472490,86992170,79750840,123515100,251985924,10586817,2919450,177847692,10581750]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr96,Bfr97,Bfr107,Bfr98,Bfr108,Bfr17],[30,10556190,117239610,195739518,48431596,98096852,100618434,116442864,63490530,7472490,86992170,79750840,123515100,251985924,10586817,2919450,177847692,10581750]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr96,Bfr97,Bfr30,Bfr74,Bfr17,Bfr108,Bfr109],[3,1055619,11723961,30941762,29383637,16586494,18168937,6349053,747249,8699217,7975084,12351510,64346496,5196842,291945,1058175,37358721,32623253]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr37,Bfr96,Bfr30,Bfr74,Bfr17,Bfr108,Bfr110,Bfr53],[1,351873,3907987,10724416,1003289,1954026,2481507,2116351,249083,2899739,725202,4117170,(-55122),97315,352725,1728491,6999609,5918460]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr96,Bfr97,Bfr30,Bfr74,Bfr17,Bfr108,Bfr87,Bfr111,Bfr89],[10,3518730,39079870,65246506,33539478,38814288,21163510,2490830,28997390,41171700,83995308,6448389,973150,3527250,59282564,10439748,(-59282564),79750840]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr30,Bfr74,Bfr120,Bfr108,Bfr121,Bfr17],[30,10556190,117239610,195739518,48431596,98096852,100618434,116442864,63490530,7472490,86992170,79750840,19345167,2919450,251985924,177847692,(-123515100),10581750]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr30,Bfr74,Bfr108,Bfr122,Bfr123,Bfr17],[30,10556190,117239610,195739518,48431596,98096852,100618434,116442864,63490530,7472490,86992170,79750840,19345167,2919450,177847692,(-210814224),41171700,10581750]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr30,Bfr74,Bfr108,Bfr124,Bfr119,Bfr17],[30,10556190,117239610,195739518,48431596,98096852,100618434,116442864,63490530,7472490,86992170,79750840,19345167,2919450,177847692,128470824,123515100,10581750]⟩,⟨[Bfr95,Bfr24,Bfr2,Bfr39,Bfr76,Bfr4,Bfr5,Bfr27,Bfr37,Bfr96,Bfr128,Bfr129,Bfr126,Bfr127,Bfr13,Bfr17,Bfr108,Bfr53],[8,34659004,85795328,8026312,10669194,16930808,1992664,23197912,5801616,32937360,14889042,51033858,5258043,778520,2814984,2821800,13827928,67199736]⟩,⟨[Bfr95,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr96,Bfr97,Bfr127,Bfr70,Bfr13,Bfr17,Bfr108,Bfr87,Bfr111,Bfr89],[10,39079870,65246506,33539478,38814288,21163510,2490830,28997390,41171700,83995308,973150,3528939,3518730,3527250,59282564,10439748,(-59282564),79750840]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr34,Bfr3,Bfr4,Bfr36,Bfr27,Bfr101,Bfr37,Bfr96,Bfr130,Bfr129,Bfr131,Bfr127,Bfr73,Bfr17],[2,703746,274268,49624266,29784500,1054962,4232702,498166,5799478,2856714,498166,8234340,6913964,7043540,17410052,194630,4171973,705450]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr34,Bfr3,Bfr4,Bfr36,Bfr27,Bfr101,Bfr37,Bfr96,Bfr130,Bfr129,Bfr131,Bfr133,Bfr31,Bfr17],[2,703746,274268,49624266,29784500,1054962,4232702,498166,5799478,2856714,498166,8234340,6913964,7043540,17410052,3588083,194630,705450]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr34,Bfr3,Bfr4,Bfr36,Bfr27,Bfr101,Bfr37,Bfr96,Bfr130,Bfr129,Bfr131,Bfr135,Bfr74,Bfr17],[2,703746,274268,49624266,29784500,1054962,4232702,498166,5799478,2856714,498166,8234340,6913964,7043540,17410052,3588083,194630,705450]⟩,⟨[Bfr100,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr101,Bfr103,Bfr146,Bfr13,Bfr147,Bfr137,Bfr148,Bfr140],[3,12351510,11723961,7717439,4133587,5716030,6349053,747249,8699217,2919698,26844950,36560108,(-4118446),1055619,14820641,291945,14820641,1058175]⟩,⟨[Bfr100,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr101,Bfr103,Bfr146,Bfr13,Bfr137,Bfr148,Bfr147,Bfr140],[3,12351510,11723961,7717439,4133587,5716030,6349053,747249,8699217,2919698,26844950,36560108,(-4118446),1055619,291945,14820641,14820641,1058175]⟩,⟨[Bfr100,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr101,Bfr103,Bfr146,Bfr158,Bfr141,Bfr156,Bfr148,Bfr142],[3,12351510,11723961,7717439,4133587,5716030,6349053,747249,8699217,2919698,26844950,36560108,(-4118446),14820641,1055619,291945,14820641,1058175]⟩,⟨[Bfr100,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr101,Bfr103,Bfr146,Bfr141,Bfr156,Bfr148,Bfr158,Bfr142],[3,12351510,11723961,7717439,4133587,5716030,6349053,747249,8699217,2919698,26844950,36560108,(-4118446),1055619,291945,14820641,14820641,1058175]⟩,⟨[Bfr100,Bfr1,Bfr41,Bfr34,Bfr3,Bfr4,Bfr5,Bfr27,Bfr101,Bfr146,Bfr167,Bfr141,Bfr159,Bfr148,Bfr168,Bfr143,Bfr169,Bfr170],[1,4117170,27968443,14394084,527481,2116351,249083,2899739,2175606,532528,7574152,351873,97315,16017770,16017770,352725,24060456,5716030]⟩,⟨[Bfr95,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr26,Bfr37,Bfr146,Bfr175,Bfr141,Bfr159,Bfr143,Bfr172,Bfr53,Bfr174,Bfr38],[18,74109060,29711661,317546208,9494658,38094318,1583755,71058037,14498695,67580284,136334736,6333714,1751670,6349050,85556732,283755725,276872880,2899739]⟩]
private theorem Bfrk13:FQ.allOk 17 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr95,Bfr1,Bfr25,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr97,Bfr205,Bfr206,Bfr207,Bfr70,Bfr13,Bfr208,Bfr17],[2,8234340,9802580,16268312,1691326,4232702,498166,5193534,605944,4912760,10309164,7815974,4361106,(-12728734),2161899,703746,194630,705450]⟩,⟨[Bfr95,Bfr1,Bfr23,Bfr41,Bfr2,Bfr25,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr97,Bfr205,Bfr207,Bfr213,Bfr214,Bfr142],[10,41171700,3518730,265582,26432218,10028528,72353766,21163510,2490830,19824384,9173006,20468276,42823608,38814288,(-59282564),6448389,973150,3527250]⟩,⟨[Bfr95,Bfr1,Bfr41,Bfr2,Bfr25,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr97,Bfr205,Bfr207,Bfr215,Bfr13,Bfr216,Bfr143],[10,41171700,265582,26432218,10028528,72353766,21163510,2490830,19824384,9173006,20468276,42823608,38814288,(-59282564),6448389,3518730,973150,3527250]⟩,⟨[Bfr95,Bfr1,Bfr23,Bfr41,Bfr2,Bfr25,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr97,Bfr205,Bfr207,Bfr217,Bfr218,Bfr140],[10,41171700,3518730,265582,26432218,10028528,72353766,21163510,2490830,19824384,9173006,20468276,42823608,38814288,(-59282564),6448389,973150,3527250]⟩,⟨[Bfr95,Bfr1,Bfr41,Bfr3,Bfr4,Bfr36,Bfr101,Bfr37,Bfr171,Bfr219,Bfr207,Bfr220,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr38],[162,666981540,85236393,85451922,342848862,14253795,211411587,273191837,375303020,778418471,2206805626,456095834,2526949992,(-499415931),57003426,15765030,57141450,26097651]⟩,⟨[Bfr95,Bfr1,Bfr3,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr227,Bfr228,Bfr53,Bfr229,Bfr230,Bfr231],[2,8234340,1054962,4232702,7975084,14901543,44951390,(-6561800),703746,194630,705450,2175606,12410713,249083,20728667,17005452,5916876,40384673]⟩,⟨[Bfr95,Bfr1,Bfr41,Bfr3,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr228,Bfr53,Bfr229,Bfr232,Bfr233],[3,12351510,13000789,1582443,6349053,11962626,12601040,47924536,(-2750864),1055619,291945,1058175,3263409,1260104,49709070,1276828,54951210,1772959]⟩,⟨[Bfr95,Bfr1,Bfr2,Bfr39,Bfr3,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr227,Bfr53,Bfr232,Bfr234],[16,65874720,219735504,79432620,8439696,33861616,63800672,(-48168724),24848984,6356319,5629968,1557040,5643600,17404848,31263896,233851144,108361308,3985328]⟩,⟨[Bfr95,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr235,Bfr228,Bfr53,Bfr236],[2,8234340,3152534,24821426,1054962,4232702,7975084,11943105,39034514,(-5082581),703746,194630,705450,2175606,9452275,249083,33139380,20420783]⟩,⟨[Bfr95,Bfr1,Bfr41,Bfr2,Bfr3,Bfr4,Bfr6,Bfr207,Bfr220,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr228,Bfr87,Bfr111,Bfr89],[6,24703020,23447922,25686670,3164886,12698106,17398434,15408532,48777608,76261976,(-15247743),2111238,583890,2116350,747249,(-95692292),7936042,47850504]⟩,⟨[Bfr95,Bfr1,Bfr41,Bfr2,Bfr3,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr252,Bfr53,Bfr232,Bfr253],[4,16468680,35558588,69569492,2109924,8465404,15950168,(-10968508),8359592,5765485,1407492,389260,1410900,4351212,498166,76242080,63722588,5986848]⟩,⟨[Bfr95,Bfr1,Bfr41,Bfr2,Bfr39,Bfr3,Bfr4,Bfr27,Bfr97,Bfr207,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr53,Bfr232,Bfr234],[2,8234340,7815974,35282912,7975084,1054962,4232702,7975084,801864,(-7975084),2260035,703746,194630,705450,2175606,33139380,19407144,498166]⟩,⟨[Bfr95,Bfr1,Bfr24,Bfr25,Bfr3,Bfr4,Bfr27,Bfr171,Bfr219,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr258,Bfr259],[6,24703020,22165388,8422200,3164886,12698106,23925252,107840340,60768206,156871584,116115256,(-22720233),2111238,583890,2116350,6526818,32905524,1494498]⟩,⟨[Bfr95,Bfr1,Bfr23,Bfr34,Bfr3,Bfr4,Bfr36,Bfr101,Bfr37,Bfr171,Bfr219,Bfr207,Bfr220,Bfr175,Bfr135,Bfr71,Bfr38,Bfr17],[162,666981540,57003426,85236393,85451922,342848862,14253795,211411587,273191837,290066627,778418471,2206805626,456095834,2526949992,499415931,15765030,26097651,57141450]⟩,⟨[Bfr95,Bfr1,Bfr23,Bfr2,Bfr3,Bfr4,Bfr6,Bfr27,Bfr37,Bfr219,Bfr207,Bfr220,Bfr175,Bfr135,Bfr71,Bfr227,Bfr228,Bfr17],[36,148218120,12667428,51622090,18989316,76188636,43161609,61228995,54881678,64308328,221067848,125859390,457571856,91486458,3503340,38189602,4483494,12698100]⟩,⟨[Bfr95,Bfr1,Bfr23,Bfr41,Bfr2,Bfr3,Bfr4,Bfr27,Bfr219,Bfr207,Bfr220,Bfr260,Bfr175,Bfr135,Bfr71,Bfr44,Bfr252,Bfr17],[6,24703020,2111238,30456860,17750628,3164886,12698106,23925252,1620550,(-2610840),28590780,10630236,76261976,15247743,583890,6526818,747249,2116350]⟩,⟨[Bfr95,Bfr1,Bfr23,Bfr24,Bfr25,Bfr3,Bfr4,Bfr27,Bfr171,Bfr219,Bfr207,Bfr175,Bfr135,Bfr71,Bfr44,Bfr258,Bfr259,Bfr17],[6,24703020,2111238,22165388,8422200,3164886,12698106,23925252,107840340,60768206,156871584,116115256,22720233,583890,6526818,32905524,1494498,2116350]⟩,⟨[Bfr95,Bfr1,Bfr23,Bfr34,Bfr3,Bfr4,Bfr36,Bfr101,Bfr37,Bfr171,Bfr219,Bfr207,Bfr220,Bfr175,Bfr74,Bfr262,Bfr38,Bfr17],[162,666981540,57003426,85236393,85451922,342848862,14253795,211411587,273191837,290066627,778418471,2206805626,456095834,2526949992,15765030,499415931,26097651,57141450]⟩,⟨[Bfr95,Bfr1,Bfr23,Bfr2,Bfr3,Bfr4,Bfr6,Bfr27,Bfr37,Bfr219,Bfr207,Bfr220,Bfr175,Bfr74,Bfr262,Bfr227,Bfr228,Bfr17],[36,148218120,12667428,51622090,18989316,76188636,43161609,61228995,54881678,64308328,221067848,125859390,457571856,3503340,91486458,38189602,4483494,12698100]⟩,⟨[Bfr95,Bfr1,Bfr23,Bfr41,Bfr2,Bfr3,Bfr4,Bfr27,Bfr219,Bfr207,Bfr220,Bfr260,Bfr175,Bfr74,Bfr262,Bfr44,Bfr252,Bfr17],[6,24703020,2111238,30456860,17750628,3164886,12698106,23925252,1620550,(-2610840),28590780,10630236,76261976,583890,15247743,6526818,747249,2116350]⟩,⟨[Bfr95,Bfr1,Bfr23,Bfr24,Bfr25,Bfr3,Bfr4,Bfr27,Bfr171,Bfr219,Bfr207,Bfr175,Bfr74,Bfr262,Bfr44,Bfr258,Bfr259,Bfr17],[6,24703020,2111238,22165388,8422200,3164886,12698106,23925252,107840340,60768206,156871584,116115256,583890,22720233,6526818,32905524,1494498,2116350]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr219,Bfr205,Bfr207,Bfr220,Bfr263,Bfr121,Bfr216,Bfr32],[7,2463111,5201551,35555189,32592147,14814457,1743581,15381348,4916825,15330646,4012101,18142257,(-21436600),7022039,(-34722730),(-28820190),681205,2469075]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr219,Bfr205,Bfr207,Bfr220,Bfr122,Bfr123,Bfr216,Bfr32],[7,2463111,5201551,35555189,32592147,14814457,1743581,15381348,4916825,15330646,4012101,18142257,(-21436600),7022039,(-25116000),9606730,681205,2469075]⟩,⟨[Bfr95,Bfr23,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr219,Bfr205,Bfr207,Bfr220,Bfr124,Bfr119,Bfr216,Bfr32],[7,2463111,5201551,35555189,32592147,14814457,1743581,15381348,4916825,15330646,4012101,18142257,(-21436600),7022039,5902540,28820190,681205,2469075]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr24,Bfr25,Bfr76,Bfr4,Bfr5,Bfr26,Bfr27,Bfr28,Bfr29,Bfr267,Bfr30,Bfr31,Bfr32,Bfr33],[2,5853830,745118,552670,260841618,247964092,753946,3183828,504570,6746116,3670318,281531464,7043376,84081430,(-16995843),167608,530632,7043376]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr25,Bfr35,Bfr76,Bfr4,Bfr36,Bfr37,Bfr28,Bfr9,Bfr10,Bfr267,Bfr30,Bfr31,Bfr32,Bfr38],[18,52684470,6706062,4974030,150746925,42861764,6785514,28654452,2705971,11881766,34462957,36391940,166862335,98547887,(-49945351),1508472,4775688,1835159]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr25,Bfr35,Bfr76,Bfr4,Bfr37,Bfr28,Bfr9,Bfr10,Bfr267,Bfr30,Bfr31,Bfr32,Bfr40,Bfr38],[54,158053410,20118186,14922090,408945239,47406162,20356542,85963356,68116950,168332175,60468342,478939237,382234733,(-160659937),4525416,14327064,2705971,5505477]⟩]
private theorem Bfrk14:FQ.allOk 17 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc15:List FQ.C:=[⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr41,Bfr2,Bfr76,Bfr4,Bfr42,Bfr6,Bfr7,Bfr28,Bfr9,Bfr30,Bfr31,Bfr32,Bfr40,Bfr43],[4,11707660,1490236,1105340,4731904,27217504,1507892,6367656,42432440,7340636,7990704,30970536,18082104,(-21051517),335216,1061264,336380,47478140]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr24,Bfr2,Bfr25,Bfr35,Bfr76,Bfr4,Bfr42,Bfr27,Bfr10,Bfr30,Bfr31,Bfr32,Bfr44,Bfr45],[2,5853830,745118,552670,2312973,3169184,18956468,3995352,753946,3183828,2522850,7043376,28784770,(-5431941),167608,530632,3373058,252285]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr41,Bfr2,Bfr76,Bfr4,Bfr42,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr30,Bfr31,Bfr32,Bfr46],[2,5853830,745118,552670,3783075,2309848,753946,3183828,7568550,3670318,8181716,5905036,8181716,8601970,(-5431941),167608,530632,252285]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr25,Bfr39,Bfr76,Bfr4,Bfr47,Bfr27,Bfr8,Bfr10,Bfr30,Bfr31,Bfr32,Bfr44,Bfr48,Bfr49],[2,5853830,745118,552670,8869868,2400,753946,3183828,2086393,5459984,3166784,21218620,(-5431941),167608,530632,1789666,3783075,252285]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr76,Bfr4,Bfr42,Bfr27,Bfr28,Bfr30,Bfr31,Bfr32,Bfr44,Bfr50,Bfr51,Bfr52,Bfr53,Bfr54],[174,509283210,64825266,48082290,65593302,276993036,3160342757,612773712,2168553389,(-741564767),14581896,46164984,293456046,48847385,1743495810,53797180,751807975,747448043]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr2,Bfr25,Bfr76,Bfr4,Bfr42,Bfr27,Bfr10,Bfr30,Bfr31,Bfr32,Bfr44,Bfr50,Bfr51,Bfr65],[2,5853830,745118,552670,7246280,21898912,753946,3183828,1280,7043376,27733142,(-2909251),167608,530632,3373058,16,14086432,504538]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr2,Bfr76,Bfr4,Bfr42,Bfr6,Bfr7,Bfr8,Bfr9,Bfr30,Bfr31,Bfr32,Bfr40,Bfr50,Bfr66],[118,345375970,43961962,32607530,452082262,44482814,187845852,169095750,216548762,1739875304,590518724,990237474,(-282644169),9888872,31307288,7568070,3532710,1047334130]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr41,Bfr2,Bfr76,Bfr4,Bfr42,Bfr6,Bfr7,Bfr28,Bfr9,Bfr10,Bfr30,Bfr31,Bfr32,Bfr67],[2,5853830,745118,552670,5501747,11541912,753946,3183828,17659950,3670318,3995352,8372728,9041052,3556270,(-5431941),167608,530632,252285]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr25,Bfr76,Bfr36,Bfr27,Bfr68,Bfr28,Bfr9,Bfr10,Bfr29,Bfr267,Bfr30,Bfr31,Bfr16,Bfr17],[84,245860860,31294956,23212140,473957132,31665732,6635109,37698708,4852277,432533674,287236746,438389795,6635109,492300055,(-183974810),7039536,133720776,22286544]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr24,Bfr25,Bfr34,Bfr35,Bfr76,Bfr4,Bfr36,Bfr37,Bfr9,Bfr10,Bfr70,Bfr71,Bfr38,Bfr17],[18,52684470,6706062,4974030,64084930,347842699,34462957,42861764,6785514,28654452,2705971,11881766,36391940,265410222,(-49945351),1508472,1835159,4775688]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr25,Bfr35,Bfr76,Bfr4,Bfr36,Bfr37,Bfr28,Bfr9,Bfr10,Bfr267,Bfr73,Bfr74,Bfr38,Bfr17],[18,52684470,6706062,4974030,150746925,42861764,6785514,28654452,2705971,11881766,34462957,36391940,166862335,98547887,49945351,1508472,1835159,4775688]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr266,Bfr25,Bfr35,Bfr76,Bfr4,Bfr27,Bfr37,Bfr28,Bfr10,Bfr29,Bfr267,Bfr73,Bfr74,Bfr40,Bfr17],[6,17561490,2235354,1658010,54199534,13630924,2261838,9551484,11010954,6746116,13198098,67478718,822434,2093624,13772973,502824,504570,1591896]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr86,Bfr83,Bfr282,Bfr32,Bfr53,Bfr89,Bfr283,Bfr48],[6,17561490,2235354,83199666,64001112,15909508,13647670,9551484,1513710,11010954,24542053,502824,1658010,1591896,46111436,42260256,111815852,55907926]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr6,Bfr86,Bfr83,Bfr282,Bfr32,Bfr53,Bfr89,Bfr283,Bfr48,Bfr46],[12,35122980,4470708,158830782,49289304,36864716,32341040,19102968,22021908,50345531,1005648,3316020,3183792,72040072,84520512,279134404,116861552,1513710]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr6,Bfr86,Bfr83,Bfr282,Bfr32,Bfr53,Bfr89,Bfr283,Bfr48,Bfr50],[6,17561490,2235354,79415391,17076102,20955208,18693370,9551484,11010954,29587753,502824,1658010,1591896,25928636,42260256,152181452,45816526,756855]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr6,Bfr86,Bfr83,Bfr282,Bfr32,Bfr53,Bfr89,Bfr283,Bfr48,Bfr67],[12,35122980,4470708,158830782,19015104,46956116,42432440,19102968,22021908,60436931,1005648,3316020,3183792,31674472,84520512,299317204,96678752,1513710]⟩,⟨[Bfr265,Bfr1,Bfr23,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr82,Bfr86,Bfr83,Bfr282,Bfr32,Bfr85,Bfr53,Bfr286,Bfr287,Bfr38],[36,105368940,13412124,300691230,163787592,13571028,57308904,5411942,465877140,18351635,3016944,9948060,9551376,180155176,604212696,249018784,18351590,3670318]⟩,⟨[Bfr288,Bfr23,Bfr266,Bfr41,Bfr2,Bfr34,Bfr280,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr101,Bfr102,Bfr103,Bfr98,Bfr104,Bfr94],[1,372559,276335,13866561,13363761,9740290,6823820,376978,5,1591914,252285,1835159,7043376,2926915,9960512,83804,7043381,265316]⟩,⟨[Bfr288,Bfr23,Bfr266,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr101,Bfr102,Bfr103,Bfr98,Bfr104,Bfr105,Bfr17],[3,1117677,829005,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,8780745,43529176,251412,27953963,1705955,795948]⟩,⟨[Bfr288,Bfr23,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr101,Bfr102,Bfr103,Bfr30,Bfr74,Bfr290,Bfr17,Bfr104],[3,1117677,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,8780745,43529176,(-951719),251412,829005,795948,27953963]⟩,⟨[Bfr288,Bfr23,Bfr266,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr101,Bfr30,Bfr74,Bfr114,Bfr104,Bfr115,Bfr17],[3,1117677,829005,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,(-951719),251412,43529176,27953963,(-8780745),795948]⟩,⟨[Bfr288,Bfr23,Bfr266,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr101,Bfr30,Bfr74,Bfr104,Bfr116,Bfr117,Bfr17],[3,1117677,829005,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,(-951719),251412,27953963,(-40602261),2926915,795948]⟩,⟨[Bfr288,Bfr23,Bfr266,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr101,Bfr30,Bfr74,Bfr104,Bfr118,Bfr119,Bfr17],[3,1117677,829005,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,(-951719),251412,27953963,34748431,8780745,795948]⟩,⟨[Bfr288,Bfr266,Bfr41,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr101,Bfr102,Bfr103,Bfr126,Bfr127,Bfr13,Bfr17,Bfr104],[3,829005,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,8780745,43529176,1705955,251412,1117677,795948,27953963]⟩,⟨[Bfr288,Bfr1,Bfr266,Bfr2,Bfr76,Bfr4,Bfr5,Bfr6,Bfr128,Bfr129,Bfr126,Bfr127,Bfr13,Bfr17,Bfr53,Bfr167,Bfr89,Bfr292],[2,5853830,552670,7688634,7577131,3183828,504570,3670318,6823185,20909937,3411590,167608,745118,530632,6274632,14106330,14086752,13645070]⟩,⟨[Bfr288,Bfr1,Bfr266,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr6,Bfr129,Bfr127,Bfr70,Bfr13,Bfr17,Bfr53,Bfr167,Bfr89,Bfr293],[4,11707660,1105340,27292740,69962748,1507892,6367656,1009140,7340636,28173504,335216,5,1490236,1061264,67134744,28212660,28173504,27295340]⟩,⟨[Bfr288,Bfr1,Bfr266,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr126,Bfr127,Bfr13,Bfr17,Bfr87,Bfr89,Bfr167,Bfr302],[3,8780745,829005,13645720,32000556,7954754,6823835,4775742,756855,5505477,1705955,251412,1117677,795948,23055718,21130128,21159495,27953963]⟩,⟨[Bfr288,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr146,Bfr167,Bfr141,Bfr97,Bfr159,Bfr143,Bfr172,Bfr311],[1,2926915,3470528,7432716,3729630,3352657,1591914,252285,1835159,3373058,(-2347004),7053165,372559,276335,83804,265316,10396033,3234136]⟩,⟨[Bfr288,Bfr1,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr6,Bfr7,Bfr101,Bfr146,Bfr167,Bfr141,Bfr97,Bfr159,Bfr143,Bfr172,Bfr181],[1,2926915,6823185,17490687,376973,1591914,252285,1835159,9740310,16783686,1005653,7053165,372559,276335,83804,265316,7043376,6823835]⟩,⟨[Bfr288,Bfr1,Bfr2,Bfr76,Bfr4,Bfr5,Bfr47,Bfr27,Bfr82,Bfr8,Bfr146,Bfr167,Bfr144,Bfr313,Bfr159,Bfr145,Bfr53,Bfr251],[1,2926915,14117629,376973,1591914,252285,10494153,1835159,650,3372408,(-5817532),7053165,372559,276335,83804,265316,16783686,6823185]⟩,⟨[Bfr288,Bfr1,Bfr41,Bfr25,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr146,Bfr167,Bfr144,Bfr313,Bfr159,Bfr145,Bfr281,Bfr89,Bfr285],[2,5853830,27733122,21901472,14621157,13867211,3183828,504570,3670318,16098058,14106330,745118,552670,167608,530632,27953963,14086752,6620259]⟩,⟨[Bfr288,Bfr1,Bfr41,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr47,Bfr146,Bfr167,Bfr144,Bfr313,Bfr159,Bfr145,Bfr53,Bfr89,Bfr314],[3,8780745,13645720,7954754,6823835,4775742,756855,5505477,27953963,(-3806876),21159495,1117677,829005,251412,795948,23055718,21130128,32000556]⟩]
private theorem Bfrk15:FQ.allOk 17 Bfrc15=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc16:List FQ.C:=[⟨[Bfr288,Bfr1,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr82,Bfr182,Bfr146,Bfr167,Bfr144,Bfr313,Bfr159,Bfr145,Bfr53,Bfr286,Bfr277],[1,2926915,13866561,3623476,376973,1591914,252285,6823835,7043376,1005653,7053165,372559,276335,83804,265316,16783686,13867211,1835159]⟩,⟨[Bfr288,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr146,Bfr167,Bfr144,Bfr313,Bfr159,Bfr145,Bfr87,Bfr89,Bfr316],[3,8780745,13645720,32000556,7954754,6823835,4775742,756855,5505477,(-3806876),21159495,1117677,829005,251412,795948,23055718,21130128,27953963]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr24,Bfr25,Bfr3,Bfr4,Bfr5,Bfr26,Bfr27,Bfr28,Bfr29,Bfr267,Bfr30,Bfr31,Bfr32,Bfr33],[2,7435868,724526,249634,279790522,266486970,146430,3849174,501384,5554064,4730098,299841312,7507130,87616158,(-17692031),152814,641522,7507130]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr25,Bfr3,Bfr4,Bfr36,Bfr47,Bfr37,Bfr28,Bfr9,Bfr10,Bfr267,Bfr30,Bfr31,Bfr32,Bfr38],[18,66922812,6520734,2246706,65411321,1317870,34642566,2147407,44457785,13972652,27553939,34779947,127256957,153318589,(-52045243),1375326,5773698,2365049]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr25,Bfr3,Bfr4,Bfr47,Bfr37,Bfr28,Bfr9,Bfr10,Bfr267,Bfr30,Bfr31,Bfr32,Bfr40,Bfr38],[54,200768436,19562202,6740118,290719871,3953610,103927698,68951145,67686840,134199585,65686515,429013825,464250581,(-164725357),4125978,17321094,2147407,7095147]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr41,Bfr2,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr28,Bfr9,Bfr30,Bfr31,Bfr32,Bfr40,Bfr43],[4,14871736,1449052,499268,6736716,26510232,292860,7698348,40131236,9460196,9973160,26707004,20000840,(-19984371),305628,1283044,334256,45145076]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr24,Bfr2,Bfr25,Bfr35,Bfr3,Bfr4,Bfr42,Bfr27,Bfr10,Bfr30,Bfr31,Bfr32,Bfr44,Bfr45],[2,7435868,724526,249634,1281918,4915454,16804574,4986580,146430,3849174,2506920,7507130,27586378,(-5184691),152814,641522,2777032,250692]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr41,Bfr2,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr30,Bfr31,Bfr32,Bfr46],[2,7435868,724526,249634,3759182,4061187,146430,3849174,7520760,4730098,9146153,5868107,9146153,7531018,(-5184691),152814,641522,250692]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr2,Bfr25,Bfr39,Bfr3,Bfr4,Bfr47,Bfr27,Bfr10,Bfr30,Bfr31,Bfr32,Bfr44,Bfr48,Bfr49],[2,7435868,724526,249634,4913058,6781686,2396,146430,3849174,6236446,7507130,20068014,(-5184691),152814,641522,2777032,3759182,250692]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr3,Bfr4,Bfr42,Bfr27,Bfr28,Bfr30,Bfr31,Bfr32,Bfr44,Bfr50,Bfr51,Bfr52,Bfr53,Bfr54],[58,215640172,21011254,7239386,4246470,111626046,1056787171,217706770,717032185,(-241950349),4431606,18604138,80533928,16429499,621969058,18318862,250243733,257572749]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr41,Bfr2,Bfr3,Bfr4,Bfr42,Bfr27,Bfr30,Bfr31,Bfr32,Bfr40,Bfr44,Bfr50,Bfr53,Bfr57],[300,1115380200,108678900,37445100,3951910655,250974810,21964500,577376100,3421286130,1126069500,(-765220340),22922100,96228300,2496662,416554800,33858807,5003151300,750031500]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr2,Bfr25,Bfr3,Bfr4,Bfr42,Bfr27,Bfr10,Bfr30,Bfr31,Bfr32,Bfr44,Bfr50,Bfr51,Bfr65],[150,557690100,54339450,18722550,596276034,1632100370,10982250,288688050,95840,563034750,2066838010,(-200844805),11461050,48114150,208277400,1198,1126045540,37601404]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr2,Bfr25,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr9,Bfr30,Bfr31,Bfr32,Bfr40,Bfr50,Bfr66],[590,2193581060,213735170,73642030,5401232460,5868107530,43196850,1135506330,840141660,1395378910,11278431720,7853819210,(-1341476825),45080130,189248990,37601404,17552034,4903695310]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr2,Bfr3,Bfr4,Bfr42,Bfr6,Bfr47,Bfr27,Bfr28,Bfr9,Bfr10,Bfr30,Bfr31,Bfr32,Bfr67],[2,7435868,724526,249634,18702316,146430,3849174,17548440,4489530,2733858,240568,13786862,7266562,2517178,(-5184691),152814,641522,250692]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr25,Bfr34,Bfr3,Bfr36,Bfr27,Bfr68,Bfr9,Bfr10,Bfr29,Bfr267,Bfr30,Bfr31,Bfr16,Bfr17],[14,52051076,5071682,1747438,221601608,70673268,1025010,701073,10641766,936205,47525374,144678993,701073,6318043,(-29508593),1069698,26944218,4490654]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr25,Bfr34,Bfr3,Bfr4,Bfr36,Bfr47,Bfr37,Bfr9,Bfr10,Bfr267,Bfr73,Bfr74,Bfr38,Bfr17],[18,66922812,6520734,2246706,120519199,27553939,1317870,34642566,2147407,44457785,13972652,34779947,154810896,125764650,52045243,1375326,2365049,5773698]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr41,Bfr3,Bfr4,Bfr42,Bfr47,Bfr27,Bfr68,Bfr28,Bfr73,Bfr74,Bfr44,Bfr43,Bfr53,Bfr17],[4,14871736,1449052,499268,19208196,292860,7698348,45145076,9973160,17019796,334256,25934484,19984371,305628,15581744,45145076,40774200,1283044]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr2,Bfr3,Bfr4,Bfr6,Bfr68,Bfr73,Bfr74,Bfr43,Bfr87,Bfr111,Bfr89,Bfr90,Bfr342,Bfr17],[4,14871736,1449052,499268,19210592,292860,7698348,1438052,334256,19984371,305628,45145076,66708684,45145076,34039592,55115840,100263312,1283044]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr2,Bfr25,Bfr3,Bfr4,Bfr42,Bfr6,Bfr27,Bfr9,Bfr10,Bfr267,Bfr73,Bfr74,Bfr45,Bfr17],[2,7435868,724526,249634,4915454,14240738,146430,3849174,2506920,2209548,2520550,4986580,21317880,6268498,5184691,152814,250692,641522]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr41,Bfr2,Bfr25,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr9,Bfr10,Bfr73,Bfr74,Bfr46,Bfr17],[2,7435868,724526,249634,3759182,9929294,11736214,146430,3849174,7520760,4730098,15014260,15014260,7531018,5184691,152814,250692,641522]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr2,Bfr25,Bfr39,Bfr3,Bfr4,Bfr47,Bfr27,Bfr10,Bfr73,Bfr74,Bfr44,Bfr48,Bfr49,Bfr17],[2,7435868,724526,249634,4913058,6781686,2396,146430,3849174,6236446,7507130,20068014,5184691,152814,2777032,3759182,250692,641522]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr41,Bfr2,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr68,Bfr28,Bfr9,Bfr73,Bfr74,Bfr50,Bfr17],[300,1115380200,108678900,37445100,386405805,2961588356,21964500,577376100,2708704560,649594812,568227336,2496662,2152825020,1425163140,765220340,22922100,33858807,96228300]⟩,⟨[Bfr341,Bfr1,Bfr23,Bfr266,Bfr41,Bfr2,Bfr3,Bfr4,Bfr42,Bfr6,Bfr7,Bfr28,Bfr9,Bfr10,Bfr73,Bfr74,Bfr67,Bfr17],[2,7435868,724526,249634,5467716,13234600,146430,3849174,17548440,4730098,4986580,8319146,10000420,2517178,5184691,152814,250692,641522]⟩,⟨[Bfr343,Bfr23,Bfr266,Bfr2,Bfr34,Bfr3,Bfr81,Bfr4,Bfr5,Bfr6,Bfr27,Bfr82,Bfr102,Bfr103,Bfr171,Bfr98,Bfr104,Bfr94],[1,362263,124817,20652668,11677144,73212,3,1924587,250692,1747694,617355,6272420,3717934,11409665,5000015,76407,7507133,320761]⟩,⟨[Bfr343,Bfr23,Bfr266,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr102,Bfr103,Bfr171,Bfr98,Bfr104,Bfr105,Bfr17],[3,1086789,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,11153802,46773835,15000045,229221,28793819,1568105,962283]⟩,⟨[Bfr343,Bfr23,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr27,Bfr101,Bfr102,Bfr103,Bfr171,Bfr30,Bfr74,Bfr290,Bfr17,Bfr104],[3,1086789,20873788,6052784,6272429,5773761,752076,805328,6289819,9941752,11153802,46773835,15000045,(-880442),229221,374451,962283,28793819]⟩,⟨[Bfr343,Bfr23,Bfr266,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr171,Bfr30,Bfr74,Bfr114,Bfr104,Bfr115,Bfr17],[3,1086789,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,15000045,(-880442),229221,46773835,28793819,(-11153802),962283]⟩,⟨[Bfr343,Bfr23,Bfr266,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr171,Bfr30,Bfr74,Bfr104,Bfr116,Bfr117,Bfr17],[3,1086789,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,15000045,(-880442),229221,28793819,(-43055901),3717934,962283]⟩,⟨[Bfr343,Bfr23,Bfr266,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr171,Bfr30,Bfr74,Bfr104,Bfr118,Bfr119,Bfr17],[3,1086789,374451,1610656,22484444,6052784,6272429,5773761,752076,7095147,8331096,16610701,(-880442),229221,28793819,35620033,11153802,962283]⟩,⟨[Bfr343,Bfr266,Bfr2,Bfr34,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr102,Bfr103,Bfr171,Bfr126,Bfr127,Bfr13,Bfr17,Bfr104],[3,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,11153802,46773835,15000045,1568105,229221,1086789,962283,28793819]⟩,⟨[Bfr343,Bfr1,Bfr25,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr171,Bfr146,Bfr136,Bfr167,Bfr141,Bfr97,Bfr159,Bfr143,Bfr172,Bfr173],[1,3717934,74445576,73215,1924587,250692,2365049,2777032,27674859,(-44439825),15094499,7322535,362263,124817,76407,320761,22674844,39230713]⟩,⟨[Bfr343,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr27,Bfr146,Bfr167,Bfr141,Bfr97,Bfr159,Bfr143,Bfr172,Bfr174,Bfr53,Bfr44],[1,3717934,12507145,17755068,73215,1924587,250692,3753565,916887,7322535,362263,124817,76407,320761,7507130,6272429,16677171,1388516]⟩]
private theorem Bfrk16:FQ.allOk 17 Bfrc16=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc17:List FQ.C:=[⟨[Bfr343,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr26,Bfr146,Bfr167,Bfr141,Bfr97,Bfr159,Bfr143,Bfr172,Bfr174,Bfr53,Bfr348],[1,3717934,12507145,17755068,73215,1924587,250692,7507130,916887,7322535,362263,124817,76407,320761,7507130,6272429,16677171,2365049]⟩,⟨[Bfr343,Bfr1,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr171,Bfr146,Bfr167,Bfr141,Bfr97,Bfr159,Bfr143,Bfr172,Bfr87,Bfr89],[3,11153802,78461426,6052784,6272429,5773761,752076,7095147,43793864,(-3521768),21967605,1086789,374451,229221,962283,28793819,(-18852067),22521390]⟩,⟨[Bfr343,Bfr1,Bfr24,Bfr2,Bfr349,Bfr3,Bfr4,Bfr5,Bfr27,Bfr182,Bfr171,Bfr146,Bfr183,Bfr167,Bfr144,Bfr313,Bfr159,Bfr145],[6,22307604,15905290,74659538,6272429,439290,11547522,1504152,14190294,8331096,14094800,(-7043536),42984113,43935210,2173578,748902,458442,1924566]⟩]
private theorem Bfrk17:FQ.allOk 17 Bfrc17=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc18:List FQ.C:=[⟨[Bfr95,Bfr1,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr136,Bfr13,Bfr137,Bfr138,Bfr139,Bfr140],[30,123515100,117239610,195739518,48431596,98096852,61928100,77752530,63490530,7472490,86992170,79750840,128470824,38690334,10556190,2919450,44461923,44461923,10581750]⟩,⟨[Bfr95,Bfr1,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr136,Bfr141,Bfr156,Bfr138,Bfr157,Bfr142],[30,123515100,117239610,195739518,48431596,98096852,61928100,77752530,63490530,7472490,86992170,79750840,128470824,38690334,10556190,2919450,44461923,44461923,10581750]⟩,⟨[Bfr95,Bfr1,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr136,Bfr141,Bfr159,Bfr138,Bfr160,Bfr143],[30,123515100,117239610,195739518,48431596,98096852,61928100,77752530,63490530,7472490,86992170,79750840,128470824,38690334,10556190,2919450,44461923,44461923,10581750]⟩,⟨[Bfr95,Bfr1,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr136,Bfr160,Bfr141,Bfr159,Bfr138,Bfr143],[30,123515100,117239610,195739518,48431596,98096852,61928100,77752530,63490530,7472490,86992170,79750840,128470824,38690334,44461923,10556190,2919450,44461923,10581750]⟩,⟨[Bfr95,Bfr1,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr37,Bfr182,Bfr8,Bfr146,Bfr183,Bfr184,Bfr175,Bfr159,Bfr138,Bfr145],[3,12351510,19028676,5541079,7123522,6349053,747249,8699217,5233353,4222476,2383608,11723961,(-1303462),8496253,1055619,14277504,291945,1055619,1058175]⟩,⟨[Bfr100,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr101,Bfr102,Bfr146,Bfr192,Bfr114,Bfr193,Bfr194,Bfr148,Bfr168,Bfr195],[3,11723961,7717439,4133587,5716030,6349053,747249,8699217,2919698,26844950,12351510,(-4118446),1055619,5820270,1058175,291945,13944806,10772837,875835]⟩,⟨[Bfr100,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr27,Bfr82,Bfr8,Bfr146,Bfr183,Bfr114,Bfr193,Bfr194,Bfr155,Bfr197,Bfr195,Bfr115],[2,15922060,2146130,3201092,4232702,498166,2646773,3152705,1828784,7815974,(-2136036),10167506,3880180,705450,194630,703746,1410900,583890,(-8234340)]⟩,⟨[Bfr100,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr27,Bfr82,Bfr8,Bfr146,Bfr183,Bfr193,Bfr194,Bfr155,Bfr197,Bfr195,Bfr116,Bfr117],[2,15922060,2146130,3201092,4232702,498166,2646773,3152705,1828784,7815974,(-2136036),10167506,705450,194630,703746,1410900,583890,(-1135400),2744780]⟩,⟨[Bfr100,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr27,Bfr182,Bfr8,Bfr102,Bfr146,Bfr183,Bfr193,Bfr194,Bfr155,Bfr197,Bfr195,Bfr119],[6,42279828,8267174,11432060,12698106,1494498,10683495,6714939,5486352,23447922,13062480,(-8236892),26844950,2116350,583890,2111238,4232700,1751670,11640540]⟩,⟨[Bfr268,Bfr1,Bfr23,Bfr269,Bfr41,Bfr76,Bfr4,Bfr42,Bfr55,Bfr27,Bfr56,Bfr30,Bfr31,Bfr32,Bfr40,Bfr44,Bfr50,Bfr53,Bfr57],[60,175614900,22353540,16580100,794898625,22618380,95514840,679144800,21740370,211301280,21740370,(-161468800),5028240,15918960,297886,101191740,7121721,1007021160,135615780]⟩,⟨[Bfr268,Bfr1,Bfr23,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr56,Bfr83,Bfr84,Bfr278,Bfr32,Bfr85,Bfr53,Bfr89,Bfr43,Bfr279],[2,5853830,745118,26792052,3483720,2729774,3183828,504570,3670318,5458348,167608,(-3411615),552670,530632,27733222,22648276,14086752,5458348,5458348]⟩,⟨[Bfr289,Bfr23,Bfr269,Bfr41,Bfr2,Bfr25,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr37,Bfr96,Bfr97,Bfr107,Bfr98,Bfr108,Bfr94],[10,3725590,2763350,138665610,50760594,53599434,45151822,41382092,15919140,2522850,18351590,97290018,55907926,29269150,70553352,3631471,838040,55907926,2653160]⟩,⟨[Bfr289,Bfr23,Bfr269,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr96,Bfr97,Bfr107,Bfr98,Bfr108,Bfr17],[10,3725590,2763350,138665610,50760594,21169428,32430006,45151822,41382092,15919140,2522850,18351590,23477920,29269150,70553352,3631471,838040,55907926,2653160]⟩,⟨[Bfr289,Bfr23,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr96,Bfr97,Bfr30,Bfr74,Bfr291,Bfr17,Bfr108],[10,3725590,138665610,50760594,21169428,32430006,45151822,41382092,15919140,2522850,18351590,23477920,29269150,70553352,6145591,838040,2763350,2653160,55907926]⟩,⟨[Bfr289,Bfr23,Bfr269,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr30,Bfr74,Bfr120,Bfr108,Bfr121,Bfr17],[10,3725590,2763350,138665610,50760594,21169428,32430006,45151822,41382092,15919140,2522850,18351590,23477920,6145591,838040,70553352,55907926,(-29269150),2653160]⟩]
private theorem Bfrk18:FQ.allOk 18 Bfrc18=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc19:List FQ.C:=[⟨[Bfr289,Bfr23,Bfr269,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr30,Bfr74,Bfr108,Bfr122,Bfr123,Bfr17],[30,11176770,8290050,415996830,152281782,63508284,97290018,135455466,124146276,47757420,7568550,55054770,70433760,18436773,2514120,167723778,(-182390906),29269150,7959480]⟩,⟨[Bfr289,Bfr23,Bfr269,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr30,Bfr74,Bfr108,Bfr124,Bfr119,Bfr17],[10,3725590,2763350,138665610,50760594,21169428,32430006,45151822,41382092,15919140,2522850,18351590,23477920,6145591,838040,55907926,41284202,29269150,2653160]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr26,Bfr97,Bfr128,Bfr126,Bfr127,Bfr13,Bfr17,Bfr108,Bfr53,Bfr277,Bfr287],[14,40976810,3868690,152749762,79341250,46659714,22286796,3531990,98607264,41245046,41382092,3192359,1173256,5215826,3714424,69994678,69443236,25692226,69994678]⟩,⟨[Bfr289,Bfr269,Bfr41,Bfr2,Bfr25,Bfr76,Bfr81,Bfr4,Bfr5,Bfr7,Bfr27,Bfr37,Bfr127,Bfr70,Bfr13,Bfr17,Bfr108,Bfr263,Bfr121],[10,2763350,138665610,50760594,53599434,45151822,41382092,15919140,2522850,133993198,18351590,55907926,838040,3631471,3725590,2653160,55907926,(-70553352),(-29269150)]⟩,⟨[Bfr289,Bfr269,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr37,Bfr127,Bfr70,Bfr13,Bfr17,Bfr108,Bfr122,Bfr123],[30,8290050,415996830,152281782,26805104,133993198,135455466,124146276,47757420,7568550,55054770,33730580,2514120,10894413,11176770,7959480,167723778,(-182390906),29269150]⟩,⟨[Bfr289,Bfr269,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr37,Bfr127,Bfr70,Bfr13,Bfr17,Bfr108,Bfr124,Bfr119],[30,8290050,415996830,152281782,26805104,133993198,135455466,124146276,47757420,7568550,55054770,33730580,2514120,10894413,11176770,7959480,167723778,123852606,87807450]⟩,⟨[Bfr289,Bfr269,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr127,Bfr70,Bfr13,Bfr17,Bfr108,Bfr87,Bfr111,Bfr89,Bfr263,Bfr121],[10,2763350,138665610,50760594,45151822,41382092,15919140,2522850,18351590,838040,3631471,3725590,2653160,55907926,2308492,(-55907926),70433760,(-70553352),(-29269150)]⟩,⟨[Bfr289,Bfr269,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr127,Bfr70,Bfr13,Bfr17,Bfr108,Bfr87,Bfr111,Bfr89,Bfr122,Bfr123],[30,8290050,415996830,152281782,135455466,124146276,47757420,7568550,55054770,2514120,10894413,11176770,7959480,167723778,6925476,(-167723778),211301280,(-182390906),29269150]⟩,⟨[Bfr289,Bfr269,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr127,Bfr70,Bfr13,Bfr17,Bfr108,Bfr87,Bfr111,Bfr89,Bfr124,Bfr119],[10,2763350,138665610,50760594,45151822,41382092,15919140,2522850,18351590,838040,3631471,3725590,2653160,55907926,2308492,(-55907926),70433760,41284202,29269150]⟩,⟨[Bfr289,Bfr23,Bfr269,Bfr41,Bfr2,Bfr76,Bfr4,Bfr6,Bfr36,Bfr7,Bfr101,Bfr37,Bfr96,Bfr130,Bfr129,Bfr131,Bfr127,Bfr73,Bfr17],[2,745118,552670,23412580,19339704,753946,3183828,3670318,504570,20489760,33062802,504570,5853830,8252500,3815972,19702510,167608,4421055,530632]⟩,⟨[Bfr289,Bfr23,Bfr269,Bfr41,Bfr2,Bfr34,Bfr76,Bfr4,Bfr6,Bfr36,Bfr101,Bfr37,Bfr96,Bfr130,Bfr129,Bfr131,Bfr133,Bfr31,Bfr17],[2,745118,552670,23412580,39829464,20489760,753946,3183828,3670318,504570,12573042,504570,5853830,8252500,3815972,19702510,3918231,167608,530632]⟩,⟨[Bfr289,Bfr23,Bfr269,Bfr41,Bfr2,Bfr34,Bfr76,Bfr4,Bfr6,Bfr36,Bfr101,Bfr37,Bfr96,Bfr130,Bfr129,Bfr131,Bfr135,Bfr74,Bfr17],[2,745118,552670,23412580,39829464,20489760,753946,3183828,3670318,504570,12573042,504570,5853830,8252500,3815972,19702510,3918231,167608,530632]⟩,⟨[Bfr308,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr7,Bfr27,Bfr101,Bfr103,Bfr146,Bfr13,Bfr278,Bfr147,Bfr137,Bfr148,Bfr140],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,25873088,11010954,46111436,69496862,(-7613752),2235354,1658010,27953963,502824,27953963,1591896]⟩,⟨[Bfr308,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr7,Bfr27,Bfr101,Bfr103,Bfr146,Bfr13,Bfr278,Bfr137,Bfr148,Bfr147,Bfr140],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,25873088,11010954,46111436,69496862,(-7613752),2235354,1658010,502824,27953963,27953963,1591896]⟩,⟨[Bfr308,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr7,Bfr27,Bfr101,Bfr103,Bfr146,Bfr158,Bfr141,Bfr291,Bfr156,Bfr148,Bfr142],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,25873088,11010954,46111436,69496862,(-7613752),27953963,2235354,1658010,502824,27953963,1591896]⟩,⟨[Bfr308,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr7,Bfr27,Bfr101,Bfr103,Bfr146,Bfr141,Bfr291,Bfr156,Bfr148,Bfr158,Bfr142],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,25873088,11010954,46111436,69496862,(-7613752),2235354,1658010,502824,27953963,27953963,1591896]⟩,⟨[Bfr308,Bfr1,Bfr41,Bfr76,Bfr4,Bfr5,Bfr27,Bfr101,Bfr171,Bfr146,Bfr167,Bfr141,Bfr309,Bfr159,Bfr148,Bfr168,Bfr143,Bfr169,Bfr170],[2,5853830,102270256,753946,3183828,504570,3670318,6746116,26821256,2011306,14106330,745118,552670,167608,30901315,30901315,530632,47715878,13647670]⟩]
private theorem Bfrk19:FQ.allOk 18 Bfrc19=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc20:List FQ.C:=[⟨[Bfr308,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr26,Bfr27,Bfr146,Bfr167,Bfr144,Bfr310,Bfr159,Bfr148,Bfr145,Bfr53,Bfr168],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,20238348,11010954,(-7613752),42318990,2235354,1658010,502824,27953963,1591896,46111436,27953963]⟩,⟨[Bfr308,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr146,Bfr167,Bfr144,Bfr310,Bfr159,Bfr148,Bfr145,Bfr87,Bfr89,Bfr168],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,11010954,(-7613752),42318990,2235354,1658010,502824,27953963,1591896,46111436,42260256,27953963]⟩,⟨[Bfr289,Bfr1,Bfr23,Bfr269,Bfr41,Bfr2,Bfr25,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr97,Bfr205,Bfr207,Bfr213,Bfr214,Bfr142],[10,29269150,3725590,2763350,97283518,9378502,12217342,86533914,15919140,2522850,4923461,13428129,14525834,41284202,41382092,(-55907926),6145591,838040,2653160]⟩,⟨[Bfr289,Bfr1,Bfr41,Bfr2,Bfr25,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr97,Bfr205,Bfr207,Bfr215,Bfr13,Bfr278,Bfr216,Bfr143],[10,29269150,97283518,9378502,12217342,86533914,15919140,2522850,4923461,13428129,14525834,41284202,41382092,(-55907926),6145591,3725590,2763350,838040,2653160]⟩,⟨[Bfr289,Bfr1,Bfr23,Bfr41,Bfr2,Bfr25,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr97,Bfr205,Bfr207,Bfr217,Bfr291,Bfr218,Bfr140],[10,29269150,3725590,97283518,9378502,12217342,86533914,15919140,2522850,4923461,13428129,14525834,41284202,41382092,(-55907926),6145591,2763350,838040,2653160]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr41,Bfr34,Bfr76,Bfr4,Bfr36,Bfr219,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr38,Bfr53,Bfr336,Bfr89],[54,158053410,14922090,150568832,67743573,20356542,85963356,8117913,253528456,796230666,959218418,(-149836053),20118186,4525416,14327064,5505477,838575471,309051708,325287534]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr34,Bfr76,Bfr4,Bfr36,Bfr26,Bfr171,Bfr207,Bfr260,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr38,Bfr53,Bfr236],[90,263422350,24870150,25816067,33927570,143272260,13529855,542145890,87089888,59408830,253528456,1767716334,(-249726755),33530310,7542360,23878440,9175795,1397625785,768614636]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr76,Bfr4,Bfr27,Bfr219,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr228,Bfr336,Bfr53,Bfr230,Bfr339],[8,23415320,2210680,3015784,12735312,28173504,32513872,128760220,183890272,(-30178749),2980472,670432,2122528,13492232,1009140,78418616,134269488,33803940,21127204]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr41,Bfr76,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr235,Bfr227,Bfr228,Bfr53,Bfr253],[6,17561490,1658010,24938540,2261838,9551484,21130128,19743718,81806426,(-16295823),2235354,502824,1591896,10119174,14895386,36578106,756855,64124010,39298324]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr41,Bfr76,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr227,Bfr228,Bfr53,Bfr232,Bfr233],[82,240007030,22659470,1029074106,30911786,130536948,288778416,369766338,1317892206,(-85323685),30549838,6871928,21755912,138295378,53991948,31577439,1322270304,1398893744,42467508]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr41,Bfr2,Bfr39,Bfr76,Bfr4,Bfr27,Bfr207,Bfr175,Bfr13,Bfr31,Bfr17,Bfr44,Bfr227,Bfr53,Bfr232,Bfr234],[3,8780745,829005,23490319,34362697,15092405,1130919,4775742,10565064,(-6037723),9084049,1117677,251412,795948,5059587,9054682,41296376,17454546,756855]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr41,Bfr2,Bfr76,Bfr4,Bfr6,Bfr207,Bfr220,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr228,Bfr87,Bfr111,Bfr89],[6,17561490,1658010,83199366,21682720,2261838,9551484,11010954,19743718,51473492,81806426,(-16295823),2235354,502824,1591896,756855,(-105191852),12175168,42260256]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr41,Bfr2,Bfr76,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr252,Bfr53,Bfr232,Bfr253],[2,5853830,552670,37824522,34476804,753946,3183828,7043376,(-4520526),5065278,2894383,745118,167608,530632,3373058,252285,38613072,33305296,1997676]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr41,Bfr2,Bfr39,Bfr76,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr53,Bfr232,Bfr234],[4,11707660,1105340,55466244,69962748,14086752,1507892,6367656,14086752,(-14086752),39156,4527341,1490236,335216,1061264,6746116,67134744,41382092,1009140]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr25,Bfr34,Bfr76,Bfr4,Bfr27,Bfr171,Bfr219,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr258,Bfr259],[6,17561490,1658010,4585044,41333846,2261838,9551484,21130128,63953314,59481124,158888766,122172026,(-23864373),2235354,502824,1591896,10119174,27123156,1513710]⟩,⟨[Bfr289,Bfr1,Bfr269,Bfr41,Bfr25,Bfr76,Bfr4,Bfr27,Bfr171,Bfr219,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr258,Bfr259],[6,17561490,1658010,41333846,4585044,2261838,9551484,21130128,105287160,59481124,158888766,122172026,(-23864373),2235354,502824,1591896,10119174,27123156,1513710]⟩,⟨[Bfr289,Bfr1,Bfr23,Bfr269,Bfr41,Bfr34,Bfr76,Bfr4,Bfr36,Bfr101,Bfr37,Bfr219,Bfr207,Bfr220,Bfr175,Bfr135,Bfr71,Bfr38,Bfr17],[162,474160230,60354558,44766270,1446940363,444203684,61069626,257890068,24353739,252943707,240972965,692506625,1943482804,445209194,2259551838,449508159,13576248,16516431,42981192]⟩,⟨[Bfr289,Bfr1,Bfr23,Bfr269,Bfr41,Bfr25,Bfr39,Bfr76,Bfr4,Bfr27,Bfr207,Bfr220,Bfr175,Bfr135,Bfr71,Bfr44,Bfr227,Bfr228,Bfr17],[6,17561490,2235354,1658010,39833926,40143692,9507552,2261838,9551484,21130128,19743718,29790772,81806426,16295823,502824,10119174,21682720,756855,1591896]⟩,⟨[Bfr289,Bfr1,Bfr23,Bfr269,Bfr41,Bfr2,Bfr39,Bfr76,Bfr4,Bfr27,Bfr219,Bfr207,Bfr175,Bfr135,Bfr71,Bfr44,Bfr252,Bfr53,Bfr17],[6,17561490,2235354,1658010,80168270,3514524,5993028,2261838,9551484,21130128,33305296,86354310,81806426,16295823,502824,10119174,756855,115839216,1591896]⟩,⟨[Bfr289,Bfr1,Bfr23,Bfr269,Bfr41,Bfr25,Bfr76,Bfr4,Bfr27,Bfr171,Bfr219,Bfr207,Bfr175,Bfr135,Bfr71,Bfr44,Bfr258,Bfr259,Bfr17],[6,17561490,2235354,1658010,41333846,4585044,2261838,9551484,21130128,105287160,59481124,158888766,122172026,23864373,502824,10119174,27123156,1513710,1591896]⟩,⟨[Bfr289,Bfr1,Bfr23,Bfr269,Bfr41,Bfr34,Bfr76,Bfr4,Bfr36,Bfr101,Bfr37,Bfr219,Bfr207,Bfr220,Bfr175,Bfr74,Bfr262,Bfr38,Bfr17],[162,474160230,60354558,44766270,1446940363,444203684,61069626,257890068,24353739,252943707,240972965,692506625,1943482804,445209194,2259551838,13576248,449508159,16516431,42981192]⟩,⟨[Bfr289,Bfr1,Bfr23,Bfr269,Bfr41,Bfr25,Bfr39,Bfr76,Bfr4,Bfr27,Bfr207,Bfr220,Bfr175,Bfr74,Bfr262,Bfr44,Bfr227,Bfr228,Bfr17],[6,17561490,2235354,1658010,39833926,40143692,9507552,2261838,9551484,21130128,19743718,29790772,81806426,502824,16295823,10119174,21682720,756855,1591896]⟩,⟨[Bfr289,Bfr1,Bfr23,Bfr269,Bfr41,Bfr2,Bfr39,Bfr76,Bfr4,Bfr27,Bfr219,Bfr207,Bfr175,Bfr74,Bfr262,Bfr44,Bfr252,Bfr53,Bfr17],[6,17561490,2235354,1658010,80168270,3514524,5993028,2261838,9551484,21130128,33305296,86354310,81806426,502824,16295823,10119174,756855,115839216,1591896]⟩,⟨[Bfr289,Bfr1,Bfr23,Bfr269,Bfr41,Bfr25,Bfr76,Bfr4,Bfr27,Bfr171,Bfr219,Bfr207,Bfr175,Bfr74,Bfr262,Bfr44,Bfr258,Bfr259,Bfr17],[6,17561490,2235354,1658010,41333846,4585044,2261838,9551484,21130128,105287160,59481124,158888766,122172026,502824,23864373,10119174,27123156,1513710,1591896]⟩,⟨[Bfr289,Bfr23,Bfr269,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr219,Bfr205,Bfr207,Bfr220,Bfr263,Bfr121,Bfr216,Bfr32],[21,7823739,5803035,217837840,67652616,130098255,33430194,5297985,15837072,22701267,34169454,12269030,61090911,(-58453275),18481077,(-79331420),(-61465215),1759884,5571636]⟩,⟨[Bfr289,Bfr23,Bfr269,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr219,Bfr205,Bfr207,Bfr220,Bfr122,Bfr123,Bfr216,Bfr32],[21,7823739,5803035,217837840,67652616,130098255,33430194,5297985,15837072,22701267,34169454,12269030,61090911,(-58453275),18481077,(-58843015),20488405,1759884,5571636]⟩]
private theorem Bfrk20:FQ.allOk 18 Bfrc20=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc21:List FQ.C:=[⟨[Bfr289,Bfr23,Bfr269,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr219,Bfr205,Bfr207,Bfr220,Bfr124,Bfr119,Bfr216,Bfr32],[21,7823739,5803035,217837840,67652616,130098255,33430194,5297985,15837072,22701267,34169454,12269030,61090911,(-58453275),18481077,17866205,61465215,1759884,5571636]⟩,⟨[Bfr344,Bfr23,Bfr269,Bfr2,Bfr25,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr37,Bfr96,Bfr97,Bfr171,Bfr107,Bfr98,Bfr108,Bfr94],[10,3622630,1248170,107971052,101231982,39371826,40103976,19245870,2506920,23650490,97691614,57587638,37179340,79129266,50000150,4370923,764070,57587638,3207610]⟩,⟨[Bfr344,Bfr23,Bfr269,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr96,Bfr97,Bfr171,Bfr107,Bfr98,Bfr108,Bfr17],[30,10867890,3744510,323913156,206004332,97691614,118115478,120311928,57737610,7520760,70951470,75071300,111538020,237387798,150000450,13112769,2292210,172762914,9622830]⟩,⟨[Bfr344,Bfr23,Bfr24,Bfr2,Bfr25,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr37,Bfr96,Bfr97,Bfr30,Bfr74,Bfr291,Bfr17,Bfr108],[10,3622630,50000150,57970902,51231832,39371826,40103976,19245870,2506920,23650490,97691614,57587638,37179340,79129266,6663133,764070,1248170,3207610,57587638]⟩,⟨[Bfr344,Bfr23,Bfr269,Bfr24,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr30,Bfr74,Bfr120,Bfr108,Bfr121,Bfr17],[30,10867890,3744510,150000450,173912706,56003882,97691614,118115478,120311928,57737610,7520760,70951470,75071300,19989399,2292210,237387798,172762914,(-111538020),9622830]⟩,⟨[Bfr344,Bfr23,Bfr269,Bfr24,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr30,Bfr74,Bfr108,Bfr122,Bfr123,Bfr17],[30,10867890,3744510,150000450,173912706,56003882,97691614,118115478,120311928,57737610,7520760,70951470,75071300,19989399,2292210,172762914,(-200208458),37179340,9622830]⟩,⟨[Bfr344,Bfr23,Bfr269,Bfr24,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr30,Bfr74,Bfr108,Bfr124,Bfr119,Bfr17],[30,10867890,3744510,150000450,173912706,56003882,97691614,118115478,120311928,57737610,7520760,70951470,75071300,19989399,2292210,172762914,125849778,111538020,9622830]⟩,⟨[Bfr344,Bfr269,Bfr2,Bfr76,Bfr4,Bfr5,Bfr27,Bfr37,Bfr96,Bfr97,Bfr171,Bfr128,Bfr130,Bfr129,Bfr126,Bfr127,Bfr13,Bfr17,Bfr108],[24,2995608,460405536,41431478,46190088,6016608,56761176,22216256,89230416,94757036,205281296,43188638,136834948,42092298,16040237,1833768,8694312,7698264,22216256]⟩,⟨[Bfr344,Bfr23,Bfr269,Bfr2,Bfr34,Bfr3,Bfr4,Bfr36,Bfr27,Bfr101,Bfr37,Bfr96,Bfr171,Bfr130,Bfr129,Bfr131,Bfr127,Bfr73,Bfr17],[2,724526,249634,48770278,12502110,146430,3849174,501384,4730098,4049912,501384,7435868,16300936,7209202,5799522,18561466,152814,4138981,641522]⟩,⟨[Bfr344,Bfr23,Bfr269,Bfr2,Bfr34,Bfr3,Bfr4,Bfr36,Bfr27,Bfr101,Bfr37,Bfr96,Bfr171,Bfr130,Bfr129,Bfr131,Bfr133,Bfr31,Bfr17],[2,724526,249634,48770278,12502110,146430,3849174,501384,4730098,4049912,501384,7435868,16300936,7209202,5799522,18561466,3680539,152814,641522]⟩,⟨[Bfr344,Bfr23,Bfr269,Bfr2,Bfr34,Bfr3,Bfr4,Bfr36,Bfr27,Bfr101,Bfr37,Bfr96,Bfr171,Bfr130,Bfr129,Bfr131,Bfr135,Bfr74,Bfr17],[2,724526,249634,48770278,12502110,146430,3849174,501384,4730098,4049912,501384,7435868,16300936,7209202,5799522,18561466,3680539,152814,641522]⟩,⟨[Bfr346,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr27,Bfr101,Bfr103,Bfr171,Bfr146,Bfr136,Bfr13,Bfr278,Bfr147,Bfr137,Bfr148,Bfr140],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,2173578,748902,28793819,458442,28793819,1924566]⟩,⟨[Bfr346,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr27,Bfr101,Bfr103,Bfr171,Bfr146,Bfr136,Bfr13,Bfr278,Bfr137,Bfr148,Bfr147,Bfr140],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,2173578,748902,458442,28793819,28793819,1924566]⟩,⟨[Bfr346,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr27,Bfr101,Bfr103,Bfr171,Bfr146,Bfr136,Bfr158,Bfr141,Bfr291,Bfr156,Bfr148,Bfr142],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,28793819,2173578,748902,458442,28793819,1924566]⟩,⟨[Bfr346,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr27,Bfr101,Bfr103,Bfr171,Bfr146,Bfr136,Bfr141,Bfr291,Bfr156,Bfr148,Bfr158,Bfr142],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,2173578,748902,458442,28793819,28793819,1924566]⟩,⟨[Bfr346,Bfr1,Bfr41,Bfr81,Bfr4,Bfr5,Bfr27,Bfr101,Bfr171,Bfr146,Bfr136,Bfr167,Bfr141,Bfr309,Bfr159,Bfr148,Bfr168,Bfr143,Bfr169],[6,22307604,48190200,439290,11547522,1504152,14190294,16662192,33221402,(-31254672),12105568,43935210,2173578,748902,458442,51278263,51278263,1924566,44968888]⟩,⟨[Bfr344,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr26,Bfr37,Bfr146,Bfr175,Bfr141,Bfr309,Bfr159,Bfr143,Bfr172,Bfr174,Bfr53,Bfr38,Bfr347],[1,3717934,8746765,17755068,73215,1924587,1239830,1253460,5930727,7322535,362263,124817,76407,320761,2493290,21313949,15423711,250692,2147407]⟩]
private theorem Bfrk21:FQ.allOk 18 Bfrc21=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc22:List FQ.C:=[⟨[Bfr344,Bfr1,Bfr269,Bfr25,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr37,Bfr97,Bfr171,Bfr205,Bfr206,Bfr207,Bfr70,Bfr13,Bfr208,Bfr17],[6,22307604,748902,157913136,85012930,5860972,11547522,1504152,14190294,5554064,46764166,69795714,39795624,53985526,(-45349688),14794985,2173578,458442,1924566]⟩,⟨[Bfr344,Bfr1,Bfr23,Bfr269,Bfr24,Bfr2,Bfr25,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr97,Bfr205,Bfr207,Bfr213,Bfr214,Bfr142],[10,37179340,3622630,1248170,90104126,17866926,11127856,79475802,19245870,2506920,12340333,11310157,17483662,41949926,40103976,(-57587638),6663133,764070,3207610]⟩,⟨[Bfr344,Bfr1,Bfr24,Bfr2,Bfr25,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr97,Bfr205,Bfr207,Bfr215,Bfr13,Bfr278,Bfr216,Bfr143],[10,37179340,90104126,17866926,11127856,79475802,19245870,2506920,12340333,11310157,17483662,41949926,40103976,(-57587638),6663133,3622630,1248170,764070,3207610]⟩,⟨[Bfr344,Bfr1,Bfr23,Bfr2,Bfr39,Bfr76,Bfr4,Bfr5,Bfr27,Bfr37,Bfr97,Bfr205,Bfr207,Bfr217,Bfr291,Bfr218,Bfr140,Bfr354,Bfr355],[24,89230416,8694312,49842944,16263372,187260764,46190088,6016608,56761176,22216256,90236340,94508962,(-132988590),15121229,2995608,1833768,7698264,214509322,223212224]⟩,⟨[Bfr344,Bfr1,Bfr23,Bfr24,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr37,Bfr171,Bfr207,Bfr175,Bfr217,Bfr291,Bfr218,Bfr140,Bfr356],[9,33461406,3260367,62110265,151057757,20935384,21594319,17321283,2256228,21285441,8331096,55386167,(-8331096),49240623,(-1252810),1123353,687663,2886849,72496297]⟩,⟨[Bfr344,Bfr1,Bfr269,Bfr24,Bfr2,Bfr3,Bfr4,Bfr36,Bfr37,Bfr171,Bfr219,Bfr207,Bfr220,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr38],[54,200768436,6740118,188100722,242494041,3953610,103927698,6442221,111477850,394715752,270897708,743133230,98593408,798092518,(-156135729),19562202,4125978,17321094,7095147]⟩,⟨[Bfr344,Bfr1,Bfr269,Bfr3,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr227,Bfr228,Bfr229,Bfr231,Bfr53,Bfr230],[4,14871736,499268,292860,7698348,15014260,29994912,89279964,(-12827109),1449052,305628,1283044,5554064,24981072,501384,69962204,114944116,41727612,9830908]⟩,⟨[Bfr344,Bfr1,Bfr269,Bfr41,Bfr39,Bfr3,Bfr4,Bfr27,Bfr175,Bfr13,Bfr31,Bfr221,Bfr17,Bfr44,Bfr228,Bfr229,Bfr53,Bfr233,Bfr232],[28,104102152,3494876,123268420,118367120,2050020,53888436,105099820,205030980,10143364,2139396,6418209,8981308,38878448,11836712,263268840,466960788,16654048,649096492]⟩,⟨[Bfr344,Bfr1,Bfr269,Bfr39,Bfr3,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr227,Bfr229,Bfr231,Bfr53,Bfr234],[2,7435868,249634,22965278,146430,3849174,7507130,(-5210210),4224650,(-2677771),724526,152814,641522,2777032,17755068,45510166,32348938,15599274,501384]⟩,⟨[Bfr344,Bfr1,Bfr269,Bfr3,Bfr4,Bfr27,Bfr171,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr235,Bfr228,Bfr236,Bfr53,Bfr361],[62,230511908,7738654,4539330,119324394,232721030,170198730,951000624,2355998418,(-385633031),22460306,4737234,19887182,86087992,648378494,30262213,508576294,863785872,44981522]⟩,⟨[Bfr344,Bfr1,Bfr269,Bfr24,Bfr2,Bfr3,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr235,Bfr236,Bfr53,Bfr362],[2,7435868,249634,25014290,35510136,146430,3849174,7507130,6272429,27189928,(-2677771),724526,152814,641522,2777032,6272429,21286689,33354342,501384]⟩,⟨[Bfr344,Bfr1,Bfr269,Bfr2,Bfr3,Bfr4,Bfr6,Bfr171,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr228,Bfr236,Bfr87,Bfr111,Bfr89],[2,7435868,249634,85112758,146430,3849174,4730098,60131686,22572538,59790146,(-5184691),724526,152814,641522,250692,50131656,(-26777344),20065618,15014260]⟩,⟨[Bfr344,Bfr1,Bfr269,Bfr41,Bfr2,Bfr3,Bfr4,Bfr27,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr252,Bfr53,Bfr232,Bfr253],[1,3717934,124817,13825,17504376,73215,1924587,3753565,(-2500105),2322325,1480978,362263,76407,320761,1388516,125346,19184091,16293294,1246645]⟩,⟨[Bfr344,Bfr1,Bfr269,Bfr2,Bfr39,Bfr3,Bfr4,Bfr27,Bfr97,Bfr207,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr363,Bfr53,Bfr232,Bfr234],[16,59486944,1997072,364081328,40056980,1171440,30793392,60057040,42953640,(-80057100),33681853,5796208,1222512,5132176,22216256,40000120,306834856,220416084,4011072]⟩,⟨[Bfr344,Bfr1,Bfr269,Bfr24,Bfr25,Bfr3,Bfr4,Bfr27,Bfr171,Bfr219,Bfr207,Bfr175,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr258,Bfr259],[2,7435868,249634,24955670,1786404,146430,3849174,7507130,35140746,20040606,52628318,39739282,(-7691611),724526,152814,641522,2777032,10000420,501384]⟩,⟨[Bfr344,Bfr1,Bfr23,Bfr269,Bfr24,Bfr2,Bfr3,Bfr4,Bfr36,Bfr37,Bfr171,Bfr219,Bfr207,Bfr220,Bfr175,Bfr135,Bfr71,Bfr38,Bfr17],[54,200768436,19562202,6740118,188100722,242494041,3953610,103927698,6442221,111477850,394715752,270897708,743133230,98593408,798092518,156135729,4125978,7095147,17321094]⟩,⟨[Bfr344,Bfr1,Bfr23,Bfr269,Bfr24,Bfr2,Bfr25,Bfr3,Bfr4,Bfr27,Bfr207,Bfr220,Bfr175,Bfr135,Bfr71,Bfr44,Bfr235,Bfr228,Bfr17],[2,7435868,724526,249634,6644964,11625586,20067602,146430,3849174,7507130,5861986,13355486,26369042,5184691,152814,2777032,3355066,250692,641522]⟩,⟨[Bfr344,Bfr1,Bfr23,Bfr269,Bfr2,Bfr3,Bfr4,Bfr27,Bfr171,Bfr219,Bfr220,Bfr260,Bfr175,Bfr135,Bfr71,Bfr44,Bfr364,Bfr252,Bfr17],[4,14871736,1449052,499268,24020457,292860,7698348,15014260,9203623,1671280,17506426,7533266,52738084,10369382,305628,5554064,2492963,501384,1283044]⟩,⟨[Bfr344,Bfr1,Bfr23,Bfr269,Bfr24,Bfr25,Bfr3,Bfr4,Bfr27,Bfr171,Bfr219,Bfr207,Bfr175,Bfr135,Bfr71,Bfr44,Bfr258,Bfr259,Bfr17],[2,7435868,724526,249634,24955670,1786404,146430,3849174,7507130,35140746,20040606,52628318,39739282,7691611,152814,2777032,10000420,501384,641522]⟩,⟨[Bfr344,Bfr1,Bfr23,Bfr269,Bfr24,Bfr2,Bfr3,Bfr4,Bfr36,Bfr37,Bfr171,Bfr219,Bfr207,Bfr220,Bfr175,Bfr74,Bfr262,Bfr38,Bfr17],[54,200768436,19562202,6740118,188100722,242494041,3953610,103927698,6442221,111477850,394715752,270897708,743133230,98593408,798092518,4125978,156135729,7095147,17321094]⟩,⟨[Bfr344,Bfr1,Bfr23,Bfr269,Bfr24,Bfr2,Bfr25,Bfr3,Bfr4,Bfr27,Bfr207,Bfr220,Bfr175,Bfr74,Bfr262,Bfr44,Bfr235,Bfr228,Bfr17],[2,7435868,724526,249634,6644964,11625586,20067602,146430,3849174,7507130,5861986,13355486,26369042,152814,5184691,2777032,3355066,250692,641522]⟩,⟨[Bfr344,Bfr1,Bfr23,Bfr269,Bfr2,Bfr3,Bfr4,Bfr27,Bfr171,Bfr219,Bfr220,Bfr260,Bfr175,Bfr74,Bfr262,Bfr44,Bfr364,Bfr252,Bfr17],[4,14871736,1449052,499268,24020457,292860,7698348,15014260,9203623,1671280,17506426,7533266,52738084,305628,10369382,5554064,2492963,501384,1283044]⟩,⟨[Bfr344,Bfr1,Bfr23,Bfr269,Bfr24,Bfr25,Bfr3,Bfr4,Bfr27,Bfr171,Bfr219,Bfr207,Bfr175,Bfr74,Bfr262,Bfr44,Bfr258,Bfr259,Bfr17],[2,7435868,724526,249634,24955670,1786404,146430,3849174,7507130,35140746,20040606,52628318,39739282,152814,7691611,2777032,10000420,501384,641522]⟩,⟨[Bfr344,Bfr23,Bfr269,Bfr24,Bfr2,Bfr25,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr205,Bfr207,Bfr220,Bfr263,Bfr121,Bfr216,Bfr32],[3,1086789,374451,23033358,14688464,12666743,15846981,5773761,752076,1703160,5391987,3912472,8033313,(-11945785),6663133,(-13077767),(-11153802),229221,962283]⟩,⟨[Bfr344,Bfr23,Bfr269,Bfr24,Bfr2,Bfr25,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr205,Bfr207,Bfr220,Bfr122,Bfr123,Bfr216,Bfr32],[3,1086789,374451,23033358,14688464,12666743,15846981,5773761,752076,1703160,5391987,3912472,8033313,(-11945785),6663133,(-9359833),3717934,229221,962283]⟩,⟨[Bfr344,Bfr23,Bfr269,Bfr24,Bfr2,Bfr76,Bfr4,Bfr5,Bfr6,Bfr27,Bfr37,Bfr219,Bfr205,Bfr207,Bfr220,Bfr124,Bfr119,Bfr216,Bfr32],[42,15215046,5242314,347800498,180305010,221857734,80832654,10529064,61844469,37487589,80108094,25333486,112466382,(-116574018),42616890,26935510,156153228,3209094,13471962]⟩]
private theorem Bfrk22:FQ.allOk 18 Bfrc22=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc23:List FQ.C:=[⟨[Bfr95,Bfr41,Bfr2,Bfr39,Bfr3,Bfr4,Bfr5,Bfr47,Bfr7,Bfr27,Bfr37,Bfr96,Bfr146,Bfr136,Bfr184,Bfr120,Bfr185,Bfr186,Bfr138,Bfr187],[3,9068039,19585062,10934554,1582443,6349053,747249,2655922,9243168,8699217,5256662,12351510,(-15550506),11113102,1055619,22011486,1058175,291945,3171969,875835]⟩,⟨[Bfr95,Bfr41,Bfr2,Bfr39,Bfr3,Bfr4,Bfr5,Bfr47,Bfr7,Bfr27,Bfr37,Bfr96,Bfr146,Bfr136,Bfr184,Bfr120,Bfr185,Bfr186,Bfr138,Bfr188],[3,4980809,21336732,2760094,1582443,6349053,747249,6743152,23256528,8699217,9927782,12351510,(-15550506),9945322,1055619,18508146,1058175,291945,3171969,875835]⟩,⟨[Bfr95,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr101,Bfr37,Bfr96,Bfr146,Bfr189,Bfr120,Bfr185,Bfr186,Bfr190,Bfr191,Bfr187],[3,11723961,12867983,6708859,8291302,6349053,747249,8699217,8070242,8818046,7725816,12351510,1032098,1055619,13546086,1058175,291945,8382461,6266111,1931454]⟩,⟨[Bfr95,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr47,Bfr27,Bfr37,Bfr96,Bfr146,Bfr183,Bfr189,Bfr120,Bfr185,Bfr186,Bfr190,Bfr196,Bfr187],[3,29000967,6708859,8291302,6349053,747249,8325315,11723961,373902,7725816,12351510,1032098,4409023,1055619,13546086,1058175,291945,315969,1800381,1931454]⟩,⟨[Bfr303,Bfr1,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr146,Bfr13,Bfr304,Bfr137,Bfr138,Bfr139,Bfr140],[20,58538300,277331220,101521188,42338856,64860012,90303644,82764184,31838280,5045700,36703180,46955840,82568404,49164728,7451180,5526700,1676080,27953963,27953963,5306320]⟩,⟨[Bfr303,Bfr1,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr146,Bfr141,Bfr305,Bfr156,Bfr138,Bfr157,Bfr142],[20,58538300,277331220,101521188,42338856,64860012,90303644,82764184,31838280,5045700,36703180,46955840,82568404,49164728,7451180,5526700,1676080,27953963,27953963,5306320]⟩,⟨[Bfr303,Bfr1,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr146,Bfr141,Bfr306,Bfr159,Bfr138,Bfr160,Bfr143],[20,58538300,277331220,101521188,42338856,64860012,90303644,82764184,31838280,5045700,36703180,46955840,82568404,49164728,7451180,5526700,1676080,27953963,27953963,5306320]⟩,⟨[Bfr303,Bfr1,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr146,Bfr160,Bfr141,Bfr306,Bfr159,Bfr138,Bfr143],[20,58538300,277331220,101521188,42338856,64860012,90303644,82764184,31838280,5045700,36703180,46955840,82568404,49164728,27953963,7451180,5526700,1676080,27953963,5306320]⟩,⟨[Bfr303,Bfr1,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr37,Bfr8,Bfr136,Bfr183,Bfr184,Bfr312,Bfr175,Bfr159,Bfr138,Bfr145],[3,8780745,29066943,11681088,9858192,8727273,4775742,756855,5505477,14762796,7786728,12532740,692138,2443343,1117677,829005,5586039,251412,1946682,795948]⟩]
private theorem Bfrk23:FQ.allOk 19 Bfrc23=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc24:List FQ.C:=[⟨[Bfr320,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr101,Bfr102,Bfr146,Bfr192,Bfr321,Bfr114,Bfr193,Bfr194,Bfr148,Bfr168,Bfr195],[6,83199366,8093186,15909508,13647670,9551484,1513710,11010954,3851180,46111436,17561490,(-7613752),2235354,1658010,9585012,1591896,502824,26445491,19368335,1508472]⟩,⟨[Bfr320,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr27,Bfr8,Bfr146,Bfr183,Bfr321,Bfr114,Bfr193,Bfr194,Bfr155,Bfr197,Bfr195,Bfr115],[3,26682051,15574452,7954754,6823835,4775742,756855,2399229,3106248,14917632,(-3806876),11527859,829005,4792506,795948,251412,1117677,2420901,754236,(-8780745)]⟩,⟨[Bfr320,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr26,Bfr27,Bfr146,Bfr321,Bfr193,Bfr194,Bfr155,Bfr197,Bfr195,Bfr116,Bfr117,Bfr53,Bfr322],[6,83199366,8093186,15909508,13647670,9551484,1513710,20238348,11010954,(-7613752),1658010,1591896,502824,2235354,4841802,27953963,(-3731182),5853830,46111436,26445491]⟩,⟨[Bfr320,Bfr2,Bfr76,Bfr4,Bfr5,Bfr47,Bfr27,Bfr82,Bfr8,Bfr146,Bfr312,Bfr193,Bfr194,Bfr197,Bfr116,Bfr117,Bfr53,Bfr155,Bfr323,Bfr251],[3,42352887,1130919,4775742,756855,31482459,5505477,1950,10117224,(-17452596),829005,795948,251412,1591896,(-1865591),2926915,50351058,1117677,1583241,20469555]⟩,⟨[Bfr320,Bfr41,Bfr25,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr146,Bfr312,Bfr193,Bfr194,Bfr197,Bfr116,Bfr117,Bfr155,Bfr323,Bfr281,Bfr89,Bfr285],[6,83199366,65704416,43863471,41601633,9551484,1513710,11010954,48294174,1658010,1591896,502824,3183792,(-3731182),5853830,2235354,3166482,83861889,42260256,19860777]⟩,⟨[Bfr320,Bfr41,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr47,Bfr146,Bfr312,Bfr193,Bfr194,Bfr197,Bfr116,Bfr117,Bfr53,Bfr155,Bfr323,Bfr89,Bfr314],[3,13645720,7954754,6823835,4775742,756855,5505477,27953963,(-3806876),829005,795948,251412,1591896,(-1865591),2926915,23055718,1117677,1583241,21130128,32000556]⟩,⟨[Bfr320,Bfr41,Bfr2,Bfr76,Bfr4,Bfr5,Bfr82,Bfr182,Bfr146,Bfr312,Bfr193,Bfr194,Bfr197,Bfr116,Bfr117,Bfr53,Bfr155,Bfr323,Bfr286,Bfr277],[3,41599683,10870428,1130919,4775742,756855,20471505,21130128,3016959,829005,795948,251412,1591896,(-1865591),2926915,50351058,1117677,1583241,41601633,5505477]⟩,⟨[Bfr320,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr146,Bfr321,Bfr193,Bfr194,Bfr155,Bfr197,Bfr195,Bfr116,Bfr117,Bfr87,Bfr89,Bfr322],[6,83199366,8093186,15909508,13647670,9551484,1513710,11010954,(-7613752),1658010,1591896,502824,2235354,4841802,27953963,(-3731182),5853830,46111436,42260256,26445491]⟩,⟨[Bfr320,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr146,Bfr312,Bfr193,Bfr194,Bfr197,Bfr116,Bfr117,Bfr87,Bfr89,Bfr155,Bfr323,Bfr316],[3,13645720,32000556,7954754,6823835,4775742,756855,5505477,(-3806876),829005,795948,251412,1591896,(-1865591),2926915,23055718,21130128,1117677,1583241,27953963]⟩,⟨[Bfr320,Bfr41,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr27,Bfr8,Bfr102,Bfr146,Bfr183,Bfr321,Bfr193,Bfr194,Bfr155,Bfr197,Bfr195,Bfr119],[3,26682051,15574452,7954754,6823835,4775742,756855,2399229,3106248,14917632,3988239,(-3806876),11527859,829005,795948,251412,1117677,2420901,754236,4792506]⟩,⟨[Bfr345,Bfr1,Bfr24,Bfr2,Bfr25,Bfr39,Bfr3,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr146,Bfr136,Bfr13,Bfr304,Bfr137,Bfr138,Bfr139,Bfr140],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,21735780,7489020,4584420,86381457,86381457,19245660]⟩,⟨[Bfr345,Bfr1,Bfr24,Bfr2,Bfr25,Bfr39,Bfr3,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr146,Bfr136,Bfr141,Bfr305,Bfr156,Bfr138,Bfr157,Bfr142],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,21735780,7489020,4584420,86381457,86381457,19245660]⟩,⟨[Bfr345,Bfr1,Bfr24,Bfr2,Bfr25,Bfr39,Bfr3,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr146,Bfr136,Bfr141,Bfr306,Bfr159,Bfr138,Bfr160,Bfr143],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,21735780,7489020,4584420,86381457,86381457,19245660]⟩,⟨[Bfr345,Bfr1,Bfr24,Bfr2,Bfr25,Bfr39,Bfr3,Bfr4,Bfr5,Bfr6,Bfr37,Bfr97,Bfr146,Bfr136,Bfr160,Bfr141,Bfr306,Bfr159,Bfr138,Bfr143],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,86381457,21735780,7489020,4584420,86381457,19245660]⟩]
private theorem Bfrk24:FQ.allOk 19 Bfrc24=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc25:List FQ.C:=[⟨[Bfr345,Bfr1,Bfr24,Bfr2,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr182,Bfr146,Bfr183,Bfr184,Bfr312,Bfr175,Bfr159,Bfr138,Bfr145],[24,89230416,120000360,145191663,43628742,64008832,65765992,46190088,6016608,56761176,3130938,85389153,2998976,67028599,8694312,2995608,82221480,1833768,11689920,7698264]⟩,⟨[Bfr351,Bfr41,Bfr2,Bfr3,Bfr4,Bfr5,Bfr27,Bfr101,Bfr102,Bfr171,Bfr146,Bfr136,Bfr192,Bfr321,Bfr114,Bfr193,Bfr194,Bfr148,Bfr168,Bfr195],[6,3221312,44529598,439290,11547522,1504152,14190294,16662192,22307604,33221402,(-32133252),12544858,2173578,748902,10960146,1924566,458442,27418493,20646881,1375326]⟩,⟨[Bfr351,Bfr24,Bfr2,Bfr349,Bfr3,Bfr4,Bfr5,Bfr27,Bfr82,Bfr146,Bfr136,Bfr183,Bfr321,Bfr114,Bfr193,Bfr194,Bfr155,Bfr197,Bfr195,Bfr115],[30,150000450,330725910,13232997,2196450,57737610,7520760,70951470,83310960,(-24423312),8487976,233181613,3744510,54800730,9622830,2292210,10867890,22990170,6876630,(-111538020)]⟩,⟨[Bfr351,Bfr24,Bfr2,Bfr349,Bfr3,Bfr4,Bfr5,Bfr27,Bfr82,Bfr146,Bfr136,Bfr183,Bfr321,Bfr193,Bfr194,Bfr155,Bfr197,Bfr195,Bfr116,Bfr117],[30,150000450,330725910,13232997,2196450,57737610,7520760,70951470,83310960,(-24423312),8487976,233181613,3744510,9622830,2292210,10867890,22990170,6876630,(-17621390),37179340]⟩,⟨[Bfr351,Bfr2,Bfr35,Bfr76,Bfr81,Bfr4,Bfr5,Bfr27,Bfr182,Bfr102,Bfr171,Bfr146,Bfr183,Bfr312,Bfr193,Bfr194,Bfr148,Bfr155,Bfr195,Bfr119],[3,39528699,13684035,6052784,6272429,5773761,752076,7095147,4165548,5673729,15000045,(-3521768),4970876,374451,962283,229221,1924566,1086789,1062114,5480073]⟩,⟨[Bfr357,Bfr1,Bfr358,Bfr24,Bfr2,Bfr3,Bfr4,Bfr27,Bfr56,Bfr359,Bfr360,Bfr221,Bfr13,Bfr31,Bfr17,Bfr44,Bfr228,Bfr236,Bfr53,Bfr279],[2,7435868,249634,60131686,24981072,146430,3849174,7507130,20065618,22572538,59790146,(-5184691),724526,152814,641522,2777032,250692,50131656,33354342,20065618]⟩]
private theorem Bfrk25:FQ.allOk 19 Bfrc25=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc26:List FQ.C:=[⟨[Bfr317,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr96,Bfr136,Bfr13,Bfr184,Bfr318,Bfr120,Bfr185,Bfr186,Bfr138,Bfr187],[20,277331220,101521188,42338856,64860012,65721280,58181820,31838280,5045700,36703180,46955840,58538300,24582364,664797,6786383,5526700,141106704,5306320,1676080,22925723,5028240]⟩,⟨[Bfr317,Bfr41,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr8,Bfr96,Bfr136,Bfr184,Bfr318,Bfr120,Bfr185,Bfr186,Bfr138,Bfr188],[1,12914904,4494267,636139,2687531,3286064,2909091,1591914,252285,1835159,2030573,951657,2926915,938222,372559,276335,6315606,265316,83804,1179526,251412]⟩,⟨[Bfr317,Bfr41,Bfr2,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr37,Bfr96,Bfr146,Bfr189,Bfr319,Bfr120,Bfr185,Bfr186,Bfr190,Bfr191,Bfr187],[6,83199366,22498082,4305700,23111956,20850118,9551484,1513710,11010954,9644676,17301644,17561490,6791144,2235354,1658010,31192356,1591896,502824,9947843,6764051,5401836]⟩,⟨[Bfr317,Bfr41,Bfr2,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr37,Bfr8,Bfr96,Bfr146,Bfr189,Bfr319,Bfr120,Bfr185,Bfr186,Bfr196,Bfr187],[3,31651840,11249041,2152850,11555978,10425059,4775742,756855,5505477,14770181,8650822,9947843,8780745,3395572,1117677,829005,15596178,795948,251412,1591896,2700918]⟩,⟨[Bfr350,Bfr24,Bfr2,Bfr25,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr37,Bfr182,Bfr96,Bfr136,Bfr184,Bfr318,Bfr120,Bfr185,Bfr186,Bfr138,Bfr187],[9,45000135,50208981,9596785,29634956,23441004,24099939,17321283,2256228,21285441,19246672,4912077,33461406,11011224,3260367,1123353,65321847,2886849,687663,10157418,2062989]⟩,⟨[Bfr350,Bfr24,Bfr2,Bfr39,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr37,Bfr182,Bfr96,Bfr136,Bfr184,Bfr318,Bfr120,Bfr185,Bfr186,Bfr138,Bfr188],[3,15000045,14902559,6659059,7813668,8033313,5773761,752076,7095147,7824011,6884165,4846453,11153802,2753524,1086789,374451,19023297,962283,229221,3385806,687663]⟩,⟨[Bfr350,Bfr24,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr37,Bfr96,Bfr171,Bfr146,Bfr189,Bfr319,Bfr120,Bfr185,Bfr186,Bfr190,Bfr191,Bfr187],[6,20229352,32979040,17835976,18275266,11547522,1504152,14190294,6530892,17191224,22307604,9770738,4417280,2173578,748902,28151370,1924566,458442,14467799,10618667,4297806]⟩,⟨[Bfr350,Bfr24,Bfr2,Bfr76,Bfr81,Bfr4,Bfr5,Bfr6,Bfr7,Bfr37,Bfr182,Bfr96,Bfr146,Bfr183,Bfr189,Bfr319,Bfr120,Bfr185,Bfr186,Bfr190,Bfr187],[6,30000090,28093671,17835976,18275266,11547522,1504152,14190294,39234822,17191224,16351965,22307604,4417280,4885369,2173578,748902,28151370,1924566,458442,3849132,4297806]⟩]
private theorem Bfrk26:FQ.allOk 20 Bfrc26=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG64_aux_1_63:MixRules62 .aux 64 ⟨17490687,17867660,-16783686,5818182,8049029,-13866611,-1005653,0,2926915,50,252285,1835159,-7053165,1591914,372559,276335,83804⟩ 265316:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 29 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 30 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.pos um ut ez az hz.hw z0x0 z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases step53 p (219) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 a (3) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 4 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.limit h.oddLimit ut ay z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 0 h.q.he.1 h.q.hv.2 z0x0 d2x3 d3x0 d4x0 d5x0 d5x1 vr
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.pay.floor ut rb ez ezr erz az hz.hw z0x0 z0x1 d0x1 d0x2
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut rb ez erz z0x0 z0x1 d0x0 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x2 d1x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 5 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz ut av ez erz az hz.hw z0x0 z0x1 d0x0 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x1 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 1 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d2x5 ve
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have nhp:=hp
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 18 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x1 d0x0 d1x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 1 z0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 1 z0x0 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 2 z0x0 d1x0
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 19 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 13 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 3 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 4 z0x0 d1x0
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 21 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 4 z0x0 d3x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 4 z0x0 d3x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 5 z0x0 d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 6 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 5 z0x0 d1x1
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 23 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x2 d0x1 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 k (32) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 24 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x2 d0x1 d1x2 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 her z0x2 d0x0 d0x1 d1x2 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um hg ef z0x0 z0x2 d0x1 d1x2 d2x0 d3x0 d5x1 d5x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 3 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos un ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 4 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 5 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
      ·rcases step53 r (65) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk5 0 hg d0x0 d2x0 d3x1 d3x3 d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.q.hp (by decide) (32) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 3 h.q.he.2 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x1 d1x2 d3x0 d3x5 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 6 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 7 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 8 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 7 d0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 8 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 9 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 10 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x2 d0x0 d1x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 11 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 12 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk3 0 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x2 d0x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk3 1 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk3 2 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk3 3 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1 d0x1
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
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk23 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk23 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 14 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk23 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk23 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk23 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·rcases step53 k (9) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 1 h.q.hv.1 h.q.hv.2 h.b0 h.so hk d0x0 d1x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 16 ζ h.q.hc h.q.he.2 h.b0 h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0 d5x0
       ·rcases step53 k (12) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 27 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 28 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uv hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk23 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk23 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk23 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 29 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos re ut uk ue hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 30 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 31 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d7x1
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d3x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 4 h.q.he.2 vr d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk26 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk26 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk26 2 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk24 0 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk26 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hk lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk24 1 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk24 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk24 3 ζ h.q.hi h.b0 h.cz h.pay.pos re ut uk ue hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk24 4 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d5x0 d5x1 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk24 5 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk24 6 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d7x1
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk24 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d4x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 4 h.q.he.2 vr d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk24 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x5 d5x0 d5x1 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk24 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1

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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (63) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 5 h.q.he.2 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 1 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 7 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d2x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x1 d2x0 d3x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 4 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 6 ζ h.q.hc h.q.hX h.q.hv.2 h.b0 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x1 d2x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d1x0 d2x4
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (53) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 7 ζ h.q.hc h.q.hX h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 8 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x2 d1x3 d3x0 d5x0
       ·rcases step53 p (194) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 9 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d1x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax1 wax2 d0x2 d1x0 d1x2 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (53) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 4 h.q.he.2 lm high.eq g0x0 wax0 d1x1 d2x0 d3x0
      ·rcases step53 p (194) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 0 h.q.he.2 high.eq g0x0 wax0 d1x2 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 14 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 24 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk20 25 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk21 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPointG64Aux63
