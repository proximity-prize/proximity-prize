import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18168937 (.sub (.v 0) (.v 1))) (.mul 17641456 (.v 1))) (.mul (-16569690) (.v 2))) (.mul 5183502 (.v 3))) (.mul 8507612 (.sub (.v 4) (.v 5)))) (.mul (-13690515) (.v 6))) (.mul (-532528) (.sub (.v 7) (.v 5)))) (.mul 4117170 (.v 8))) (.mul 249083 (.v 9))) (.mul 2899739 (.v 10))) (.mul 2116351 (.v 11))) (.mul 351873 (.v 12))) (.mul 97315 (.v 13))) (.mul 352725 (.v 14))) (.k 0)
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
private noncomputable def fr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)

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
private noncomputable def fr32:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr33:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr34:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr36:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr37:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr38:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr39:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr40:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr41:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr42:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr43:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr44:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr46:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr47:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr48:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr50:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr52:FQ.R:=.le (.v 9) (.k 219)
private noncomputable def fr53:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr54:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def fr55:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr56:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr57:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def fr58:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr59:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 64)
private noncomputable def fr60:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr61:FQ.R:=.le (.v 6) (.k 219)
private noncomputable def fr62:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr63:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr64:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr65:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 9)
private noncomputable def fr66:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr67:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr68:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr69:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def fr70:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr71:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def fr72:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr73:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr74:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)

private noncomputable def fr76:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr77:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr78:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr79:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 64))
private noncomputable def fr80:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def fr81:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr82:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr83:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr84:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr85:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr86:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr87:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr88:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr89:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr90:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr91:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr93:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr94:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr95:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18168937 (.sub (.v 0) (.v 1))) (.mul 17641456 (.v 1))) (.mul (-16569690) (.v 2))) (.mul 5183502 (.v 3))) (.mul 8507612 (.sub (.v 4) (.v 5)))) (.mul (-13690515) (.v 6))) (.mul (-532528) (.sub (.v 7) (.v 5)))) (.mul 4117170 (.v 8))) (.mul 9782528 (.v 6))) (.mul 249083 (.v 9))) (.mul 2899739 (.v 10))) (.mul (-7574152) (.v 16))) (.mul 2116351 (.v 11))) (.mul 351873 (.v 12))) (.mul 97315 (.v 13))) (.mul 352725 (.v 14))) (.k 0)
private noncomputable def fr96:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 8)
private noncomputable def fr97:FQ.R:=.le (.k 64) (.v 16)
private noncomputable def fr98:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr99:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr100:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18168937 (.sub (.v 0) (.v 1))) (.mul 17641456 (.v 1))) (.mul (-16569690) (.v 2))) (.mul 5183502 (.v 3))) (.mul 8507612 (.sub (.v 4) (.v 5)))) (.mul (-13690515) (.v 6))) (.mul (-532528) (.sub (.v 7) (.v 5)))) (.mul 4117170 (.v 8))) (.mul 9782528 (.v 6))) (.mul 249083 (.v 9))) (.mul 2899739 (.v 10))) (.mul (-7574152) (.v 15))) (.mul 2116351 (.v 11))) (.mul 351873 (.v 12))) (.mul 97315 (.v 13))) (.mul 352725 (.v 14))) (.k 0)
private noncomputable def fr101:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr102:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 8)
private noncomputable def fr103:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def fr104:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr105:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr106:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fr107:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr108:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr109:FQ.R:=.le (.v 4) (.k 70)
private noncomputable def fr110:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 4)
private noncomputable def fr111:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr113:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr114:FQ.R:=.le (.mul 2 (.k 64)) (.v 15)
private noncomputable def fr115:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr116:FQ.R:=.eq (.v 15) (.mul 3 (.k 64))
private noncomputable def fr117:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr118:FQ.R:=.le (.mul 4 (.k 64)) (.v 15)
private noncomputable def fr119:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr120:FQ.R:=.le (.mul 2 (.k 64)) (.v 16)
private noncomputable def fr121:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr122:FQ.R:=.eq (.v 16) (.mul 3 (.k 64))
private noncomputable def fr123:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr124:FQ.R:=.le (.mul 4 (.k 64)) (.v 16)
private noncomputable def fr125:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fr126:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr127:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 13)
private noncomputable def fr128:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr129:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr130:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr131:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr132:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr133:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr134:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr135:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr136:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr137:FQ.R:=.le (.mul (-5) (.k 64)) (.v 13)
private noncomputable def fr138:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr139:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr140:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr141:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def fr142:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def fr143:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def fr144:FQ.R:=.le (.mul 4 (.k 64)) (.v 12)
private noncomputable def fr145:FQ.R:=.le (.mul 15 (.k 64)) (.v 14)
private noncomputable def fr146:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr147:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr148:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr149:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fr150:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr151:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def fr152:FQ.R:=.le (.v 1) (.mul 2 (.k 64))
private noncomputable def fr153:FQ.R:=.le (.v 1) (.mul 3 (.k 64))

private noncomputable def fr155:FQ.R:=.le (.mul 4 (.v 15)) (.v 12)
private noncomputable def fr156:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr157:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr158:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr159:FQ.R:=.le (.mul 9 (.k 64)) (.v 13)
private noncomputable def fr160:FQ.R:=.le (.v 17) (.mul 3 (.k 64))

private noncomputable def fr162:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr163:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 5))
private noncomputable def fr164:FQ.R:=.le (.sub (.mul 4 (.v 6)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 7)
private noncomputable def fr165:FQ.R:=.le (.v 7) (.sub (.mul 4 (.v 6)) (.k 64))
private noncomputable def fr166:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def fr167:FQ.R:=.eq (.v 15) (.k 64)
private noncomputable def fr168:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 15)) (.k 64))
private noncomputable def fr169:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 15))
private noncomputable def fr170:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def fr171:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr172:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr173:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def fr174:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fr175:FQ.R:=.eq (.v 16) (.k 64)
private noncomputable def fr176:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr177:FQ.R:=.eq (.v 2) (.sub (.v 3) (.v 5))
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr179:FQ.R:=.le (.v 2) (.k 12)
private noncomputable def fr180:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 2)) (.v 5))
private noncomputable def fr181:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 3)
private noncomputable def fr182:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr183:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr184:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 12)
private noncomputable def fr185:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr186:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 18))) (.v 13)
private noncomputable def fr187:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr188:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr189:FQ.R:=.le (.sub (.v 18) (.k 64)) (.v 12)
private noncomputable def fr190:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr191:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.k 64))
private noncomputable def fr192:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 12)
private noncomputable def fr193:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr194:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def fr195:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr196:FQ.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def fr197:FQ.R:=.le (.mul 4 (.v 15)) (.v 16)
private noncomputable def fr198:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr199:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr200:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr201:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr202:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))


private noncomputable def fr205:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr206:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr207:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr208:FQ.R:=.le (.mul (-9) (.k 64)) (.v 13)




private noncomputable def fr213:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr214:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fr215:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr216:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fr217:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr218:FQ.R:=.le (.mul 0 (.k 64)) (.v 13)
private noncomputable def fr219:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr220:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr222:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr223:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr224:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr226:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr227:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr228:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr229:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr230:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr231:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr232:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr233:FQ.R:=.le (.v 9) (.k 194)
private noncomputable def fr234:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 9)
private noncomputable def fr235:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr236:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr237:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr238:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr239:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr240:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr241:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr242:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr243:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr244:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr245:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def fr246:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr247:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 7)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr248:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 7))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr249:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def fr250:FQ.R:=.le (.v 6) (.k 194)
private noncomputable def fr251:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr252:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr253:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr254:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr255:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr256:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr257:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr258:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr260:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))

private noncomputable def fr262:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr263:FQ.R:=.eq (.v 16) (.mul 2 (.k 64))
private noncomputable def fr264:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 15))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def fr265:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 16))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def fr266:FQ.R:=.le (.mul (-2) (.k 64)) (.v 16)
private noncomputable def fr267:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr268:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 17))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def fr269:FQ.R:=.le (.mul (-2) (.k 64)) (.v 17)
private noncomputable def fr270:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fr271:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr272:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr273:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr274:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr275:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr276:FQ.R:=.le (.neg (.k 64)) (.v 15)
private noncomputable def fr277:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr278:FQ.R:=.le (.neg (.k 64)) (.v 17)
private noncomputable def fr279:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr280:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr281:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr282:FQ.R:=.le (.neg (.k 64)) (.v 16)
private noncomputable def fr283:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr284:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr285:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr286:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr287:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr288:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 15))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 16))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def fr289:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 16))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 17))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def fr290:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr291:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr292:FQ.R:=.le (.v 3) (.k 32)
private noncomputable def fr293:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 3)
private noncomputable def fr294:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr295:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def fr296:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fr297:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr298:FQ.R:=.le (.v 1) (.k 65)
private noncomputable def fr299:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr300:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 0)
private noncomputable def fr301:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 32))
private noncomputable def fr302:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr303:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 16))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 18))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def fr304:FQ.R:=.le (.neg (.k 64)) (.v 18)
private noncomputable def fr305:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr306:FQ.R:=.le (.k 64) (.v 18)

private noncomputable def fr308:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 15))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 17))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def fr309:FQ.R:=.le (.k 64) (.v 17)
private noncomputable def fr310:FQ.R:=.le (.mul 3 (.k 64)) (.v 17)
private noncomputable def fr311:FQ.R:=.le (.v 3) (.k 12)
private noncomputable def fr312:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 18)
private noncomputable def fr313:FQ.R:=.le (.mul 3 (.k 64)) (.v 16)
private noncomputable def fr314:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr315:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr316:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr317:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 16))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 19))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def fr318:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 19)
private noncomputable def fr319:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 64))) (.v 19)
private noncomputable def fr320:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490687 (.sub (.v 0) (.v 1))) (.mul 17867660 (.v 1))) (.mul (-16783686) (.v 2))) (.mul 5818182 (.v 3))) (.mul 8049029 (.sub (.v 4) (.v 5)))) (.mul (-13866611) (.v 6))) (.mul (-1005653) (.sub (.v 7) (.v 5)))) (.mul 2926915 (.v 8))) (.mul 50 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835159 (.v 10))) (.mul (-7053165) (.v 15))) (.mul 1591914 (.v 11))) (.mul 372559 (.v 12))) (.mul 276335 (.v 18))) (.mul 83804 (.v 13))) (.mul 265316 (.v 14))) (.k 0)
private noncomputable def fr321:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 18)
private noncomputable def fr322:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 15)) (.k 64))
private noncomputable def fr323:FQ.R:=.le (.mul 4 (.v 15)) (.v 17)
private noncomputable def fr324:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 64))
private noncomputable def fr325:FQ.R:=.le (.v 4) (.k 63)
private noncomputable def fr326:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 0)
private noncomputable def fr327:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 31))
private noncomputable def fr328:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr329:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr330:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 64))
private noncomputable def fr331:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr332:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def fr333:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr334:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr335:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr336:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr337:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr338:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr339:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr340:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 15))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr341:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 16))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr342:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr343:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 15))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 16))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr344:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 16))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 17))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr345:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 16))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 18))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr346:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 15))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 17))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr347:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def fr348:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 10)
private noncomputable def fr349:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr350:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 16))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 19))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr351:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 15))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 18))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr352:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr353:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr354:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr355:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr356:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr357:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 17))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 18))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr358:FQ.R:=.le (.mul (-2) (.k 64)) (.v 18)
private noncomputable def fr359:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 15)) (.v 4))
private noncomputable def fr360:FQ.R:=.eq (.v 17) (.k 64)
private noncomputable def fr361:FQ.R:=.le (.v 9) (.k 184)
private noncomputable def fr362:FQ.R:=.le (.add (.k 184) (.k 1)) (.v 9)
private noncomputable def fr363:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr364:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr112,fr113],[1,1]⟩,⟨[fr284,fr285],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr149,fr150,fr151],[4,1,1]⟩,⟨[fr149,fr150,fr152],[4,1,1]⟩,⟨[fr149,fr150,fr153],[4,1,1]⟩,⟨[fr299,fr300,fr301],[1,1,1]⟩,⟨[fr299,fr284,fr315],[1,1,1]⟩,⟨[fr299,fr326,fr327],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr106,fr69],[1,(-1)]⟩,⟨[fr106,fr72],[1,1]⟩,⟨[fr19,fr106],[(-1),1]⟩,⟨[fr19,fr69],[1,(-1)]⟩,⟨[fr19,fr72],[1,1]⟩,⟨[fr20,fr125],[1,1]⟩,⟨[fr20,fr106],[1,1]⟩,⟨[fr69,fr72],[1,1]⟩,⟨[fr72,fr106],[1,1]⟩,⟨[fr72,fr125],[1,1]⟩,⟨[fr72,fr69],[1,1]⟩,⟨[fr132,fr106],[1,1]⟩,⟨[fr132,fr125],[1,1]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr132,fr69],[1,1]⟩,⟨[fr134,fr106],[1,1]⟩,⟨[fr134,fr125],[1,1]⟩,⟨[fr134,fr69],[1,1]⟩]
private theorem frk3:FQ.allOk 3 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr294,fr69,fr295,fr296,fr297,fr298],[12,1,6,(-6),2,10]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr76,fr77,fr78,fr79,fr80],[4,4,4,1,4]⟩,⟨[fr2,fr176,fr177,fr178,fr179,fr62,fr180],[1,1,(-1),1,3,(-1),1]⟩,⟨[fr254,fr2,fr255,fr256,fr62,fr257],[2,1,1,1,(-3),1]⟩,⟨[fr254,fr76,fr58,fr35,fr333,fr334,fr335],[5,3,3,3,4,1,6]⟩,⟨[fr254,fr76,fr58,fr333,fr334,fr337,fr338],[5,3,3,4,1,3,6]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr76,fr58,fr7,fr222,fr223,fr224,fr225,fr226],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr25,fr34,fr76,fr271,fr328,fr329,fr330,fr331],[14,4,2,2,2,6,1,2]⟩,⟨[fr254,fr58,fr222,fr224,fr255,fr338,fr62,fr257],[3,1,2,(-1),1,3,(-5),(-1)]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr35,fr58,fr59,fr60,fr7,fr61,fr62,fr63,fr64],[5,42,(-10),1,60,2,(-42),80,80]⟩,⟨[fr25,fr34,fr76,fr162,fr163,fr164,fr165,fr166],[16,8,2,2,(-2),1,1,6]⟩,⟨[fr25,fr34,fr24,fr76,fr162,fr198,fr199,fr200,fr201],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr25,fr34,fr24,fr76,fr162,fr198,fr199,fr200,fr202],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr237,fr238,fr239,fr240,fr241,fr242,fr243,fr244],[14,4,12,8,(-3),6,6,12]⟩,⟨[fr7,fr25,fr34,fr76,fr271,fr272,fr273,fr274,fr275],[1,51,43,2,2,1,4,1,1]⟩,⟨[fr25,fr34,fr24,fr76,fr162,fr198,fr200,fr324,fr325],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr25,fr34,fr76,fr162,fr198,fr199,fr200,fr324,fr332],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[fr25,fr34,fr24,fr76,fr162,fr198,fr200,fr352,fr353],[14,6,6,2,2,12,(-6),1,10]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr237,fr245,fr246,fr241,fr247,fr248,fr243,fr249,fr250,fr251],[336,76,152,23,8,8,168,412,16,164]⟩]
private theorem frk9:FQ.allOk 9 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[1,4117170,6519157,527481,2116351,249083,2899739,2568815,5406269,2568815,5715431,599,(-5182903),351873,97315,352725]⟩,⟨[fr0,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[1,4117170,6519157,527481,249083,2899739,2568815,5406269,2568815,5715431,599,(-5182903),351873,97315,2116351,352725]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr3,fr4,fr26,fr27,fr68,fr28,fr9,fr10,fr70,fr71,fr17],[6,24703020,2111238,35556728,100428362,3164886,12698106,7022508,5442450,498166,35553134,17960544,64186140,(-12756913),583890,2116350]⟩,⟨[fr0,fr1,fr23,fr41,fr2,fr76,fr81,fr4,fr5,fr27,fr82,fr83,fr84,fr32,fr85,fr53],[3,12351510,1055619,13605869,37358721,1957981,3540424,6349053,747249,8699217,6526818,291945,(-1361545),1058175,27465676,35547374]⟩,⟨[fr0,fr1,fr23,fr2,fr3,fr4,fr5,fr6,fr86,fr83,fr32,fr87,fr88,fr89,fr90,fr51],[1,4117170,351873,17641456,527481,2116351,249083,2899739,1834958,97315,352725,16569690,6845557,7975084,13690515,14820641]⟩,⟨[fr0,fr1,fr23,fr2,fr3,fr4,fr5,fr6,fr11,fr86,fr83,fr32,fr87,fr89,fr90,fr91],[1,4117170,351873,11925426,527481,2116351,249083,2899739,5716030,1834958,97315,352725,(-2837454),7975084,13690515,7975084]⟩,⟨[fr0,fr1,fr23,fr41,fr2,fr3,fr5,fr27,fr82,fr28,fr11,fr92,fr86,fr83,fr16,fr17],[1,4117170,351873,4201673,13439184,527481,249083,2899739,2175606,9488842,3540424,7975084,1834958,97315,2116351,352725]⟩,⟨[fr0,fr1,fr23,fr41,fr2,fr3,fr4,fr5,fr27,fr82,fr28,fr11,fr92,fr83,fr93,fr94],[1,4117170,351873,4201673,13439184,527481,2116351,249083,2899739,2175606,9488842,3540424,7975084,97315,1834958,352725]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr23,fr24,fr25,fr3,fr4,fr5,fr26,fr27,fr28,fr10,fr29,fr30,fr31,fr32,fr33],[2,8234340,703746,390854714,468304180,1054962,4232702,498166,4351212,5799478,319077760,91182900,7975084,(-18541919),194630,705450,7975084]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr34,fr35,fr3,fr4,fr36,fr37,fr9,fr10,fr30,fr31,fr32,fr38],[18,74109060,6333714,98684506,403318819,27428137,46068326,9494658,38094318,1583755,16082450,33153386,295877940,(-55490659),1751670,6349050,2899739]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr39,fr3,fr4,fr37,fr28,fr9,fr10,fr30,fr31,fr32,fr40,fr38],[54,222327180,19001142,519710417,1406899801,60461552,28483974,114282954,6790858,120294531,161644896,925643940,(-172806997),5255010,19047150,1583755,8699217]⟩,⟨[fr0,fr1,fr23,fr41,fr2,fr3,fr4,fr42,fr6,fr7,fr28,fr9,fr30,fr31,fr32,fr40,fr43],[3,12351510,1055619,6569822,18206370,1582443,6349053,28356825,8699217,8980272,16803546,16452762,(-14401724),291945,1058175,249083,32093070]⟩,⟨[fr0,fr1,fr23,fr24,fr2,fr25,fr35,fr3,fr4,fr42,fr27,fr10,fr30,fr31,fr32,fr44,fr45],[2,8234340,703746,241425,5916876,14633040,5986848,1054962,4232702,2490830,7975084,26377040,(-5082581),194630,705450,2175606,249083]⟩,⟨[fr0,fr1,fr23,fr41,fr2,fr3,fr4,fr42,fr6,fr7,fr8,fr9,fr10,fr30,fr31,fr32,fr46],[2,8234340,703746,3735047,5067658,1054962,4232702,7472490,5799478,10119290,5830878,10119290,6450400,(-5082581),194630,705450,249083]⟩,⟨[fr0,fr1,fr23,fr25,fr39,fr3,fr4,fr6,fr47,fr27,fr8,fr10,fr30,fr31,fr32,fr48,fr49],[2,8234340,703746,4674512,2396,1054962,4232702,781634,1314189,5017844,5914480,18906946,(-5082581),194630,705450,3735047,249083]⟩,⟨[fr0,fr1,fr23,fr3,fr4,fr42,fr27,fr28,fr30,fr31,fr32,fr44,fr50,fr51,fr52,fr53,fr54],[58,238795860,20408634,30593898,122748358,1050013346,231277436,712428490,(-238403539),5644270,20458050,63092574,16324276,647926820,18201738,248613530,255928734]⟩,⟨[fr0,fr1,fr23,fr2,fr25,fr3,fr4,fr42,fr27,fr10,fr30,fr31,fr32,fr44,fr50,fr51,fr65],[150,617575500,52780950,592500984,1621689020,79122150,317452650,95840,598131300,2053571260,(-194393305),14597250,52908750,163170450,1198,1196238640,37360054]⟩,⟨[fr0,fr1,fr23,fr2,fr25,fr3,fr4,fr42,fr6,fr7,fr9,fr30,fr31,fr32,fr40,fr50,fr66],[590,2429130300,207605070,5366767540,5830696020,311213790,1248647090,834751510,1710846010,10901513560,7803406560,(-1312561125),57415850,208107750,37360054,17439404,4567696700]⟩,⟨[fr0,fr1,fr23,fr2,fr3,fr4,fr42,fr6,fr47,fr7,fr28,fr9,fr10,fr30,fr31,fr32,fr67],[4,16468680,1407492,39230486,2109924,8465404,34871620,11598956,5433483,1106730,27396734,16503533,2937480,(-10165162),389260,1410900,498166]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr3,fr36,fr27,fr68,fr28,fr9,fr10,fr29,fr30,fr31,fr16,fr17],[28,115280760,9852444,154422287,461253042,14769468,585209,30079772,2129705,149138634,94349634,293683230,585209,(-58751982),2724820,59257828,9876300]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr35,fr3,fr4,fr36,fr37,fr28,fr9,fr10,fr73,fr74,fr38,fr17],[18,74109060,6333714,126112643,403318819,46068326,9494658,38094318,1583755,16082450,27428137,33153386,295877940,55490659,1751670,2899739,6349050]⟩,⟨[fr0,fr1,fr23,fr41,fr2,fr3,fr4,fr42,fr27,fr68,fr28,fr9,fr73,fr74,fr44,fr43,fr17],[3,12351510,1055619,342747,13971959,1582443,6349053,32093070,4476852,249083,31748526,8980272,14401724,291945,1755627,32093070,1058175]⟩,⟨[fr0,fr1,fr23,fr24,fr2,fr25,fr35,fr3,fr4,fr42,fr27,fr10,fr73,fr74,fr44,fr45,fr17],[2,8234340,703746,241425,5916876,14633040,5986848,1054962,4232702,2490830,7975084,26377040,5082581,194630,2175606,249083,705450]⟩,⟨[fr0,fr1,fr23,fr41,fr2,fr25,fr3,fr4,fr42,fr6,fr7,fr9,fr10,fr73,fr74,fr46,fr17],[2,8234340,703746,3735047,10898536,11661756,1054962,4232702,7472490,5799478,15950168,15950168,6450400,5082581,194630,249083,705450]⟩,⟨[fr0,fr1,fr23,fr25,fr39,fr3,fr4,fr6,fr47,fr27,fr8,fr10,fr73,fr74,fr48,fr49,fr17],[2,8234340,703746,4674512,2396,1054962,4232702,781634,1314189,5017844,5914480,18906946,5082581,194630,3735047,249083,705450]⟩,⟨[fr0,fr1,fr23,fr41,fr2,fr3,fr4,fr42,fr6,fr7,fr68,fr28,fr9,fr73,fr74,fr50,fr17],[30,123515100,10556190,51567075,272370946,15824430,63490530,256744560,78561162,64509696,351292,189112980,153988860,74482255,2919450,3209307,10581750]⟩,⟨[fr0,fr1,fr23,fr41,fr2,fr3,fr4,fr42,fr6,fr7,fr28,fr9,fr10,fr73,fr74,fr67,fr17],[2,8234340,703746,5433483,14181760,1054962,4232702,17435810,5799478,5986848,8264884,10968508,1468740,5082581,194630,249083,705450]⟩,⟨[fr100,fr23,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr27,fr101,fr102,fr103,fr98,fr104,fr105,fr17],[6,2111238,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,24703020,97823236,583890,59282564,3810893,2116350]⟩,⟨[fr100,fr23,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr27,fr101,fr102,fr103,fr30,fr74,fr17,fr104],[6,2111238,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,24703020,97823236,(-2059223),583890,2116350,59282564]⟩,⟨[fr100,fr23,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr27,fr101,fr30,fr74,fr114,fr104,fr115,fr17],[6,2111238,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,(-2059223),583890,97823236,59282564,(-24703020),2116350]⟩,⟨[fr100,fr23,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr27,fr101,fr30,fr74,fr104,fr116,fr117,fr17],[6,2111238,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,(-2059223),583890,59282564,(-89588896),8234340,2116350]⟩,⟨[fr100,fr23,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr27,fr101,fr30,fr74,fr104,fr118,fr119,fr17],[6,2111238,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,(-2059223),583890,59282564,73120216,24703020,2116350]⟩,⟨[fr100,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr27,fr101,fr102,fr103,fr126,fr127,fr13,fr17,fr104],[6,23447922,56071142,40636264,8267174,11432060,12698106,1494498,17398434,13053636,24703020,97823236,3810893,583890,2111238,2116350,59282564]⟩,⟨[fr100,fr1,fr25,fr76,fr81,fr4,fr5,fr26,fr27,fr171,fr146,fr167,fr141,fr159,fr143,fr172,fr173],[1,4117170,43087492,10590536,11118017,2116351,249083,2175606,2899739,15185114,(-10585489),7574152,351873,97315,352725,19093101,27638021]⟩,⟨[fr100,fr1,fr24,fr2,fr3,fr4,fr5,fr27,fr146,fr167,fr141,fr159,fr143,fr172,fr53,fr174,fr44],[1,4117170,4067097,17641456,527481,2116351,249083,3987542,532528,7574152,351873,97315,352725,7975084,16569690,5716030,1087803]⟩,⟨[fr100,fr1,fr2,fr34,fr3,fr4,fr5,fr27,fr101,fr171,fr146,fr167,fr141,fr159,fr143,fr172,fr181],[1,4117170,32035540,10326987,527481,2116351,249083,2899739,2175606,4067097,532528,7574152,351873,97315,352725,7975084,5716030]⟩,⟨[fr100,fr1,fr2,fr76,fr81,fr4,fr5,fr6,fr27,fr82,fr8,fr146,fr183,fr167,fr144,fr159,fr145],[2,8234340,17089840,1756870,2811832,4232702,498166,3230663,2568815,2996564,7815974,(-1746776),10946026,15148304,703746,194630,705450]⟩,⟨[fr264,fr1,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr12,fr13,fr39,fr14,fr15],[1,2926915,5191484,377273,300,1591914,252285,1835159,1568608,5475368,1568308,6822935,(-5817582),372559,276335,83804,265316]⟩,⟨[fr264,fr1,fr2,fr76,fr81,fr5,fr6,fr7,fr8,fr9,fr10,fr12,fr13,fr39,fr14,fr16,fr17],[1,2926915,5191484,377273,300,252285,1835159,1568608,5475368,1568308,6822935,(-5817582),372559,276335,83804,1591914,265316]⟩,⟨[fr264,fr1,fr23,fr270,fr25,fr34,fr35,fr76,fr4,fr27,fr68,fr28,fr10,fr70,fr71,fr44,fr17],[2,5853830,745118,552670,28737914,10832994,3995352,753946,3183828,8052516,168190,3994152,23739070,(-4590991),167608,8418758,530632]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr264,fr1,fr23,fr41,fr2,fr76,fr81,fr4,fr5,fr83,fr84,fr276,fr32,fr85,fr53,fr89,fr277],[3,8780745,1117677,13645870,32000556,7954754,6823835,4775742,756855,251412,(-1705955),829005,795948,27953963,23055718,21130128,5505477]⟩,⟨[fr264,fr1,fr23,fr2,fr280,fr76,fr4,fr5,fr6,fr83,fr84,fr276,fr32,fr85,fr53,fr89,fr251],[2,5853830,745118,34980174,1200,753946,3183828,504570,3670318,167608,(-3411615),552670,530632,27733222,33567372,14086752,13646470]⟩,⟨[fr264,fr1,fr23,fr41,fr25,fr76,fr81,fr4,fr5,fr6,fr28,fr86,fr83,fr276,fr32,fr89,fr281],[4,11707660,1490236,42225926,57043462,29242314,27734422,6367656,1009140,7340636,13240518,7043381,335216,1105340,1061264,28173504,55907926]⟩,⟨[fr264,fr1,fr23,fr2,fr76,fr4,fr5,fr6,fr11,fr86,fr83,fr276,fr32,fr85,fr87,fr89,fr90],[4,11707660,1490236,42667408,1507892,6367656,1009140,7340636,27295340,5,335216,1105340,1061264,28173504,12544064,28173504,27292940]⟩,⟨[fr264,fr1,fr23,fr270,fr41,fr2,fr76,fr5,fr27,fr82,fr28,fr11,fr92,fr86,fr83,fr16,fr17],[4,11707660,1490236,1105340,15937916,54022432,1507892,1009140,7340636,13492232,39528528,13803108,28173504,7043381,335216,6367656,1061264]⟩,⟨[fr264,fr1,fr23,fr270,fr41,fr2,fr76,fr4,fr5,fr27,fr82,fr28,fr11,fr92,fr83,fr93,fr94],[4,11707660,1490236,1105340,15937916,54022432,1507892,6367656,1009140,7340636,13492232,39528528,13803108,28173504,335216,7043381,1061264]⟩,⟨[fr340,fr1,fr2,fr25,fr3,fr81,fr4,fr5,fr6,fr47,fr9,fr10,fr12,fr13,fr39,fr14,fr15],[2,7435868,22965877,6748436,145831,599,3849174,501384,4730098,7507729,7507130,12543061,(-10709886),724526,249634,152814,641522]⟩,⟨[fr340,fr1,fr2,fr25,fr3,fr81,fr5,fr6,fr47,fr9,fr10,fr12,fr13,fr39,fr14,fr16,fr17],[2,7435868,22965877,6748436,145831,599,501384,4730098,7507729,7507130,12543061,(-10709886),724526,249634,152814,3849174,641522]⟩,⟨[fr340,fr1,fr23,fr270,fr25,fr3,fr4,fr26,fr27,fr68,fr28,fr9,fr10,fr267,fr70,fr71,fr17],[2,7435868,724526,249634,8794256,146430,3849174,5608584,719026,167128,12967242,4986580,9604098,12968440,(-4349051),152814,641522]⟩,⟨[fr340,fr1,fr23,fr41,fr2,fr76,fr81,fr4,fr5,fr27,fr82,fr83,fr84,fr276,fr32,fr85,fr53],[3,11153802,1086789,15320093,34667562,3275752,3495397,5773761,752076,7095147,8331096,229221,(-873847),374451,962283,26016787,36049925]⟩,⟨[fr340,fr1,fr23,fr2,fr3,fr4,fr5,fr6,fr11,fr86,fr83,fr276,fr32,fr85,fr87,fr89,fr90],[4,14871736,1449052,45930556,292860,7698348,1002768,9460196,25089716,3,305628,499268,1283044,30028520,16529252,30028520,25087320]⟩,⟨[fr340,fr1,fr23,fr270,fr41,fr2,fr3,fr5,fr27,fr82,fr28,fr11,fr92,fr86,fr83,fr16,fr17],[4,14871736,1449052,499268,16370332,54647544,292860,1002768,9460196,11108128,38745508,13981588,30028520,7507133,305628,7698348,1283044]⟩,⟨[fr340,fr1,fr23,fr270,fr41,fr2,fr3,fr4,fr5,fr27,fr82,fr28,fr11,fr92,fr83,fr93,fr94],[4,14871736,1449052,499268,16370332,54647544,292860,7698348,1002768,9460196,11108128,38745508,13981588,30028520,305628,7507133,1283044]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr0,fr1,fr23,fr41,fr3,fr4,fr42,fr55,fr27,fr56,fr30,fr31,fr32,fr40,fr44,fr50,fr53,fr57],[30,123515100,10556190,392912455,15824430,63490530,305695350,28043640,119626260,28043640,(-74482255),2919450,10581750,351292,32634090,3209307,497090700,82263810]⟩,⟨[fr95,fr23,fr41,fr2,fr34,fr3,fr4,fr5,fr6,fr36,fr7,fr37,fr82,fr96,fr97,fr98,fr99,fr94],[1,351873,3749174,14167512,16410877,527481,2116351,90270,2899739,158813,123141,158813,7621786,4117170,11222682,97315,7339832,352725]⟩,⟨[fr95,fr23,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr96,fr97,fr107,fr98,fr108,fr94],[30,10556190,117239610,195739518,48431596,98096852,100618434,116442864,63490530,7472490,86992170,79750840,123515100,251985924,10586817,2919450,177847692,10581750]⟩,⟨[fr95,fr23,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr96,fr97,fr107,fr98,fr108,fr17],[30,10556190,117239610,195739518,48431596,98096852,100618434,116442864,63490530,7472490,86992170,79750840,123515100,251985924,10586817,2919450,177847692,10581750]⟩,⟨[fr95,fr23,fr41,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr96,fr97,fr30,fr74,fr17,fr108,fr109],[3,1055619,11723961,30941762,29383637,16586494,18168937,6349053,747249,8699217,7975084,12351510,64346496,5196842,291945,1058175,37358721,32623253]⟩,⟨[fr95,fr23,fr41,fr2,fr39,fr76,fr81,fr4,fr5,fr27,fr37,fr96,fr30,fr74,fr17,fr108,fr110,fr53],[1,351873,3907987,10724416,1003289,1954026,2481507,2116351,249083,2899739,725202,4117170,(-55122),97315,352725,1728491,6999609,5918460]⟩,⟨[fr95,fr23,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr96,fr97,fr30,fr74,fr17,fr108,fr87,fr111,fr89],[10,3518730,39079870,65246506,33539478,38814288,21163510,2490830,28997390,41171700,83995308,6448389,973150,3527250,59282564,10439748,(-59282564),79750840]⟩,⟨[fr95,fr23,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr30,fr74,fr120,fr108,fr121,fr17],[30,10556190,117239610,195739518,48431596,98096852,100618434,116442864,63490530,7472490,86992170,79750840,19345167,2919450,251985924,177847692,(-123515100),10581750]⟩,⟨[fr95,fr23,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr30,fr74,fr108,fr122,fr123,fr17],[30,10556190,117239610,195739518,48431596,98096852,100618434,116442864,63490530,7472490,86992170,79750840,19345167,2919450,177847692,(-210814224),41171700,10581750]⟩,⟨[fr95,fr23,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr30,fr74,fr108,fr124,fr119,fr17],[30,10556190,117239610,195739518,48431596,98096852,100618434,116442864,63490530,7472490,86992170,79750840,19345167,2919450,177847692,128470824,123515100,10581750]⟩,⟨[fr95,fr24,fr2,fr39,fr76,fr4,fr5,fr27,fr37,fr96,fr128,fr129,fr126,fr127,fr13,fr17,fr108,fr53],[8,34659004,85795328,8026312,10669194,16930808,1992664,23197912,5801616,32937360,14889042,51033858,5258043,778520,2814984,2821800,13827928,67199736]⟩,⟨[fr95,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr96,fr97,fr127,fr70,fr13,fr17,fr108,fr87,fr111,fr89],[10,39079870,65246506,33539478,38814288,21163510,2490830,28997390,41171700,83995308,973150,3528939,3518730,3527250,59282564,10439748,(-59282564),79750840]⟩,⟨[fr95,fr23,fr41,fr2,fr34,fr3,fr4,fr36,fr27,fr101,fr37,fr96,fr130,fr129,fr131,fr127,fr73,fr17],[2,703746,274268,49624266,29784500,1054962,4232702,498166,5799478,2856714,498166,8234340,6913964,7043540,17410052,194630,4171973,705450]⟩,⟨[fr95,fr23,fr41,fr2,fr34,fr3,fr4,fr36,fr27,fr101,fr37,fr96,fr130,fr129,fr131,fr133,fr31,fr17],[2,703746,274268,49624266,29784500,1054962,4232702,498166,5799478,2856714,498166,8234340,6913964,7043540,17410052,3588083,194630,705450]⟩,⟨[fr95,fr23,fr41,fr2,fr34,fr3,fr4,fr36,fr27,fr101,fr37,fr96,fr130,fr129,fr131,fr135,fr74,fr17],[2,703746,274268,49624266,29784500,1054962,4232702,498166,5799478,2856714,498166,8234340,6913964,7043540,17410052,3588083,194630,705450]⟩,⟨[fr100,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr101,fr103,fr146,fr13,fr147,fr137,fr148,fr140],[3,12351510,11723961,7717439,4133587,5716030,6349053,747249,8699217,2919698,26844950,36560108,(-4118446),1055619,14820641,291945,14820641,1058175]⟩,⟨[fr100,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr101,fr103,fr146,fr13,fr137,fr148,fr147,fr140],[3,12351510,11723961,7717439,4133587,5716030,6349053,747249,8699217,2919698,26844950,36560108,(-4118446),1055619,291945,14820641,14820641,1058175]⟩,⟨[fr100,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr101,fr103,fr146,fr158,fr141,fr156,fr148,fr142],[3,12351510,11723961,7717439,4133587,5716030,6349053,747249,8699217,2919698,26844950,36560108,(-4118446),14820641,1055619,291945,14820641,1058175]⟩,⟨[fr100,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr101,fr103,fr146,fr141,fr156,fr148,fr158,fr142],[3,12351510,11723961,7717439,4133587,5716030,6349053,747249,8699217,2919698,26844950,36560108,(-4118446),1055619,291945,14820641,14820641,1058175]⟩,⟨[fr100,fr1,fr41,fr34,fr3,fr4,fr5,fr27,fr101,fr146,fr167,fr141,fr159,fr148,fr168,fr143,fr169,fr170],[1,4117170,27968443,14394084,527481,2116351,249083,2899739,2175606,532528,7574152,351873,97315,16017770,16017770,352725,24060456,5716030]⟩,⟨[fr95,fr1,fr24,fr2,fr3,fr4,fr5,fr26,fr37,fr146,fr175,fr141,fr159,fr143,fr172,fr53,fr174,fr38],[18,74109060,29711661,317546208,9494658,38094318,1583755,71058037,14498695,67580284,136334736,6333714,1751670,6349050,85556732,283755725,276872880,2899739]⟩]
private theorem frk13:FQ.allOk 17 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr95,fr1,fr25,fr76,fr81,fr4,fr5,fr6,fr27,fr37,fr97,fr205,fr206,fr207,fr70,fr13,fr208,fr17],[2,8234340,9802580,16268312,1691326,4232702,498166,5193534,605944,4912760,10309164,7815974,4361106,(-12728734),2161899,703746,194630,705450]⟩,⟨[fr95,fr1,fr23,fr41,fr2,fr25,fr76,fr4,fr5,fr6,fr27,fr37,fr97,fr205,fr207,fr213,fr214,fr142],[10,41171700,3518730,265582,26432218,10028528,72353766,21163510,2490830,19824384,9173006,20468276,42823608,38814288,(-59282564),6448389,973150,3527250]⟩,⟨[fr95,fr1,fr41,fr2,fr25,fr76,fr4,fr5,fr6,fr27,fr37,fr97,fr205,fr207,fr215,fr13,fr216,fr143],[10,41171700,265582,26432218,10028528,72353766,21163510,2490830,19824384,9173006,20468276,42823608,38814288,(-59282564),6448389,3518730,973150,3527250]⟩,⟨[fr95,fr1,fr23,fr41,fr2,fr25,fr76,fr4,fr5,fr6,fr27,fr37,fr97,fr205,fr207,fr217,fr218,fr140],[10,41171700,3518730,265582,26432218,10028528,72353766,21163510,2490830,19824384,9173006,20468276,42823608,38814288,(-59282564),6448389,973150,3527250]⟩,⟨[fr95,fr1,fr41,fr3,fr4,fr36,fr101,fr37,fr171,fr219,fr207,fr220,fr175,fr221,fr13,fr31,fr17,fr38],[162,666981540,85236393,85451922,342848862,14253795,211411587,273191837,375303020,778418471,2206805626,456095834,2526949992,(-499415931),57003426,15765030,57141450,26097651]⟩,⟨[fr95,fr1,fr3,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr227,fr228,fr53,fr229,fr230,fr231],[2,8234340,1054962,4232702,7975084,14901543,44951390,(-6561800),703746,194630,705450,2175606,12410713,249083,20728667,17005452,5916876,40384673]⟩,⟨[fr95,fr1,fr41,fr3,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr228,fr53,fr229,fr232,fr233],[3,12351510,13000789,1582443,6349053,11962626,12601040,47924536,(-2750864),1055619,291945,1058175,3263409,1260104,49709070,1276828,54951210,1772959]⟩,⟨[fr95,fr1,fr2,fr39,fr3,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr227,fr53,fr232,fr234],[16,65874720,219735504,79432620,8439696,33861616,63800672,(-48168724),24848984,6356319,5629968,1557040,5643600,17404848,31263896,233851144,108361308,3985328]⟩,⟨[fr95,fr1,fr24,fr2,fr3,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr235,fr228,fr53,fr236],[2,8234340,3152534,24821426,1054962,4232702,7975084,11943105,39034514,(-5082581),703746,194630,705450,2175606,9452275,249083,33139380,20420783]⟩,⟨[fr95,fr1,fr41,fr2,fr3,fr4,fr6,fr207,fr220,fr175,fr221,fr13,fr31,fr17,fr228,fr87,fr111,fr89],[6,24703020,23447922,25686670,3164886,12698106,17398434,15408532,48777608,76261976,(-15247743),2111238,583890,2116350,747249,(-95692292),7936042,47850504]⟩,⟨[fr95,fr1,fr41,fr2,fr3,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr252,fr53,fr232,fr253],[4,16468680,35558588,69569492,2109924,8465404,15950168,(-10968508),8359592,5765485,1407492,389260,1410900,4351212,498166,76242080,63722588,5986848]⟩,⟨[fr95,fr1,fr41,fr2,fr39,fr3,fr4,fr27,fr97,fr207,fr221,fr13,fr31,fr17,fr44,fr53,fr232,fr234],[2,8234340,7815974,35282912,7975084,1054962,4232702,7975084,801864,(-7975084),2260035,703746,194630,705450,2175606,33139380,19407144,498166]⟩,⟨[fr95,fr1,fr24,fr25,fr3,fr4,fr27,fr171,fr219,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr258,fr259],[6,24703020,22165388,8422200,3164886,12698106,23925252,107840340,60768206,156871584,116115256,(-22720233),2111238,583890,2116350,6526818,32905524,1494498]⟩,⟨[fr95,fr1,fr23,fr34,fr3,fr4,fr36,fr101,fr37,fr171,fr219,fr207,fr220,fr175,fr135,fr71,fr38,fr17],[162,666981540,57003426,85236393,85451922,342848862,14253795,211411587,273191837,290066627,778418471,2206805626,456095834,2526949992,499415931,15765030,26097651,57141450]⟩,⟨[fr95,fr1,fr23,fr2,fr3,fr4,fr6,fr27,fr37,fr219,fr207,fr220,fr175,fr135,fr71,fr227,fr228,fr17],[36,148218120,12667428,51622090,18989316,76188636,43161609,61228995,54881678,64308328,221067848,125859390,457571856,91486458,3503340,38189602,4483494,12698100]⟩,⟨[fr95,fr1,fr23,fr41,fr2,fr3,fr4,fr27,fr219,fr207,fr220,fr260,fr175,fr135,fr71,fr44,fr252,fr17],[6,24703020,2111238,30456860,17750628,3164886,12698106,23925252,1620550,(-2610840),28590780,10630236,76261976,15247743,583890,6526818,747249,2116350]⟩,⟨[fr95,fr1,fr23,fr24,fr25,fr3,fr4,fr27,fr171,fr219,fr207,fr175,fr135,fr71,fr44,fr258,fr259,fr17],[6,24703020,2111238,22165388,8422200,3164886,12698106,23925252,107840340,60768206,156871584,116115256,22720233,583890,6526818,32905524,1494498,2116350]⟩,⟨[fr95,fr1,fr23,fr34,fr3,fr4,fr36,fr101,fr37,fr171,fr219,fr207,fr220,fr175,fr74,fr262,fr38,fr17],[162,666981540,57003426,85236393,85451922,342848862,14253795,211411587,273191837,290066627,778418471,2206805626,456095834,2526949992,15765030,499415931,26097651,57141450]⟩,⟨[fr95,fr1,fr23,fr2,fr3,fr4,fr6,fr27,fr37,fr219,fr207,fr220,fr175,fr74,fr262,fr227,fr228,fr17],[36,148218120,12667428,51622090,18989316,76188636,43161609,61228995,54881678,64308328,221067848,125859390,457571856,3503340,91486458,38189602,4483494,12698100]⟩,⟨[fr95,fr1,fr23,fr41,fr2,fr3,fr4,fr27,fr219,fr207,fr220,fr260,fr175,fr74,fr262,fr44,fr252,fr17],[6,24703020,2111238,30456860,17750628,3164886,12698106,23925252,1620550,(-2610840),28590780,10630236,76261976,583890,15247743,6526818,747249,2116350]⟩,⟨[fr95,fr1,fr23,fr24,fr25,fr3,fr4,fr27,fr171,fr219,fr207,fr175,fr74,fr262,fr44,fr258,fr259,fr17],[6,24703020,2111238,22165388,8422200,3164886,12698106,23925252,107840340,60768206,156871584,116115256,583890,22720233,6526818,32905524,1494498,2116350]⟩,⟨[fr95,fr23,fr41,fr2,fr76,fr4,fr5,fr6,fr27,fr37,fr219,fr205,fr207,fr220,fr263,fr121,fr216,fr32],[7,2463111,5201551,35555189,32592147,14814457,1743581,15381348,4916825,15330646,4012101,18142257,(-21436600),7022039,(-34722730),(-28820190),681205,2469075]⟩,⟨[fr95,fr23,fr41,fr2,fr76,fr4,fr5,fr6,fr27,fr37,fr219,fr205,fr207,fr220,fr122,fr123,fr216,fr32],[7,2463111,5201551,35555189,32592147,14814457,1743581,15381348,4916825,15330646,4012101,18142257,(-21436600),7022039,(-25116000),9606730,681205,2469075]⟩,⟨[fr95,fr23,fr41,fr2,fr76,fr4,fr5,fr6,fr27,fr37,fr219,fr205,fr207,fr220,fr124,fr119,fr216,fr32],[7,2463111,5201551,35555189,32592147,14814457,1743581,15381348,4916825,15330646,4012101,18142257,(-21436600),7022039,5902540,28820190,681205,2469075]⟩,⟨[fr265,fr1,fr23,fr266,fr24,fr25,fr76,fr4,fr5,fr26,fr27,fr28,fr29,fr267,fr30,fr31,fr32,fr33],[2,5853830,745118,552670,260841618,247964092,753946,3183828,504570,6746116,3670318,281531464,7043376,84081430,(-16995843),167608,530632,7043376]⟩,⟨[fr265,fr1,fr23,fr266,fr25,fr35,fr76,fr4,fr36,fr37,fr28,fr9,fr10,fr267,fr30,fr31,fr32,fr38],[18,52684470,6706062,4974030,150746925,42861764,6785514,28654452,2705971,11881766,34462957,36391940,166862335,98547887,(-49945351),1508472,4775688,1835159]⟩,⟨[fr265,fr1,fr23,fr266,fr25,fr35,fr76,fr4,fr37,fr28,fr9,fr10,fr267,fr30,fr31,fr32,fr40,fr38],[54,158053410,20118186,14922090,408945239,47406162,20356542,85963356,68116950,168332175,60468342,478939237,382234733,(-160659937),4525416,14327064,2705971,5505477]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr265,fr1,fr23,fr266,fr41,fr2,fr76,fr4,fr42,fr6,fr7,fr28,fr9,fr30,fr31,fr32,fr40,fr43],[4,11707660,1490236,1105340,4731904,27217504,1507892,6367656,42432440,7340636,7990704,30970536,18082104,(-21051517),335216,1061264,336380,47478140]⟩,⟨[fr265,fr1,fr23,fr266,fr24,fr2,fr25,fr35,fr76,fr4,fr42,fr27,fr10,fr30,fr31,fr32,fr44,fr45],[2,5853830,745118,552670,2312973,3169184,18956468,3995352,753946,3183828,2522850,7043376,28784770,(-5431941),167608,530632,3373058,252285]⟩,⟨[fr265,fr1,fr23,fr266,fr41,fr2,fr76,fr4,fr42,fr6,fr7,fr8,fr9,fr10,fr30,fr31,fr32,fr46],[2,5853830,745118,552670,3783075,2309848,753946,3183828,7568550,3670318,8181716,5905036,8181716,8601970,(-5431941),167608,530632,252285]⟩,⟨[fr265,fr1,fr23,fr266,fr25,fr39,fr76,fr4,fr47,fr27,fr8,fr10,fr30,fr31,fr32,fr44,fr48,fr49],[2,5853830,745118,552670,8869868,2400,753946,3183828,2086393,5459984,3166784,21218620,(-5431941),167608,530632,1789666,3783075,252285]⟩,⟨[fr265,fr1,fr23,fr266,fr76,fr4,fr42,fr27,fr28,fr30,fr31,fr32,fr44,fr50,fr51,fr52,fr53,fr54],[174,509283210,64825266,48082290,65593302,276993036,3160342757,612773712,2168553389,(-741564767),14581896,46164984,293456046,48847385,1743495810,53797180,751807975,747448043]⟩,⟨[fr265,fr1,fr23,fr266,fr2,fr25,fr76,fr4,fr42,fr27,fr10,fr30,fr31,fr32,fr44,fr50,fr51,fr65],[2,5853830,745118,552670,7246280,21898912,753946,3183828,1280,7043376,27733142,(-2909251),167608,530632,3373058,16,14086432,504538]⟩,⟨[fr265,fr1,fr23,fr266,fr2,fr76,fr4,fr42,fr6,fr7,fr8,fr9,fr30,fr31,fr32,fr40,fr50,fr66],[118,345375970,43961962,32607530,452082262,44482814,187845852,169095750,216548762,1739875304,590518724,990237474,(-282644169),9888872,31307288,7568070,3532710,1047334130]⟩,⟨[fr265,fr1,fr23,fr266,fr41,fr2,fr76,fr4,fr42,fr6,fr7,fr28,fr9,fr10,fr30,fr31,fr32,fr67],[2,5853830,745118,552670,5501747,11541912,753946,3183828,17659950,3670318,3995352,8372728,9041052,3556270,(-5431941),167608,530632,252285]⟩,⟨[fr265,fr1,fr23,fr266,fr25,fr76,fr36,fr27,fr68,fr28,fr9,fr10,fr29,fr267,fr30,fr31,fr16,fr17],[84,245860860,31294956,23212140,473957132,31665732,6635109,37698708,4852277,432533674,287236746,438389795,6635109,492300055,(-183974810),7039536,133720776,22286544]⟩,⟨[fr265,fr1,fr23,fr266,fr24,fr25,fr34,fr35,fr76,fr4,fr36,fr37,fr9,fr10,fr70,fr71,fr38,fr17],[18,52684470,6706062,4974030,64084930,347842699,34462957,42861764,6785514,28654452,2705971,11881766,36391940,265410222,(-49945351),1508472,1835159,4775688]⟩,⟨[fr265,fr1,fr23,fr266,fr25,fr35,fr76,fr4,fr36,fr37,fr28,fr9,fr10,fr267,fr73,fr74,fr38,fr17],[18,52684470,6706062,4974030,150746925,42861764,6785514,28654452,2705971,11881766,34462957,36391940,166862335,98547887,49945351,1508472,1835159,4775688]⟩,⟨[fr265,fr1,fr23,fr266,fr25,fr35,fr76,fr4,fr27,fr37,fr28,fr10,fr29,fr267,fr73,fr74,fr40,fr17],[6,17561490,2235354,1658010,54199534,13630924,2261838,9551484,11010954,6746116,13198098,67478718,822434,2093624,13772973,502824,504570,1591896]⟩,⟨[fr265,fr1,fr23,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr86,fr83,fr282,fr32,fr53,fr89,fr283,fr48],[6,17561490,2235354,83199666,64001112,15909508,13647670,9551484,1513710,11010954,24542053,502824,1658010,1591896,46111436,42260256,111815852,55907926]⟩,⟨[fr265,fr1,fr23,fr41,fr2,fr76,fr81,fr4,fr6,fr86,fr83,fr282,fr32,fr53,fr89,fr283,fr48,fr46],[12,35122980,4470708,158830782,49289304,36864716,32341040,19102968,22021908,50345531,1005648,3316020,3183792,72040072,84520512,279134404,116861552,1513710]⟩,⟨[fr265,fr1,fr23,fr41,fr2,fr76,fr81,fr4,fr6,fr86,fr83,fr282,fr32,fr53,fr89,fr283,fr48,fr50],[6,17561490,2235354,79415391,17076102,20955208,18693370,9551484,11010954,29587753,502824,1658010,1591896,25928636,42260256,152181452,45816526,756855]⟩,⟨[fr265,fr1,fr23,fr41,fr2,fr76,fr81,fr4,fr6,fr86,fr83,fr282,fr32,fr53,fr89,fr283,fr48,fr67],[12,35122980,4470708,158830782,19015104,46956116,42432440,19102968,22021908,60436931,1005648,3316020,3183792,31674472,84520512,299317204,96678752,1513710]⟩,⟨[fr265,fr1,fr23,fr41,fr2,fr76,fr4,fr5,fr82,fr86,fr83,fr282,fr32,fr85,fr53,fr286,fr287,fr38],[36,105368940,13412124,300691230,163787592,13571028,57308904,5411942,465877140,18351635,3016944,9948060,9551376,180155176,604212696,249018784,18351590,3670318]⟩,⟨[fr288,fr23,fr266,fr41,fr2,fr34,fr280,fr76,fr81,fr4,fr5,fr6,fr101,fr102,fr103,fr98,fr104,fr94],[1,372559,276335,13866561,13363761,9740290,6823820,376978,5,1591914,252285,1835159,7043376,2926915,9960512,83804,7043381,265316]⟩,⟨[fr288,fr23,fr266,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr6,fr101,fr102,fr103,fr98,fr104,fr105,fr17],[3,1117677,829005,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,8780745,43529176,251412,27953963,1705955,795948]⟩,⟨[fr288,fr23,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr6,fr101,fr102,fr103,fr30,fr74,fr290,fr17,fr104],[3,1117677,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,8780745,43529176,(-951719),251412,829005,795948,27953963]⟩,⟨[fr288,fr23,fr266,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr6,fr101,fr30,fr74,fr114,fr104,fr115,fr17],[3,1117677,829005,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,(-951719),251412,43529176,27953963,(-8780745),795948]⟩,⟨[fr288,fr23,fr266,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr6,fr101,fr30,fr74,fr104,fr116,fr117,fr17],[3,1117677,829005,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,(-951719),251412,27953963,(-40602261),2926915,795948]⟩,⟨[fr288,fr23,fr266,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr6,fr101,fr30,fr74,fr104,fr118,fr119,fr17],[3,1117677,829005,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,(-951719),251412,27953963,34748431,8780745,795948]⟩,⟨[fr288,fr266,fr41,fr2,fr34,fr76,fr81,fr4,fr5,fr6,fr101,fr102,fr103,fr126,fr127,fr13,fr17,fr104],[3,829005,41599683,5972183,1925590,7954754,6823835,4775742,756855,5505477,21130128,8780745,43529176,1705955,251412,1117677,795948,27953963]⟩,⟨[fr288,fr1,fr266,fr2,fr76,fr4,fr5,fr6,fr128,fr129,fr126,fr127,fr13,fr17,fr53,fr167,fr89,fr292],[2,5853830,552670,7688634,7577131,3183828,504570,3670318,6823185,20909937,3411590,167608,745118,530632,6274632,14106330,14086752,13645070]⟩,⟨[fr288,fr1,fr266,fr41,fr2,fr76,fr4,fr5,fr6,fr129,fr127,fr70,fr13,fr17,fr53,fr167,fr89,fr293],[4,11707660,1105340,27292740,69962748,1507892,6367656,1009140,7340636,28173504,335216,5,1490236,1061264,67134744,28212660,28173504,27295340]⟩,⟨[fr288,fr1,fr266,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr126,fr127,fr13,fr17,fr87,fr89,fr167,fr302],[3,8780745,829005,13645720,32000556,7954754,6823835,4775742,756855,5505477,1705955,251412,1117677,795948,23055718,21130128,21159495,27953963]⟩,⟨[fr288,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr27,fr101,fr146,fr167,fr141,fr97,fr159,fr143,fr172,fr311],[1,2926915,3470528,7432716,3729630,3352657,1591914,252285,1835159,3373058,(-2347004),7053165,372559,276335,83804,265316,10396033,3234136]⟩,⟨[fr288,fr1,fr41,fr2,fr76,fr4,fr5,fr6,fr7,fr101,fr146,fr167,fr141,fr97,fr159,fr143,fr172,fr181],[1,2926915,6823185,17490687,376973,1591914,252285,1835159,9740310,16783686,1005653,7053165,372559,276335,83804,265316,7043376,6823835]⟩,⟨[fr288,fr1,fr2,fr76,fr4,fr5,fr47,fr27,fr82,fr8,fr146,fr167,fr144,fr313,fr159,fr145,fr53,fr251],[1,2926915,14117629,376973,1591914,252285,10494153,1835159,650,3372408,(-5817532),7053165,372559,276335,83804,265316,16783686,6823185]⟩,⟨[fr288,fr1,fr41,fr25,fr76,fr81,fr4,fr5,fr6,fr146,fr167,fr144,fr313,fr159,fr145,fr281,fr89,fr285],[2,5853830,27733122,21901472,14621157,13867211,3183828,504570,3670318,16098058,14106330,745118,552670,167608,530632,27953963,14086752,6620259]⟩,⟨[fr288,fr1,fr41,fr76,fr81,fr4,fr5,fr6,fr47,fr146,fr167,fr144,fr313,fr159,fr145,fr53,fr89,fr314],[3,8780745,13645720,7954754,6823835,4775742,756855,5505477,27953963,(-3806876),21159495,1117677,829005,251412,795948,23055718,21130128,32000556]⟩]
private theorem frk15:FQ.allOk 17 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr288,fr1,fr41,fr2,fr76,fr4,fr5,fr82,fr182,fr146,fr167,fr144,fr313,fr159,fr145,fr53,fr286,fr277],[1,2926915,13866561,3623476,376973,1591914,252285,6823835,7043376,1005653,7053165,372559,276335,83804,265316,16783686,13867211,1835159]⟩,⟨[fr288,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr146,fr167,fr144,fr313,fr159,fr145,fr87,fr89,fr316],[3,8780745,13645720,32000556,7954754,6823835,4775742,756855,5505477,(-3806876),21159495,1117677,829005,251412,795948,23055718,21130128,27953963]⟩,⟨[fr341,fr1,fr23,fr266,fr24,fr25,fr3,fr4,fr5,fr26,fr27,fr28,fr29,fr267,fr30,fr31,fr32,fr33],[2,7435868,724526,249634,279790522,266486970,146430,3849174,501384,5554064,4730098,299841312,7507130,87616158,(-17692031),152814,641522,7507130]⟩,⟨[fr341,fr1,fr23,fr266,fr25,fr3,fr4,fr36,fr47,fr37,fr28,fr9,fr10,fr267,fr30,fr31,fr32,fr38],[18,66922812,6520734,2246706,65411321,1317870,34642566,2147407,44457785,13972652,27553939,34779947,127256957,153318589,(-52045243),1375326,5773698,2365049]⟩,⟨[fr341,fr1,fr23,fr266,fr25,fr3,fr4,fr47,fr37,fr28,fr9,fr10,fr267,fr30,fr31,fr32,fr40,fr38],[54,200768436,19562202,6740118,290719871,3953610,103927698,68951145,67686840,134199585,65686515,429013825,464250581,(-164725357),4125978,17321094,2147407,7095147]⟩,⟨[fr341,fr1,fr23,fr266,fr41,fr2,fr3,fr4,fr42,fr6,fr7,fr28,fr9,fr30,fr31,fr32,fr40,fr43],[4,14871736,1449052,499268,6736716,26510232,292860,7698348,40131236,9460196,9973160,26707004,20000840,(-19984371),305628,1283044,334256,45145076]⟩,⟨[fr341,fr1,fr23,fr266,fr24,fr2,fr25,fr35,fr3,fr4,fr42,fr27,fr10,fr30,fr31,fr32,fr44,fr45],[2,7435868,724526,249634,1281918,4915454,16804574,4986580,146430,3849174,2506920,7507130,27586378,(-5184691),152814,641522,2777032,250692]⟩,⟨[fr341,fr1,fr23,fr266,fr41,fr2,fr3,fr4,fr42,fr6,fr7,fr8,fr9,fr10,fr30,fr31,fr32,fr46],[2,7435868,724526,249634,3759182,4061187,146430,3849174,7520760,4730098,9146153,5868107,9146153,7531018,(-5184691),152814,641522,250692]⟩,⟨[fr341,fr1,fr23,fr266,fr2,fr25,fr39,fr3,fr4,fr47,fr27,fr10,fr30,fr31,fr32,fr44,fr48,fr49],[2,7435868,724526,249634,4913058,6781686,2396,146430,3849174,6236446,7507130,20068014,(-5184691),152814,641522,2777032,3759182,250692]⟩,⟨[fr341,fr1,fr23,fr266,fr3,fr4,fr42,fr27,fr28,fr30,fr31,fr32,fr44,fr50,fr51,fr52,fr53,fr54],[58,215640172,21011254,7239386,4246470,111626046,1056787171,217706770,717032185,(-241950349),4431606,18604138,80533928,16429499,621969058,18318862,250243733,257572749]⟩,⟨[fr341,fr1,fr23,fr266,fr41,fr2,fr3,fr4,fr42,fr27,fr30,fr31,fr32,fr40,fr44,fr50,fr53,fr57],[300,1115380200,108678900,37445100,3951910655,250974810,21964500,577376100,3421286130,1126069500,(-765220340),22922100,96228300,2496662,416554800,33858807,5003151300,750031500]⟩,⟨[fr341,fr1,fr23,fr266,fr2,fr25,fr3,fr4,fr42,fr27,fr10,fr30,fr31,fr32,fr44,fr50,fr51,fr65],[150,557690100,54339450,18722550,596276034,1632100370,10982250,288688050,95840,563034750,2066838010,(-200844805),11461050,48114150,208277400,1198,1126045540,37601404]⟩,⟨[fr341,fr1,fr23,fr266,fr2,fr25,fr3,fr4,fr42,fr6,fr7,fr9,fr30,fr31,fr32,fr40,fr50,fr66],[590,2193581060,213735170,73642030,5401232460,5868107530,43196850,1135506330,840141660,1395378910,11278431720,7853819210,(-1341476825),45080130,189248990,37601404,17552034,4903695310]⟩,⟨[fr341,fr1,fr23,fr266,fr2,fr3,fr4,fr42,fr6,fr47,fr27,fr28,fr9,fr10,fr30,fr31,fr32,fr67],[2,7435868,724526,249634,18702316,146430,3849174,17548440,4489530,2733858,240568,13786862,7266562,2517178,(-5184691),152814,641522,250692]⟩,⟨[fr341,fr1,fr23,fr266,fr25,fr34,fr3,fr36,fr27,fr68,fr9,fr10,fr29,fr267,fr30,fr31,fr16,fr17],[14,52051076,5071682,1747438,221601608,70673268,1025010,701073,10641766,936205,47525374,144678993,701073,6318043,(-29508593),1069698,26944218,4490654]⟩,⟨[fr341,fr1,fr23,fr266,fr25,fr34,fr3,fr4,fr36,fr47,fr37,fr9,fr10,fr267,fr73,fr74,fr38,fr17],[18,66922812,6520734,2246706,120519199,27553939,1317870,34642566,2147407,44457785,13972652,34779947,154810896,125764650,52045243,1375326,2365049,5773698]⟩,⟨[fr341,fr1,fr23,fr266,fr41,fr3,fr4,fr42,fr47,fr27,fr68,fr28,fr73,fr74,fr44,fr43,fr53,fr17],[4,14871736,1449052,499268,19208196,292860,7698348,45145076,9973160,17019796,334256,25934484,19984371,305628,15581744,45145076,40774200,1283044]⟩,⟨[fr341,fr1,fr23,fr266,fr2,fr3,fr4,fr6,fr68,fr73,fr74,fr43,fr87,fr111,fr89,fr90,fr342,fr17],[4,14871736,1449052,499268,19210592,292860,7698348,1438052,334256,19984371,305628,45145076,66708684,45145076,34039592,55115840,100263312,1283044]⟩,⟨[fr341,fr1,fr23,fr266,fr2,fr25,fr3,fr4,fr42,fr6,fr27,fr9,fr10,fr267,fr73,fr74,fr45,fr17],[2,7435868,724526,249634,4915454,14240738,146430,3849174,2506920,2209548,2520550,4986580,21317880,6268498,5184691,152814,250692,641522]⟩,⟨[fr341,fr1,fr23,fr266,fr41,fr2,fr25,fr3,fr4,fr42,fr6,fr7,fr9,fr10,fr73,fr74,fr46,fr17],[2,7435868,724526,249634,3759182,9929294,11736214,146430,3849174,7520760,4730098,15014260,15014260,7531018,5184691,152814,250692,641522]⟩,⟨[fr341,fr1,fr23,fr266,fr2,fr25,fr39,fr3,fr4,fr47,fr27,fr10,fr73,fr74,fr44,fr48,fr49,fr17],[2,7435868,724526,249634,4913058,6781686,2396,146430,3849174,6236446,7507130,20068014,5184691,152814,2777032,3759182,250692,641522]⟩,⟨[fr341,fr1,fr23,fr266,fr41,fr2,fr3,fr4,fr42,fr6,fr7,fr68,fr28,fr9,fr73,fr74,fr50,fr17],[300,1115380200,108678900,37445100,386405805,2961588356,21964500,577376100,2708704560,649594812,568227336,2496662,2152825020,1425163140,765220340,22922100,33858807,96228300]⟩,⟨[fr341,fr1,fr23,fr266,fr41,fr2,fr3,fr4,fr42,fr6,fr7,fr28,fr9,fr10,fr73,fr74,fr67,fr17],[2,7435868,724526,249634,5467716,13234600,146430,3849174,17548440,4730098,4986580,8319146,10000420,2517178,5184691,152814,250692,641522]⟩,⟨[fr343,fr23,fr266,fr2,fr34,fr3,fr81,fr4,fr5,fr6,fr27,fr82,fr102,fr103,fr171,fr98,fr104,fr94],[1,362263,124817,20652668,11677144,73212,3,1924587,250692,1747694,617355,6272420,3717934,11409665,5000015,76407,7507133,320761]⟩,⟨[fr343,fr23,fr266,fr2,fr34,fr76,fr81,fr4,fr5,fr27,fr101,fr102,fr103,fr171,fr98,fr104,fr105,fr17],[3,1086789,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,11153802,46773835,15000045,229221,28793819,1568105,962283]⟩,⟨[fr343,fr23,fr2,fr76,fr81,fr4,fr5,fr6,fr27,fr101,fr102,fr103,fr171,fr30,fr74,fr290,fr17,fr104],[3,1086789,20873788,6052784,6272429,5773761,752076,805328,6289819,9941752,11153802,46773835,15000045,(-880442),229221,374451,962283,28793819]⟩,⟨[fr343,fr23,fr266,fr2,fr34,fr76,fr81,fr4,fr5,fr27,fr101,fr171,fr30,fr74,fr114,fr104,fr115,fr17],[3,1086789,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,15000045,(-880442),229221,46773835,28793819,(-11153802),962283]⟩,⟨[fr343,fr23,fr266,fr2,fr34,fr76,fr81,fr4,fr5,fr27,fr101,fr171,fr30,fr74,fr104,fr116,fr117,fr17],[3,1086789,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,15000045,(-880442),229221,28793819,(-43055901),3717934,962283]⟩,⟨[fr343,fr23,fr266,fr41,fr2,fr76,fr81,fr4,fr5,fr27,fr101,fr171,fr30,fr74,fr104,fr118,fr119,fr17],[3,1086789,374451,1610656,22484444,6052784,6272429,5773761,752076,7095147,8331096,16610701,(-880442),229221,28793819,35620033,11153802,962283]⟩,⟨[fr343,fr266,fr2,fr34,fr76,fr81,fr4,fr5,fr27,fr101,fr102,fr103,fr171,fr126,fr127,fr13,fr17,fr104],[3,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,11153802,46773835,15000045,1568105,229221,1086789,962283,28793819]⟩,⟨[fr343,fr1,fr25,fr81,fr4,fr5,fr27,fr101,fr171,fr146,fr136,fr167,fr141,fr97,fr159,fr143,fr172,fr173],[1,3717934,74445576,73215,1924587,250692,2365049,2777032,27674859,(-44439825),15094499,7322535,362263,124817,76407,320761,22674844,39230713]⟩,⟨[fr343,fr1,fr24,fr2,fr3,fr4,fr5,fr27,fr146,fr167,fr141,fr97,fr159,fr143,fr172,fr174,fr53,fr44],[1,3717934,12507145,17755068,73215,1924587,250692,3753565,916887,7322535,362263,124817,76407,320761,7507130,6272429,16677171,1388516]⟩]
private theorem frk16:FQ.allOk 17 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr343,fr1,fr24,fr2,fr3,fr4,fr5,fr26,fr146,fr167,fr141,fr97,fr159,fr143,fr172,fr174,fr53,fr348],[1,3717934,12507145,17755068,73215,1924587,250692,7507130,916887,7322535,362263,124817,76407,320761,7507130,6272429,16677171,2365049]⟩,⟨[fr343,fr1,fr2,fr76,fr81,fr4,fr5,fr6,fr171,fr146,fr167,fr141,fr97,fr159,fr143,fr172,fr87,fr89],[3,11153802,78461426,6052784,6272429,5773761,752076,7095147,43793864,(-3521768),21967605,1086789,374451,229221,962283,28793819,(-18852067),22521390]⟩,⟨[fr343,fr1,fr24,fr2,fr349,fr3,fr4,fr5,fr27,fr182,fr171,fr146,fr183,fr167,fr144,fr313,fr159,fr145],[6,22307604,15905290,74659538,6272429,439290,11547522,1504152,14190294,8331096,14094800,(-7043536),42984113,43935210,2173578,748902,458442,1924566]⟩]
private theorem frk17:FQ.allOk 17 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr95,fr1,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr97,fr136,fr13,fr137,fr138,fr139,fr140],[30,123515100,117239610,195739518,48431596,98096852,61928100,77752530,63490530,7472490,86992170,79750840,128470824,38690334,10556190,2919450,44461923,44461923,10581750]⟩,⟨[fr95,fr1,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr97,fr136,fr141,fr156,fr138,fr157,fr142],[30,123515100,117239610,195739518,48431596,98096852,61928100,77752530,63490530,7472490,86992170,79750840,128470824,38690334,10556190,2919450,44461923,44461923,10581750]⟩,⟨[fr95,fr1,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr97,fr136,fr141,fr159,fr138,fr160,fr143],[30,123515100,117239610,195739518,48431596,98096852,61928100,77752530,63490530,7472490,86992170,79750840,128470824,38690334,10556190,2919450,44461923,44461923,10581750]⟩,⟨[fr95,fr1,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr97,fr136,fr160,fr141,fr159,fr138,fr143],[30,123515100,117239610,195739518,48431596,98096852,61928100,77752530,63490530,7472490,86992170,79750840,128470824,38690334,44461923,10556190,2919450,44461923,10581750]⟩,⟨[fr95,fr1,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr37,fr182,fr8,fr146,fr183,fr184,fr175,fr159,fr138,fr145],[3,12351510,19028676,5541079,7123522,6349053,747249,8699217,5233353,4222476,2383608,11723961,(-1303462),8496253,1055619,14277504,291945,1055619,1058175]⟩,⟨[fr100,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr101,fr102,fr146,fr192,fr114,fr193,fr194,fr148,fr168,fr195],[3,11723961,7717439,4133587,5716030,6349053,747249,8699217,2919698,26844950,12351510,(-4118446),1055619,5820270,1058175,291945,13944806,10772837,875835]⟩,⟨[fr100,fr2,fr76,fr81,fr4,fr5,fr6,fr27,fr82,fr8,fr146,fr183,fr114,fr193,fr194,fr155,fr197,fr195,fr115],[2,15922060,2146130,3201092,4232702,498166,2646773,3152705,1828784,7815974,(-2136036),10167506,3880180,705450,194630,703746,1410900,583890,(-8234340)]⟩,⟨[fr100,fr2,fr76,fr81,fr4,fr5,fr6,fr27,fr82,fr8,fr146,fr183,fr193,fr194,fr155,fr197,fr195,fr116,fr117],[2,15922060,2146130,3201092,4232702,498166,2646773,3152705,1828784,7815974,(-2136036),10167506,705450,194630,703746,1410900,583890,(-1135400),2744780]⟩,⟨[fr100,fr2,fr76,fr81,fr4,fr5,fr6,fr27,fr182,fr8,fr102,fr146,fr183,fr193,fr194,fr155,fr197,fr195,fr119],[6,42279828,8267174,11432060,12698106,1494498,10683495,6714939,5486352,23447922,13062480,(-8236892),26844950,2116350,583890,2111238,4232700,1751670,11640540]⟩,⟨[fr268,fr1,fr23,fr269,fr41,fr76,fr4,fr42,fr55,fr27,fr56,fr30,fr31,fr32,fr40,fr44,fr50,fr53,fr57],[60,175614900,22353540,16580100,794898625,22618380,95514840,679144800,21740370,211301280,21740370,(-161468800),5028240,15918960,297886,101191740,7121721,1007021160,135615780]⟩,⟨[fr268,fr1,fr23,fr2,fr76,fr81,fr4,fr5,fr6,fr56,fr83,fr84,fr278,fr32,fr85,fr53,fr89,fr43,fr279],[2,5853830,745118,26792052,3483720,2729774,3183828,504570,3670318,5458348,167608,(-3411615),552670,530632,27733222,22648276,14086752,5458348,5458348]⟩,⟨[fr289,fr23,fr269,fr41,fr2,fr25,fr76,fr81,fr4,fr5,fr6,fr7,fr37,fr96,fr97,fr107,fr98,fr108,fr94],[10,3725590,2763350,138665610,50760594,53599434,45151822,41382092,15919140,2522850,18351590,97290018,55907926,29269150,70553352,3631471,838040,55907926,2653160]⟩,⟨[fr289,fr23,fr269,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr96,fr97,fr107,fr98,fr108,fr17],[10,3725590,2763350,138665610,50760594,21169428,32430006,45151822,41382092,15919140,2522850,18351590,23477920,29269150,70553352,3631471,838040,55907926,2653160]⟩,⟨[fr289,fr23,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr96,fr97,fr30,fr74,fr291,fr17,fr108],[10,3725590,138665610,50760594,21169428,32430006,45151822,41382092,15919140,2522850,18351590,23477920,29269150,70553352,6145591,838040,2763350,2653160,55907926]⟩,⟨[fr289,fr23,fr269,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr30,fr74,fr120,fr108,fr121,fr17],[10,3725590,2763350,138665610,50760594,21169428,32430006,45151822,41382092,15919140,2522850,18351590,23477920,6145591,838040,70553352,55907926,(-29269150),2653160]⟩]
private theorem frk18:FQ.allOk 18 frc18=true:=by decide +kernel
@[reducible] private noncomputable def frc19:List FQ.C:=[⟨[fr289,fr23,fr269,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr30,fr74,fr108,fr122,fr123,fr17],[30,11176770,8290050,415996830,152281782,63508284,97290018,135455466,124146276,47757420,7568550,55054770,70433760,18436773,2514120,167723778,(-182390906),29269150,7959480]⟩,⟨[fr289,fr23,fr269,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr30,fr74,fr108,fr124,fr119,fr17],[10,3725590,2763350,138665610,50760594,21169428,32430006,45151822,41382092,15919140,2522850,18351590,23477920,6145591,838040,55907926,41284202,29269150,2653160]⟩,⟨[fr289,fr1,fr269,fr41,fr2,fr76,fr4,fr5,fr26,fr97,fr128,fr126,fr127,fr13,fr17,fr108,fr53,fr277,fr287],[14,40976810,3868690,152749762,79341250,46659714,22286796,3531990,98607264,41245046,41382092,3192359,1173256,5215826,3714424,69994678,69443236,25692226,69994678]⟩,⟨[fr289,fr269,fr41,fr2,fr25,fr76,fr81,fr4,fr5,fr7,fr27,fr37,fr127,fr70,fr13,fr17,fr108,fr263,fr121],[10,2763350,138665610,50760594,53599434,45151822,41382092,15919140,2522850,133993198,18351590,55907926,838040,3631471,3725590,2653160,55907926,(-70553352),(-29269150)]⟩,⟨[fr289,fr269,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr27,fr37,fr127,fr70,fr13,fr17,fr108,fr122,fr123],[30,8290050,415996830,152281782,26805104,133993198,135455466,124146276,47757420,7568550,55054770,33730580,2514120,10894413,11176770,7959480,167723778,(-182390906),29269150]⟩,⟨[fr289,fr269,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr27,fr37,fr127,fr70,fr13,fr17,fr108,fr124,fr119],[30,8290050,415996830,152281782,26805104,133993198,135455466,124146276,47757420,7568550,55054770,33730580,2514120,10894413,11176770,7959480,167723778,123852606,87807450]⟩,⟨[fr289,fr269,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr127,fr70,fr13,fr17,fr108,fr87,fr111,fr89,fr263,fr121],[10,2763350,138665610,50760594,45151822,41382092,15919140,2522850,18351590,838040,3631471,3725590,2653160,55907926,2308492,(-55907926),70433760,(-70553352),(-29269150)]⟩,⟨[fr289,fr269,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr127,fr70,fr13,fr17,fr108,fr87,fr111,fr89,fr122,fr123],[30,8290050,415996830,152281782,135455466,124146276,47757420,7568550,55054770,2514120,10894413,11176770,7959480,167723778,6925476,(-167723778),211301280,(-182390906),29269150]⟩,⟨[fr289,fr269,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr127,fr70,fr13,fr17,fr108,fr87,fr111,fr89,fr124,fr119],[10,2763350,138665610,50760594,45151822,41382092,15919140,2522850,18351590,838040,3631471,3725590,2653160,55907926,2308492,(-55907926),70433760,41284202,29269150]⟩,⟨[fr289,fr23,fr269,fr41,fr2,fr76,fr4,fr6,fr36,fr7,fr101,fr37,fr96,fr130,fr129,fr131,fr127,fr73,fr17],[2,745118,552670,23412580,19339704,753946,3183828,3670318,504570,20489760,33062802,504570,5853830,8252500,3815972,19702510,167608,4421055,530632]⟩,⟨[fr289,fr23,fr269,fr41,fr2,fr34,fr76,fr4,fr6,fr36,fr101,fr37,fr96,fr130,fr129,fr131,fr133,fr31,fr17],[2,745118,552670,23412580,39829464,20489760,753946,3183828,3670318,504570,12573042,504570,5853830,8252500,3815972,19702510,3918231,167608,530632]⟩,⟨[fr289,fr23,fr269,fr41,fr2,fr34,fr76,fr4,fr6,fr36,fr101,fr37,fr96,fr130,fr129,fr131,fr135,fr74,fr17],[2,745118,552670,23412580,39829464,20489760,753946,3183828,3670318,504570,12573042,504570,5853830,8252500,3815972,19702510,3918231,167608,530632]⟩,⟨[fr308,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr7,fr27,fr101,fr103,fr146,fr13,fr278,fr147,fr137,fr148,fr140],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,25873088,11010954,46111436,69496862,(-7613752),2235354,1658010,27953963,502824,27953963,1591896]⟩,⟨[fr308,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr7,fr27,fr101,fr103,fr146,fr13,fr278,fr137,fr148,fr147,fr140],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,25873088,11010954,46111436,69496862,(-7613752),2235354,1658010,502824,27953963,27953963,1591896]⟩,⟨[fr308,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr7,fr27,fr101,fr103,fr146,fr158,fr141,fr291,fr156,fr148,fr142],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,25873088,11010954,46111436,69496862,(-7613752),27953963,2235354,1658010,502824,27953963,1591896]⟩,⟨[fr308,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr7,fr27,fr101,fr103,fr146,fr141,fr291,fr156,fr148,fr158,fr142],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,25873088,11010954,46111436,69496862,(-7613752),2235354,1658010,502824,27953963,27953963,1591896]⟩,⟨[fr308,fr1,fr41,fr76,fr4,fr5,fr27,fr101,fr171,fr146,fr167,fr141,fr309,fr159,fr148,fr168,fr143,fr169,fr170],[2,5853830,102270256,753946,3183828,504570,3670318,6746116,26821256,2011306,14106330,745118,552670,167608,30901315,30901315,530632,47715878,13647670]⟩]
private theorem frk19:FQ.allOk 18 frc19=true:=by decide +kernel
@[reducible] private noncomputable def frc20:List FQ.C:=[⟨[fr308,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr26,fr27,fr146,fr167,fr144,fr310,fr159,fr148,fr145,fr53,fr168],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,20238348,11010954,(-7613752),42318990,2235354,1658010,502824,27953963,1591896,46111436,27953963]⟩,⟨[fr308,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr146,fr167,fr144,fr310,fr159,fr148,fr145,fr87,fr89,fr168],[6,17561490,83199366,8093186,15909508,13647670,9551484,1513710,11010954,(-7613752),42318990,2235354,1658010,502824,27953963,1591896,46111436,42260256,27953963]⟩,⟨[fr289,fr1,fr23,fr269,fr41,fr2,fr25,fr76,fr4,fr5,fr6,fr27,fr37,fr97,fr205,fr207,fr213,fr214,fr142],[10,29269150,3725590,2763350,97283518,9378502,12217342,86533914,15919140,2522850,4923461,13428129,14525834,41284202,41382092,(-55907926),6145591,838040,2653160]⟩,⟨[fr289,fr1,fr41,fr2,fr25,fr76,fr4,fr5,fr6,fr27,fr37,fr97,fr205,fr207,fr215,fr13,fr278,fr216,fr143],[10,29269150,97283518,9378502,12217342,86533914,15919140,2522850,4923461,13428129,14525834,41284202,41382092,(-55907926),6145591,3725590,2763350,838040,2653160]⟩,⟨[fr289,fr1,fr23,fr41,fr2,fr25,fr76,fr4,fr5,fr6,fr27,fr37,fr97,fr205,fr207,fr217,fr291,fr218,fr140],[10,29269150,3725590,97283518,9378502,12217342,86533914,15919140,2522850,4923461,13428129,14525834,41284202,41382092,(-55907926),6145591,2763350,838040,2653160]⟩,⟨[fr289,fr1,fr269,fr41,fr34,fr76,fr4,fr36,fr219,fr207,fr175,fr221,fr13,fr31,fr17,fr38,fr53,fr336,fr89],[54,158053410,14922090,150568832,67743573,20356542,85963356,8117913,253528456,796230666,959218418,(-149836053),20118186,4525416,14327064,5505477,838575471,309051708,325287534]⟩,⟨[fr289,fr1,fr269,fr34,fr76,fr4,fr36,fr26,fr171,fr207,fr260,fr175,fr221,fr13,fr31,fr17,fr38,fr53,fr236],[90,263422350,24870150,25816067,33927570,143272260,13529855,542145890,87089888,59408830,253528456,1767716334,(-249726755),33530310,7542360,23878440,9175795,1397625785,768614636]⟩,⟨[fr289,fr1,fr269,fr76,fr4,fr27,fr219,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr228,fr336,fr53,fr230,fr339],[8,23415320,2210680,3015784,12735312,28173504,32513872,128760220,183890272,(-30178749),2980472,670432,2122528,13492232,1009140,78418616,134269488,33803940,21127204]⟩,⟨[fr289,fr1,fr269,fr41,fr76,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr235,fr227,fr228,fr53,fr253],[6,17561490,1658010,24938540,2261838,9551484,21130128,19743718,81806426,(-16295823),2235354,502824,1591896,10119174,14895386,36578106,756855,64124010,39298324]⟩,⟨[fr289,fr1,fr269,fr41,fr76,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr227,fr228,fr53,fr232,fr233],[82,240007030,22659470,1029074106,30911786,130536948,288778416,369766338,1317892206,(-85323685),30549838,6871928,21755912,138295378,53991948,31577439,1322270304,1398893744,42467508]⟩,⟨[fr289,fr1,fr269,fr41,fr2,fr39,fr76,fr4,fr27,fr207,fr175,fr13,fr31,fr17,fr44,fr227,fr53,fr232,fr234],[3,8780745,829005,23490319,34362697,15092405,1130919,4775742,10565064,(-6037723),9084049,1117677,251412,795948,5059587,9054682,41296376,17454546,756855]⟩,⟨[fr289,fr1,fr269,fr41,fr2,fr76,fr4,fr6,fr207,fr220,fr175,fr221,fr13,fr31,fr17,fr228,fr87,fr111,fr89],[6,17561490,1658010,83199366,21682720,2261838,9551484,11010954,19743718,51473492,81806426,(-16295823),2235354,502824,1591896,756855,(-105191852),12175168,42260256]⟩,⟨[fr289,fr1,fr269,fr41,fr2,fr76,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr252,fr53,fr232,fr253],[2,5853830,552670,37824522,34476804,753946,3183828,7043376,(-4520526),5065278,2894383,745118,167608,530632,3373058,252285,38613072,33305296,1997676]⟩,⟨[fr289,fr1,fr269,fr41,fr2,fr39,fr76,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr53,fr232,fr234],[4,11707660,1105340,55466244,69962748,14086752,1507892,6367656,14086752,(-14086752),39156,4527341,1490236,335216,1061264,6746116,67134744,41382092,1009140]⟩,⟨[fr289,fr1,fr269,fr25,fr34,fr76,fr4,fr27,fr171,fr219,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr258,fr259],[6,17561490,1658010,4585044,41333846,2261838,9551484,21130128,63953314,59481124,158888766,122172026,(-23864373),2235354,502824,1591896,10119174,27123156,1513710]⟩,⟨[fr289,fr1,fr269,fr41,fr25,fr76,fr4,fr27,fr171,fr219,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr258,fr259],[6,17561490,1658010,41333846,4585044,2261838,9551484,21130128,105287160,59481124,158888766,122172026,(-23864373),2235354,502824,1591896,10119174,27123156,1513710]⟩,⟨[fr289,fr1,fr23,fr269,fr41,fr34,fr76,fr4,fr36,fr101,fr37,fr219,fr207,fr220,fr175,fr135,fr71,fr38,fr17],[162,474160230,60354558,44766270,1446940363,444203684,61069626,257890068,24353739,252943707,240972965,692506625,1943482804,445209194,2259551838,449508159,13576248,16516431,42981192]⟩,⟨[fr289,fr1,fr23,fr269,fr41,fr25,fr39,fr76,fr4,fr27,fr207,fr220,fr175,fr135,fr71,fr44,fr227,fr228,fr17],[6,17561490,2235354,1658010,39833926,40143692,9507552,2261838,9551484,21130128,19743718,29790772,81806426,16295823,502824,10119174,21682720,756855,1591896]⟩,⟨[fr289,fr1,fr23,fr269,fr41,fr2,fr39,fr76,fr4,fr27,fr219,fr207,fr175,fr135,fr71,fr44,fr252,fr53,fr17],[6,17561490,2235354,1658010,80168270,3514524,5993028,2261838,9551484,21130128,33305296,86354310,81806426,16295823,502824,10119174,756855,115839216,1591896]⟩,⟨[fr289,fr1,fr23,fr269,fr41,fr25,fr76,fr4,fr27,fr171,fr219,fr207,fr175,fr135,fr71,fr44,fr258,fr259,fr17],[6,17561490,2235354,1658010,41333846,4585044,2261838,9551484,21130128,105287160,59481124,158888766,122172026,23864373,502824,10119174,27123156,1513710,1591896]⟩,⟨[fr289,fr1,fr23,fr269,fr41,fr34,fr76,fr4,fr36,fr101,fr37,fr219,fr207,fr220,fr175,fr74,fr262,fr38,fr17],[162,474160230,60354558,44766270,1446940363,444203684,61069626,257890068,24353739,252943707,240972965,692506625,1943482804,445209194,2259551838,13576248,449508159,16516431,42981192]⟩,⟨[fr289,fr1,fr23,fr269,fr41,fr25,fr39,fr76,fr4,fr27,fr207,fr220,fr175,fr74,fr262,fr44,fr227,fr228,fr17],[6,17561490,2235354,1658010,39833926,40143692,9507552,2261838,9551484,21130128,19743718,29790772,81806426,502824,16295823,10119174,21682720,756855,1591896]⟩,⟨[fr289,fr1,fr23,fr269,fr41,fr2,fr39,fr76,fr4,fr27,fr219,fr207,fr175,fr74,fr262,fr44,fr252,fr53,fr17],[6,17561490,2235354,1658010,80168270,3514524,5993028,2261838,9551484,21130128,33305296,86354310,81806426,502824,16295823,10119174,756855,115839216,1591896]⟩,⟨[fr289,fr1,fr23,fr269,fr41,fr25,fr76,fr4,fr27,fr171,fr219,fr207,fr175,fr74,fr262,fr44,fr258,fr259,fr17],[6,17561490,2235354,1658010,41333846,4585044,2261838,9551484,21130128,105287160,59481124,158888766,122172026,502824,23864373,10119174,27123156,1513710,1591896]⟩,⟨[fr289,fr23,fr269,fr41,fr2,fr76,fr4,fr5,fr6,fr27,fr37,fr219,fr205,fr207,fr220,fr263,fr121,fr216,fr32],[21,7823739,5803035,217837840,67652616,130098255,33430194,5297985,15837072,22701267,34169454,12269030,61090911,(-58453275),18481077,(-79331420),(-61465215),1759884,5571636]⟩,⟨[fr289,fr23,fr269,fr41,fr2,fr76,fr4,fr5,fr6,fr27,fr37,fr219,fr205,fr207,fr220,fr122,fr123,fr216,fr32],[21,7823739,5803035,217837840,67652616,130098255,33430194,5297985,15837072,22701267,34169454,12269030,61090911,(-58453275),18481077,(-58843015),20488405,1759884,5571636]⟩]
private theorem frk20:FQ.allOk 18 frc20=true:=by decide +kernel
@[reducible] private noncomputable def frc21:List FQ.C:=[⟨[fr289,fr23,fr269,fr41,fr2,fr76,fr4,fr5,fr6,fr27,fr37,fr219,fr205,fr207,fr220,fr124,fr119,fr216,fr32],[21,7823739,5803035,217837840,67652616,130098255,33430194,5297985,15837072,22701267,34169454,12269030,61090911,(-58453275),18481077,17866205,61465215,1759884,5571636]⟩,⟨[fr344,fr23,fr269,fr2,fr25,fr76,fr81,fr4,fr5,fr6,fr7,fr37,fr96,fr97,fr171,fr107,fr98,fr108,fr94],[10,3622630,1248170,107971052,101231982,39371826,40103976,19245870,2506920,23650490,97691614,57587638,37179340,79129266,50000150,4370923,764070,57587638,3207610]⟩,⟨[fr344,fr23,fr269,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr96,fr97,fr171,fr107,fr98,fr108,fr17],[30,10867890,3744510,323913156,206004332,97691614,118115478,120311928,57737610,7520760,70951470,75071300,111538020,237387798,150000450,13112769,2292210,172762914,9622830]⟩,⟨[fr344,fr23,fr24,fr2,fr25,fr76,fr81,fr4,fr5,fr6,fr7,fr37,fr96,fr97,fr30,fr74,fr291,fr17,fr108],[10,3622630,50000150,57970902,51231832,39371826,40103976,19245870,2506920,23650490,97691614,57587638,37179340,79129266,6663133,764070,1248170,3207610,57587638]⟩,⟨[fr344,fr23,fr269,fr24,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr30,fr74,fr120,fr108,fr121,fr17],[30,10867890,3744510,150000450,173912706,56003882,97691614,118115478,120311928,57737610,7520760,70951470,75071300,19989399,2292210,237387798,172762914,(-111538020),9622830]⟩,⟨[fr344,fr23,fr269,fr24,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr30,fr74,fr108,fr122,fr123,fr17],[30,10867890,3744510,150000450,173912706,56003882,97691614,118115478,120311928,57737610,7520760,70951470,75071300,19989399,2292210,172762914,(-200208458),37179340,9622830]⟩,⟨[fr344,fr23,fr269,fr24,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr30,fr74,fr108,fr124,fr119,fr17],[30,10867890,3744510,150000450,173912706,56003882,97691614,118115478,120311928,57737610,7520760,70951470,75071300,19989399,2292210,172762914,125849778,111538020,9622830]⟩,⟨[fr344,fr269,fr2,fr76,fr4,fr5,fr27,fr37,fr96,fr97,fr171,fr128,fr130,fr129,fr126,fr127,fr13,fr17,fr108],[24,2995608,460405536,41431478,46190088,6016608,56761176,22216256,89230416,94757036,205281296,43188638,136834948,42092298,16040237,1833768,8694312,7698264,22216256]⟩,⟨[fr344,fr23,fr269,fr2,fr34,fr3,fr4,fr36,fr27,fr101,fr37,fr96,fr171,fr130,fr129,fr131,fr127,fr73,fr17],[2,724526,249634,48770278,12502110,146430,3849174,501384,4730098,4049912,501384,7435868,16300936,7209202,5799522,18561466,152814,4138981,641522]⟩,⟨[fr344,fr23,fr269,fr2,fr34,fr3,fr4,fr36,fr27,fr101,fr37,fr96,fr171,fr130,fr129,fr131,fr133,fr31,fr17],[2,724526,249634,48770278,12502110,146430,3849174,501384,4730098,4049912,501384,7435868,16300936,7209202,5799522,18561466,3680539,152814,641522]⟩,⟨[fr344,fr23,fr269,fr2,fr34,fr3,fr4,fr36,fr27,fr101,fr37,fr96,fr171,fr130,fr129,fr131,fr135,fr74,fr17],[2,724526,249634,48770278,12502110,146430,3849174,501384,4730098,4049912,501384,7435868,16300936,7209202,5799522,18561466,3680539,152814,641522]⟩,⟨[fr346,fr1,fr2,fr3,fr4,fr5,fr6,fr27,fr101,fr103,fr171,fr146,fr136,fr13,fr278,fr147,fr137,fr148,fr140],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,2173578,748902,28793819,458442,28793819,1924566]⟩,⟨[fr346,fr1,fr2,fr3,fr4,fr5,fr6,fr27,fr101,fr103,fr171,fr146,fr136,fr13,fr278,fr137,fr148,fr147,fr140],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,2173578,748902,458442,28793819,28793819,1924566]⟩,⟨[fr346,fr1,fr2,fr3,fr4,fr5,fr6,fr27,fr101,fr103,fr171,fr146,fr136,fr158,fr141,fr291,fr156,fr148,fr142],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,28793819,2173578,748902,458442,28793819,1924566]⟩,⟨[fr346,fr1,fr2,fr3,fr4,fr5,fr6,fr27,fr101,fr103,fr171,fr146,fr136,fr141,fr291,fr156,fr148,fr158,fr142],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,2173578,748902,458442,28793819,28793819,1924566]⟩,⟨[fr346,fr1,fr41,fr81,fr4,fr5,fr27,fr101,fr171,fr146,fr136,fr167,fr141,fr309,fr159,fr148,fr168,fr143,fr169],[6,22307604,48190200,439290,11547522,1504152,14190294,16662192,33221402,(-31254672),12105568,43935210,2173578,748902,458442,51278263,51278263,1924566,44968888]⟩,⟨[fr344,fr1,fr24,fr2,fr3,fr4,fr26,fr37,fr146,fr175,fr141,fr309,fr159,fr143,fr172,fr174,fr53,fr38,fr347],[1,3717934,8746765,17755068,73215,1924587,1239830,1253460,5930727,7322535,362263,124817,76407,320761,2493290,21313949,15423711,250692,2147407]⟩]
private theorem frk21:FQ.allOk 18 frc21=true:=by decide +kernel
@[reducible] private noncomputable def frc22:List FQ.C:=[⟨[fr344,fr1,fr269,fr25,fr76,fr81,fr4,fr5,fr27,fr37,fr97,fr171,fr205,fr206,fr207,fr70,fr13,fr208,fr17],[6,22307604,748902,157913136,85012930,5860972,11547522,1504152,14190294,5554064,46764166,69795714,39795624,53985526,(-45349688),14794985,2173578,458442,1924566]⟩,⟨[fr344,fr1,fr23,fr269,fr24,fr2,fr25,fr76,fr4,fr5,fr6,fr27,fr37,fr97,fr205,fr207,fr213,fr214,fr142],[10,37179340,3622630,1248170,90104126,17866926,11127856,79475802,19245870,2506920,12340333,11310157,17483662,41949926,40103976,(-57587638),6663133,764070,3207610]⟩,⟨[fr344,fr1,fr24,fr2,fr25,fr76,fr4,fr5,fr6,fr27,fr37,fr97,fr205,fr207,fr215,fr13,fr278,fr216,fr143],[10,37179340,90104126,17866926,11127856,79475802,19245870,2506920,12340333,11310157,17483662,41949926,40103976,(-57587638),6663133,3622630,1248170,764070,3207610]⟩,⟨[fr344,fr1,fr23,fr2,fr39,fr76,fr4,fr5,fr27,fr37,fr97,fr205,fr207,fr217,fr291,fr218,fr140,fr354,fr355],[24,89230416,8694312,49842944,16263372,187260764,46190088,6016608,56761176,22216256,90236340,94508962,(-132988590),15121229,2995608,1833768,7698264,214509322,223212224]⟩,⟨[fr344,fr1,fr23,fr24,fr2,fr76,fr81,fr4,fr5,fr27,fr37,fr171,fr207,fr175,fr217,fr291,fr218,fr140,fr356],[9,33461406,3260367,62110265,151057757,20935384,21594319,17321283,2256228,21285441,8331096,55386167,(-8331096),49240623,(-1252810),1123353,687663,2886849,72496297]⟩,⟨[fr344,fr1,fr269,fr24,fr2,fr3,fr4,fr36,fr37,fr171,fr219,fr207,fr220,fr175,fr221,fr13,fr31,fr17,fr38],[54,200768436,6740118,188100722,242494041,3953610,103927698,6442221,111477850,394715752,270897708,743133230,98593408,798092518,(-156135729),19562202,4125978,17321094,7095147]⟩,⟨[fr344,fr1,fr269,fr3,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr227,fr228,fr229,fr231,fr53,fr230],[4,14871736,499268,292860,7698348,15014260,29994912,89279964,(-12827109),1449052,305628,1283044,5554064,24981072,501384,69962204,114944116,41727612,9830908]⟩,⟨[fr344,fr1,fr269,fr41,fr39,fr3,fr4,fr27,fr175,fr13,fr31,fr221,fr17,fr44,fr228,fr229,fr53,fr233,fr232],[28,104102152,3494876,123268420,118367120,2050020,53888436,105099820,205030980,10143364,2139396,6418209,8981308,38878448,11836712,263268840,466960788,16654048,649096492]⟩,⟨[fr344,fr1,fr269,fr39,fr3,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr227,fr229,fr231,fr53,fr234],[2,7435868,249634,22965278,146430,3849174,7507130,(-5210210),4224650,(-2677771),724526,152814,641522,2777032,17755068,45510166,32348938,15599274,501384]⟩,⟨[fr344,fr1,fr269,fr3,fr4,fr27,fr171,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr235,fr228,fr236,fr53,fr361],[62,230511908,7738654,4539330,119324394,232721030,170198730,951000624,2355998418,(-385633031),22460306,4737234,19887182,86087992,648378494,30262213,508576294,863785872,44981522]⟩,⟨[fr344,fr1,fr269,fr24,fr2,fr3,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr235,fr236,fr53,fr362],[2,7435868,249634,25014290,35510136,146430,3849174,7507130,6272429,27189928,(-2677771),724526,152814,641522,2777032,6272429,21286689,33354342,501384]⟩,⟨[fr344,fr1,fr269,fr2,fr3,fr4,fr6,fr171,fr207,fr175,fr221,fr13,fr31,fr17,fr228,fr236,fr87,fr111,fr89],[2,7435868,249634,85112758,146430,3849174,4730098,60131686,22572538,59790146,(-5184691),724526,152814,641522,250692,50131656,(-26777344),20065618,15014260]⟩,⟨[fr344,fr1,fr269,fr41,fr2,fr3,fr4,fr27,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr252,fr53,fr232,fr253],[1,3717934,124817,13825,17504376,73215,1924587,3753565,(-2500105),2322325,1480978,362263,76407,320761,1388516,125346,19184091,16293294,1246645]⟩,⟨[fr344,fr1,fr269,fr2,fr39,fr3,fr4,fr27,fr97,fr207,fr221,fr13,fr31,fr17,fr44,fr363,fr53,fr232,fr234],[16,59486944,1997072,364081328,40056980,1171440,30793392,60057040,42953640,(-80057100),33681853,5796208,1222512,5132176,22216256,40000120,306834856,220416084,4011072]⟩,⟨[fr344,fr1,fr269,fr24,fr25,fr3,fr4,fr27,fr171,fr219,fr207,fr175,fr221,fr13,fr31,fr17,fr44,fr258,fr259],[2,7435868,249634,24955670,1786404,146430,3849174,7507130,35140746,20040606,52628318,39739282,(-7691611),724526,152814,641522,2777032,10000420,501384]⟩,⟨[fr344,fr1,fr23,fr269,fr24,fr2,fr3,fr4,fr36,fr37,fr171,fr219,fr207,fr220,fr175,fr135,fr71,fr38,fr17],[54,200768436,19562202,6740118,188100722,242494041,3953610,103927698,6442221,111477850,394715752,270897708,743133230,98593408,798092518,156135729,4125978,7095147,17321094]⟩,⟨[fr344,fr1,fr23,fr269,fr24,fr2,fr25,fr3,fr4,fr27,fr207,fr220,fr175,fr135,fr71,fr44,fr235,fr228,fr17],[2,7435868,724526,249634,6644964,11625586,20067602,146430,3849174,7507130,5861986,13355486,26369042,5184691,152814,2777032,3355066,250692,641522]⟩,⟨[fr344,fr1,fr23,fr269,fr2,fr3,fr4,fr27,fr171,fr219,fr220,fr260,fr175,fr135,fr71,fr44,fr364,fr252,fr17],[4,14871736,1449052,499268,24020457,292860,7698348,15014260,9203623,1671280,17506426,7533266,52738084,10369382,305628,5554064,2492963,501384,1283044]⟩,⟨[fr344,fr1,fr23,fr269,fr24,fr25,fr3,fr4,fr27,fr171,fr219,fr207,fr175,fr135,fr71,fr44,fr258,fr259,fr17],[2,7435868,724526,249634,24955670,1786404,146430,3849174,7507130,35140746,20040606,52628318,39739282,7691611,152814,2777032,10000420,501384,641522]⟩,⟨[fr344,fr1,fr23,fr269,fr24,fr2,fr3,fr4,fr36,fr37,fr171,fr219,fr207,fr220,fr175,fr74,fr262,fr38,fr17],[54,200768436,19562202,6740118,188100722,242494041,3953610,103927698,6442221,111477850,394715752,270897708,743133230,98593408,798092518,4125978,156135729,7095147,17321094]⟩,⟨[fr344,fr1,fr23,fr269,fr24,fr2,fr25,fr3,fr4,fr27,fr207,fr220,fr175,fr74,fr262,fr44,fr235,fr228,fr17],[2,7435868,724526,249634,6644964,11625586,20067602,146430,3849174,7507130,5861986,13355486,26369042,152814,5184691,2777032,3355066,250692,641522]⟩,⟨[fr344,fr1,fr23,fr269,fr2,fr3,fr4,fr27,fr171,fr219,fr220,fr260,fr175,fr74,fr262,fr44,fr364,fr252,fr17],[4,14871736,1449052,499268,24020457,292860,7698348,15014260,9203623,1671280,17506426,7533266,52738084,305628,10369382,5554064,2492963,501384,1283044]⟩,⟨[fr344,fr1,fr23,fr269,fr24,fr25,fr3,fr4,fr27,fr171,fr219,fr207,fr175,fr74,fr262,fr44,fr258,fr259,fr17],[2,7435868,724526,249634,24955670,1786404,146430,3849174,7507130,35140746,20040606,52628318,39739282,152814,7691611,2777032,10000420,501384,641522]⟩,⟨[fr344,fr23,fr269,fr24,fr2,fr25,fr76,fr4,fr5,fr6,fr27,fr37,fr205,fr207,fr220,fr263,fr121,fr216,fr32],[3,1086789,374451,23033358,14688464,12666743,15846981,5773761,752076,1703160,5391987,3912472,8033313,(-11945785),6663133,(-13077767),(-11153802),229221,962283]⟩,⟨[fr344,fr23,fr269,fr24,fr2,fr25,fr76,fr4,fr5,fr6,fr27,fr37,fr205,fr207,fr220,fr122,fr123,fr216,fr32],[3,1086789,374451,23033358,14688464,12666743,15846981,5773761,752076,1703160,5391987,3912472,8033313,(-11945785),6663133,(-9359833),3717934,229221,962283]⟩,⟨[fr344,fr23,fr269,fr24,fr2,fr76,fr4,fr5,fr6,fr27,fr37,fr219,fr205,fr207,fr220,fr124,fr119,fr216,fr32],[42,15215046,5242314,347800498,180305010,221857734,80832654,10529064,61844469,37487589,80108094,25333486,112466382,(-116574018),42616890,26935510,156153228,3209094,13471962]⟩]
private theorem frk22:FQ.allOk 18 frc22=true:=by decide +kernel
@[reducible] private noncomputable def frc23:List FQ.C:=[⟨[fr95,fr41,fr2,fr39,fr3,fr4,fr5,fr47,fr7,fr27,fr37,fr96,fr146,fr136,fr184,fr120,fr185,fr186,fr138,fr187],[3,9068039,19585062,10934554,1582443,6349053,747249,2655922,9243168,8699217,5256662,12351510,(-15550506),11113102,1055619,22011486,1058175,291945,3171969,875835]⟩,⟨[fr95,fr41,fr2,fr39,fr3,fr4,fr5,fr47,fr7,fr27,fr37,fr96,fr146,fr136,fr184,fr120,fr185,fr186,fr138,fr188],[3,4980809,21336732,2760094,1582443,6349053,747249,6743152,23256528,8699217,9927782,12351510,(-15550506),9945322,1055619,18508146,1058175,291945,3171969,875835]⟩,⟨[fr95,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr101,fr37,fr96,fr146,fr189,fr120,fr185,fr186,fr190,fr191,fr187],[3,11723961,12867983,6708859,8291302,6349053,747249,8699217,8070242,8818046,7725816,12351510,1032098,1055619,13546086,1058175,291945,8382461,6266111,1931454]⟩,⟨[fr95,fr2,fr76,fr81,fr4,fr5,fr6,fr47,fr27,fr37,fr96,fr146,fr183,fr189,fr120,fr185,fr186,fr190,fr196,fr187],[3,29000967,6708859,8291302,6349053,747249,8325315,11723961,373902,7725816,12351510,1032098,4409023,1055619,13546086,1058175,291945,315969,1800381,1931454]⟩,⟨[fr303,fr1,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr97,fr146,fr13,fr304,fr137,fr138,fr139,fr140],[20,58538300,277331220,101521188,42338856,64860012,90303644,82764184,31838280,5045700,36703180,46955840,82568404,49164728,7451180,5526700,1676080,27953963,27953963,5306320]⟩,⟨[fr303,fr1,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr97,fr146,fr141,fr305,fr156,fr138,fr157,fr142],[20,58538300,277331220,101521188,42338856,64860012,90303644,82764184,31838280,5045700,36703180,46955840,82568404,49164728,7451180,5526700,1676080,27953963,27953963,5306320]⟩,⟨[fr303,fr1,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr97,fr146,fr141,fr306,fr159,fr138,fr160,fr143],[20,58538300,277331220,101521188,42338856,64860012,90303644,82764184,31838280,5045700,36703180,46955840,82568404,49164728,7451180,5526700,1676080,27953963,27953963,5306320]⟩,⟨[fr303,fr1,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr97,fr146,fr160,fr141,fr306,fr159,fr138,fr143],[20,58538300,277331220,101521188,42338856,64860012,90303644,82764184,31838280,5045700,36703180,46955840,82568404,49164728,27953963,7451180,5526700,1676080,27953963,5306320]⟩,⟨[fr303,fr1,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr37,fr8,fr136,fr183,fr184,fr312,fr175,fr159,fr138,fr145],[3,8780745,29066943,11681088,9858192,8727273,4775742,756855,5505477,14762796,7786728,12532740,692138,2443343,1117677,829005,5586039,251412,1946682,795948]⟩]
private theorem frk23:FQ.allOk 19 frc23=true:=by decide +kernel
@[reducible] private noncomputable def frc24:List FQ.C:=[⟨[fr320,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr101,fr102,fr146,fr192,fr321,fr114,fr193,fr194,fr148,fr168,fr195],[6,83199366,8093186,15909508,13647670,9551484,1513710,11010954,3851180,46111436,17561490,(-7613752),2235354,1658010,9585012,1591896,502824,26445491,19368335,1508472]⟩,⟨[fr320,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr27,fr8,fr146,fr183,fr321,fr114,fr193,fr194,fr155,fr197,fr195,fr115],[3,26682051,15574452,7954754,6823835,4775742,756855,2399229,3106248,14917632,(-3806876),11527859,829005,4792506,795948,251412,1117677,2420901,754236,(-8780745)]⟩,⟨[fr320,fr41,fr2,fr76,fr81,fr4,fr5,fr26,fr27,fr146,fr321,fr193,fr194,fr155,fr197,fr195,fr116,fr117,fr53,fr322],[6,83199366,8093186,15909508,13647670,9551484,1513710,20238348,11010954,(-7613752),1658010,1591896,502824,2235354,4841802,27953963,(-3731182),5853830,46111436,26445491]⟩,⟨[fr320,fr2,fr76,fr4,fr5,fr47,fr27,fr82,fr8,fr146,fr312,fr193,fr194,fr197,fr116,fr117,fr53,fr155,fr323,fr251],[3,42352887,1130919,4775742,756855,31482459,5505477,1950,10117224,(-17452596),829005,795948,251412,1591896,(-1865591),2926915,50351058,1117677,1583241,20469555]⟩,⟨[fr320,fr41,fr25,fr76,fr81,fr4,fr5,fr6,fr146,fr312,fr193,fr194,fr197,fr116,fr117,fr155,fr323,fr281,fr89,fr285],[6,83199366,65704416,43863471,41601633,9551484,1513710,11010954,48294174,1658010,1591896,502824,3183792,(-3731182),5853830,2235354,3166482,83861889,42260256,19860777]⟩,⟨[fr320,fr41,fr76,fr81,fr4,fr5,fr6,fr47,fr146,fr312,fr193,fr194,fr197,fr116,fr117,fr53,fr155,fr323,fr89,fr314],[3,13645720,7954754,6823835,4775742,756855,5505477,27953963,(-3806876),829005,795948,251412,1591896,(-1865591),2926915,23055718,1117677,1583241,21130128,32000556]⟩,⟨[fr320,fr41,fr2,fr76,fr4,fr5,fr82,fr182,fr146,fr312,fr193,fr194,fr197,fr116,fr117,fr53,fr155,fr323,fr286,fr277],[3,41599683,10870428,1130919,4775742,756855,20471505,21130128,3016959,829005,795948,251412,1591896,(-1865591),2926915,50351058,1117677,1583241,41601633,5505477]⟩,⟨[fr320,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr146,fr321,fr193,fr194,fr155,fr197,fr195,fr116,fr117,fr87,fr89,fr322],[6,83199366,8093186,15909508,13647670,9551484,1513710,11010954,(-7613752),1658010,1591896,502824,2235354,4841802,27953963,(-3731182),5853830,46111436,42260256,26445491]⟩,⟨[fr320,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr146,fr312,fr193,fr194,fr197,fr116,fr117,fr87,fr89,fr155,fr323,fr316],[3,13645720,32000556,7954754,6823835,4775742,756855,5505477,(-3806876),829005,795948,251412,1591896,(-1865591),2926915,23055718,21130128,1117677,1583241,27953963]⟩,⟨[fr320,fr41,fr2,fr76,fr81,fr4,fr5,fr6,fr27,fr8,fr102,fr146,fr183,fr321,fr193,fr194,fr155,fr197,fr195,fr119],[3,26682051,15574452,7954754,6823835,4775742,756855,2399229,3106248,14917632,3988239,(-3806876),11527859,829005,795948,251412,1117677,2420901,754236,4792506]⟩,⟨[fr345,fr1,fr24,fr2,fr25,fr39,fr3,fr4,fr5,fr6,fr37,fr97,fr146,fr136,fr13,fr304,fr137,fr138,fr139,fr140],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,21735780,7489020,4584420,86381457,86381457,19245660]⟩,⟨[fr345,fr1,fr24,fr2,fr25,fr39,fr3,fr4,fr5,fr6,fr37,fr97,fr146,fr136,fr141,fr305,fr156,fr138,fr157,fr142],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,21735780,7489020,4584420,86381457,86381457,19245660]⟩,⟨[fr345,fr1,fr24,fr2,fr25,fr39,fr3,fr4,fr5,fr6,fr37,fr97,fr146,fr136,fr141,fr306,fr159,fr138,fr160,fr143],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,21735780,7489020,4584420,86381457,86381457,19245660]⟩,⟨[fr345,fr1,fr24,fr2,fr25,fr39,fr3,fr4,fr5,fr6,fr37,fr97,fr146,fr136,fr160,fr141,fr306,fr159,fr138,fr143],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,86381457,21735780,7489020,4584420,86381457,19245660]⟩]
private theorem frk24:FQ.allOk 19 frc24=true:=by decide +kernel
@[reducible] private noncomputable def frc25:List FQ.C:=[⟨[fr345,fr1,fr24,fr2,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr182,fr146,fr183,fr184,fr312,fr175,fr159,fr138,fr145],[24,89230416,120000360,145191663,43628742,64008832,65765992,46190088,6016608,56761176,3130938,85389153,2998976,67028599,8694312,2995608,82221480,1833768,11689920,7698264]⟩,⟨[fr351,fr41,fr2,fr3,fr4,fr5,fr27,fr101,fr102,fr171,fr146,fr136,fr192,fr321,fr114,fr193,fr194,fr148,fr168,fr195],[6,3221312,44529598,439290,11547522,1504152,14190294,16662192,22307604,33221402,(-32133252),12544858,2173578,748902,10960146,1924566,458442,27418493,20646881,1375326]⟩,⟨[fr351,fr24,fr2,fr349,fr3,fr4,fr5,fr27,fr82,fr146,fr136,fr183,fr321,fr114,fr193,fr194,fr155,fr197,fr195,fr115],[30,150000450,330725910,13232997,2196450,57737610,7520760,70951470,83310960,(-24423312),8487976,233181613,3744510,54800730,9622830,2292210,10867890,22990170,6876630,(-111538020)]⟩,⟨[fr351,fr24,fr2,fr349,fr3,fr4,fr5,fr27,fr82,fr146,fr136,fr183,fr321,fr193,fr194,fr155,fr197,fr195,fr116,fr117],[30,150000450,330725910,13232997,2196450,57737610,7520760,70951470,83310960,(-24423312),8487976,233181613,3744510,9622830,2292210,10867890,22990170,6876630,(-17621390),37179340]⟩,⟨[fr351,fr2,fr35,fr76,fr81,fr4,fr5,fr27,fr182,fr102,fr171,fr146,fr183,fr312,fr193,fr194,fr148,fr155,fr195,fr119],[3,39528699,13684035,6052784,6272429,5773761,752076,7095147,4165548,5673729,15000045,(-3521768),4970876,374451,962283,229221,1924566,1086789,1062114,5480073]⟩,⟨[fr357,fr1,fr358,fr24,fr2,fr3,fr4,fr27,fr56,fr359,fr360,fr221,fr13,fr31,fr17,fr44,fr228,fr236,fr53,fr279],[2,7435868,249634,60131686,24981072,146430,3849174,7507130,20065618,22572538,59790146,(-5184691),724526,152814,641522,2777032,250692,50131656,33354342,20065618]⟩]
private theorem frk25:FQ.allOk 19 frc25=true:=by decide +kernel
@[reducible] private noncomputable def frc26:List FQ.C:=[⟨[fr317,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr96,fr136,fr13,fr184,fr318,fr120,fr185,fr186,fr138,fr187],[20,277331220,101521188,42338856,64860012,65721280,58181820,31838280,5045700,36703180,46955840,58538300,24582364,664797,6786383,5526700,141106704,5306320,1676080,22925723,5028240]⟩,⟨[fr317,fr41,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr8,fr96,fr136,fr184,fr318,fr120,fr185,fr186,fr138,fr188],[1,12914904,4494267,636139,2687531,3286064,2909091,1591914,252285,1835159,2030573,951657,2926915,938222,372559,276335,6315606,265316,83804,1179526,251412]⟩,⟨[fr317,fr41,fr2,fr39,fr76,fr81,fr4,fr5,fr6,fr7,fr37,fr96,fr146,fr189,fr319,fr120,fr185,fr186,fr190,fr191,fr187],[6,83199366,22498082,4305700,23111956,20850118,9551484,1513710,11010954,9644676,17301644,17561490,6791144,2235354,1658010,31192356,1591896,502824,9947843,6764051,5401836]⟩,⟨[fr317,fr41,fr2,fr39,fr76,fr81,fr4,fr5,fr6,fr7,fr37,fr8,fr96,fr146,fr189,fr319,fr120,fr185,fr186,fr196,fr187],[3,31651840,11249041,2152850,11555978,10425059,4775742,756855,5505477,14770181,8650822,9947843,8780745,3395572,1117677,829005,15596178,795948,251412,1591896,2700918]⟩,⟨[fr350,fr24,fr2,fr25,fr39,fr76,fr81,fr4,fr5,fr6,fr37,fr182,fr96,fr136,fr184,fr318,fr120,fr185,fr186,fr138,fr187],[9,45000135,50208981,9596785,29634956,23441004,24099939,17321283,2256228,21285441,19246672,4912077,33461406,11011224,3260367,1123353,65321847,2886849,687663,10157418,2062989]⟩,⟨[fr350,fr24,fr2,fr39,fr76,fr81,fr4,fr5,fr6,fr7,fr37,fr182,fr96,fr136,fr184,fr318,fr120,fr185,fr186,fr138,fr188],[3,15000045,14902559,6659059,7813668,8033313,5773761,752076,7095147,7824011,6884165,4846453,11153802,2753524,1086789,374451,19023297,962283,229221,3385806,687663]⟩,⟨[fr350,fr24,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr37,fr96,fr171,fr146,fr189,fr319,fr120,fr185,fr186,fr190,fr191,fr187],[6,20229352,32979040,17835976,18275266,11547522,1504152,14190294,6530892,17191224,22307604,9770738,4417280,2173578,748902,28151370,1924566,458442,14467799,10618667,4297806]⟩,⟨[fr350,fr24,fr2,fr76,fr81,fr4,fr5,fr6,fr7,fr37,fr182,fr96,fr146,fr183,fr189,fr319,fr120,fr185,fr186,fr190,fr187],[6,30000090,28093671,17835976,18275266,11547522,1504152,14190294,39234822,17191224,16351965,22307604,4417280,4885369,2173578,748902,28151370,1924566,458442,3849132,4297806]⟩]
private theorem frk26:FQ.allOk 20 frc26=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG64_aux_0_63:MixRules62 .aux 64 ⟨18168937,17641456,-16569690,5183502,8507612,-13690515,-532528,0,4117170,9782528,249083,2899739,-7574152,2116351,351873,0,97315⟩ 352725:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos um ut ez erz az z0x0 z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz av ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 re ut ue erz z0x0 z0x1 d0x1 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases step53 p (219) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 a (3) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.hc h.q.hL h.bi h.cz h.limit ut ez z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.limit h.oddLimit ut ay z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.2 z0x0 d2x3 d3x0 d4x0 d5x0 d5x1 vr
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.limit h.pay.pole.1 re un ez ezr erz z0x0 z0x1 d0x1 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.pay.floor ut rb ez ezr erz az z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz um ut rb ez ezr erz z0x0 z0x1 d0x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz z0x0 z0x1 d0x1 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit ut rb ez ezr z0x0 z0x1 d0x0 d0x1 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 re ut ue erz z0x0 z0x1 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk z0x1 d0x0 d0x2 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x2 d2x0 d2x3 d2x5 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x2 d2x0 d2x5 ve d3x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor un av uk cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 19 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x1 d0x0 d1x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d1x0
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d1x2 d2x0
     ·rcases step53 r (70) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 4 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x2 d2x0 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm z0x0 z0x1 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 6 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 cm hg z0x0 z0x1 d1x2 d2x0 d4x0 d4x1 d4x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d1x0
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 21 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 22 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 23 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 5 z0x0 d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 6 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 5 z0x0 d1x1
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 24 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x2 d0x1 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 10 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos ut av cm ef her z0x0 z0x2 d0x1 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 cm hg z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 7 d0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 8 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 9 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 10 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 12 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x2 d0x0 d1x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 11 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 12 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 0 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 13 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2 d0x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 1 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 2 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 3 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 14 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1 d0x1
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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 18 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 18 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·rcases step53 k (9) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.b0 h.so hk d0x0 d1x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 19 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos ut uv hk g0x0 wax1 wax3 d0x0 d1x0 d3x3 d4x0 d5x0
       ·rcases step53 k (12) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases step53 k (10) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 25 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut ie hk g0x0 wax1 wax3 d3x3 d4x0 d7x0
          ·rcases h.fix with d8x0|⟨d8x0,d8x1,d8x2⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut hk g0x0 wax1 wax3 d3x3 d4x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 20 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um av hk g0x0 wax1 wax3 d3x3 d4x0 d6x0 d7x0 d8x2
         ·have vr:=hv d6x0
          exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.hi ie hk d4x0 d5x0 d6x0 d6x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 27 ζ h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax3 d3x3 d4x0 d5x0
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur ue hk rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur ue hk rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur ue hk rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 28 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk ue hk rv g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 0 ζ h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos re un ut av cm hk hs lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 1 ζ h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos re un ut av cm hk hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv av cm hk lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hk lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 3 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re ut av cm hk rv lmu g0x0 y2 y d0x0 d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk ue hk rv g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 7 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk ue hk rv y2 y d1x0 d1x1 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 8 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ur ue cm hk rv y2 y d1x0 d1x1 d2x0 d3x1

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax2 d0x2
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·rcases step53 k (53) with d4x0|d4x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 5 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d1x3 d2x0 d3x0 d4x0 d5x0
       ·rcases step53 p (194) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 6 ζ h.q.hc h.q.he.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 7 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (53) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.he.2 lm high.eq g0x0 wax0 d1x1 d2x0 d3x0
      ·rcases step53 p (194) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 high.eq g0x0 wax0 d1x2 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 13 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 14 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut av lm high.eq high.w2 g0x0 wax0 y7 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 17 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 18 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut av lm high.eq high.w2 g0x0 wax1 ge8 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 21 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 22 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 23 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 29 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.pos um ut ez az hz.hw z0x0 z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases step53 p (219) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 a (3) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 4 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.limit h.oddLimit ut ay z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.2 z0x0 d2x3 d3x0 d4x0 d5x0 d5x1 vr
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.pay.floor ut rb ez ezr erz az hz.hw z0x0 z0x1 d0x1 d0x2
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut rb ez erz z0x0 z0x1 d0x0 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x2 d1x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz ut av ez erz az hz.hw z0x0 z0x1 d0x0 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x1 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d2x5 ve
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 18 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x1 d0x0 d1x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d1x0
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 19 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 13 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d1x0
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 21 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 5 z0x0 d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 6 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 5 z0x0 d1x1
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 23 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x2 d0x1 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 k (32) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 24 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x2 d0x1 d1x2 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 her z0x2 d0x0 d0x1 d1x2 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um hg ef z0x0 z0x2 d0x1 d1x2 d2x0 d3x0 d5x1 d5x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 3 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos un ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 4 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 5 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
      ·rcases step53 r (65) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 hg d0x0 d2x0 d3x1 d3x3 d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.q.hp (by decide) (32) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 h.q.he.2 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x1 d1x2 d3x0 d3x5 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 6 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 7 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 8 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 7 d0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 8 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 9 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 10 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x2 d0x0 d1x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 11 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 12 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 0 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x2 d0x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 1 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 2 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 3 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1 d0x1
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
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 14 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·rcases step53 k (9) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.b0 h.so hk d0x0 d1x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk19 16 ζ h.q.hc h.q.he.2 h.b0 h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0 d5x0
       ·rcases step53 k (12) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 27 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 28 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uv hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk23 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 29 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos re ut uk ue hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 30 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 31 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d7x1
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d3x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 h.q.he.2 vr d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk26 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk26 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk26 2 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 0 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk26 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hk lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 1 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 3 ζ h.q.hi h.b0 h.cz h.pay.pos re ut uk ue hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 4 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d5x0 d5x1 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 5 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 6 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d7x1
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d4x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 h.q.he.2 vr d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x5 d5x0 d5x1 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (63) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 h.q.he.2 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 1 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 7 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d2x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x1 d2x0 d3x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 6 ζ h.q.hc h.q.hX h.q.hv.2 h.b0 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x1 d2x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x4
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (53) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 7 ζ h.q.hc h.q.hX h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 8 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x2 d1x3 d3x0 d5x0
       ·rcases step53 p (194) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 9 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d1x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax1 wax2 d0x2 d1x0 d1x2 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (53) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.he.2 lm high.eq g0x0 wax0 d1x1 d2x0 d3x0
      ·rcases step53 p (194) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 high.eq g0x0 wax0 d1x2 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 14 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 24 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 25 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
theorem mixG64_aux_2_63:MixRules62 .aux 64 ⟨17828283,17755068,-16677171,5355542,8424017,-13778960,-916887,0,3717934,18778975,250692,2365049,-7322535,1924587,362263,124817,76407⟩ 320761:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 re ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 re ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos um ut ez az hz.hw z0x0 z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor re av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz re av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases step53 p (219) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 a (3) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 9 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.2 z0x0 d2x3 d3x0 d4x0 d5x0 d5x1 vr
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x1 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.pay.floor ut rb ezr erz az hz.hw z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz um ut rb ez ezr erz hz.hw z0x0 z0x1 d0x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor re av ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk z0x1 d0x0 d0x1 d0x2 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d2x5 ve
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 23 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 24 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 1 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 2 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d1x0
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 25 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d1x0
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 26 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 27 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 5 z0x0 d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 6 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 5 z0x0 d1x1
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 29 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 7 ζ h.q.hX h.q.hi h.b0 h.cz h.pay.pos ut av cm hg ie ef gr her z0x0 z0x2 d0x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 7 d0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 8 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 9 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 10 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 8 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 11 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 12 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 0 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 9 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 1 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 2 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk3 3 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 10 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1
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
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 10 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 11 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 12 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 12 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 13 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 14 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 14 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk24 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 15 ζ h.q.hc h.q.he.2 h.so h.cz h.pay.pos ut uv ie hk hs g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0
       ·rcases step53 k (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 30 ζ h.q.hc h.q.hv.1 h.so h.cz h.pay.pos ut uv ie hk hs g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0 d7x0
          ·rcases step53 T (2) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk21 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz um av hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0 d7x2 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0 d8x0
         ·have vr:=hv d6x0
          exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 1 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d6x0 d6x5
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk25 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk25 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk25 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur hk rv lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos ut ur ie hk rv g0x0 wax0 wax1 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk26 4 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk26 5 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur cm hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk26 6 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk25 1 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uv cm ie hk hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk26 7 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur cm hk rv lmu xmu g0x0 y2 y d0x0 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk25 2 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos ut uk hk hs rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk25 3 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos ut uk hk hs rv xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk25 4 ζ h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos ut ur cm ie hk rv xmu y2 y d0x0 d1x0 d2x0 d3x1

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 0 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 3 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x2 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
     ·rcases step53 r (42) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d1x1 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (194) with d5x0|d5x0
        ·rcases step53 k (53) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 6 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d1x3 d2x0 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut g0x0 wax1 wax2 d0x0 d0x2 d1x0 d1x3 d2x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 8 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk25 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ay high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 p (184) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 9 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d2x0 d3x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 11 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x3 d2x0 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (53) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.he.2 lm high.eq g0x0 wax0 d1x1 d2x0 d3x0
      ·rcases step53 p (194) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 high.eq g0x0 wax0 d1x2 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 13 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x2 d1x0 d1x2 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 14 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 14 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 21 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 23 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 24 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk22 25 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
