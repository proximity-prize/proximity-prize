import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18749382 (.sub (.v 0) (.v 1))) (.mul 17447872 (.v 1))) (.mul (-16386552) (.v 2))) (.mul 4236474 (.v 3))) (.mul 9303938 (.sub (.v 4) (.v 5)))) (.mul (-13539812) (.v 6))) (.mul (-1367497) (.sub (.v 7) (.v 5)))) (.mul 2998384 (.v 8))) (.mul 246343 (.v 9))) (.mul 3392806 (.v 10))) (.mul 347232 (.v 11))) (.mul 26426 (.v 12))) (.mul 167308 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fr16:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr19:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr20:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr21:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr22:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr23:FQ.R:=.le (.k 64) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr24:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr25:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr27:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr28:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr29:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr30:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr31:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr32:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr33:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr34:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr35:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr38:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr39:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr41:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr44:FQ.R:=.le (.v 9) (.k 219)
private noncomputable def fr45:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr46:FQ.R:=.le (.v 14) (.k 3)
private noncomputable def fr47:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 14)
private noncomputable def fr48:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr49:FQ.R:=.le (.k 64) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr50:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr51:FQ.R:=.le (.v 6) (.k 219)
private noncomputable def fr52:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr53:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr54:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr55:FQ.R:=.le (.v 14) (.k 2)
private noncomputable def fr56:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 9)
private noncomputable def fr57:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def fr58:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def fr59:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def fr60:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr61:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr63:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr65:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 64))
private noncomputable def fr66:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def fr67:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr68:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr70:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr71:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 2)))
private noncomputable def fr72:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr73:FQ.R:=.le (.mul 64 (.add (.neg (.k 2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr74:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr75:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr76:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr77:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18749382 (.sub (.v 0) (.v 1))) (.mul 17447872 (.v 1))) (.mul (-16386552) (.v 2))) (.mul 4236474 (.v 3))) (.mul 9303938 (.sub (.v 4) (.v 5)))) (.mul (-13539812) (.v 6))) (.mul (-1367497) (.sub (.v 7) (.v 5)))) (.mul 2998384 (.v 8))) (.mul 50 (.v 6))) (.mul 246343 (.v 9))) (.mul 3392806 (.v 10))) (.mul (-6487400) (.v 15))) (.mul 347232 (.v 11))) (.mul 26426 (.v 12))) (.mul 167308 (.v 13))) (.k 0)
private noncomputable def fr78:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 8)
private noncomputable def fr79:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def fr80:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 13)
private noncomputable def fr81:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr82:FQ.R:=.le (.add (.v 14) (.mul 2 (.v 15))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr83:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18749382 (.sub (.v 0) (.v 1))) (.mul 17447872 (.v 1))) (.mul (-16386552) (.v 2))) (.mul 4236474 (.v 3))) (.mul 9303938 (.sub (.v 4) (.v 5)))) (.mul (-13539812) (.v 6))) (.mul (-1367497) (.sub (.v 7) (.v 5)))) (.mul 2998384 (.v 8))) (.mul 50 (.v 6))) (.mul 246343 (.v 9))) (.mul 3392806 (.v 10))) (.mul (-6487400) (.v 14))) (.mul 347232 (.v 11))) (.mul 26426 (.v 12))) (.mul 167308 (.v 13))) (.k 0)
private noncomputable def fr84:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr85:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 8)
private noncomputable def fr86:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr87:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr88:FQ.R:=.le (.sub (.add (.mul 2 (.v 14)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr89:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr90:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr91:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr92:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr93:FQ.R:=.le (.mul (-15) (.k 64)) (.v 13)
private noncomputable def fr94:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr95:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fr96:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr97:FQ.R:=.le (.mul (-10) (.k 64)) (.v 13)
private noncomputable def fr98:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr99:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fr100:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr101:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr102:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr103:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fr104:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def fr105:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def fr106:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def fr107:FQ.R:=.le (.mul 6 (.k 64)) (.v 13)
private noncomputable def fr108:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr109:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr110:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 5))
private noncomputable def fr111:FQ.R:=.le (.v 7) (.mul 3 (.k 64))
private noncomputable def fr112:FQ.R:=.le (.sub (.mul 4 (.v 6)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 7)
private noncomputable def fr113:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def fr114:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def fr115:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 15))
private noncomputable def fr116:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def fr117:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def fr118:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr119:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr120:FQ.R:=.eq (.v 2) (.sub (.v 3) (.v 5))
private noncomputable def fr121:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr122:FQ.R:=.le (.v 2) (.k 12)
private noncomputable def fr123:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 2)) (.v 5))
private noncomputable def fr124:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 3)
private noncomputable def fr125:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr126:FQ.R:=.le (.mul 3 (.k 64)) (.v 12)
private noncomputable def fr127:FQ.R:=.le (.mul 30 (.k 64)) (.v 13)
private noncomputable def fr128:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr129:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr130:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr131:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr132:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr133:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr135:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 11)
private noncomputable def fr136:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 12)
private noncomputable def fr137:FQ.R:=.le (.mul 2 (.k 64)) (.v 15)
private noncomputable def fr138:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 5 (.v 16))) (.v 13)
private noncomputable def fr139:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 11)
private noncomputable def fr140:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 64))) (.v 12)
private noncomputable def fr141:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def fr142:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 5 (.v 15))) (.v 13)
private noncomputable def fr143:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 14)) (.k 64))
private noncomputable def fr144:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr145:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr146:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr147:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr148:FQ.R:=.le (.mul 4 (.v 14)) (.v 15)
private noncomputable def fr149:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr150:FQ.R:=.eq (.v 14) (.mul 3 (.k 64))
private noncomputable def fr151:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr152:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr153:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr154:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr155:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr157:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr158:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr159:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr160:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr161:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr162:FQ.R:=.le (.mul 0 (.k 64)) (.v 13)
private noncomputable def fr163:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr164:FQ.R:=.le (.mul (-13) (.k 64)) (.v 13)
private noncomputable def fr165:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 28))
private noncomputable def fr166:FQ.R:=.le (.mul 2 (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr169:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fr170:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr171:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr172:FQ.R:=.eq (.v 15) (.k 64)
private noncomputable def fr173:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr174:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def fr175:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr176:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr177:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr178:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr179:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 9))
private noncomputable def fr180:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr181:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr182:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fr183:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fr184:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fr185:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def fr186:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr187:FQ.R:=.le (.v 9) (.k 194)
private noncomputable def fr188:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 9)
private noncomputable def fr189:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr190:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr191:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr192:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr193:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr194:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr195:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr196:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr197:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr198:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def fr199:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr200:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 7)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr201:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 7))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr202:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def fr203:FQ.R:=.le (.v 6) (.k 194)
private noncomputable def fr204:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr205:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr206:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr207:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr208:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr209:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fr210:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr211:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr212:FQ.R:=.le (.mul (-9) (.k 64)) (.v 13)
private noncomputable def fr213:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr214:FQ.R:=.eq (.v 15) (.mul 2 (.k 64))
private noncomputable def fr215:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr216:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fr217:FQ.R:=.eq (.v 15) (.mul 3 (.k 64))
private noncomputable def fr218:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr219:FQ.R:=.le (.mul 4 (.k 64)) (.v 15)
private noncomputable def fr220:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18381468 (.sub (.v 0) (.v 1))) (.mul 17570575 (.v 1))) (.mul (-16502633) (.v 2))) (.mul 4020825 (.v 3))) (.mul 9615110 (.sub (.v 4) (.v 5)))) (.mul 8266737 (.v 6))) (.mul (-1348072) (.sub (.v 7) (.v 5)))) (.mul 3097355 (.v 8))) (.mul 248080 (.v 9))) (.mul 3233328 (.v 10))) (.mul 420281 (.v 11))) (.mul 172072 (.v 12))) (.k 0)
private noncomputable def fr221:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 13)
private noncomputable def fr222:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr223:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr224:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 13)) (.v 6)) (.v 9)
private noncomputable def fr225:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 13)
private noncomputable def fr226:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr227:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 13))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr228:FQ.R:=.le (.v 13) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr229:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def fr230:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr231:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.v 13) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr232:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr233:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr234:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 13)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr235:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fr236:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr237:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 13))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 13)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr238:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr239:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18381468 (.sub (.v 0) (.v 1))) (.mul 17570575 (.v 1))) (.mul (-16502633) (.v 2))) (.mul 4020825 (.v 3))) (.mul 9615110 (.sub (.v 4) (.v 5)))) (.mul 8266737 (.v 6))) (.mul (-1348072) (.sub (.v 7) (.v 5)))) (.mul 3097355 (.v 8))) (.mul 50 (.v 6))) (.mul 248080 (.v 9))) (.mul 3233328 (.v 10))) (.mul (-6843250) (.v 14))) (.mul 420281 (.v 11))) (.mul 172072 (.v 12))) (.k 0)
private noncomputable def fr240:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 12)
private noncomputable def fr241:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr242:FQ.R:=.le (.add (.v 13) (.mul 2 (.v 14))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr243:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18381468 (.sub (.v 0) (.v 1))) (.mul 17570575 (.v 1))) (.mul (-16502633) (.v 2))) (.mul 4020825 (.v 3))) (.mul 9615110 (.sub (.v 4) (.v 5)))) (.mul 8266737 (.v 6))) (.mul (-1348072) (.sub (.v 7) (.v 5)))) (.mul 3097355 (.v 8))) (.mul 50 (.v 6))) (.mul 248080 (.v 9))) (.mul 3233328 (.v 10))) (.mul (-6843250) (.v 13))) (.mul 420281 (.v 11))) (.mul 172072 (.v 12))) (.k 0)
private noncomputable def fr244:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 8)
private noncomputable def fr245:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr246:FQ.R:=.le (.sub (.add (.mul 2 (.v 13)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr247:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def fr248:FQ.R:=.le (.mul (-15) (.k 64)) (.v 12)
private noncomputable def fr249:FQ.R:=.le (.mul (-10) (.k 64)) (.v 12)
private noncomputable def fr250:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 13) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fr251:FQ.R:=.le (.v 14) (.k 64)
private noncomputable def fr252:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fr253:FQ.R:=.le (.v 14) (.mul 2 (.k 64))
private noncomputable def fr254:FQ.R:=.le (.mul 6 (.k 64)) (.v 12)
private noncomputable def fr255:FQ.R:=.le (.v 14) (.mul 3 (.k 64))
private noncomputable def fr256:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr257:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr258:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def fr259:FQ.R:=.le (.mul 30 (.k 64)) (.v 12)
private noncomputable def fr260:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 5 (.v 15))) (.v 12)
private noncomputable def fr261:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 11)
private noncomputable def fr262:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr263:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 5 (.v 14))) (.v 12)
private noncomputable def fr264:FQ.R:=.le (.v 14) (.sub (.mul 4 (.v 13)) (.k 64))
private noncomputable def fr265:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fr266:FQ.R:=.le (.mul 4 (.v 13)) (.v 14)
private noncomputable def fr267:FQ.R:=.eq (.v 8) (.v 13)
private noncomputable def fr268:FQ.R:=.eq (.v 13) (.mul 3 (.k 64))
private noncomputable def fr269:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 8))
private noncomputable def fr270:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def fr271:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 13)) (.v 4))
private noncomputable def fr272:FQ.R:=.le (.mul 0 (.k 64)) (.v 12)
private noncomputable def fr273:FQ.R:=.le (.mul (-13) (.k 64)) (.v 12)
private noncomputable def fr274:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def fr275:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def fr276:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def fr277:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def fr278:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr279:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fr280:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr281:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr282:FQ.R:=.le (.mul (-3) (.k 64)) (.v 12)
private noncomputable def fr283:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr284:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr285:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr286:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fr287:FQ.R:=.le (.mul (-12) (.k 64)) (.v 12)
private noncomputable def fr288:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr289:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr290:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr291:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr292:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def fr293:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)))) (.mul 2 (.v 9))
private noncomputable def fr294:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr295:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr296:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 15)))
private noncomputable def fr297:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr298:FQ.R:=.le (.sub (.v 13) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr299:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def fr300:FQ.R:=.le (.v 9) (.k 184)
private noncomputable def fr301:FQ.R:=.le (.add (.k 184) (.k 1)) (.v 9)
private noncomputable def fr302:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr303:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 13))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr304:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def fr305:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr306:FQ.R:=.le (.mul (-9) (.k 64)) (.v 12)
private noncomputable def fr307:FQ.R:=.eq (.v 14) (.mul 2 (.k 64))
private noncomputable def fr308:FQ.R:=.le (.mul (-6) (.k 64)) (.v 12)
private noncomputable def fr309:FQ.R:=.le (.mul 4 (.k 64)) (.v 14)
private noncomputable def fr310:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18126111 (.sub (.v 0) (.v 1))) (.mul 17655739 (.v 1))) (.mul (-16583202) (.v 2))) (.mul 4312066 (.v 3))) (.mul 9390168 (.sub (.v 4) (.v 5)))) (.mul (-13701634) (.v 6))) (.mul (-1473912) (.sub (.v 7) (.v 5)))) (.mul 3163428 (.v 8))) (.mul 249286 (.v 9))) (.mul 2832521 (.v 10))) (.mul 353179 (.v 11))) (.mul 175743 (.v 12))) (.k 0)
private noncomputable def fr311:FQ.R:=.le (.v 13) (.k 3)
private noncomputable def fr312:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 13)
private noncomputable def fr313:FQ.R:=.le (.v 13) (.k 2)
private noncomputable def fr314:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 13)
private noncomputable def fr315:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr316:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr317:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18126111 (.sub (.v 0) (.v 1))) (.mul 17655739 (.v 1))) (.mul (-16583202) (.v 2))) (.mul 4312066 (.v 3))) (.mul 9390168 (.sub (.v 4) (.v 5)))) (.mul (-13701634) (.v 6))) (.mul (-1473912) (.sub (.v 7) (.v 5)))) (.mul 3163428 (.v 8))) (.mul 16583352 (.v 6))) (.mul 249286 (.v 9))) (.mul 2832521 (.v 10))) (.mul (-6684964) (.v 14))) (.mul 353179 (.v 11))) (.mul 175743 (.v 12))) (.k 0)
private noncomputable def fr318:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18126111 (.sub (.v 0) (.v 1))) (.mul 17655739 (.v 1))) (.mul (-16583202) (.v 2))) (.mul 4312066 (.v 3))) (.mul 9390168 (.sub (.v 4) (.v 5)))) (.mul (-13701634) (.v 6))) (.mul (-1473912) (.sub (.v 7) (.v 5)))) (.mul 3163428 (.v 8))) (.mul 16583352 (.v 6))) (.mul 249286 (.v 9))) (.mul 2832521 (.v 10))) (.mul (-6684964) (.v 13))) (.mul 353179 (.v 11))) (.mul 175743 (.v 12))) (.k 0)
private noncomputable def fr319:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def fr320:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fr321:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr322:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 13)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr144,fr145],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr131,fr132,fr133],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr62,fr63,fr64,fr65,fr66],[4,4,4,1,4]⟩,⟨[fr2,fr119,fr120,fr121,fr122,fr52,fr123],[1,1,(-1),1,3,(-1),1]⟩,⟨[fr175,fr62,fr48,fr26,fr176,fr177,fr178],[5,3,3,3,4,1,6]⟩,⟨[fr175,fr2,fr205,fr206,fr52,fr207],[2,1,1,1,(-3),1]⟩]
private theorem frk2:FQ.allOk 6 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr62,fr48,fr7,fr109,fr288,fr289,fr290,fr291],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr175,fr48,fr109,fr289,fr205,fr321,fr52,fr207],[3,1,2,(-1),1,3,(-5),(-1)]⟩]
private theorem frk3:FQ.allOk 7 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr26,fr48,fr49,fr50,fr7,fr51,fr52,fr53,fr54],[5,42,10,1,60,2,(-42),80,80]⟩,⟨[fr18,fr89,fr62,fr108,fr109,fr110,fr111,fr112,fr113],[16,8,2,2,4,(-2),1,1,6]⟩,⟨[fr18,fr89,fr17,fr62,fr108,fr153,fr154,fr155,fr156],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr18,fr89,fr17,fr62,fr108,fr153,fr154,fr155,fr157],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr190,fr191,fr192,fr193,fr194,fr195,fr196,fr197],[14,4,12,8,(-3),6,6,12]⟩,⟨[fr18,fr89,fr17,fr62,fr108,fr153,fr155,fr280,fr281],[14,6,6,2,2,12,(-6),1,10]⟩]
private theorem frk4:FQ.allOk 8 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr190,fr198,fr199,fr194,fr200,fr201,fr196,fr202,fr203,fr128],[336,76,152,23,8,8,168,412,16,164]⟩]
private theorem frk5:FQ.allOk 9 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr220,fr1,fr17,fr2,fr26,fr3,fr5,fr6,fr67,fr9,fr68,fr11,fr12,fr13],[6,18584130,71899337,73210068,27303313,4865358,1488480,19399968,5004398,22298915,27208984,8088432,2521686,1032432]⟩,⟨[fr220,fr1,fr15,fr17,fr2,fr3,fr5,fr6,fr20,fr84,fr68,fr69,fr87,fr238],[2,6194710,840562,16533474,7869280,1621786,496160,3964457,2502199,11529678,10737794,16534076,1021971,344144]⟩,⟨[fr310,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr68,fr11,fr12,fr13],[1,3163428,6459128,470372,249286,2832521,2505623,5410633,2505623,5785378,600,(-4311466),353179,175743]⟩,⟨[fr310,fr1,fr15,fr32,fr2,fr3,fr5,fr20,fr67,fr21,fr68,fr69,fr238,fr71],[1,3163428,353179,4187960,13467179,470372,249286,2832521,2251214,9513674,3534764,7916256,175743,414369]⟩,⟨[fr310,fr1,fr15,fr32,fr2,fr62,fr4,fr5,fr6,fr238,fr72,fr73,fr45,fr75],[6,18980568,2119074,23140312,74040798,8749724,11571956,1495716,16995126,1054458,59069492,12281159,53211388,47497536]⟩,⟨[fr310,fr1,fr15,fr32,fr2,fr3,fr5,fr19,fr67,fr238,fr72,fr73,fr45,fr278],[1,3163428,353179,5785378,11869761,470372,249286,2130278,5785978,175743,7916256,1564695,16583202,2832521]⟩,⟨[fr310,fr1,fr15,fr2,fr3,fr5,fr6,fr87,fr238,fr74,fr315,fr75,fr76,fr43],[1,3163428,353179,17655739,470372,249286,2832521,414369,175743,16583202,6851117,7916256,13701634,14767373]⟩,⟨[fr310,fr1,fr15,fr2,fr3,fr5,fr6,fr68,fr87,fr238,fr74,fr75,fr76,fr316],[1,3163428,353179,11869761,470372,249286,2832521,5785978,414369,175743,(-2905010),7916256,13701634,7916256]⟩]
private theorem frk6:FQ.allOk 13 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,2998384,6497065,1301210,300,246343,3392806,2589905,5347136,2589605,5603071,(-4235874),347232,26426,167308]⟩,⟨[fr0,fr1,fr15,fr16,fr32,fr2,fr3,fr5,fr20,fr67,fr21,fr68,fr69,fr70,fr71],[2,5996768,694464,52852,12119088,22775456,2603020,492686,6785612,2301658,14960536,8906284,15872882,334616,971193]⟩,⟨[fr0,fr1,fr15,fr16,fr32,fr2,fr62,fr4,fr5,fr20,fr67,fr70,fr72,fr73,fr45],[12,35980608,4166784,317112,49427884,157744932,2194448,17812568,2956116,40713672,13809948,2007696,113049860,22435307,125388352]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr3,fr5,fr6,fr68,fr70,fr72,fr73,fr74,fr75,fr76],[4,11993536,1388928,105704,47375604,5206040,985372,13571224,22415884,669232,31745764,5994055,20714440,31745764,22413484]⟩,⟨[fr220,fr1,fr15,fr17,fr18,fr89,fr3,fr5,fr19,fr20,fr10,fr221,fr23,fr222,fr223],[4,12389420,1681124,236417372,969780720,662158556,3243572,992320,7201528,12933312,186816348,16534076,30894385,688288,16534076]⟩,⟨[fr220,fr1,fr15,fr17,fr18,fr89,fr26,fr3,fr224,fr225,fr9,fr10,fr23,fr222,fr226],[12,37168260,5043372,335842508,281886092,18233528,31382068,9730716,821408,11599168,21425716,203616780,16677035,2064864,2155552]⟩,⟨[fr220,fr1,fr15,fr17,fr18,fr89,fr26,fr3,fr225,fr9,fr10,fr23,fr222,fr227,fr226],[36,111504780,15130116,1014098788,885085860,74414376,69503964,29192148,44654400,49491804,630564132,53316737,6194592,821408,6466656]⟩,⟨[fr220,fr1,fr15,fr17,fr2,fr3,fr228,fr6,fr7,fr84,fr9,fr23,fr222,fr227,fr229],[6,18584130,2521686,86798650,4739988,4865358,54540582,19399968,49413570,29580942,34717428,17196695,1032432,496160,61982982]⟩,⟨[fr220,fr1,fr15,fr17,fr2,fr26,fr3,fr228,fr20,fr10,fr29,fr23,fr222,fr41,fr230],[4,12389420,1681124,73514614,13083192,13221752,3243572,4961600,16534076,37966866,13278322,2787833,688288,3600764,496160]⟩,⟨[fr220,fr1,fr15,fr17,fr2,fr26,fr3,fr228,fr6,fr7,fr9,fr10,fr23,fr222,fr231],[4,12389420,1681124,68553014,23006392,11615274,3243572,14884800,12933312,9837604,21452878,11552388,2787833,688288,496160]⟩,⟨[fr220,fr1,fr15,fr17,fr18,fr14,fr3,fr20,fr10,fr221,fr23,fr222,fr41,fr232,fr233],[4,12389420,1681124,81069092,25032156,11122074,3243572,16534076,45521344,1961118,2787833,688288,3600764,900804,496160]⟩,⟨[fr220,fr1,fr15,fr17,fr2,fr26,fr3,fr228,fr20,fr23,fr222,fr41,fr234,fr45,fr57],[1,3097355,420281,8886937,2437695,5786238,810893,9923200,4133519,1215334,172072,900191,124040,16502633,2073503]⟩,⟨[fr220,fr1,fr15,fr17,fr2,fr26,fr3,fr228,fr20,fr222,fr227,fr41,fr234,fr45,fr59],[85,263275175,35723885,749312975,462424215,491830230,68925905,515331820,351349115,14626120,2430668,76516235,6897398,1402723805,188352445]⟩,⟨[fr220,fr1,fr15,fr17,fr2,fr3,fr6,fr23,fr222,fr227,fr234,fr74,fr235,fr75,fr236],[300,929206500,126084300,2655713585,3583858320,243267900,969998400,188352445,51621600,4147006,30991491,4950789900,2417114190,2480111400,6570099780]⟩,⟨[fr220,fr1,fr15,fr17,fr2,fr3,fr228,fr6,fr7,fr84,fr9,fr10,fr23,fr222,fr237],[4,12389420,1681124,60321888,13083192,3243572,34731200,12933312,29684004,16462252,23144952,1629188,2787833,688288,496160]⟩,⟨[fr243,fr15,fr2,fr62,fr4,fr5,fr19,fr20,fr84,fr244,fr245,fr208,fr87,fr240,fr246],[12,5043372,134672252,11744872,21475588,2976960,8676784,38799936,12927800,37168260,196409348,99201444,36301837,2064864,120680044]⟩,⟨[fr243,fr15,fr2,fr62,fr4,fr5,fr19,fr20,fr84,fr244,fr245,fr208,fr247,fr92,fr248],[12,5043372,255352296,11744872,21475588,2976960,8676784,38799936,12927800,37168260,75729304,99201444,120680044,1324681,2064864]⟩,⟨[fr243,fr1,fr2,fr26,fr256,fr3,fr5,fr6,fr257,fr8,fr208,fr94,fr258,fr125,fr259],[6,18584130,122717214,5462473,5368897,4865358,1488480,19399968,93576,49415076,99015798,(-2649362),41059500,2521686,1032432]⟩,⟨[fr243,fr1,fr15,fr18,fr62,fr4,fr5,fr6,fr208,fr258,fr163,fr273,fr275,fr75,fr276],[12,37168260,5043372,327541928,96862304,106593020,2976960,38799936,99201444,82119000,(-22604039),2064864,205797476,99204456,255352296]⟩,⟨[fr243,fr1,fr15,fr17,fr2,fr3,fr5,fr6,fr258,fr163,fr273,fr275,fr75,fr45,fr277],[1,3097355,420281,8266787,17570575,810893,248080,3233328,6843250,337018,172072,8267038,8267038,16502633,5368897]⟩,⟨[fr243,fr1,fr15,fr17,fr2,fr62,fr4,fr5,fr6,fr208,fr258,fr168,fr282,fr285,fr75],[12,37168260,5043372,107752244,268280096,11744872,21475588,2976960,38799936,112129244,82119000,(-1324681),2064864,120680044,99204456]⟩,⟨[fr310,fr1,fr15,fr17,fr18,fr3,fr5,fr19,fr20,fr21,fr10,fr221,fr23,fr222,fr223],[2,6326856,706358,387906990,464962114,940744,498572,4502428,5665042,316659486,90734516,7916256,14825171,351486,7916256]⟩,⟨[fr310,fr1,fr15,fr17,fr18,fr26,fr3,fr224,fr225,fr21,fr9,fr10,fr23,fr222,fr226],[18,56941704,6357222,123944582,399388597,45865829,8466696,1654627,15817232,27444523,33357851,293954388,22568395,3163374,2832521]⟩,⟨[fr310,fr1,fr15,fr17,fr18,fr26,fr3,fr225,fr21,fr9,fr10,fr23,fr222,fr227,fr226],[54,170825112,19071666,424781810,1277587887,87958677,25400088,67307220,122044617,70290267,921574212,74323693,9490122,1654627,8497563]⟩,⟨[fr310,fr1,fr15,fr32,fr2,fr3,fr228,fr6,fr7,fr21,fr9,fr23,fr222,fr227,fr229],[3,9490284,1059537,6379054,18417045,1411116,28575804,8497563,8791608,17209230,16270188,9060622,527229,249286,32315094]⟩,⟨[fr310,fr1,fr15,fr17,fr2,fr18,fr3,fr228,fr6,fr20,fr9,fr10,fr23,fr222,fr230],[2,6326856,706358,6233350,5790930,26628252,940744,2492860,3609858,2055184,5861072,26529116,1485519,351486,249286]⟩,⟨[fr310,fr1,fr15,fr32,fr2,fr18,fr3,fr228,fr6,fr7,fr9,fr10,fr23,fr222,fr231],[2,6326856,706358,3738090,10776650,11671092,940744,7478580,5665042,15832512,15832512,6586236,1485519,351486,249286]⟩,⟨[fr310,fr1,fr15,fr18,fr14,fr3,fr6,fr38,fr20,fr8,fr10,fr23,fr222,fr232,fr233],[2,6326856,706358,4939468,2400,940744,643051,1315372,5021991,5788530,19052936,1485519,351486,3738090,249286]⟩,⟨[fr310,fr1,fr15,fr3,fr228,fr20,fr21,fr23,fr222,fr41,fr234,fr43,fr44,fr45,fr311],[58,183478824,20484382,27281576,1050864946,229571424,713007252,134162151,10193094,65285206,16337504,644663516,18216420,248818464,256135374]⟩,⟨[fr310,fr1,fr15,fr32,fr2,fr3,fr228,fr20,fr23,fr222,fr227,fr41,fr234,fr45,fr312],[150,474514200,52976850,1965994355,138362460,70555800,1673969430,593719200,102950915,26361450,1692602,168841050,16157547,2487480300,406754700]⟩,⟨[fr310,fr1,fr15,fr3,fr228,fr6,fr38,fr20,fr9,fr10,fr23,fr222,fr234,fr43,fr313],[2,6326856,706358,940744,10595255,85777,9573636,5579265,2336991,14246211,1485519,351486,249286,17631415,9347625]⟩,⟨[fr310,fr1,fr15,fr2,fr18,fr3,fr228,fr20,fr10,fr222,fr41,fr43,fr56,fr57,fr314],[1,3163428,353179,2946464,10820066,470372,1007641,3958128,13701634,175743,1125607,5900974,249286,2014682,1007641]⟩]
private theorem frk7:FQ.allOk 14 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr310,fr1,fr15,fr2,fr3,fr228,fr20,fr21,fr10,fr222,fr41,fr234,fr43,fr56,fr59],[125,395428500,44147375,1440836949,58796500,1026827840,494766000,1224154770,424372740,21967875,140700875,12835348,732825040,5490054,261578670]⟩,⟨[fr310,fr1,fr15,fr2,fr3,fr228,fr6,fr7,fr8,fr9,fr23,fr222,fr227,fr234,fr60],[118,373284504,41675122,490677300,55503896,167086420,334237478,1606239402,583539774,978408918,50255121,20737674,7478100,3490724,921987964]⟩,⟨[fr310,fr1,fr15,fr32,fr2,fr3,fr228,fr6,fr7,fr21,fr9,fr10,fr23,fr222,fr237],[2,6326856,706358,5437742,14062718,940744,17450020,5665042,5861072,8271788,10846792,1600516,1485519,351486,249286]⟩,⟨[fr318,fr15,fr2,fr89,fr62,fr4,fr5,fr20,fr84,fr244,fr245,fr208,fr87,fr240,fr246],[6,2119074,54675410,22413796,8749724,11571956,1495716,16995126,13507284,18980568,97009768,17290308,17253587,1054458,59069492]⟩,⟨[fr318,fr15,fr2,fr62,fr4,fr5,fr20,fr84,fr244,fr245,fr208,fr247,fr91,fr92,fr248],[6,2119074,113744902,8749724,11571956,1495716,16995126,13507284,18980568,15526480,39704104,36655696,22413796,682121,1054458]⟩,⟨[fr318,fr1,fr18,fr62,fr4,fr5,fr19,fr20,fr208,fr94,fr258,fr102,fr254,fr118,fr319],[2,6326856,133049969,27983341,28924085,498572,4502428,5665042,50520033,(-25976261),13369928,706358,351486,44756597,75200299]⟩,⟨[fr318,fr1,fr17,fr2,fr3,fr5,fr20,fr94,fr258,fr102,fr254,fr118,fr320,fr45,fr41],[1,3163428,10797974,17655739,470372,249286,3958128,1473912,6684964,353179,175743,7916256,5785978,16583202,1125607]⟩,⟨[fr318,fr1,fr2,fr62,fr4,fr5,fr6,fr208,fr94,fr258,fr102,fr254,fr118,fr74,fr75],[3,9490284,75200299,4374862,5785978,747858,8497563,38179900,(-1364242),20054892,1059537,527229,29534746,(-11574206),23748768]⟩,⟨[fr318,fr1,fr17,fr2,fr256,fr62,fr4,fr5,fr6,fr257,fr94,fr146,fr258,fr125,fr259],[3,9490284,8645154,25146015,871503,2631856,4042972,747858,8497563,11874384,(-1364242),16788859,20054892,1059537,527229]⟩,⟨[fr318,fr1,fr15,fr18,fr62,fr4,fr5,fr6,fr208,fr258,fr163,fr273,fr275,fr75,fr276],[12,37961136,4238148,171707456,78386852,84031316,2991432,33990252,34580616,80219568,(-16586093),2108916,179026388,94995072,182662212]⟩,⟨[fr318,fr1,fr15,fr17,fr2,fr3,fr5,fr6,fr258,fr163,fr273,fr275,fr45,fr75,fr277],[1,3163428,353179,2881718,17655739,470372,249286,2832521,6684964,368478,175743,7916256,16583202,7916256,5785978]⟩]
private theorem frk8:FQ.allOk 14 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr15,fr16,fr17,fr18,fr3,fr5,fr19,fr20,fr21,fr10,fr22,fr23,fr24,fr25],[2,5996768,694464,52852,389008330,465950761,2603020,492686,2301658,6785612,317579161,90572352,7936441,14979575,334616,7936441]⟩,⟨[fr0,fr1,fr15,fr16,fr18,fr26,fr3,fr27,fr28,fr21,fr9,fr10,fr29,fr23,fr24,fr30],[18,53970912,6250176,475668,139312932,43378504,23427180,1041368,18005398,35156966,27455842,163098410,153837844,27971033,3011544,3392806]⟩,⟨[fr0,fr1,fr15,fr16,fr18,fr26,fr3,fr21,fr9,fr10,fr22,fr29,fr23,fr24,fr31,fr30],[54,161912736,18750528,1427004,334764298,132150777,70281540,130463730,163391817,381195371,66512610,461581003,88078571,9034632,1041368,10178418]⟩,⟨[fr0,fr1,fr15,fr16,fr32,fr2,fr3,fr33,fr6,fr7,fr21,fr9,fr23,fr24,fr31,fr34],[12,35980608,4166784,317112,26588392,71431836,15618120,111589392,40713672,36114972,65286360,65676132,36086371,2007696,985372,126369972]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr2,fr18,fr3,fr33,fr6,fr20,fr9,fr10,fr23,fr24,fr35],[2,5996768,694464,52852,6159775,5951106,26315404,2603020,2463430,4868333,1917279,6019162,25988522,1570123,334616,246343]⟩,⟨[fr0,fr1,fr15,fr16,fr32,fr2,fr18,fr3,fr33,fr6,fr7,fr9,fr10,fr23,fr24,fr36],[2,5996768,694464,52852,3693945,10877966,11534824,2603020,7390290,6785612,15872882,15872882,6281082,1570123,334616,246343]⟩,⟨[fr0,fr1,fr15,fr16,fr18,fr37,fr3,fr6,fr38,fr20,fr8,fr10,fr23,fr24,fr39,fr40],[2,5996768,694464,52852,4428160,2400,2603020,1823524,1298571,4962088,5948706,18600632,1570123,334616,3693945,246343]⟩,⟨[fr0,fr1,fr15,fr16,fr3,fr33,fr20,fr21,fr23,fr24,fr41,fr42,fr43,fr44,fr45,fr46],[174,521718816,60418368,4598124,226462740,3115414084,690470367,2113752508,406631851,29111592,100122123,48434956,1931006406,54006230,737507540,759382396]⟩,⟨[fr0,fr1,fr15,fr16,fr32,fr2,fr3,fr33,fr20,fr23,fr24,fr31,fr41,fr42,fr45,fr47],[300,899515200,104169600,7927800,3886117945,280460040,390453000,3294761520,1190466150,217655260,50192400,3572638,172624350,31592493,4915965600,820951650]⟩,⟨[fr0,fr1,fr15,fr16,fr3,fr33,fr6,fr38,fr20,fr9,fr10,fr23,fr24,fr42,fr43,fr55],[4,11993536,1388928,105704,5206040,20940355,2313125,18922714,11258099,4614783,28158321,3140246,669232,492686,35303597,18474525]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr18,fr3,fr33,fr20,fr10,fr24,fr41,fr43,fr56,fr57,fr58],[2,5996768,694464,52852,6028906,21386144,2603020,1787214,7936441,27079624,334616,1150829,12298454,492686,3573228,1787214]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr3,fr33,fr20,fr21,fr10,fr24,fr41,fr42,fr43,fr56,fr59],[250,749596000,86808000,6606500,2903952636,325377500,1996845760,992055125,2423662280,836487860,41827000,143853625,24960572,1484898810,11664606,551769380]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr3,fr33,fr6,fr7,fr8,fr9,fr23,fr24,fr31,fr42,fr60],[118,353809312,40973376,3118268,484907444,153578180,165114610,400351108,1573807686,576694588,966806568,55688207,19742344,7389810,3449522,897685858]⟩,⟨[fr0,fr1,fr15,fr16,fr32,fr2,fr3,fr33,fr6,fr7,fr21,fr9,fr10,fr23,fr24,fr61],[2,5996768,694464,52852,5375049,14123722,2603020,17244010,6785612,6019162,8172616,10946022,1354222,1570123,334616,246343]⟩,⟨[fr83,fr15,fr16,fr32,fr2,fr62,fr4,fr5,fr7,fr20,fr84,fr85,fr86,fr87,fr80,fr88],[3,1041696,79278,40619286,10022939,1699441,5603971,739029,23291285,10178418,26743772,8995152,48359540,8810113,501924,29413294]⟩,⟨[fr83,fr15,fr16,fr32,fr2,fr89,fr62,fr4,fr5,fr20,fr84,fr85,fr90,fr91,fr92,fr93],[3,1041696,79278,21673040,62727518,23291285,1699441,5603971,739029,10178418,3452487,8995152,10467048,18946246,375370,501924]⟩,⟨[fr83,fr1,fr32,fr2,fr62,fr4,fr5,fr19,fr20,fr94,fr117,fr102,fr106,fr107,fr118,fr45],[3,8995152,11205992,39436233,1699441,5603971,739029,3452487,10178418,(-1501480),19462200,1041696,79278,501924,29413294,26743772]⟩,⟨[fr83,fr1,fr32,fr2,fr3,fr5,fr6,fr7,fr84,fr94,fr117,fr102,fr106,fr107,fr118,fr124],[1,2998384,5603321,17447872,1301510,246343,3392806,8450111,16386552,1367497,6487400,347232,26426,167308,7936441,5603971]⟩,⟨[fr83,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr94,fr117,fr125,fr126,fr127,fr45,fr128],[1,2998384,3907460,1301185,325,246343,3392806,5603321,13539762,(-4235824),6487400,347232,26426,167308,16385252,5602996]⟩,⟨[fr83,fr1,fr32,fr18,fr62,fr4,fr5,fr38,fr20,fr8,fr129,fr117,fr125,fr126,fr127,fr130],[3,8995152,35195156,21234556,2450181,6354711,739029,1971643,10178418,3452487,11243842,19462200,1041696,79278,501924,35983746]⟩,⟨[fr83,fr1,fr32,fr2,fr62,fr4,fr5,fr6,fr94,fr117,fr125,fr126,fr127,fr74,fr75,fr134],[3,8995152,11205992,39436233,1699441,5603971,739029,10178418,(-1501480),19462200,1041696,79278,501924,26743772,23809323,29413294]⟩,⟨[fr239,fr15,fr17,fr2,fr14,fr62,fr4,fr5,fr6,fr225,fr85,fr86,fr208,fr240,fr241,fr242],[3,1260843,24265636,19017701,6155873,7743855,10176534,744240,9699984,8267038,9292065,29871789,534725,516216,6131826,14422911]⟩,⟨[fr239,fr15,fr17,fr2,fr18,fr14,fr62,fr4,fr5,fr6,fr225,fr85,fr86,fr87,fr240,fr242],[30,12608430,248003610,209357064,43707358,98349686,89702202,114028992,7442400,96999840,82670380,92920650,249663282,15329565,5162160,181020066]⟩,⟨[fr243,fr1,fr17,fr2,fr62,fr4,fr5,fr20,fr84,fr245,fr208,fr94,fr12,fr251,fr249,fr252],[6,18584130,4338392,62997734,5872436,10737794,1488480,19399968,10802292,79620544,45262330,(-2649362),2521686,30170011,1032432,30170011]⟩,⟨[fr243,fr1,fr17,fr2,fr62,fr4,fr5,fr20,fr84,fr245,fr208,fr94,fr253,fr102,fr16,fr252],[6,18584130,4338392,62997734,5872436,10737794,1488480,19399968,10802292,79620544,45262330,(-2649362),30170011,2521686,1032432,30170011]⟩,⟨[fr243,fr1,fr17,fr2,fr62,fr4,fr5,fr20,fr84,fr245,fr208,fr94,fr255,fr102,fr254,fr252],[6,18584130,4338392,62997734,5872436,10737794,1488480,19399968,10802292,79620544,45262330,(-2649362),30170011,2521686,1032432,30170011]⟩,⟨[fr243,fr62,fr3,fr4,fr5,fr19,fr20,fr84,fr244,fr208,fr94,fr261,fr262,fr263,fr252,fr264],[6,73208562,67336126,10737794,1488480,4338392,19399968,6463900,18584130,49600722,(-2649362),2521686,8260014,1032432,30170011,22486165]⟩,⟨[fr243,fr2,fr26,fr256,fr3,fr5,fr6,fr257,fr8,fr208,fr94,fr262,fr263,fr265,fr266,fr267],[6,122717214,5462473,5368897,4865358,1488480,19399968,93576,49415076,99015798,(-2649362),8260014,1032432,2521686,5162160,(-18584130)]⟩,⟨[fr243,fr2,fr26,fr256,fr3,fr5,fr6,fr257,fr8,fr208,fr94,fr263,fr265,fr266,fr268,fr269],[6,122717214,5462473,5368897,4865358,1488480,19399968,93576,49415076,99015798,(-2649362),1032432,2521686,5162160,(-2065304),6194710]⟩,⟨[fr243,fr2,fr256,fr3,fr4,fr5,fr6,fr20,fr8,fr244,fr208,fr94,fr263,fr252,fr265,fr152],[27,510957386,21775901,17125840,4768271,6698160,77342222,9957634,203294758,46458522,426498007,(-11922129),4645944,23229720,11347587,37170063]⟩,⟨[fr239,fr1,fr18,fr62,fr4,fr5,fr20,fr225,fr86,fr208,fr270,fr159,fr271,fr161,fr12,fr272],[12,37168260,430440666,192559514,10895810,2976960,38799936,7201528,123678476,194898654,95697210,152453558,(-102898738),41234035,5043372,2064864]⟩,⟨[fr239,fr1,fr15,fr18,fr62,fr5,fr6,fr7,fr225,fr86,fr208,fr270,fr271,fr163,fr273,fr274],[12,37168260,5043372,582894224,203455324,2976960,38799936,347073372,148759276,428585592,205794464,106593020,(-255352296),41234035,2064864,304907116]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr239,fr1,fr15,fr2,fr62,fr4,fr5,fr6,fr86,fr208,fr271,fr163,fr273,fr75,fr74,fr235],[20,61947100,8405620,304907116,59801468,76019328,4961600,64666560,104495088,165335740,(-120680044),17905539,3441440,165340760,(-139360392),(-120680044)]⟩,⟨[fr239,fr1,fr15,fr17,fr2,fr62,fr4,fr5,fr19,fr84,fr86,fr271,fr163,fr273,fr278,fr279],[20,61947100,8405620,165335740,139571376,59801468,76019328,4961600,139365412,25975348,104495088,(-120680044),17905539,3441440,64666560,120680044]⟩,⟨[fr239,fr1,fr17,fr2,fr18,fr62,fr5,fr6,fr20,fr225,fr86,fr270,fr271,fr167,fr12,fr16],[20,61947100,241355068,63552048,18685368,135820796,4961600,48987254,15679306,44660716,104495088,76019328,(-120680044),17905539,8405620,3441440]⟩,⟨[fr239,fr1,fr15,fr2,fr14,fr62,fr5,fr20,fr225,fr86,fr270,fr271,fr168,fr282,fr283,fr284],[24,74336520,10086744,59495096,47573484,171368636,5953920,77599872,14403056,150545148,95415034,(-157391574),23582567,4129728,293817922,272858720]⟩,⟨[fr239,fr1,fr15,fr17,fr2,fr62,fr4,fr5,fr19,fr84,fr86,fr271,fr168,fr282,fr278,fr279],[20,61947100,8405620,165335740,139571376,59801468,76019328,4961600,139365412,25975348,104495088,(-120680044),17905539,3441440,64666560,120680044]⟩,⟨[fr239,fr1,fr17,fr2,fr3,fr224,fr225,fr208,fr286,fr271,fr171,fr117,fr173,fr12,fr287,fr226],[36,111504780,300498364,128011884,29192148,2464224,77648936,225563900,193660428,538129852,72720488,547974992,(-105782433),15130116,6194592,6466656]⟩,⟨[fr239,fr1,fr3,fr6,fr7,fr225,fr271,fr171,fr117,fr173,fr12,fr287,fr292,fr293,fr294,fr295],[28,86725940,22705004,90533184,43269968,91582344,87995836,56411100,367602672,(-62876975),11767868,4818016,144846980,3473120,521163996,588449852]⟩,⟨[fr239,fr1,fr3,fr20,fr208,fr271,fr117,fr173,fr12,fr287,fr41,fr299,fr293,fr297,fr45,fr300],[124,384072020,100550732,512556356,686018300,2038091614,4924746228,(-806733575),52114844,21336928,111623684,1356003614,68208800,1016940326,1360308192,105655680]⟩,⟨[fr239,fr1,fr17,fr2,fr3,fr20,fr271,fr117,fr173,fr12,fr287,fr41,fr299,fr297,fr45,fr301],[4,12389420,66135300,70282300,3243572,16534076,10737794,48848588,(-4020825),1681124,688288,3600764,10737794,43805946,66010532,992320]⟩,⟨[fr239,fr1,fr2,fr3,fr6,fr208,fr271,fr117,fr173,fr12,fr287,fr293,fr297,fr74,fr235,fr75],[4,12389420,178376456,3243572,12933312,128932876,41321988,110016976,(-8982425),1681124,688288,496160,95865728,(-62922344),36360388,33068152]⟩,⟨[fr239,fr1,fr2,fr14,fr3,fr20,fr86,fr271,fr173,fr12,fr287,fr41,fr302,fr303,fr45,fr186],[16,49557680,330042912,13222756,12974288,66136304,9529304,(-59510652),36803525,6724496,2753152,14403056,26441496,1984640,330176424,290932900]⟩,⟨[fr239,fr1,fr17,fr18,fr3,fr20,fr208,fr286,fr271,fr117,fr173,fr12,fr287,fr41,fr304,fr305],[12,37168260,191359256,20666940,9730716,49602228,218698536,122343092,312479220,217705072,(-41832075),5043372,2064864,10802292,69434856,2976960]⟩,⟨[fr239,fr1,fr15,fr17,fr3,fr6,fr224,fr20,fr225,fr208,fr286,fr271,fr171,fr117,fr211,fr306],[12,37168260,5043372,124873816,9730716,27593391,2976960,11206545,25597122,4209306,26904718,58093992,42056292,90688112,18016395,2064864]⟩,⟨[fr239,fr1,fr15,fr17,fr3,fr6,fr224,fr20,fr225,fr208,fr286,fr271,fr171,fr117,fr248,fr213],[12,37168260,5043372,124873816,9730716,27593391,2976960,11206545,25597122,4209306,26904718,58093992,42056292,90688112,2064864,18016395]⟩,⟨[fr239,fr15,fr17,fr2,fr62,fr4,fr5,fr6,fr225,fr286,fr270,fr271,fr171,fr307,fr149,fr308],[24,10086744,257175246,166011018,68865659,8172709,5953920,77599872,66136304,18695167,40077191,(-50127994),34231822,(-85135176),(-74336520),4129728]⟩,⟨[fr239,fr15,fr17,fr2,fr62,fr4,fr5,fr6,fr225,fr286,fr270,fr271,fr171,fr150,fr151,fr308],[24,10086744,257175246,166011018,68865659,8172709,5953920,77599872,66136304,18695167,40077191,(-50127994),34231822,(-60356336),24778840,4129728]⟩,⟨[fr239,fr15,fr17,fr2,fr14,fr62,fr5,fr6,fr225,fr208,fr286,fr270,fr271,fr309,fr152,fr308],[12,5043372,72768289,138824843,4471601,38519184,2976960,38799936,33068152,68463644,17905539,24124950,(-7948086),5399328,37168260,2064864]⟩,⟨[fr317,fr15,fr17,fr2,fr18,fr14,fr62,fr4,fr5,fr6,fr225,fr85,fr86,fr240,fr241,fr242],[5,1765895,14408590,28850967,1600694,11368558,15478876,17830736,1246430,14162605,13193760,15817140,48091716,878715,8287380,24562318]⟩,⟨[fr317,fr15,fr17,fr2,fr18,fr14,fr62,fr4,fr5,fr6,fr225,fr85,fr86,fr87,fr240,fr242],[5,1765895,14408590,32165919,8230598,16340986,17136352,19488212,1246430,14162605,13193760,15817140,41461812,2071845,878715,29534746]⟩,⟨[fr318,fr1,fr2,fr89,fr62,fr4,fr5,fr20,fr84,fr245,fr208,fr94,fr12,fr251,fr249,fr252],[3,9490284,27337705,11206898,4374862,5785978,747858,8497563,6753642,39014600,8645154,(-1364242),1059537,14767373,527229,14767373]⟩,⟨[fr318,fr1,fr2,fr89,fr62,fr4,fr5,fr20,fr84,fr245,fr208,fr94,fr253,fr102,fr16,fr252],[3,9490284,27337705,11206898,4374862,5785978,747858,8497563,6753642,39014600,8645154,(-1364242),14767373,1059537,527229,14767373]⟩,⟨[fr318,fr1,fr32,fr89,fr62,fr4,fr5,fr19,fr20,fr245,fr94,fr255,fr102,fr254,fr252,fr115],[6,18980568,50892386,53211388,8749724,11571956,1495716,13507284,16995126,214394588,(-2728484),63626093,2119074,1054458,63626093,68182694]⟩,⟨[fr317,fr1,fr17,fr2,fr3,fr5,fr19,fr225,fr94,fr117,fr102,fr254,fr118,fr320,fr45,fr226],[18,56941704,151875717,317803302,8466696,1654627,71679583,14162605,83180836,120329352,6357222,3163374,85842188,274098864,284335031,2832521]⟩,⟨[fr318,fr2,fr3,fr5,fr6,fr20,fr84,fr244,fr208,fr94,fr129,fr261,fr262,fr263,fr252,fr264],[3,14719691,1411116,747858,5603449,2894114,17960540,9490284,8645154,(-12936198),5785978,1059537,4218120,527229,14767373,11071691]⟩,⟨[fr318,fr17,fr2,fr256,fr62,fr4,fr5,fr6,fr257,fr94,fr146,fr262,fr263,fr265,fr266,fr267],[3,8645154,25146015,871503,2631856,4042972,747858,8497563,11874384,(-1364242),16788859,4218120,527229,1059537,2636145,(-9490284)]⟩,⟨[fr318,fr17,fr2,fr256,fr62,fr4,fr5,fr6,fr257,fr94,fr146,fr263,fr265,fr266,fr268,fr269],[3,8645154,25146015,871503,2631856,4042972,747858,8497563,11874384,(-1364242),16788859,527229,1059537,2636145,(-1054692),3163428]⟩,⟨[fr318,fr17,fr2,fr4,fr5,fr6,fr20,fr67,fr244,fr94,fr129,fr146,fr263,fr252,fr265,fr152],[2,5763436,21165406,940744,498572,1401989,4263053,7306406,3514776,563762,481106,13739502,351486,1757430,706358,2812080]⟩,⟨[fr317,fr1,fr18,fr14,fr62,fr4,fr5,fr6,fr225,fr86,fr208,fr159,fr271,fr161,fr12,fr272],[6,18980568,101686240,28924085,39193426,42015658,1495716,16995126,15832512,49403410,17290308,46574509,(-44756597),14539730,2119074,1054458]⟩,⟨[fr317,fr1,fr15,fr18,fr14,fr62,fr4,fr5,fr6,fr225,fr86,fr208,fr271,fr163,fr273,fr274],[3,9490284,1059537,50843120,37749297,19596713,21007829,747858,8497563,7916256,71276214,8645154,(-45665553),7269865,527229,46574509]⟩,⟨[fr317,fr1,fr15,fr17,fr2,fr62,fr4,fr5,fr19,fr86,fr271,fr163,fr273,fr45,fr278,fr279],[10,31634280,3531790,28817180,64331838,34272704,38976424,2492860,79162560,51289344,(-59069492),8708047,1757430,9926324,28325210,59069492]⟩,⟨[fr317,fr1,fr15,fr2,fr62,fr4,fr5,fr6,fr86,fr208,fr271,fr163,fr273,fr74,fr235,fr75],[10,31634280,3531790,93149018,34272704,38976424,2492860,28325210,51289344,28817180,(-59069492),8708047,1757430,(-18890856),(-59069492),79162560]⟩,⟨[fr317,fr1,fr17,fr2,fr18,fr14,fr62,fr4,fr5,fr6,fr225,fr86,fr271,fr167,fr12,fr16],[10,31634280,28817180,64331838,16461196,32681972,34272704,38976424,2492860,28325210,26387520,51289344,(-59069492),8708047,3531790,1757430]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr317,fr1,fr15,fr2,fr14,fr62,fr5,fr20,fr225,fr86,fr270,fr271,fr168,fr282,fr283,fr284],[6,18980568,2119074,13759882,8280096,44676160,1495716,16995126,4502428,32953656,23749196,(-36531720),5406499,1054458,41039504,39222796]⟩,⟨[fr317,fr1,fr15,fr17,fr2,fr62,fr4,fr5,fr20,fr225,fr208,fr271,fr117,fr168,fr282,fr285],[18,56941704,6357222,78450092,336732278,30751600,39218296,4487148,50985378,13507284,128117168,(-13507284),93314784,204851,3163374,154696336]⟩,⟨[fr317,fr1,fr17,fr2,fr3,fr224,fr225,fr208,fr286,fr271,fr171,fr117,fr173,fr12,fr287,fr226],[54,170825112,120143912,215317695,25400088,4963881,114167398,364366966,281446410,777623528,104239636,790449472,(-153116283),19071666,9490122,8497563]⟩,⟨[fr317,fr1,fr3,fr20,fr271,fr117,fr173,fr12,fr287,fr41,fr292,fr293,fr294,fr295,fr45,fr181],[4,12653712,1881488,15832512,29827186,86394228,(-12193251),1412716,702972,4502428,24841466,498572,61209804,107744854,41491342,11581860]⟩,⟨[fr317,fr1,fr32,fr14,fr3,fr20,fr117,fr173,fr12,fr287,fr41,fr293,fr294,fr45,fr187,fr186],[42,132863976,252714652,176557390,19755624,166241376,280768488,15476076,14833518,7381206,47275494,17655739,373746808,696494484,24841466,949240636]⟩,⟨[fr317,fr1,fr14,fr3,fr20,fr271,fr117,fr173,fr12,fr287,fr41,fr292,fr294,fr295,fr45,fr188],[2,6326856,23739522,940744,7916256,(-6083783),1202362,(-2156033),706358,351486,2251214,17655739,41074914,27084121,15510665,498572]⟩,⟨[fr317,fr1,fr2,fr3,fr20,fr208,fr271,fr117,fr173,fr12,fr287,fr41,fr299,fr292,fr293,fr297],[2,6326856,45590738,940744,7916256,29027360,12018128,37406184,(-4648893),706358,351486,2251214,5386224,4139044,249286,20372060]⟩,⟨[fr317,fr1,fr32,fr2,fr3,fr20,fr271,fr117,fr173,fr12,fr287,fr41,fr303,fr45,fr186,fr322],[2,6326856,4208004,34812906,940744,7916256,(-5423396),2523136,3339235,706358,351486,2251214,249286,38152124,31952512,2930536]⟩,⟨[fr317,fr1,fr2,fr14,fr3,fr20,fr86,fr271,fr173,fr12,fr287,fr41,fr302,fr45,fr186,fr188],[8,25307424,164299656,25901588,3762976,31665024,21377208,(-37428460),15186657,2825432,1405944,9004856,11526872,144192488,95243156,1994288]⟩,⟨[fr317,fr1,fr17,fr18,fr3,fr20,fr208,fr286,fr271,fr117,fr173,fr12,fr287,fr41,fr304,fr305],[2,6326856,20936574,2679130,940744,7916256,35845534,20229000,52333068,37120064,(-7141753),706358,351486,2251214,10846792,498572]⟩,⟨[fr317,fr1,fr15,fr17,fr2,fr18,fr3,fr224,fr20,fr225,fr286,fr271,fr171,fr117,fr211,fr306],[6,18980568,2119074,25509332,3896066,47008208,2822232,1495716,16995126,4502428,6723308,17163212,35501248,47542976,9459531,1054458]⟩,⟨[fr317,fr1,fr15,fr17,fr2,fr18,fr3,fr224,fr20,fr225,fr286,fr271,fr171,fr117,fr248,fr213],[6,18980568,2119074,25509332,3896066,47008208,2822232,1495716,16995126,4502428,6723308,17163212,35501248,47542976,1054458,9459531]⟩,⟨[fr317,fr15,fr17,fr2,fr14,fr62,fr4,fr5,fr6,fr225,fr286,fr271,fr171,fr307,fr149,fr308],[12,4238148,44016233,95628339,20788233,20227932,25872396,2991432,33990252,31665024,9435617,(-24146406),15960954,(-43776848),(-37961136),2108916]⟩,⟨[fr317,fr15,fr17,fr2,fr14,fr62,fr4,fr5,fr6,fr225,fr286,fr271,fr171,fr150,fr151,fr308],[12,4238148,44016233,95628339,20788233,20227932,25872396,2991432,33990252,31665024,9435617,(-24146406),15960954,(-31123136),12653712,2108916]⟩,⟨[fr317,fr15,fr17,fr2,fr62,fr4,fr5,fr6,fr7,fr225,fr286,fr271,fr171,fr309,fr152,fr308],[21,7416759,82225466,162152535,35398881,45276693,5235006,59482941,124729398,96990258,21709388,(-31862094),17537553,10177496,66431988,3690603]⟩]
private theorem frk11:FQ.allOk 15 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr77,fr15,fr16,fr32,fr2,fr18,fr37,fr62,fr4,fr5,fr6,fr28,fr78,fr79,fr80,fr81,fr82],[15,5208480,396390,203096430,97286967,307889,31076203,32083341,51605991,3695145,50892090,39682205,44975760,147453156,2509620,29135790,70758408]⟩,⟨[fr77,fr15,fr16,fr32,fr2,fr18,fr37,fr62,fr4,fr5,fr6,fr28,fr78,fr79,fr87,fr80,fr82],[30,10416960,792780,406192860,217882566,47233042,97115354,75820998,114866298,7390290,101784180,79364410,89951520,248289048,14567895,5019240,176479764]⟩,⟨[fr83,fr1,fr32,fr2,fr62,fr4,fr5,fr6,fr7,fr84,fr86,fr94,fr12,fr95,fr99,fr97,fr100],[3,8995152,40619286,10022939,1699441,5603971,739029,10178418,2934449,26743772,39364388,(-1501480),1041696,79278,14706647,501924,14706647]⟩,⟨[fr83,fr1,fr32,fr2,fr62,fr4,fr5,fr6,fr7,fr84,fr86,fr94,fr104,fr102,fr13,fr103,fr100],[3,8995152,40619286,10022939,1699441,5603971,739029,10178418,2934449,26743772,39364388,(-1501480),14706647,1041696,79278,501924,14706647]⟩,⟨[fr83,fr1,fr32,fr89,fr3,fr5,fr20,fr84,fr86,fr94,fr114,fr102,fr106,fr107,fr100,fr115,fr116],[2,5996768,76573832,30471446,2603020,492686,6785612,2301658,117759580,2734994,32683595,694464,52852,334616,32683595,49494308,11207942]⟩,⟨[fr83,fr32,fr2,fr62,fr4,fr5,fr6,fr7,fr84,fr85,fr94,fr139,fr140,fr141,fr142,fr100,fr143],[3,40619286,10022939,1699441,5603971,739029,10178418,2934449,26743772,8995152,(-1501480),1041696,79278,4055328,501924,14706647,11076053]⟩,⟨[fr83,fr32,fr2,fr62,fr4,fr5,fr6,fr20,fr8,fr94,fr146,fr140,fr141,fr142,fr147,fr148,fr149],[6,49155756,46789650,3398882,11207942,1478058,12588921,7767915,32082816,(-3002960),26743772,158556,8110656,1003848,2083392,5177796,(-17990304)]⟩,⟨[fr83,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr94,fr140,fr142,fr147,fr148,fr150,fr151,fr45,fr128],[3,11722380,3903555,975,739029,10178418,16809963,40619286,(-12707472),79278,501924,1041696,2588898,(-1056944),2998384,49155756,16808988]⟩,⟨[fr83,fr32,fr18,fr62,fr4,fr5,fr38,fr20,fr8,fr129,fr140,fr142,fr147,fr148,fr150,fr151,fr130],[3,35195156,21234556,2450181,6354711,739029,1971643,10178418,3452487,11243842,79278,501924,1041696,2588898,(-1056944),2998384,35983746]⟩,⟨[fr83,fr32,fr2,fr62,fr4,fr5,fr6,fr94,fr140,fr142,fr147,fr148,fr150,fr151,fr74,fr75,fr134],[3,11205992,39436233,1699441,5603971,739029,10178418,(-1501480),79278,501924,1041696,2588898,(-1056944),2998384,26743772,23809323,29413294]⟩,⟨[fr83,fr32,fr2,fr62,fr4,fr5,fr6,fr20,fr8,fr85,fr94,fr146,fr140,fr142,fr147,fr148,fr152],[6,49155756,46789650,3398882,11207942,1478058,12588921,7767915,32082816,9879648,(-3002960),26743772,158556,1003848,2083392,5177796,8110656]⟩,⟨[fr77,fr1,fr16,fr32,fr18,fr62,fr5,fr6,fr20,fr28,fr79,fr158,fr159,fr160,fr161,fr12,fr162],[8,23987072,211408,70819332,31899022,64585448,1970744,14891257,12251191,12996382,49091092,37498764,17169378,(-50495146),10276434,2777856,1338464]⟩,⟨[fr77,fr1,fr15,fr16,fr32,fr18,fr37,fr62,fr4,fr5,fr6,fr28,fr79,fr160,fr163,fr164,fr165],[6,17990304,2083392,158556,153866094,67548626,62999584,29689704,37498764,1478058,20356836,15872882,118820532,(-78872466),12394671,1003848,72627522]⟩,⟨[fr77,fr1,fr15,fr16,fr32,fr2,fr62,fr4,fr5,fr6,fr7,fr28,fr79,fr160,fr163,fr164,fr166],[7,20988688,2430624,184982,70720268,65274105,12879953,21990523,1724401,23749642,24676229,26743772,8075744,(-26743772),3581432,1171156,24058066]⟩,⟨[fr77,fr1,fr32,fr2,fr18,fr62,fr5,fr6,fr20,fr28,fr79,fr158,fr160,fr167,fr12,fr95,fr103],[5,14991920,48554427,17169378,4913683,31781216,1231715,12526294,4437736,10268911,26389588,19144383,(-29413294),4276599,1736160,132130,836540]⟩,⟨[fr77,fr1,fr15,fr32,fr2,fr18,fr62,fr5,fr6,fr20,fr28,fr79,fr158,fr160,fr168,fr13,fr169],[5,14991920,1736160,48554427,17169378,4913683,31781216,1231715,12526294,4437736,10268911,26389588,19144383,(-29413294),4276599,132130,836540]⟩,⟨[fr77,fr1,fr16,fr32,fr89,fr3,fr27,fr84,fr28,fr170,fr160,fr171,fr172,fr173,fr12,fr174,fr30],[162,485738208,4281012,1196633642,412866190,210844620,9372312,204844668,258502078,834759220,2407824164,444602122,2527570248,(-495674361),56251584,27103896,30535254]⟩,⟨[fr77,fr1,fr16,fr3,fr20,fr170,fr160,fr172,fr173,fr12,fr174,fr41,fr179,fr180,fr45,fr181,fr182],[12,35980608,317112,15618120,47618646,49098676,185927776,253309648,(-42379453),4166784,2007696,6904974,1478058,113378468,196638624,59557804,23851168]⟩,⟨[fr77,fr1,fr16,fr32,fr3,fr20,fr160,fr172,fr173,fr12,fr174,fr41,fr183,fr184,fr179,fr45,fr185],[6,17990304,158556,18909037,7809060,23809323,15042500,69009400,(-13745001),2083392,1003848,3452487,11318479,36824007,739029,61495305,40490276]⟩,⟨[fr77,fr1,fr16,fr32,fr3,fr20,fr160,fr172,fr173,fr12,fr174,fr41,fr184,fr179,fr45,fr186,fr187],[164,491734976,4333864,2158013296,213447640,650788162,697668916,2459271432,(-126163311),56946048,27438512,94367978,31253836,66641508,2656140692,2855788812,92882764]⟩,⟨[fr77,fr1,fr16,fr32,fr2,fr37,fr3,fr20,fr160,fr172,fr12,fr174,fr41,fr184,fr45,fr186,fr188],[2,5996768,52852,12850944,20667164,11493586,2603020,7936441,(-4379296),4216208,694464,334616,1150829,7114290,25658814,8472948,492686]⟩,⟨[fr77,fr1,fr16,fr32,fr2,fr3,fr6,fr160,fr171,fr172,fr173,fr12,fr174,fr179,fr74,fr189,fr75],[6,17990304,158556,81238572,25505528,7809060,20356836,15042500,48142486,69009400,(-13745001),2083392,1003848,739029,(-94250632),7652210,47618646]⟩,⟨[fr77,fr1,fr16,fr32,fr2,fr3,fr20,fr160,fr172,fr173,fr12,fr174,fr41,fr204,fr45,fr186,fr185],[8,23987072,211408,147732976,137612232,10412080,31745764,(-21892044),8115112,13134865,2777856,1338464,4603316,985372,150799856,125846132,12038324]⟩,⟨[fr77,fr1,fr16,fr32,fr2,fr37,fr3,fr20,fr79,fr160,fr173,fr12,fr174,fr41,fr45,fr186,fr188],[8,23987072,211408,108318096,139582976,31745764,10412080,31745764,11592328,(-31745764),10671435,2777856,1338464,4603316,131092416,76577532,1970744]⟩,⟨[fr77,fr1,fr16,fr18,fr89,fr3,fr20,fr208,fr170,fr160,fr172,fr173,fr12,fr174,fr41,fr209,fr210],[6,17990304,158556,8625822,36025604,7809060,23809323,70919530,60197716,155145372,108424280,(-21135291),2083392,1003848,3452487,32838066,1478058]⟩,⟨[fr77,fr1,fr15,fr16,fr32,fr18,fr3,fr6,fr27,fr20,fr28,fr170,fr160,fr171,fr172,fr211,fr212],[6,17990304,2083392,158556,69035566,17436018,7809060,10024968,1478058,10331868,8984970,10724948,24667932,26692590,45360472,9310827,1003848]⟩,⟨[fr77,fr1,fr15,fr16,fr32,fr18,fr3,fr6,fr27,fr20,fr28,fr170,fr160,fr171,fr172,fr93,fr213],[6,17990304,2083392,158556,69035566,17436018,7809060,10024968,1478058,10331868,8984970,10724948,24667932,26692590,45360472,1003848,9310827]⟩,⟨[fr77,fr15,fr16,fr32,fr2,fr62,fr5,fr6,fr20,fr28,fr170,fr158,fr160,fr171,fr214,fr215,fr216],[14,4861248,369964,149952892,94006694,41089496,3448802,38021833,9477451,30718424,9948458,29655318,(-30528368),20018008,(-52004344),(-41977376),2342312]⟩,⟨[fr77,fr15,fr16,fr32,fr2,fr62,fr5,fr6,fr20,fr28,fr170,fr158,fr160,fr171,fr217,fr218,fr216],[42,14583744,1109892,449858676,282020082,123268488,10346406,114065499,28432353,92155272,29845374,88965954,(-91585104),60054024,(-114035656),41977376,7026936]⟩,⟨[fr77,fr15,fr16,fr32,fr2,fr62,fr5,fr6,fr20,fr28,fr170,fr158,fr160,fr171,fr219,fr152,fr216],[14,4861248,369964,149952892,94006694,41089496,3448802,38021833,9477451,30718424,9948458,29655318,(-30528368),20018008,10026968,41977376,2342312]⟩,⟨[fr239,fr1,fr17,fr2,fr14,fr62,fr4,fr5,fr7,fr20,fr225,fr86,fr94,fr12,fr99,fr249,fr250],[20,61947100,165335740,139571376,94704696,59801468,76019328,4961600,41918404,64666560,25975348,104495088,71622156,8405620,30170011,3441440,30170011]⟩,⟨[fr239,fr1,fr17,fr2,fr14,fr62,fr4,fr5,fr7,fr20,fr225,fr86,fr94,fr104,fr102,fr16,fr250],[20,61947100,165335740,139571376,94704696,59801468,76019328,4961600,41918404,64666560,25975348,104495088,71622156,30170011,8405620,3441440,30170011]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr239,fr1,fr17,fr2,fr14,fr62,fr4,fr5,fr7,fr20,fr225,fr86,fr94,fr114,fr102,fr254,fr250],[20,61947100,165335740,139571376,94704696,59801468,76019328,4961600,41918404,64666560,25975348,104495088,71622156,30170011,8405620,3441440,30170011]⟩,⟨[fr239,fr17,fr2,fr14,fr62,fr4,fr5,fr6,fr225,fr257,fr85,fr208,fr94,fr139,fr141,fr260,fr250],[9,67461650,64277923,30416344,24176346,31474383,2232720,29099952,15686732,13671573,27876195,6939433,26761341,3782529,58493097,1548648,11525769]⟩,⟨[fr239,fr1,fr17,fr2,fr3,fr20,fr296,fr271,fr117,fr173,fr12,fr287,fr41,fr293,fr297,fr45,fr298],[4,12389420,128932876,49443580,3243572,16534076,36360388,41321988,110016976,(-8982425),1681124,688288,3600764,496160,95865728,66010532,36360388]⟩,⟨[fr317,fr1,fr17,fr2,fr18,fr14,fr3,fr5,fr6,fr225,fr86,fr94,fr129,fr12,fr99,fr249,fr250],[10,31634280,28817180,59628118,16461196,32681972,4703720,2492860,28325210,26387520,51289344,(-43120660),38976424,3531790,14767373,1757430,14767373]⟩,⟨[fr317,fr1,fr17,fr2,fr18,fr14,fr3,fr5,fr6,fr225,fr86,fr94,fr129,fr104,fr102,fr16,fr250],[10,31634280,28817180,59628118,16461196,32681972,4703720,2492860,28325210,26387520,51289344,(-43120660),38976424,14767373,3531790,1757430,14767373]⟩,⟨[fr317,fr1,fr17,fr2,fr18,fr14,fr3,fr5,fr6,fr225,fr86,fr94,fr129,fr114,fr102,fr254,fr250],[10,31634280,28817180,59628118,16461196,32681972,4703720,2492860,28325210,26387520,51289344,(-43120660),38976424,14767373,3531790,1757430,14767373]⟩,⟨[fr317,fr17,fr2,fr14,fr256,fr62,fr4,fr5,fr20,fr225,fr85,fr129,fr146,fr139,fr141,fr260,fr250],[15,43225770,111188355,62657570,2574778,20135359,27190939,3739290,42487815,11256070,47451420,21227275,21909552,5297685,95004240,2636145,18478410]⟩]
private theorem frk13:FQ.allOk 16 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr77,fr1,fr32,fr2,fr37,fr62,fr4,fr5,fr7,fr20,fr28,fr79,fr94,fr12,fr95,fr96,fr97,fr98],[10,29983840,135397620,72627522,48116132,25273666,38288766,2463430,20623078,33928060,10710456,52779176,34212792,3472320,264260,14706647,1673080,14706647]⟩,⟨[fr77,fr1,fr32,fr2,fr37,fr62,fr4,fr5,fr7,fr20,fr28,fr79,fr94,fr101,fr102,fr13,fr103,fr98],[10,29983840,135397620,72627522,48116132,25273666,38288766,2463430,20623078,33928060,10710456,52779176,34212792,14706647,3472320,264260,1673080,14706647]⟩,⟨[fr77,fr1,fr32,fr2,fr37,fr62,fr4,fr5,fr7,fr20,fr28,fr79,fr94,fr105,fr102,fr106,fr107,fr98],[10,29983840,135397620,72627522,48116132,25273666,38288766,2463430,20623078,33928060,10710456,52779176,34212792,14706647,3472320,264260,1673080,14706647]⟩,⟨[fr77,fr32,fr2,fr37,fr62,fr4,fr5,fr6,fr7,fr28,fr8,fr78,fr129,fr135,fr136,fr137,fr138,fr98],[3,35409952,19704523,7141772,2450181,6354711,739029,10178418,3541823,7380604,5209334,8995152,4090052,1041696,79278,18577704,501924,3630594]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointF64_0_63:Rules53 .f 64 ⟨18749382,17447872,-16386552,4236474,9303938,-13539812,-1367497,0,2998384,50,246343,3392806,-6487400,0,347232,26426,167308⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 0 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.pos um ut ez erz az t0 y0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.pay.floor av ez ezr erz hz.hw t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi ez ezr erz az hz.hw t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 ut ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.pay.pole.1 re ut ue erz t0 y0 d1x2 d1x3
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases step53 p (219) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 7 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit ut ez t0 y0 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit ut t0 y0 d0x0 d1x0 d1x3 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 0 h.q.he.1 h.q.hv.2 t0 d1x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases step53 k (17) with d4x0|d4x0
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 9 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit h.pay.pole.1 re ut ezr erz t0 y0 d1x3 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.limit ut erz y0 d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.limit ut ez erz y0 d1x0 d1x3 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un ue ezr t0 y0 d0x0 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr erz t0 y0 d1x3
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 h.q.hv.1 ez kwz tf d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz y0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk y0 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos h.pay.pole.1 kz y0 d0x0 d1x0 d2x0 d2x5 ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos un ut uv cm hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos un ut uv cm hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·rcases step53 k (9) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 1 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hk wax0 d0x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pos ut uv hg hk wax0 wax1 wax2 wax3 d0x0 d1x0 d2x0
     ·rcases step53 k (12) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos um ut hk g0x0 wax1 wax2 wax3 d1x0 d3x0
       ·have vr:=hv d3x0
        exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 1 h.q.hi ie hk d1x0 d2x0 d3x0 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un uv hk g0x0 wax1 wax2 wax3 d1x0 d2x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 18 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 19 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos re ut ue hs g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 20 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 un av ue cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ue hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ζ h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos re ut ue hs xmu y d1x0 d1x1 d2x0 d2x1 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 10 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ue cm hk rv xmu y d1x0 d1x1 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (28) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (53) with d3x0|d3x0
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 17 ζ h.q.hc h.q.hX h.bi ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 18 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d2x0 d4x0
       ·rcases step53 p (194) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 19 ζ h.q.hc h.q.hX h.q.he.2 h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 20 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi ut high.eq g0x0 wax1 wax2 d0x0 d0x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·rcases step53 p (194) with d3x0|d3x0
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk5 0 h.q.he.2 high.eq g0x0 wax0 d0x2 d0x3 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi ut hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 24 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 24 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 27 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem pointF64_1_63:Rules53 .f 64 ⟨18381468,17570575,-16502633,4020825,9615110,8266737,-1348072,0,3097355,50,248080,3233328,-6843250,0,420281,0,172072⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.pay.pos h.pay.pole.1 uk ezr kz t0 l0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.pay.pos um ut erz az t0 y0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor av ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi av ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.limit h.pay.pole.1 un uv ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.limit ut erz hz.hw t0 y0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.limit h.pay.pole.1 un ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi ut erz az t0 y0 d1x0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (17) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.limit ut t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.limit ut y0 d0x0 d1x0 d1x3 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.pay.pole.1 t0 y0 d0x0 d1x3 d2x0 d2x1 d2x5 vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.limit h.pay.pole.1 un uv ezr erz t0 y0 d1x3
  ·have tf:4*(k-r+w)≤ -64:=by omega
   exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut uv kz kwz tf y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 21 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg ie z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 15 ζ h.q.hL h.q.hi h.b0 h.so h.pay.pos um ut uv cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 22 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 15 ζ h.q.hL h.q.hi h.b0 h.so h.pay.pos um ut uv cm hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 16 ζ h.q.hL h.q.hi h.b0 h.so h.pay.pos um ut uv cm hg ie gr z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 30 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 23 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 31 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 24 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 25 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 17 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.pay.pos h.pay.pole.1 ur ue ie hk g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 1 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av ur cm ie hk lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 26 ζ h.b0 h.bi h.so h.pay.pos um ut uv cm ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 27 ζ h.q.hi h.q.hr h.q.hs h.bi h.pay.pos h.pay.pole.1 ur ue ie hk g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 28 ζ h.q.hi h.q.hr h.q.hs h.bi h.pay.pos h.pay.pole.1 ur ue ie hk y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 29 ζ h.q.hi h.q.hs h.bi h.so h.pay.pos h.pay.pole.1 ut ue cm ie hk y d0x0 d1x0 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 30 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 31 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (35) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 18 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax1 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.pay.pos ut av hg la high.eq wax0 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ζ h.q.hc h.bi h.pay.pole.1 un av high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d0x3 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi ut ay high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases step53 p (184) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 7 ζ h.q.hc h.bi ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 10 ζ h.q.hc h.q.hi h.q.ha h.bi ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 11 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 11 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 12 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 13 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 14 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 15 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 16 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.pay.pos h.pay.pole.1 av ie lm la high.eq g0x0 g0x1 y
theorem pointF64_2_63:Rules53 .f 64 ⟨18126111,17655739,-16583202,4312066,9390168,-13701634,-1473912,0,3163428,16583352,249286,2832521,-6684964,0,353179,0,175743⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 2 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kz t0 l0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.pay.pos um ut ez erz az t0 y0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.pay.floor av ez ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi av ez ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 ut ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 27 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.pay.pole.1 re ut ue erz t0 y0 d1x2 d1x3
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases step53 p (219) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 28 ζ h.q.hc h.q.hL h.bi h.limit ut ez t0 y0 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit ut t0 y0 d0x0 d1x0 d1x3 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 0 h.q.he.1 h.q.hv.2 t0 d1x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases step53 k (17) with d4x0|d4x0
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 30 ζ h.q.hc h.q.hL h.bi h.limit h.pay.pole.1 re ut ezr erz t0 y0 d1x3 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 31 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.limit ut erz y0 d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.limit ut ez erz y0 d1x0 d1x3 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.limit h.pay.pole.1 un ue ezr t0 y0 d0x0 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr erz t0 y0 d1x3
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 h.q.hv.1 ez kwz tf d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz y0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 y0 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.pay.pos um uk y0 d0x0 d1x0 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos h.pay.pole.1 tf y0 d2x0 d2x3 d2x5 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk6 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos h.pay.pole.1 kz tf y0 d2x0 d2x5 ve d3x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 17 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 3 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 18 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 3 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 4 ζ h.q.hL h.q.hi h.b0 h.so h.pay.pos ut uv cm hg ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.pay.pos h.pay.pole.1 av hg hk hs hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 19 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 20 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 21 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.pay.pos um ut hg hk wax0 wax1 wax3 d0x0 d1x0
     ·rcases step53 k (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 5 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos um ut ie hk g0x0 wax1 wax3 d1x0 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos ut hk g0x0 wax1 wax3 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos um av hk g0x0 wax1 wax3 d1x0 d2x0 d3x0 d4x2
       ·have vr:=hv d3x0
        exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 7 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ie hk g0x0 wax1 wax3 d1x0 d3x0 d3x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.pay.pos h.pay.pole.1 ur hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 6 ζ h.q.he.1 h.q.hi h.q.ha h.q.hs h.b0 h.so h.pay.pos ut av cm hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 23 ζ h.q.hi h.bi h.pay.pos h.pay.pole.1 ut uv cm ie hk hs lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 24 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.pay.pos h.pay.pole.1 ur hk rv g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 25 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.pay.pos h.pay.pole.1 ur hk rv y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 26 ζ h.q.he.1 h.q.hi h.so h.pay.pos h.pay.pole.1 ut uk cm hk hs rv y d0x0 d1x0 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 27 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 28 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (35) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 9 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 30 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 31 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 0 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.pay.pos ut av hg la high.eq wax0 wax2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut av ie high.eq g0x0 wax0 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (194) with d4x0|d4x0
        ·rcases step53 k (53) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 3 ζ h.q.hc h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 4 ζ h.q.hc h.q.he.2 h.q.ha h.bi ut g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 5 ζ h.q.hc h.q.ha h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 6 ζ h.q.hc h.q.hi h.bi ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk4 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·rcases step53 p (194) with d3x0|d3x0
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk5 0 h.q.he.2 high.eq g0x0 wax0 d0x2 d0x3 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 8 ζ h.q.hc h.q.hi h.q.ha h.bi ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 12 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 13 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 14 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
