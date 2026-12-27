import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsStableF6463
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100000360 (.sub (.v 0) (.v 1))) (.mul 350 (.v 1))) (.mul (-93793538) (.v 2))) (.mul 35526298 (.v 3))) (.mul 42053771 (.sub (.v 4) (.v 5)))) (.mul (-25297564) (.v 6))) (.mul (-15340958) (.sub (.v 7) (.v 5)))) (.mul 12954346 (.v 8))) (.mul 150000500 (.v 9))) (.mul 1609579 (.v 10))) (.mul 719683 (.v 11))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr7:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr10:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr11:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr12:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr13:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr15:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr16:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr18:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr19:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr20:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr21:FQ.R:=.le (.v 3) (.sub (.v 12) (.mul 2 (.v 7)))
private noncomputable def fr22:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr23:FQ.R:=.eq (.v 12) (.k 1)
private noncomputable def fr24:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr25:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr26:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr27:FQ.R:=.le (.add (.sub (.v 12) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr28:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 12))
private noncomputable def fr29:FQ.R:=.le (.neg (.k 64)) (.v 10)
private noncomputable def fr30:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr31:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr32:FQ.R:=.le (.k 64) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr33:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 11)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr35:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr36:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr37:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 64))
private noncomputable def fr38:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def fr39:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr40:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr42:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 11)
private noncomputable def fr43:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 2)))
private noncomputable def fr44:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr45:FQ.R:=.le (.mul 64 (.add (.neg (.k 2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr46:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100000360 (.sub (.v 0) (.v 1))) (.mul 350 (.v 1))) (.mul (-93793538) (.v 2))) (.mul 35526298 (.v 3))) (.mul 42053771 (.sub (.v 4) (.v 5)))) (.mul (-25297564) (.v 6))) (.mul (-15340958) (.sub (.v 7) (.v 5)))) (.mul 12954346 (.v 8))) (.mul 50 (.v 6))) (.mul 150000500 (.v 9))) (.mul (-28028758) (.v 13))) (.mul 1609579 (.v 10))) (.mul 719683 (.v 11))) (.k 0)
private noncomputable def fr47:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr48:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 14))
private noncomputable def fr49:FQ.R:=.le (.sub (.v 12) (.v 14)) (.v 12)
private noncomputable def fr50:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 8)
private noncomputable def fr51:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr52:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 11)
private noncomputable def fr53:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def fr54:FQ.R:=.le (.add (.v 12) (.mul 2 (.v 13))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr55:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100000360 (.sub (.v 0) (.v 1))) (.mul 350 (.v 1))) (.mul (-93793538) (.v 2))) (.mul 35526298 (.v 3))) (.mul 42053771 (.sub (.v 4) (.v 5)))) (.mul (-25297564) (.v 6))) (.mul (-15340958) (.sub (.v 7) (.v 5)))) (.mul 12954346 (.v 8))) (.mul 50 (.v 6))) (.mul 150000500 (.v 9))) (.mul (-28028758) (.v 12))) (.mul 1609579 (.v 10))) (.mul 719683 (.v 11))) (.k 0)
private noncomputable def fr56:FQ.R:=.le (.sub (.v 12) (.k 64)) (.v 8)
private noncomputable def fr57:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def fr58:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr59:FQ.R:=.le (.sub (.add (.mul 2 (.v 12)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr61:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr62:FQ.R:=.le (.v 12) (.v 4)
private noncomputable def fr63:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr64:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr65:FQ.R:=.le (.mul (-15) (.k 64)) (.v 11)
private noncomputable def fr66:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr67:FQ.R:=.le (.v 14) (.k 64)
private noncomputable def fr68:FQ.R:=.le (.mul (-10) (.k 64)) (.v 11)
private noncomputable def fr69:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 12) (.mul 2 (.v 13))) (.v 7)) (.v 4))) (.v 14)
private noncomputable def fr70:FQ.R:=.le (.v 13) (.k 64)
private noncomputable def fr71:FQ.R:=.le (.sub (.mul 4 (.v 12)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 13)
private noncomputable def fr72:FQ.R:=.le (.v 14) (.mul 2 (.k 64))
private noncomputable def fr73:FQ.R:=.le (.mul 2 (.k 64)) (.v 10)
private noncomputable def fr74:FQ.R:=.le (.mul (-2) (.k 64)) (.v 11)
private noncomputable def fr75:FQ.R:=.le (.v 13) (.mul 2 (.k 64))
private noncomputable def fr76:FQ.R:=.le (.v 14) (.mul 3 (.k 64))
private noncomputable def fr77:FQ.R:=.le (.mul 6 (.k 64)) (.v 11)
private noncomputable def fr78:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr79:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr80:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 5))
private noncomputable def fr81:FQ.R:=.le (.v 7) (.mul 3 (.k 64))
private noncomputable def fr82:FQ.R:=.le (.sub (.mul 4 (.v 6)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 7)
private noncomputable def fr83:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def fr84:FQ.R:=.le (.v 13) (.mul 3 (.k 64))
private noncomputable def fr85:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def fr86:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def fr87:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def fr88:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr89:FQ.R:=.eq (.v 2) (.sub (.v 3) (.v 5))
private noncomputable def fr90:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr91:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def fr92:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr93:FQ.R:=.eq (.v 12) (.k 64)
private noncomputable def fr94:FQ.R:=.le (.mul 4 (.k 64)) (.v 10)
private noncomputable def fr95:FQ.R:=.le (.mul 30 (.k 64)) (.v 11)
private noncomputable def fr96:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr97:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 10)
private noncomputable def fr98:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr99:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 5 (.v 14))) (.v 11)
private noncomputable def fr100:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 10)
private noncomputable def fr101:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def fr102:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 5 (.v 13))) (.v 11)
private noncomputable def fr103:FQ.R:=.le (.v 13) (.sub (.mul 4 (.v 12)) (.k 64))
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr105:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr106:FQ.R:=.le (.mul 4 (.v 12)) (.v 10)
private noncomputable def fr107:FQ.R:=.le (.mul 4 (.v 12)) (.v 13)
private noncomputable def fr108:FQ.R:=.eq (.v 8) (.v 12)
private noncomputable def fr109:FQ.R:=.eq (.v 12) (.mul 3 (.k 64))
private noncomputable def fr110:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 8))
private noncomputable def fr111:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr112:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr113:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr114:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr115:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr116:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr117:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 12)) (.v 0))
private noncomputable def fr118:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr119:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 12)) (.v 4))
private noncomputable def fr120:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr121:FQ.R:=.le (.mul 0 (.k 64)) (.v 11)
private noncomputable def fr122:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr123:FQ.R:=.le (.mul (-13) (.k 64)) (.v 11)
private noncomputable def fr124:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr125:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr126:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr127:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr128:FQ.R:=.le (.mul (-3) (.k 64)) (.v 11)
private noncomputable def fr129:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr130:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 12)
private noncomputable def fr131:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 12) (.v 0))) (.v 6))
private noncomputable def fr132:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr133:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def fr134:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr135:FQ.R:=.le (.mul (-12) (.k 64)) (.v 11)
private noncomputable def fr136:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr137:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr138:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr139:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr140:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr141:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr142:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr143:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr144:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr145:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr146:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr147:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 12))
private noncomputable def fr148:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12))
private noncomputable def fr149:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr150:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr151:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr152:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr153:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr154:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr155:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr156:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr157:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 7)))
private noncomputable def fr158:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr159:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr160:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr161:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr162:FQ.R:=.le (.sub (.v 5) (.v 7)) (.mul 2 (.k 0))
private noncomputable def fr163:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr164:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr165:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr166:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr167:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def fr168:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)) (.k 0)
private noncomputable def fr169:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr170:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fr171:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr172:FQ.R:=.le (.mul (-9) (.k 64)) (.v 11)
private noncomputable def fr173:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr174:FQ.R:=.eq (.v 13) (.mul 2 (.k 64))
private noncomputable def fr175:FQ.R:=.eq (.v 8) (.v 13)
private noncomputable def fr176:FQ.R:=.le (.mul (-6) (.k 64)) (.v 11)
private noncomputable def fr177:FQ.R:=.eq (.v 13) (.mul 3 (.k 64))
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 8))
private noncomputable def fr179:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def fr180:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313513874 (.sub (.v 0) (.v 1))) (.mul 156757107 (.v 1))) (.mul (-245700146) (.v 2))) (.mul 54133908 (.v 3))) (.mul 68716764 (.sub (.v 4) (.v 5)))) (.mul (-122850073) (.v 6))) (.mul (-22681936) (.sub (.v 7) (.v 5)))) (.mul 20827349 (.v 8))) (.mul 150000500 (.v 9))) (.mul 3119778 (.v 10))) (.mul 1157072 (.v 11))) (.k 0)
private noncomputable def fr181:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr183:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr184:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr185:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313513874 (.sub (.v 0) (.v 1))) (.mul 156757107 (.v 1))) (.mul (-245700146) (.v 2))) (.mul 54133908 (.v 3))) (.mul 68716764 (.sub (.v 4) (.v 5)))) (.mul (-122850073) (.v 6))) (.mul (-22681936) (.sub (.v 7) (.v 5)))) (.mul 20827349 (.v 8))) (.mul 81661753 (.v 6))) (.mul 150000500 (.v 9))) (.mul (-47191225) (.v 13))) (.mul 3119778 (.v 10))) (.mul 1157072 (.v 11))) (.k 0)
private noncomputable def fr186:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr187:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313513874 (.sub (.v 0) (.v 1))) (.mul 156757107 (.v 1))) (.mul (-245700146) (.v 2))) (.mul 54133908 (.v 3))) (.mul 68716764 (.sub (.v 4) (.v 5)))) (.mul (-122850073) (.v 6))) (.mul (-22681936) (.sub (.v 7) (.v 5)))) (.mul 20827349 (.v 8))) (.mul 81661753 (.v 6))) (.mul 150000500 (.v 9))) (.mul (-47191225) (.v 12))) (.mul 3119778 (.v 10))) (.mul 1157072 (.v 11))) (.k 0)
private noncomputable def fr188:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 15))
private noncomputable def fr189:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr190:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr191:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr192:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr193:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr194:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr195:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr196:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr197:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr198:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr199:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr200:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr201:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr202:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr203:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr204:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr205:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr206:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr207:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr208:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr209:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr210:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 921810308 (.sub (.v 0) (.v 1))) (.mul 360905324 (.v 1))) (.mul (-526093084) (.v 2))) (.mul 201980718 (.v 3))) (.mul 233167213 (.sub (.v 4) (.v 5)))) (.mul (-435147331) (.v 6))) (.mul (-78871641) (.sub (.v 7) (.v 5)))) (.mul 65472412 (.v 8))) (.mul 150000500 (.v 9))) (.mul 11187493 (.v 10))) (.mul 2920647 (.v 12))) (.mul 3718483 (.v 11))) (.k 0)
private noncomputable def fr211:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fr212:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr213:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def fr214:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 921810308 (.sub (.v 0) (.v 1))) (.mul 360905324 (.v 1))) (.mul (-526093084) (.v 2))) (.mul 201980718 (.v 3))) (.mul 233167213 (.sub (.v 4) (.v 5)))) (.mul (-435147331) (.v 6))) (.mul (-78871641) (.sub (.v 7) (.v 5)))) (.mul 65472412 (.v 8))) (.mul 150000500 (.v 9))) (.mul 11187493 (.v 10))) (.mul 2920647 (.v 14))) (.mul 3718483 (.v 11))) (.k 0)
private noncomputable def fr215:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr216:FQ.R:=.le (.v 12) (.add (.k 1) (.sub (.v 12) (.v 13)))
private noncomputable def fr217:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul 2 (.k 0))
private noncomputable def fr218:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def fr219:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr220:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr221:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr222:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr223:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr224:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr225:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr226:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 921810308 (.sub (.v 0) (.v 1))) (.mul 360905324 (.v 1))) (.mul (-526093084) (.v 2))) (.mul 201980718 (.v 3))) (.mul 233167213 (.sub (.v 4) (.v 5)))) (.mul (-435147331) (.v 6))) (.mul (-78871641) (.sub (.v 7) (.v 5)))) (.mul 65472412 (.v 8))) (.mul 150000500 (.v 9))) (.mul 11187493 (.v 10))) (.mul 2920647 (.v 13))) (.mul 3718483 (.v 11))) (.k 0)
private noncomputable def fr227:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fr228:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 921810308 (.sub (.v 0) (.v 1))) (.mul 360905324 (.v 1))) (.mul (-526093084) (.v 2))) (.mul 201980718 (.v 3))) (.mul 233167213 (.sub (.v 4) (.v 5)))) (.mul (-435147331) (.v 6))) (.mul (-78871641) (.sub (.v 7) (.v 5)))) (.mul 65472412 (.v 8))) (.mul 50 (.v 6))) (.mul 150000500 (.v 9))) (.mul (-165066338) (.v 13))) (.mul 11187493 (.v 10))) (.mul 2920647 (.v 14))) (.mul 3718483 (.v 11))) (.k 0)
private noncomputable def fr229:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 921810308 (.sub (.v 0) (.v 1))) (.mul 360905324 (.v 1))) (.mul (-526093084) (.v 2))) (.mul 201980718 (.v 3))) (.mul 233167213 (.sub (.v 4) (.v 5)))) (.mul (-435147331) (.v 6))) (.mul (-78871641) (.sub (.v 7) (.v 5)))) (.mul 65472412 (.v 8))) (.mul 50 (.v 6))) (.mul 150000500 (.v 9))) (.mul (-165066338) (.v 12))) (.mul 11187493 (.v 10))) (.mul 2920647 (.v 13))) (.mul 3718483 (.v 11))) (.k 0)
private noncomputable def fr230:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 921810308 (.sub (.v 0) (.v 1))) (.mul 360905324 (.v 1))) (.mul (-526093084) (.v 2))) (.mul 201980718 (.v 3))) (.mul 233167213 (.sub (.v 4) (.v 5)))) (.mul (-435147331) (.v 6))) (.mul (-78871641) (.sub (.v 7) (.v 5)))) (.mul 65472412 (.v 8))) (.mul 50 (.v 6))) (.mul 150000500 (.v 9))) (.mul (-165066338) (.v 13))) (.mul 11187493 (.v 10))) (.mul 2920647 (.v 15))) (.mul 3718483 (.v 11))) (.k 0)
private noncomputable def fr231:FQ.R:=.le (.neg (.k 64)) (.v 15)
private noncomputable def fr232:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 921810308 (.sub (.v 0) (.v 1))) (.mul 360905324 (.v 1))) (.mul (-526093084) (.v 2))) (.mul 201980718 (.v 3))) (.mul 233167213 (.sub (.v 4) (.v 5)))) (.mul (-435147331) (.v 6))) (.mul (-78871641) (.sub (.v 7) (.v 5)))) (.mul 65472412 (.v 8))) (.mul 50 (.v 6))) (.mul 150000500 (.v 9))) (.mul (-165066338) (.v 12))) (.mul 11187493 (.v 10))) (.mul 2920647 (.v 14))) (.mul 3718483 (.v 11))) (.k 0)
private noncomputable def fr233:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def fr234:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr235:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr236:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def fr237:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr238:FQ.R:=.le (.mul 3 (.k 64)) (.v 13)
private noncomputable def fr239:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr240:FQ.R:=.le (.sub (.v 14) (.mul 2 (.k 64))) (.v 15)
private noncomputable def fr241:FQ.R:=.le (.sub (.v 13) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr242:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 28))
private noncomputable def fr243:FQ.R:=.le (.mul 2 (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr244:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr104,fr105],[1,1]⟩,⟨[fr206,fr193],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr192,fr193,fr194],[1,1,1]⟩,⟨[fr220,fr221,fr222],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr136,fr5,fr151,fr20,fr152],[3,2,1,1,2]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr141,fr142,fr143,fr144,fr145,fr146],[2,2,(-1),1,1,4]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr34,fr35,fr36,fr37,fr38],[4,4,4,1,4]⟩,⟨[fr34,fr86,fr87,fr88,fr89,fr90,fr91],[6,1,6,6,(-7),5,11]⟩,⟨[fr136,fr34,fr137,fr4,fr138,fr139,fr140],[5,3,3,3,4,1,6]⟩,⟨[fr136,fr17,fr153,fr154,fr155,fr156],[2,1,1,1,(-3),1]⟩,⟨[fr136,fr17,fr153,fr155,fr156,fr154],[2,1,1,(-3),1,1]⟩,⟨[fr158,fr153,fr155,fr156,fr161],[1,1,(-5),1,1]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr34,fr137,fr30,fr79,fr159,fr160,fr199,fr200],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr136,fr137,fr79,fr160,fr153,fr155,fr156,fr207],[3,1,2,(-1),1,(-5),(-1),3]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr3,fr13,fr34,fr78,fr79,fr80,fr81,fr82,fr83],[16,8,2,2,4,(-2),1,1,6]⟩,⟨[fr3,fr13,fr2,fr34,fr78,fr112,fr113,fr114,fr115],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr13,fr2,fr34,fr78,fr112,fr113,fr114,fr116],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr13,fr2,fr34,fr78,fr112,fr114,fr125,fr126],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr34,fr157,fr158,fr159,fr160,fr161,fr162],[3,1,3,1,2,2,1]⟩,⟨[fr34,fr137,fr88,fr163,fr164,fr165,fr166,fr167],[12,8,4,4,12,8,(-3),12]⟩,⟨[fr203,fr163,fr164,fr165,fr166,fr150,fr204,fr205],[14,4,12,8,(-3),6,6,12]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[2,25908692,43939993,69306874,60624317,166088516,33911504,67822308,26712813,(-3229588),3219158,1439366,300001000]⟩,⟨[fr0,fr1,fr3,fr13,fr4,fr6,fr14,fr15,fr7,fr9,fr10,fr11,fr16],[2,25908692,1012412344,349404212,253425646,200000020,273288187,26712813,50595128,(-169318104),3219158,1439366,498265548]⟩,⟨[fr0,fr1,fr17,fr4,fr5,fr14,fr18,fr15,fr9,fr10,fr11,fr19,fr20],[2,25908692,700,2830498,200000020,273288187,50595128,26712813,30681916,3219158,1439366,101734512,187587076]⟩,⟨[fr0,fr1,fr29,fr3,fr13,fr4,fr5,fr30,fr15,fr8,fr31,fr32,fr33],[2,25908692,3219158,15336992,101733812,2830498,200000020,647766630,300001000,50595128,101734512,4808855,1439366]⟩,⟨[fr0,fr1,fr29,fr13,fr5,fr30,fr15,fr39,fr7,fr40,fr41,fr42,fr43],[4,51817384,6438316,209128620,400000040,1264194134,600002000,171041386,101190256,32427638,106851252,2878732,10387719]⟩,⟨[fr0,fr1,fr29,fr2,fr3,fr13,fr5,fr6,fr30,fr15,fr42,fr44,fr45],[2,25908692,3219158,36742002,15881248,67822308,166088516,33911504,546576374,300001000,1439366,87337130,16640423]⟩,⟨[fr180,fr1,fr17,fr5,fr6,fr18,fr30,fr15,fr8,fr181,fr9,fr10,fr11],[2,41654698,159883125,313512935,599,1198,692070458,300001000,92069057,153629891,(-108266618),6239556,2314144]⟩,⟨[fr180,fr1,fr29,fr2,fr17,fr3,fr5,fr30,fr15,fr8,fr181,fr32,fr33],[1,20827349,3119778,599,79941263,1198,156756767,346035828,150000500,46034828,76815844,3119829,1157072]⟩,⟨[fr180,fr1,fr29,fr17,fr5,fr30,fr15,fr39,fr7,fr40,fr41,fr42,fr43],[2,41654698,6239556,313513016,313513534,538713959,300001000,30781615,245700146,122850073,92069656,2314144,8902798]⟩,⟨[fr180,fr1,fr29,fr17,fr5,fr6,fr30,fr15,fr7,fr42,fr44,fr45,fr182],[12,249928188,37437336,1881078096,1389679714,491401490,3047594064,1800006000,982795792,13884864,491405084,69434483,552414342]⟩,⟨[fr180,fr1,fr29,fr17,fr5,fr30,fr15,fr7,fr58,fr42,fr44,fr183,fr184],[8,166618792,24958224,2236855044,1254054136,2031729376,1200004000,982798188,35610593,9256576,2396,614526752,982802980]⟩]
private theorem frk7:FQ.allOk 12 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr17,fr5,fr14,fr9,fr10,fr11,fr21,fr22,fr23,fr24,fr25,fr26],[1,12954346,350,100000010,150000500,(-86393554),1609579,719683,50867256,93793538,50867256,26712813,25297564,128447325]⟩,⟨[fr0,fr1,fr3,fr13,fr5,fr6,fr14,fr15,fr7,fr9,fr10,fr11,fr27,fr28],[2,25908692,15881248,17227180,166088516,33911504,273288187,26712813,50595128,171444672,3219158,1439366,174674260,87337130]⟩,⟨[fr55,fr29,fr47,fr3,fr13,fr5,fr6,fr30,fr15,fr56,fr57,fr58,fr52,fr59],[1,1609579,25297514,51609189,77579719,83044258,16955752,273288187,150000500,12954346,72262718,13514071,719683,43668565]⟩,⟨[fr55,fr29,fr3,fr13,fr5,fr6,fr30,fr15,fr56,fr61,fr62,fr63,fr64,fr65],[2,3219158,15881248,61229030,166088516,33911504,546576374,300001000,25908692,6593278,30148824,57188306,807397,1439366]⟩,⟨[fr55,fr1,fr4,fr5,fr18,fr30,fr15,fr66,fr92,fr93,fr94,fr95,fr20,fr19],[3,38863038,4246247,300000030,75892542,819864561,450001500,46021824,350,84086274,4828737,2159049,281379214,152600718]⟩,⟨[fr55,fr1,fr47,fr13,fr5,fr6,fr14,fr66,fr93,fr94,fr95,fr22,fr24,fr26],[1,12954346,25297514,33911154,83044258,16955752,150000500,(-1614794),28028758,1609579,719683,(-7940624),26712813,43668565]⟩,⟨[fr55,fr1,fr47,fr3,fr5,fr6,fr30,fr15,fr61,fr66,fr93,fr94,fr95,fr96],[2,25908692,205754466,277892638,122419951,77580069,546576374,300001000,155159438,84107542,56057516,3219158,1439366,131005695]⟩,⟨[fr55,fr1,fr29,fr47,fr3,fr13,fr5,fr6,fr30,fr15,fr93,fr127,fr128,fr129],[2,25908692,3219158,50595028,15881248,67822308,166088516,33911504,546576374,300001000,56057516,(-807397),1439366,87337130]⟩,⟨[fr187,fr29,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr56,fr57,fr58,fr52,fr59],[3,9359334,123564960,101719305,393454457,76815844,1191735578,450001500,429837062,62482047,350749028,67084279,3471216,214920328]⟩,⟨[fr187,fr29,fr17,fr5,fr6,fr30,fr15,fr186,fr56,fr61,fr62,fr63,fr64,fr65],[3,9359334,328903373,393454457,76815844,1179471838,450001500,417573322,62482047,12263740,79091628,135828700,2192509,3471216]⟩,⟨[fr187,fr1,fr17,fr5,fr6,fr30,fr15,fr186,fr61,fr66,fr93,fr73,fr77,fr189],[3,62482047,407995001,393454457,76815844,1100380210,450001500,338481694,91355368,(-8770036),141573675,9359334,3471216,214920328]⟩,⟨[fr187,fr1,fr17,fr4,fr190,fr5,fr30,fr15,fr191,fr66,fr93,fr94,fr95,fr20],[3,62482047,116258829,52947446,38407922,470270301,885463476,450001500,123564960,(-8770036),141573675,9359334,3471216,737100438]⟩,⟨[fr187,fr1,fr17,fr5,fr6,fr14,fr61,fr66,fr93,fr94,fr95,fr22,fr24,fr195],[3,62482047,407995001,393454457,76815844,450001500,91355368,(-8770036),141573675,9359334,3471216,338481694,138104484,214920328]⟩,⟨[fr187,fr1,fr29,fr2,fr17,fr5,fr6,fr30,fr15,fr93,fr127,fr128,fr198,fr20],[3,62482047,9359334,91355368,316639633,393454457,76815844,761898516,450001500,141573675,(-2192509),3471216,214920328,429837062]⟩,⟨[fr187,fr1,fr29,fr47,fr17,fr5,fr30,fr15,fr186,fr132,fr209,fr93,fr171,fr172],[3,62482047,9359334,92783944,239823789,470270301,885018986,450001500,123120470,153494992,15390508,203135707,40600431,3471216]⟩,⟨[fr187,fr1,fr29,fr47,fr17,fr5,fr30,fr15,fr186,fr132,fr209,fr93,fr65,fr173],[3,62482047,9359334,92783944,239823789,470270301,885018986,450001500,123120470,153494992,15390508,203135707,3471216,40600431]⟩,⟨[fr210,fr1,fr17,fr3,fr5,fr6,fr30,fr15,fr8,fr181,fr9,fr10,fr60,fr11],[1,65472412,80053265,344202778,560904684,300,454297172,150000500,154295872,280851459,(-201980118),11187493,2920647,3718483]⟩,⟨[fr210,fr1,fr29,fr211,fr2,fr17,fr3,fr5,fr30,fr15,fr8,fr181,fr32,fr33],[2,130944824,22374986,5841294,1200,160105930,688405556,1121809968,908593144,300001000,308591144,561704718,34057665,7436966]⟩,⟨[fr210,fr1,fr29,fr211,fr47,fr5,fr30,fr15,fr39,fr7,fr40,fr41,fr42,fr43],[4,261889648,44749972,11682588,1443618896,2243619936,802530194,600002000,219708482,296970428,903700954,617182288,14873932,69553961]⟩,⟨[fr210,fr1,fr29,fr211,fr17,fr5,fr6,fr39,fr7,fr40,fr42,fr44,fr45,fr12],[2,130944824,22374986,5841294,721809448,1116561802,5248166,308591144,556455352,237369076,7436966,313839310,43682847,300001000]⟩,⟨[fr210,fr1,fr29,fr211,fr17,fr212,fr5,fr14,fr15,fr42,fr44,fr45,fr20,fr213],[4,261889648,44749972,11682588,320211860,1123409436,2243619936,291410856,308591144,14873932,1740589324,84741611,2104372336,1123407036]⟩,⟨[fr210,fr1,fr29,fr211,fr13,fr5,fr14,fr40,fr41,fr42,fr44,fr22,fr24,fr25],[1,65472412,11187493,2920647,4688646,560904984,150000500,280852359,84741611,3718483,69553961,(-40300280),154295572,365593370]⟩,⟨[fr210,fr1,fr29,fr211,fr17,fr5,fr14,fr15,fr41,fr42,fr44,fr45,fr219,fr20],[2,130944824,22374986,5841294,721809448,1121809968,145705428,154295572,1200,7436966,870294662,182796685,561704718,1052186168]⟩,⟨[fr210,fr1,fr29,fr211,fr3,fr5,fr6,fr14,fr15,fr7,fr58,fr42,fr223,fr224],[4,261889648,44749972,11682588,6004638228,651514626,1592105310,291410856,308591144,1740589324,69553961,14873932,2209287598,1443618896]⟩,⟨[fr210,fr1,fr29,fr211,fr17,fr5,fr6,fr14,fr15,fr7,fr58,fr42,fr223,fr225],[4,261889648,44749972,11682588,3002319114,2152674183,90945753,291410856,308591144,1740589324,69553961,14873932,708128041,1558700218]⟩]
private theorem frk8:FQ.allOk 13 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr46,fr29,fr47,fr3,fr13,fr60,fr5,fr6,fr30,fr15,fr50,fr51,fr58,fr52,fr54],[4,6438316,101190056,241371608,205514320,104804556,297242180,102757860,1093152748,600002000,51817384,149311464,10387719,2878732,104804556]⟩,⟨[fr55,fr1,fr47,fr3,fr13,fr5,fr6,fr30,fr15,fr57,fr66,fr10,fr70,fr68,fr71],[2,25908692,50595028,103218378,155159438,166088516,33911504,546576374,300001000,118616744,(-3229588),3219158,43668565,1439366,43668565]⟩,⟨[fr55,fr1,fr47,fr3,fr13,fr5,fr6,fr30,fr15,fr57,fr66,fr75,fr73,fr74,fr71],[2,25908692,50595028,103218378,155159438,166088516,33911504,546576374,300001000,118616744,(-3229588),43668565,3219158,1439366,43668565]⟩,⟨[fr55,fr1,fr47,fr13,fr5,fr30,fr15,fr57,fr66,fr84,fr73,fr77,fr71,fr85,fr20],[2,25908692,50595028,53424926,200000020,546576374,300001000,50793736,30681916,26712813,3219158,1439366,26712813,101734512,134162150]⟩,⟨[fr55,fr1,fr47,fr13,fr5,fr6,fr14,fr57,fr66,fr84,fr73,fr77,fr71,fr22,fr24],[2,25908692,50595028,155159438,166088516,33911504,300001000,118616744,(-3229588),43668565,3219158,1439366,43668565,(-103218378),53425626]⟩,⟨[fr55,fr47,fr3,fr13,fr5,fr6,fr30,fr15,fr56,fr66,fr100,fr101,fr102,fr71,fr103],[2,50595028,103218378,155159438,166088516,33911504,546576374,300001000,25908692,(-3229588),3219158,11515128,1439366,43668565,33252577]⟩,⟨[fr55,fr47,fr3,fr5,fr6,fr18,fr30,fr15,fr61,fr66,fr101,fr102,fr106,fr107,fr108],[1,15540103,7940624,83044258,16955752,43668565,273288187,150000500,33911154,(-1614794),5757564,719683,1609579,3598415,(-12954346)]⟩,⟨[fr55,fr4,fr5,fr18,fr30,fr15,fr66,fr92,fr102,fr106,fr107,fr109,fr110,fr20,fr19],[3,4246247,300000030,75892542,819864561,450001500,46021824,350,2159049,4828737,10795245,(-4318346),12954346,281379214,152600718]⟩,⟨[fr55,fr47,fr13,fr5,fr6,fr14,fr66,fr102,fr106,fr107,fr109,fr110,fr22,fr24,fr26],[3,75892542,101733462,249132774,50867256,450001500,(-4844382),2159049,4828737,10795245,(-4318346),12954346,(-23821872),80138439,131005695]⟩,⟨[fr55,fr47,fr3,fr5,fr6,fr30,fr15,fr61,fr66,fr102,fr106,fr107,fr109,fr110,fr96],[6,617263398,833677914,367259853,232740207,1639729122,900003000,465478314,252322626,4318098,9657474,21590490,(-8636692),25908692,393017085]⟩,⟨[fr55,fr47,fr3,fr5,fr6,fr18,fr30,fr15,fr56,fr61,fr66,fr102,fr106,fr107,fr111],[1,15540103,7940624,83044258,16955752,43668565,273288187,150000500,7196782,33911154,(-1614794),719683,1609579,3598415,5757564]⟩,⟨[fr46,fr1,fr3,fr13,fr6,fr30,fr15,fr51,fr61,fr117,fr118,fr119,fr120,fr10,fr121],[3,38863038,758341578,295753083,46574384,819864561,450001500,169339372,50820281,126712823,240547030,(-126712823),59998880,4828737,2159049]⟩,⟨[fr46,fr1,fr29,fr3,fr13,fr60,fr5,fr30,fr15,fr51,fr61,fr117,fr119,fr122,fr123],[1,12954346,1609579,60342902,50986629,511674,48621080,273288187,150000500,24373520,391951,25689465,(-26201139),3963158,719683]⟩,⟨[fr46,fr1,fr3,fr13,fr60,fr5,fr30,fr15,fr51,fr61,fr117,fr119,fr124,fr10,fr74],[1,12954346,60342902,50986629,511674,48621080,273288187,150000500,24373520,391951,25689465,(-26201139),3963158,1609579,719683]⟩,⟨[fr46,fr1,fr47,fr3,fr13,fr5,fr130,fr131,fr119,fr132,fr133,fr134,fr10,fr135,fr12],[2,25908692,16683524,20997988,119542354,200000020,17808542,33911504,83925970,17808542,88263440,(-17763149),3219158,1439366,300001000]⟩,⟨[fr46,fr1,fr47,fr5,fr14,fr15,fr119,fr133,fr134,fr10,fr135,fr147,fr148,fr20,fr149],[2,25908692,101461234,200000020,273288187,26712813,50867256,157792028,(-17763149),3219158,1439366,50866906,350,187586726,104292882]⟩,⟨[fr46,fr1,fr47,fr13,fr5,fr14,fr119,fr132,fr133,fr134,fr10,fr135,fr22,fr23,fr24],[2,25908692,50595028,85630850,200000020,300001000,16102962,85631550,88263440,(-17763149),3219158,1439366,(-240569974),16102962,53425626]⟩,⟨[fr46,fr1,fr47,fr17,fr60,fr14,fr15,fr131,fr119,fr133,fr134,fr10,fr135,fr20,fr150],[2,25908692,7779253,71553395,26712813,273288187,26712813,42815775,101734512,88263440,(-17763149),3219158,1439366,187587076,200000020]⟩,⟨[fr46,fr1,fr5,fr14,fr15,fr51,fr61,fr131,fr119,fr134,fr10,fr135,fr168,fr169,fr170],[36,466356456,3600000360,4919187366,480830634,129960568,2643204052,392163340,214828752,324776751,57944844,25908588,961661268,733363316,2578053732]⟩,⟨[fr46,fr1,fr29,fr47,fr3,fr13,fr5,fr30,fr15,fr131,fr119,fr132,fr133,fr171,fr172],[2,25908692,3219158,34492066,127849240,101733812,200000020,546576374,300001000,16102962,48308886,53425626,88263440,17763149,1439366]⟩,⟨[fr46,fr1,fr29,fr47,fr3,fr13,fr5,fr30,fr15,fr131,fr119,fr132,fr133,fr65,fr173],[2,25908692,3219158,34492066,127849240,101733812,200000020,546576374,300001000,16102962,48308886,53425626,88263440,1439366,17763149]⟩,⟨[fr46,fr29,fr47,fr3,fr13,fr5,fr30,fr15,fr131,fr117,fr119,fr132,fr174,fr175,fr176],[3,4828737,16211801,191773860,152600718,193421136,819864561,450001500,6391294,53289447,(-34115565),26848992,(-48573070),(-38863038),2159049]⟩,⟨[fr46,fr29,fr47,fr3,fr13,fr5,fr30,fr15,fr131,fr117,fr119,fr132,fr177,fr178,fr176],[3,4828737,16211801,191773860,152600718,193421136,819864561,450001500,6391294,53289447,(-34115565),26848992,(-35618724),12954346,2159049]⟩,⟨[fr46,fr29,fr47,fr3,fr13,fr60,fr5,fr30,fr15,fr131,fr117,fr119,fr179,fr111,fr176],[3,4828737,2787305,97802388,166025214,13424496,193421136,819864561,450001500,19815790,53289447,(-7266573),9710032,38863038,2159049]⟩,⟨[fr185,fr29,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr130,fr50,fr51,fr52,fr53,fr54],[1,3119778,41188320,66207143,120384583,36372184,418778998,150000500,67910702,32300708,20827349,73848732,1157072,17805596,32300708]⟩,⟨[fr185,fr29,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr130,fr50,fr51,fr58,fr52,fr54],[5,15598890,205941600,384452503,584117319,199666516,2129506182,750002500,214914338,214920328,104136745,298021276,22256995,5785360,214920328]⟩,⟨[fr187,fr1,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr57,fr66,fr10,fr70,fr68,fr71],[3,62482047,123564960,101719305,393454457,76815844,1191735578,450001500,429837062,288266981,(-8770036),9359334,107460164,3471216,107460164]⟩,⟨[fr187,fr1,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr57,fr66,fr75,fr73,fr74,fr71],[3,62482047,123564960,101719305,393454457,76815844,1191735578,450001500,429837062,288266981,(-8770036),107460164,9359334,3471216,107460164]⟩,⟨[fr187,fr1,fr47,fr13,fr5,fr6,fr30,fr15,fr57,fr66,fr84,fr73,fr77,fr71,fr188],[6,124964094,1310242654,859674124,786908914,153631688,1523797032,900003000,2702759430,(-17540072),746476695,18718668,6942432,746476695,1063112734]⟩,⟨[fr187,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr56,fr66,fr100,fr101,fr102,fr71,fr103],[3,123564960,101719305,393454457,76815844,1191735578,450001500,429837062,62482047,(-8770036),9359334,27770028,3471216,107460164,80744750]⟩,⟨[fr187,fr47,fr17,fr5,fr6,fr18,fr30,fr15,fr66,fr196,fr101,fr102,fr106,fr107,fr108],[3,123563163,316639633,393454457,76815844,1797,761898516,450001500,(-8770036),214918531,27770028,3471216,9359334,17356080,(-62482047)]⟩,⟨[fr187,fr17,fr4,fr190,fr5,fr30,fr15,fr191,fr66,fr102,fr106,fr107,fr109,fr110,fr20],[3,116258829,52947446,38407922,470270301,885463476,450001500,123564960,(-8770036),3471216,9359334,17356080,(-6942679),20827349,737100438]⟩]
private theorem frk9:FQ.allOk 14 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr187,fr17,fr5,fr6,fr14,fr61,fr66,fr102,fr106,fr107,fr109,fr110,fr22,fr24,fr195],[3,407995001,393454457,76815844,450001500,91355368,(-8770036),3471216,9359334,17356080,(-6942679),20827349,338481694,138104484,214920328]⟩,⟨[fr187,fr47,fr17,fr5,fr6,fr30,fr15,fr191,fr56,fr66,fr196,fr102,fr106,fr107,fr111],[3,123563163,316637836,393454457,76815844,761900313,450001500,1797,34712019,(-8770036),214918531,3471216,9359334,17356080,27770028]⟩,⟨[fr185,fr1,fr3,fr60,fr6,fr30,fr15,fr51,fr61,fr117,fr118,fr119,fr120,fr10,fr121],[3,62482047,426581565,7270272,74380807,761898516,450001500,268856363,74379787,197944747,381314111,(-205215019),95562346,9359334,3471216]⟩,⟨[fr185,fr1,fr29,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr130,fr51,fr119,fr122,fr123],[5,104136745,15598890,205941600,384452503,584117319,199666516,2129506182,750002500,214914338,214920328,193884531,(-214920328),32165873,5785360]⟩,⟨[fr185,fr1,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr130,fr51,fr119,fr124,fr10,fr74],[5,104136745,205941600,384452503,584117319,199666516,2129506182,750002500,214914338,214920328,193884531,(-214920328),32165873,15598890,5785360]⟩,⟨[fr185,fr1,fr29,fr47,fr17,fr5,fr30,fr15,fr130,fr51,fr117,fr119,fr127,fr128,fr197],[2,41654698,6239556,113064928,98503554,98502874,692069260,300001000,61378972,243386154,107505330,(-168884302),26685711,2314144,138193618]⟩,⟨[fr185,fr1,fr29,fr17,fr5,fr14,fr61,fr119,fr133,fr127,fr128,fr198,fr22,fr23,fr24],[1,20827349,3119778,315235303,156756767,150000500,158478196,76815844,200822913,(-13533477),1157072,199666516,87221950,76815844,46034828]⟩,⟨[fr185,fr1,fr47,fr17,fr60,fr5,fr130,fr131,fr119,fr133,fr134,fr10,fr135,fr20,fr12],[3,62482047,23731702,170771547,23017414,470270301,46034828,99833258,230447532,203135707,(-40600431),9359334,3471216,691065610,450001500]⟩,⟨[fr185,fr1,fr5,fr14,fr15,fr119,fr133,fr134,fr10,fr135,fr20,fr147,fr148,fr201,fr149],[4,83309396,627027068,507932344,92069656,775789362,1740343624,(-365212745),12479112,4628288,669286370,462275148,313514214,1244315348,959928674]⟩,⟨[fr185,fr1,fr47,fr17,fr60,fr5,fr14,fr15,fr119,fr133,fr134,fr10,fr135,fr20,fr202],[2,41654698,82376640,313514214,46034828,313513534,253966172,46034828,(-46034828),2312794,22849675,6239556,2314144,491400292,199666516]⟩,⟨[fr185,fr1,fr2,fr5,fr14,fr15,fr61,fr131,fr119,fr133,fr134,fr10,fr135,fr20,fr168],[3,62482047,147039845,470270301,380949258,69052242,36385179,168885500,368552016,203135707,(-40600431),9359334,3471216,700715259,138104484]⟩,⟨[fr185,fr1,fr17,fr5,fr14,fr61,fr119,fr133,fr134,fr10,fr135,fr22,fr23,fr24,fr208],[1,20827349,315235303,156756767,150000500,158478196,76815844,200822913,(-13533477),3119778,1157072,87221950,76815844,46034828,199666516]⟩,⟨[fr185,fr29,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr130,fr119,fr132,fr174,fr175,fr176],[3,9359334,123564960,243537851,389069439,81200862,1071842122,450001500,77483206,77486800,(-77486800),64331746,(-75881972),(-62482047),3471216]⟩,⟨[fr185,fr29,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr130,fr119,fr132,fr177,fr178,fr176],[3,9359334,123564960,243537851,389069439,81200862,1071842122,450001500,77483206,77486800,(-77486800),64331746,(-55054623),20827349,3471216]⟩,⟨[fr185,fr29,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr130,fr119,fr132,fr179,fr111,fr176],[3,9359334,123564960,243537851,389069439,81200862,1071842122,450001500,77483206,77486800,(-77486800),64331746,13399925,62482047,3471216]⟩,⟨[fr226,fr1,fr29,fr227,fr47,fr17,fr5,fr6,fr14,fr15,fr7,fr58,fr42,fr27,fr28],[2,130944824,22374986,5841294,567048118,650587380,934575062,187234906,145705428,154295572,303246544,158733493,7436966,991652100,495826050]⟩,⟨[fr229,fr29,fr227,fr47,fr5,fr6,fr30,fr15,fr186,fr56,fr57,fr61,fr58,fr52,fr59],[2,22374986,5841294,1018779776,934575062,187234906,446172186,300001000,154761330,130944824,792464248,148485214,158733493,7436966,495826050]⟩,⟨[fr229,fr29,fr227,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr56,fr62,fr63,fr64,fr65],[1,11187493,2920647,286828182,173670418,467287531,93617453,297328700,150000500,151623272,65472412,99593926,148319099,3686453,3718483]⟩,⟨[fr229,fr1,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr66,fr93,fr73,fr51,fr77,fr189],[1,65472412,187234256,173670418,467287531,93617453,297328700,150000500,151623272,(-14745812),165066338,11187493,2920647,3718483,247913025]⟩,⟨[fr229,fr1,fr17,fr4,fr5,fr18,fr30,fr15,fr66,fr93,fr94,fr238,fr95,fr20,fr219],[1,65472412,360905324,650,560904984,435147281,145705428,150000500,(-201980718),165066338,11187493,2920647,3718483,526093084,280852359]⟩,⟨[fr229,fr1,fr47,fr3,fr6,fr30,fr15,fr92,fr93,fr94,fr238,fr95,fr223,fr150,fr224],[6,392834472,2610883686,4217923960,1144118977,874232568,900003000,699501639,990398028,67124958,17523882,22310898,2769394048,2221310927,1076353646]⟩,⟨[fr229,fr1,fr47,fr17,fr30,fr15,fr66,fr93,fr94,fr238,fr95,fr20,fr223,fr150,fr225],[1,65472412,435147281,921810308,145705428,150000500,233167213,165066338,11187493,2920647,3718483,526093084,154295572,560904984,435147931]⟩,⟨[fr229,fr1,fr5,fr18,fr30,fr15,fr61,fr66,fr93,fr94,fr238,fr95,fr20,fr152,fr239],[1,65472412,921810958,435147931,145705428,150000500,650,(-201980718),165066338,11187493,2920647,3718483,526092434,360905974,280852359]⟩,⟨[fr229,fr1,fr47,fr3,fr13,fr5,fr6,fr30,fr15,fr66,fr93,fr94,fr238,fr95,fr96],[2,130944824,870294562,836890770,148485214,686662037,435147931,291410856,300001000,466334426,330132676,22374986,5841294,7436966,743739075]⟩,⟨[fr229,fr1,fr47,fr17,fr5,fr6,fr14,fr66,fr93,fr94,fr238,fr95,fr22,fr24,fr195],[1,65472412,187234256,173670418,467287531,93617453,150000500,(-14745812),165066338,11187493,2920647,3718483,151623272,154295572,247913025]⟩,⟨[fr229,fr1,fr29,fr227,fr47,fr34,fr5,fr6,fr30,fr15,fr186,fr93,fr122,fr123,fr243],[1,65472412,11187493,2920647,187234256,173670418,640957949,93617453,297328700,150000500,151623272,165066338,(-3686453),3718483,247913025]⟩]
private theorem frk10:FQ.allOk 14 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr46,fr29,fr47,fr3,fr13,fr5,fr6,fr30,fr15,fr48,fr49,fr50,fr51,fr52,fr53,fr54],[5,8047895,126487570,291326791,288056057,381940444,118059606,1366440935,750002500,99842538,99842538,64771730,228190206,3598415,51938595,99842538]⟩,⟨[fr46,fr1,fr47,fr3,fr13,fr60,fr5,fr6,fr30,fr15,fr51,fr66,fr10,fr67,fr68,fr69],[4,51817384,101190056,241371608,205514320,104804556,297242180,102757860,1093152748,600002000,97494080,63410528,6438316,26201139,2878732,26201139]⟩,⟨[fr46,fr1,fr47,fr3,fr13,fr60,fr5,fr6,fr30,fr15,fr51,fr66,fr72,fr73,fr74,fr69],[4,51817384,101190056,241371608,205514320,104804556,297242180,102757860,1093152748,600002000,97494080,63410528,26201139,6438316,2878732,26201139]⟩,⟨[fr46,fr1,fr47,fr3,fr13,fr60,fr5,fr6,fr30,fr15,fr51,fr66,fr76,fr73,fr77,fr69],[4,51817384,101190056,241371608,205514320,104804556,297242180,102757860,1093152748,600002000,97494080,63410528,26201139,6438316,2878732,26201139]⟩,⟨[fr46,fr47,fr3,fr60,fr5,fr6,fr18,fr30,fr15,fr50,fr61,fr66,fr97,fr98,fr99,fr69],[1,64148047,49604576,20831976,76100266,23899744,8948605,273288187,150000500,12954346,47799138,12273190,1609579,26589540,719683,5207994]⟩,⟨[fr185,fr1,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr130,fr51,fr66,fr10,fr67,fr68,fr69],[5,104136745,205941600,384452503,584117319,199666516,2129506182,750002500,214914338,214920328,193884531,128663492,15598890,53730082,5785360,53730082]⟩,⟨[fr185,fr1,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr130,fr51,fr66,fr72,fr73,fr74,fr69],[5,104136745,205941600,384452503,584117319,199666516,2129506182,750002500,214914338,214920328,193884531,128663492,53730082,15598890,5785360,53730082]⟩,⟨[fr185,fr1,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr130,fr51,fr66,fr76,fr73,fr77,fr69],[5,104136745,205941600,384452503,584117319,199666516,2129506182,750002500,214914338,214920328,193884531,128663492,53730082,15598890,5785360,53730082]⟩,⟨[fr185,fr47,fr17,fr5,fr6,fr30,fr15,fr186,fr130,fr50,fr92,fr196,fr97,fr98,fr99,fr69],[3,123564960,214162995,389069439,81200862,1189341546,450001500,106858062,106861656,62482047,31235534,36817568,9359334,134631684,3471216,26715414]⟩,⟨[fr214,fr1,fr29,fr215,fr17,fr5,fr14,fr15,fr216,fr7,fr42,fr45,fr21,fr217,fr20,fr218],[4,261889648,44749972,11682588,3184210620,2243619936,291410856,308591144,1123409436,1740589324,14873932,646446329,1123409436,1123409436,363783012,2864001160]⟩,⟨[fr228,fr29,fr215,fr47,fr17,fr3,fr5,fr6,fr30,fr15,fr130,fr50,fr51,fr52,fr53,fr54],[5,55937465,14603235,2175736405,163864157,490397088,2158078591,646446329,2333758716,750002500,535077192,327362060,1267724364,18592415,347769805,535077192]⟩,⟨[fr228,fr29,fr215,fr47,fr17,fr3,fr60,fr5,fr6,fr30,fr15,fr50,fr51,fr58,fr52,fr54],[4,44749972,11682588,1740589124,298020832,186828592,594991260,1670819704,572800232,582821712,600002000,261889648,791606816,69553961,14873932,594991260]⟩,⟨[fr232,fr1,fr47,fr5,fr6,fr30,fr15,fr186,fr57,fr61,fr66,fr10,fr233,fr70,fr68,fr71],[2,130944824,1018779776,934575062,187234906,446172186,300001000,154761330,661519424,148485214,(-29491624),22374986,5841294,247913025,7436966,247913025]⟩,⟨[fr232,fr1,fr47,fr5,fr6,fr30,fr15,fr186,fr57,fr61,fr66,fr75,fr73,fr235,fr74,fr71],[2,130944824,1018779776,934575062,187234906,446172186,300001000,154761330,661519424,148485214,(-29491624),247913025,22374986,5841294,7436966,247913025]⟩,⟨[fr232,fr1,fr47,fr13,fr5,fr30,fr15,fr57,fr66,fr84,fr73,fr237,fr77,fr71,fr188,fr85],[1,65472412,1167850117,526093084,560904984,145705428,150000500,1608930478,78871641,443499204,11187493,2920647,3718483,443499204,732702836,280852359]⟩,⟨[fr232,fr47,fr5,fr6,fr30,fr15,fr186,fr56,fr61,fr66,fr100,fr241,fr101,fr102,fr71,fr103],[2,1018779776,934575062,187234906,446172186,300001000,154761330,130944824,148485214,(-29491624),22374986,5841294,62416588,7436966,247913025,182511915]⟩,⟨[fr232,fr47,fr17,fr5,fr6,fr18,fr30,fr15,fr66,fr196,fr241,fr101,fr102,fr106,fr107,fr108],[1,263045892,173670418,467287531,93617453,172101389,145705428,150000500,(-14745812),75811636,2920647,31208294,3718483,11187493,21513062,(-65472412)]⟩,⟨[fr232,fr17,fr4,fr5,fr18,fr30,fr15,fr66,fr241,fr102,fr106,fr107,fr109,fr110,fr20,fr219],[3,1082715972,1950,1682714952,1305441843,437116284,450001500,(-605942154),8761941,11155449,33562479,64539186,(-28152470),65472412,1578279252,842557077]⟩,⟨[fr232,fr47,fr3,fr6,fr30,fr15,fr92,fr241,fr102,fr106,fr107,fr109,fr110,fr223,fr150,fr224],[6,2610883686,4217923960,1144118977,874232568,900003000,699501639,17523882,22310898,67124958,129078372,(-56304940),130944824,2769394048,2221310927,1076353646]⟩,⟨[fr232,fr47,fr17,fr30,fr15,fr66,fr241,fr102,fr106,fr107,fr109,fr110,fr20,fr223,fr150,fr225],[3,1305441843,2765430924,437116284,450001500,699501639,8761941,11155449,33562479,64539186,(-28152470),65472412,1578279252,462886716,1682714952,1305443793]⟩,⟨[fr232,fr5,fr18,fr30,fr15,fr61,fr66,fr241,fr102,fr106,fr107,fr109,fr110,fr20,fr152,fr239],[3,2765432874,1305443793,437116284,450001500,1950,(-605942154),8761941,11155449,33562479,64539186,(-28152470),65472412,1578277302,1082717922,842557077]⟩,⟨[fr232,fr47,fr3,fr13,fr5,fr6,fr30,fr15,fr66,fr241,fr102,fr106,fr107,fr109,fr110,fr96],[6,2610883686,2510672310,445455642,2059986111,1305443793,874232568,900003000,1399003278,17523882,22310898,67124958,129078372,(-56304940),130944824,2231217225]⟩,⟨[fr232,fr47,fr17,fr5,fr6,fr14,fr66,fr241,fr102,fr106,fr107,fr109,fr110,fr22,fr24,fr195],[3,561702768,521011254,1401862593,280852359,450001500,(-44237436),8761941,11155449,33562479,64539186,(-28152470),65472412,454869816,462886716,743739075]⟩,⟨[fr232,fr47,fr17,fr5,fr6,fr18,fr30,fr15,fr56,fr66,fr196,fr241,fr102,fr106,fr107,fr111],[1,263045892,173670418,467287531,93617453,172101389,145705428,150000500,34264118,(-14745812),75811636,2920647,3718483,11187493,21513062,31208294]⟩,⟨[fr228,fr1,fr215,fr47,fr3,fr6,fr30,fr15,fr51,fr61,fr117,fr118,fr119,fr120,fr10,fr121],[6,392834472,17523882,2885108214,6288182304,504627680,874232568,900003000,1870404196,1704625640,1430401112,2689571110,(-1430401112),664543319,67124958,22310898]⟩,⟨[fr228,fr1,fr29,fr215,fr47,fr3,fr60,fr30,fr15,fr51,fr61,fr117,fr119,fr122,fr123,fr242],[2,130944824,22374986,5841294,2081913238,1591433088,560105250,291410856,300001000,1911887792,399999320,560904984,(-1121010234),179462133,7436966,1372524340]⟩,⟨[fr228,fr1,fr47,fr3,fr60,fr34,fr5,fr30,fr15,fr51,fr117,fr119,fr124,fr10,fr233,fr74],[2,130944824,583894446,93414296,11095514,149010416,698020152,291410856,300001000,264858584,286400116,(-297495630),42209699,22374986,5841294,7436966]⟩,⟨[fr228,fr1,fr29,fr47,fr3,fr60,fr34,fr5,fr30,fr15,fr51,fr117,fr119,fr127,fr235,fr128],[2,130944824,22374986,583894446,93414296,11095514,149010416,698020152,291410856,300001000,264858584,286400116,(-297495630),42209699,5841294,7436966]⟩,⟨[fr228,fr1,fr215,fr47,fr17,fr60,fr5,fr130,fr131,fr119,fr133,fr134,fr10,fr135,fr20,fr12],[6,392834472,17523882,1894883396,17431074,154295572,3365429904,308591144,716000290,1685114154,1496625176,(-302971077),67124958,22310898,2847967360,900003000]⟩,⟨[fr228,fr1,fr215,fr5,fr14,fr15,fr131,fr119,fr133,fr134,fr10,fr135,fr20,fr148,fr244,fr201],[28,1833227536,81778116,15705339552,2039875992,2160138008,2084050216,8178749860,12643156320,(-1974235781),313249804,104117524,12804007140,1926599212,6246875228,2241483020]⟩,⟨[fr228,fr1,fr215,fr47,fr17,fr60,fr5,fr14,fr15,fr119,fr133,fr134,fr10,fr135,fr20,fr202],[4,261889648,11682588,1740589124,1443621296,308591144,2243619936,291410856,308591144,(-308591144),43083064,156019427,44749972,14873932,2104372336,1432000580]⟩,⟨[fr228,fr1,fr215,fr47,fr13,fr5,fr14,fr15,fr131,fr119,fr133,fr134,fr10,fr135,fr20,fr168],[6,392834472,17523882,506223248,1371229074,3365429904,437116284,462886716,1178887006,2610887586,1496625176,(-302971077),67124958,22310898,1785329430,925773432]⟩]
private theorem frk11:FQ.allOk 15 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr228,fr1,fr215,fr47,fr17,fr5,fr14,fr119,fr132,fr133,fr134,fr10,fr135,fr22,fr23,fr24],[6,392834472,17523882,2610883686,733431364,3365429904,900003000,253113574,1432000580,1496625176,(-302971077),67124958,22310898,(-2571443816),253113574,925773432]⟩,⟨[fr228,fr1,fr29,fr215,fr47,fr17,fr5,fr30,fr15,fr130,fr131,fr119,fr132,fr133,fr171,fr172],[42,2749841304,469874706,122667174,15957855560,2815689306,23558009328,7759233648,6300021000,546535224,2318330242,6408455502,5387343576,10476376232,2120797539,156176286]⟩,⟨[fr228,fr1,fr29,fr215,fr47,fr17,fr5,fr30,fr15,fr130,fr131,fr119,fr132,fr133,fr65,fr173],[42,2749841304,469874706,122667174,15957855560,2815689306,23558009328,7759233648,6300021000,546535224,2318330242,6408455502,5387343576,10476376232,156176286,2120797539]⟩,⟨[fr228,fr29,fr215,fr47,fr34,fr5,fr30,fr15,fr130,fr131,fr117,fr119,fr132,fr174,fr175,fr176],[21,234937353,61333587,6565062754,1407844653,8945254239,3879616824,3150010500,273267612,452232608,2120797539,(-1037367327),572874249,(-1792192640),(-1374920652),78088143]⟩,⟨[fr228,fr29,fr215,fr47,fr34,fr5,fr30,fr15,fr130,fr131,fr117,fr119,fr132,fr177,fr178,fr176],[21,234937353,61333587,6565062754,1407844653,8945254239,3879616824,3150010500,273267612,452232608,2120797539,(-1037367327),572874249,(-1333885756),458306884,78088143]⟩,⟨[fr228,fr29,fr215,fr47,fr17,fr5,fr30,fr15,fr130,fr131,fr117,fr119,fr132,fr179,fr111,fr176],[21,234937353,61333587,6565062754,1407844653,7537409586,3879616824,3150010500,273267612,452232608,2120797539,(-1037367327),572874249,417271988,1374920652,78088143]⟩]
private theorem frk12:FQ.allOk 15 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr230,fr1,fr47,fr3,fr60,fr34,fr5,fr6,fr30,fr15,fr51,fr66,fr10,fr231,fr67,fr68,fr69],[4,261889648,1740589124,186828592,594991260,298020832,1968840536,572800232,582821712,600002000,529717168,337677592,44749972,11682588,148747815,14873932,148747815]⟩,⟨[fr230,fr1,fr47,fr3,fr60,fr34,fr5,fr6,fr30,fr15,fr51,fr66,fr72,fr73,fr234,fr74,fr69],[4,261889648,1740589124,186828592,594991260,298020832,1968840536,572800232,582821712,600002000,529717168,337677592,148747815,44749972,11682588,14873932,148747815]⟩,⟨[fr230,fr1,fr47,fr3,fr60,fr34,fr5,fr6,fr30,fr15,fr51,fr66,fr76,fr73,fr236,fr77,fr69],[4,261889648,1740589124,186828592,594991260,298020832,1968840536,572800232,582821712,600002000,529717168,337677592,148747815,44749972,11682588,14873932,148747815]⟩,⟨[fr230,fr47,fr3,fr60,fr34,fr5,fr6,fr30,fr15,fr191,fr50,fr92,fr97,fr240,fr98,fr99,fr69],[1,405237956,22779688,130802220,20331779,480246404,100990359,175614753,150000500,29909325,65472412,36227834,11187493,2920647,162010514,3718483,32700555]⟩]
private theorem frk13:FQ.allOk 16 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableF64_0_63:Rules53 .f 64 ⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩:=by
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
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk7 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.bi h.so ez ezr t0 l0 y0 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk7 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pole.1 ut ez t0 l0 y0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk7 2 ζ h.q.hc h.q.hi h.q.hr h.bi h.pay.pole.1 re ut t0 l0 y0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 0 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 t0 l0 y0 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ez t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ez t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ez t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ez t0 l0 y0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ez t0 l0 y0 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk7 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi un ut ezr hz.hw t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.hv.1 ez kwz tf d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk7 4 ζ h.q.hc h.q.hL h.q.hv.2 h.bi un ut uk ez kz kwz y0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk7 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so un ut y0 d0x0 d1x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 0 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn ya cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 2 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut cm hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 0 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so un ut cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 2 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut cm hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 3 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so un ut cm ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so un ut hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so un ut hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so un ut hg hk wax0 wax1 wax3 d0x0
    ·rcases step53 k (9) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hk wax0 d0x0 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut hg hk wax0 wax1 wax3 d0x0 d1x0 d2x0
      ·have vr:=hv d2x0
       exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 hg hk wax0 wax1 wax3 d0x0 d2x0 d2x5
   ·rcases step53 w (1) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.hv.1 h.q.hs re ie hk d0x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 4 ζ h.q.hc h.q.hr h.bi re un ut hk hs g0x0 wax0 wax2 d1x0 d2x0
     ·have vr:=hv d1x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 hk g0x0 wax0 wax2 d1x0 d1x5 vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so un ut ie hk g0x0 wax0 wax2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 4 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so re un ut cm ie hk lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 5 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut cm hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 6 ζ h.q.he.2 h.q.hv.1 h.bi h.so re un ut ie hk g0x0 y d1x0 d1x1 d2x1
     ·rcases step53 w (1) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.hv.1 h.q.hs re ie hk d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 7 ζ h.q.hr h.bi re un ut hk hs y d1x0 d1x1 d2x0 d2x1 d4x0 d5x0
       ·have vr:=hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 8 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 hk y d1x0 d1x1 d2x0 d2x1 d4x0 d4x5 vr
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 9 ζ h.q.he.2 h.q.hv.1 h.bi h.so un ut ie hk y d1x0 d1x1 d2x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 10 ζ h.q.he.2 h.q.hv.1 h.bi h.so re un ut cm ie hk y d1x0 d1x1 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 11 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.bi un ut hg ie la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 13 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.ha h.bi un ut hg ie la high.eq wax0 wax1 wax3
   ·rcases step53 r (44) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut g0x0 wax0 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.ha hg high.eq d0x1 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 15 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 16 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 h.q.he.2 h.bi d0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 ay ie lm high.eq d0x1 d1x0
     ·rcases step53 k (52) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 18 ζ h.q.hc h.bi h.pay.pole.1 ut hg ie lm high.eq wax0 wax1 wax2 d0x1 d0x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 ay ie lm high.eq d0x1 d1x0
     ·rcases step53 k (52) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 18 ζ h.q.hc h.bi h.pay.pole.1 ut hg ie lm high.eq wax0 wax1 wax2 d0x1 d0x2 d2x0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 21 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 22 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 23 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi un ut lm la high.eq g0x0 g0x1 y
theorem stableF64_1_63:Rules53 .f 64 ⟨313513874,156757107,-245700146,54133908,68716764,-122850073,-22681936,0,20827349,81661753,0,150000500,-47191225,0,3119778,0,1157072⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk7 6 ζ h.q.hc h.q.hi h.bi h.so re un ut ezr erz t0 l0 y0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk7 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.hv.1 ez kwz tf d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk7 8 ζ h.q.hc h.q.hL h.q.hi h.bi un ut uk ez kz kwz y0 d1x0
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk7 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.so un ut ez y0 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk7 10 ζ h.q.hc h.q.hL h.q.hi h.bi un ut ez tf y0 d0x0 d2x0 d2x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 24 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv cm hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 25 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 8 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv cm hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 9 ζ h.q.hL h.q.hi h.bi h.so un ut uv cm ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv av hg hk wax0 wax1 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 28 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut hg hk wax0 wax1 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 10 ζ h.q.hc h.q.hi h.bi h.so un ut uv ie hk g0x0 wax1 wax3 d1x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 11 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi un ut ue hk g0x0 wax0 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 12 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 8 ζ h.q.he.2 h.q.hi h.bi h.so un ut uv av cm hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 29 ζ h.q.he.2 h.q.hi h.bi h.so un ut uv cm hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 30 ζ h.q.he.2 h.q.hi h.bi h.so re un ut hk rv g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 31 ζ h.q.hi h.q.hr h.q.hs h.bi un ut ue hk y d1x0 d1x1 d2x0 d2x1 d3x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 0 ζ h.q.hi h.bi h.so h.pay.pole.1 ie hk y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 1 ζ h.q.he.2 h.q.hi h.bi h.so un ut ue cm hk rv y d1x0 d1x1 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 2 ζ h.q.hc h.q.hv.1 h.q.ha h.so un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv av hg high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi un ut av hg la high.eq wax0 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so un ut g0x0 wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pole.1 ie high.eq g0x0 wax0 wax2 d0x0 d1x0 d1x1 d1x5
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi av lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 k (53) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d1x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 8 ζ h.q.hc h.bi h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 6 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d1x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 10 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 10 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x4 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d0x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 11 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d1x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 ie high.w2 d0x0 d0x1 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 ie high.w2 d0x0 d0x1 d1x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi un ut uv high.w2 high.w5 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 12 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 13 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 14 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv av high.eq high.w2 g0x0 g0x1 y
theorem stableF64_2_63:Rules53 .f 64 ⟨921810308,360905324,-526093084,201980718,233167213,-435147331,-78871641,0,65472412,50,0,150000500,-165066338,0,11187493,2920647,3718483⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 16 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so un ut ezr erz t0 l0 x0 y0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.hv.1 ez kwz tf d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi un ut uk ez kz kwz y0 d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 19 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so uk ez kz y0 d0x0 d1x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.pay.pole.1 ut y0 d0x0 d1x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 ut ay ez y0 d1x0 d2x1 d3x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 21 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.pay.pole.1 kz kwz y0 d0x0 d4x0 d4x5 ve
      ·rcases step53 w (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 ut kwz y0 d0x0 d1x0 d4x0 d5x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ya d3x0 d5x1
       ·rcases step53 k (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 23 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez tf y0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.pay.pole.1 ut ez tf y0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ez tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ez tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ez tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ez tf y0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ez tf y0 d2x1 d2x2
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 16 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.so un ut uv cm hg ie z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so un ut cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 16 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.so un ut uv cm hg ie z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so un ut uv cm gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so un ut hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 12 ζ h.q.hc h.q.he.2 h.bi h.so un ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so un ut hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 13 ζ h.q.hc h.q.he.2 h.bi h.so un ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so un ut hg hk wax0 wax1 wax2 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·rcases step53 k (9) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hk wax0 d0x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut hg hk wax0 wax1 wax2 wax3 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv hk g0x0 wax1 wax2 wax3 d1x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 19 ζ h.q.hc h.q.hi h.q.hr h.bi re un ut hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 k (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 20 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so un ut hs g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 21 ζ h.q.hc h.q.he.2 h.q.hi un ut hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
      ·rcases step53 w (1) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 22 ζ h.q.hc h.bi re un ut ie hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 23 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut hk g0x0 wax0 wax1 wax2 d3x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 3 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so un ut ue cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 15 ζ h.q.he.2 h.bi h.so un ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 16 ζ h.q.he.2 h.q.hi h.bi h.so re un ut hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 17 ζ h.q.hi h.q.hr h.bi re un ut hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 18 ζ h.q.he.2 h.q.hv.1 h.so un ut hs xmu y d1x0 d1x1 d2x0 d2x1 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 19 ζ h.q.he.2 h.q.hi un ut hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 w (1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 20 ζ h.bi re un ut ie hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 21 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut hk xmu y d1x0 d1x1 d2x0 d2x1 d6x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 22 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 23 ζ h.q.he.2 h.q.hi h.bi h.so re un ut cm hk rv xmu y d1x0 d1x1 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 24 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.so un ut hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (28) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha un ut hg ie la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so un ut uv g0x0 wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi un ut hg la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi un ut hg la high.eq wax0 wax1 wax2
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi av lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0
      ·rcases step53 k (53) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 29 ζ h.q.hc h.q.hX h.bi h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 30 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d3x0
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 6 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d1x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 30 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi un ut av lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi un ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 3 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.bi un ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 4 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.bi un ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi un ut av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStableF6463

section ProofsStationaryE256Bound64
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35057084 (.sub (.v 0) (.v 1))) (.mul 2527347 (.v 1))) (.mul (-30538998) (.v 2))) (.mul 8709879 (.v 3))) (.mul 6560220 (.sub (.v 4) (.v 5)))) (.mul (-2169476) (.v 6))) (.mul (-8699656) (.sub (.v 7) (.v 5)))) (.mul 1069893 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2125578 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr3:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr6:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def Bfr8:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr11:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr12:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr13:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr14:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr16:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr17:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr18:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def Bfr19:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr20:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr21:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def Bfr22:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def Bfr23:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr24:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr25:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr26:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr27:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def Bfr28:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr29:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr30:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def Bfr31:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr32:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def Bfr33:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr34:FQ.R:=.le (.k 256) (.v 12)
private noncomputable def Bfr35:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def Bfr36:FQ.R:=.le (.v 12) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr37:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr38:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 12))
private noncomputable def Bfr39:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35057084 (.sub (.v 0) (.v 1))) (.mul 2527347 (.v 1))) (.mul (-30538998) (.v 2))) (.mul 8709879 (.v 3))) (.mul 6560220 (.sub (.v 4) (.v 5)))) (.mul (-2169476) (.v 6))) (.mul (-8699656) (.sub (.v 7) (.v 5)))) (.mul 1069893 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2125578 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 7012 (.v 13))) (.k 0)
private noncomputable def Bfr40:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr41:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr42:FQ.R:=.le (.v 12) (.v 13)
private noncomputable def Bfr43:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) (-1))
private noncomputable def Bfr44:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr45:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr46:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 0)
private noncomputable def Bfr47:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr48:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def Bfr49:FQ.R:=.le (.mulr (.v 12) 0) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr50:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def Bfr51:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr52:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr53:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def Bfr54:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def Bfr55:FQ.R:=.le (.sub (.add (.v 0) (.v 2)) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr56:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def Bfr57:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr58:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr59:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr60:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 5)
private noncomputable def Bfr61:FQ.R:=.le (.sub (.add (.v 3) (.v 5)) (.v 4)) (.mul 2 (.k 0))
private noncomputable def Bfr62:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr63:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr64:FQ.R:=.le (.mulr (.v 12) 1) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr65:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr66:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def Bfr67:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 2)
private noncomputable def Bfr68:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr69:FQ.R:=.le (.mulr (.v 12) 3) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr70:FQ.R:=.eq (.v 13) (.v 12)
private noncomputable def Bfr71:FQ.R:=.eq (.v 13) (.mul 2 (.v 12))
private noncomputable def Bfr72:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def Bfr73:FQ.R:=.le (.sub (.v 13) (.v 12)) (.v 11)
private noncomputable def Bfr74:FQ.R:=.eq (.v 13) (.mul 3 (.v 12))
private noncomputable def Bfr75:FQ.R:=.le (.mul 4 (.v 12)) (.v 11)
private noncomputable def Bfr76:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr77:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def Bfr78:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def Bfr79:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def Bfr80:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 43))
private noncomputable def Bfr81:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr82:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def Bfr83:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.v 2)) (.v 4))
private noncomputable def Bfr84:FQ.R:=.le (.mulr (.v 5) 3) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def Bfr85:FQ.R:=.eq (.v 6) (.v 5)
private noncomputable def Bfr86:FQ.R:=.le (.mul 4 (.add (.k 43) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr87:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 54))
private noncomputable def Bfr88:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def Bfr89:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def Bfr90:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def Bfr91:FQ.R:=.eq (.v 5) (.v 4)
private noncomputable def Bfr92:FQ.R:=.le (.mul 4 (.add (.k 43) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr93:FQ.R:=.le (.v 4) (.mul 16 (.k 16))
private noncomputable def Bfr94:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr95:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 12)
private noncomputable def Bfr96:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 7)
private noncomputable def Bfr97:FQ.R:=.le (.mulr (.v 12) 8) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr98:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 128))
private noncomputable def Bfr99:FQ.R:=.eq (.v 5) (.mul 3 (.v 4))
private noncomputable def Bfr100:FQ.R:=.le (.mul 4 (.add (.k 128) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr101:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 3)) (.mul 3 (.v 1))) (.mul 2 (.k 1))
private noncomputable def Bfr102:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 136))
private noncomputable def Bfr103:FQ.R:=.le (.mul 4 (.add (.k 136) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr104:FQ.R:=.le (.v 4) (.mul 16 (.k 17))
private noncomputable def Bfr105:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 12)
private noncomputable def Bfr106:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 144))
private noncomputable def Bfr107:FQ.R:=.le (.mul 4 (.add (.k 144) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr108:FQ.R:=.le (.v 4) (.mul 16 (.k 18))
private noncomputable def Bfr109:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 12)
private noncomputable def Bfr110:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 152))
private noncomputable def Bfr111:FQ.R:=.le (.mul 4 (.add (.k 152) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr112:FQ.R:=.le (.v 4) (.mul 16 (.k 19))
private noncomputable def Bfr113:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 12)
private noncomputable def Bfr114:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 160))
private noncomputable def Bfr115:FQ.R:=.le (.mul 4 (.add (.k 160) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr116:FQ.R:=.le (.v 4) (.mul 16 (.k 20))
private noncomputable def Bfr117:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 12)
private noncomputable def Bfr118:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 168))
private noncomputable def Bfr119:FQ.R:=.le (.mul 4 (.add (.k 168) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr120:FQ.R:=.le (.v 4) (.mul 16 (.k 21))
private noncomputable def Bfr121:FQ.R:=.le (.mul 16 (.add (.k 21) (.k 1))) (.v 12)
private noncomputable def Bfr122:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 176))
private noncomputable def Bfr123:FQ.R:=.le (.mul 4 (.add (.k 176) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr124:FQ.R:=.le (.v 4) (.mul 16 (.k 22))
private noncomputable def Bfr125:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 12)
private noncomputable def Bfr126:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 184))
private noncomputable def Bfr127:FQ.R:=.le (.mul 4 (.add (.k 184) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr128:FQ.R:=.le (.v 4) (.mul 16 (.k 23))
private noncomputable def Bfr129:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr130:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 12)
private noncomputable def Bfr131:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 192))
private noncomputable def Bfr132:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def Bfr133:FQ.R:=.le (.mul 4 (.add (.k 192) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr134:FQ.R:=.le (.v 12) (.mul 16 (.k 24))
private noncomputable def Bfr135:FQ.R:=.le (.mul 16 (.add (.k 24) (.k 1))) (.v 12)
private noncomputable def Bfr136:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 200))
private noncomputable def Bfr137:FQ.R:=.le (.mul 4 (.add (.k 200) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr138:FQ.R:=.le (.v 4) (.mul 16 (.k 25))
private noncomputable def Bfr139:FQ.R:=.le (.mul 16 (.add (.k 25) (.k 1))) (.v 12)
private noncomputable def Bfr140:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 208))
private noncomputable def Bfr141:FQ.R:=.le (.mul 4 (.add (.k 208) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr142:FQ.R:=.le (.v 4) (.mul 16 (.k 26))
private noncomputable def Bfr143:FQ.R:=.le (.mul 16 (.add (.k 26) (.k 1))) (.v 12)
private noncomputable def Bfr144:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 216))
private noncomputable def Bfr145:FQ.R:=.le (.mul 4 (.add (.k 216) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr146:FQ.R:=.le (.v 12) (.mul 16 (.k 27))
private noncomputable def Bfr147:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6))) (.mul 2 (.k 1))
private noncomputable def Bfr148:FQ.R:=.le (.mul 16 (.add (.k 27) (.k 1))) (.v 12)
private noncomputable def Bfr149:FQ.R:=.le (.mul 4 (.add (.k 128) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr150:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6)))
private noncomputable def Bfr151:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 8)
private noncomputable def Bfr152:FQ.R:=.le (.mulr (.v 12) 9) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr153:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr154:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr155:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr156:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr157:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr158:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def Bfr159:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr160:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr161:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr162:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr163:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr164:FQ.R:=.le (.sub (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6))) (.v 3)) (.mul 2 (.k 0))
private noncomputable def Bfr165:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6))
private noncomputable def Bfr166:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 54))
private noncomputable def Bfr167:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr168:FQ.R:=.le (.mul 4 (.add (.k 54) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr169:FQ.R:=.le (.v 12) (.mul 16 (.k 16))
private noncomputable def Bfr170:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 45))
private noncomputable def Bfr171:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def Bfr172:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def Bfr173:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr174:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.sub (.mul 3 (.v 1)) (.mul 2 (.v 6))) (.v 2))
private noncomputable def Bfr175:FQ.R:=.le (.mul 4 (.add (.k 45) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr176:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 58))
private noncomputable def Bfr177:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 5))) (.v 1))
private noncomputable def Bfr178:FQ.R:=.le (.mul 4 (.add (.k 45) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))
private noncomputable def Bfr179:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr180:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr181:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def Bfr182:FQ.R:=.le (.mulr (.v 7) 3) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr183:FQ.R:=.eq (.v 8) (.v 7)
private noncomputable def Bfr184:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 7)
private noncomputable def Bfr185:FQ.R:=.le (.v 2) (.k 239)
private noncomputable def Bfr186:FQ.R:=.le (.add (.k 239) (.k 1)) (.v 3)
private noncomputable def Bfr187:FQ.R:=.le (.v 12) (.mul 16 (.k 18))
private noncomputable def Bfr188:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 32402856 (.sub (.v 0) (.v 1))) (.mul 16200099 (.v 1))) (.mul (-25212982) (.v 2))) (.mul 7168036 (.v 3))) (.mul 5439055 (.sub (.v 4) (.v 5)))) (.mul (-1815003) (.v 6))) (.mul (-7198772) (.sub (.v 7) (.v 5)))) (.mul 1178919 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 1790730 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr189:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr190:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr191:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 32402856 (.sub (.v 0) (.v 1))) (.mul 16200099 (.v 1))) (.mul (-25212982) (.v 2))) (.mul 7168036 (.v 3))) (.mul 5439055 (.sub (.v 4) (.v 5)))) (.mul (-1815003) (.v 6))) (.mul (-7198772) (.sub (.v 7) (.v 5)))) (.mul 1178919 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 1790730 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 265 (.v 13))) (.k 0)
private noncomputable def Bfr192:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr193:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def Bfr194:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.k 1))
private noncomputable def Bfr195:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def Bfr196:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def Bfr197:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def Bfr198:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 5))) (.v 1))
private noncomputable def Bfr199:FQ.R:=.le (.v 2) (.k 342)
private noncomputable def Bfr200:FQ.R:=.le (.add (.k 342) (.k 1)) (.v 7)
private noncomputable def Bfr201:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.sub (.mul 3 (.v 1)) (.mul 2 (.v 6))) (.v 2))
private noncomputable def Bfr202:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 5)
private noncomputable def Bfr203:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 57))
private noncomputable def Bfr204:FQ.R:=.le (.mul 4 (.add (.k 57) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr205:FQ.R:=.le (.v 12) (.mul 16 (.k 17))
private noncomputable def Bfr206:FQ.R:=.le (.sub (.sub (.v 1) (.v 6)) (.v 2)) (.mul 2 (.neg (.k 48)))
private noncomputable def Bfr207:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 61))
private noncomputable def Bfr208:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6))
private noncomputable def Bfr209:FQ.R:=.le (.mul 4 (.add (.k 61) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr210:FQ.R:=.le (.mul 2 (.add (.neg (.k 48)) (.k 1))) (.sub (.sub (.v 4) (.v 13)) (.v 6))
private noncomputable def Bfr211:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 25))
private noncomputable def Bfr212:FQ.R:=.le (.v 5) (.v 6)
private noncomputable def Bfr213:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def Bfr214:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr215:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mulr (.v 5) 2)
private noncomputable def Bfr216:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr217:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 40))
private noncomputable def Bfr218:FQ.R:=.le (.mul 4 (.add (.k 40) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr219:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 229649499 (.sub (.v 0) (.v 1))) (.mul 104813669 (.v 1))) (.mul (-117211302) (.v 2))) (.mul 55314315 (.v 3))) (.mul 41815163 (.sub (.v 4) (.v 5)))) (.mul (-44449935) (.v 6))) (.mul (-55445416) (.sub (.v 7) (.v 5)))) (.mul 9083151 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 13774512 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr220:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 229649499 (.sub (.v 0) (.v 1))) (.mul 104813669 (.v 1))) (.mul (-117211302) (.v 2))) (.mul 55314315 (.v 3))) (.mul 41815163 (.sub (.v 4) (.v 5)))) (.mul (-44449935) (.v 6))) (.mul (-55445416) (.sub (.v 7) (.v 5)))) (.mul 9083151 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 13774512 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 13))) (.k 0)
private noncomputable def Bfr221:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr222:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr223:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr224:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr225:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.k 51))
private noncomputable def Bfr226:FQ.R:=.le (.mul 2 (.add (.k 51) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6))
private noncomputable def Bfr227:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 39))
private noncomputable def Bfr228:FQ.R:=.le (.mul 4 (.add (.k 39) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr229:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 27))
private noncomputable def Bfr230:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr231:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 42))
private noncomputable def Bfr232:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr233:FQ.R:=.le (.mul 4 (.add (.k 42) (.k 1))) (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr234:FQ.R:=.le (.v 5) (.mul 16 (.k 17))
private noncomputable def Bfr235:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def Bfr236:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr237:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def Bfr238:FQ.R:=.eq (.v 7) (.v 6)
private noncomputable def Bfr239:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr240:FQ.R:=.le (.sub (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7))) (.v 3)) (.mul 2 (.k 0))
private noncomputable def Bfr241:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 4)
private noncomputable def Bfr242:FQ.R:=.le (.v 6) (.mul 16 (.k 16))
private noncomputable def Bfr243:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr244:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr245:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr246:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def Bfr247:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def Bfr248:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def Bfr249:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr250:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr251:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def Bfr252:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 54))
private noncomputable def Bfr253:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def Bfr254:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr255:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr256:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def Bfr257:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr258:FQ.R:=.le (.k 256) (.v 8)
private noncomputable def Bfr259:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 5))
private noncomputable def Bfr260:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def Bfr261:FQ.R:=.eq (.v 9) (.mul 3 (.v 8))
private noncomputable def Bfr262:FQ.R:=.le (.mulr (.v 8) 8) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def Bfr263:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr264:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 128))
private noncomputable def Bfr265:FQ.R:=.le (.mul 4 (.add (.k 128) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr266:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 8)
private noncomputable def Bfr267:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 136))
private noncomputable def Bfr268:FQ.R:=.le (.mul 4 (.add (.k 136) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr269:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 8)
private noncomputable def Bfr270:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 144))
private noncomputable def Bfr271:FQ.R:=.le (.mul 4 (.add (.k 144) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr272:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 8)
private noncomputable def Bfr273:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 152))
private noncomputable def Bfr274:FQ.R:=.le (.mul 4 (.add (.k 152) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr275:FQ.R:=.le (.v 12) (.mul 16 (.k 19))
private noncomputable def Bfr276:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 8)
private noncomputable def Bfr277:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 160))
private noncomputable def Bfr278:FQ.R:=.le (.mul 4 (.add (.k 160) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr279:FQ.R:=.le (.v 12) (.mul 16 (.k 20))
private noncomputable def Bfr280:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 8)
private noncomputable def Bfr281:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 168))
private noncomputable def Bfr282:FQ.R:=.le (.mul 4 (.add (.k 168) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr283:FQ.R:=.le (.v 12) (.mul 16 (.k 21))
private noncomputable def Bfr284:FQ.R:=.le (.mul 16 (.add (.k 21) (.k 1))) (.v 8)
private noncomputable def Bfr285:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 176))
private noncomputable def Bfr286:FQ.R:=.le (.mul 4 (.add (.k 176) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr287:FQ.R:=.le (.v 12) (.mul 16 (.k 22))
private noncomputable def Bfr288:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 8)
private noncomputable def Bfr289:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 184))
private noncomputable def Bfr290:FQ.R:=.le (.mul 4 (.add (.k 184) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr291:FQ.R:=.le (.v 12) (.mul 16 (.k 23))
private noncomputable def Bfr292:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 8)
private noncomputable def Bfr293:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 192))
private noncomputable def Bfr294:FQ.R:=.le (.mul 16 (.add (.k 24) (.k 1))) (.v 8)
private noncomputable def Bfr295:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 200))
private noncomputable def Bfr296:FQ.R:=.le (.mul 4 (.add (.k 200) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr297:FQ.R:=.le (.v 12) (.mul 16 (.k 25))
private noncomputable def Bfr298:FQ.R:=.le (.mul 16 (.add (.k 25) (.k 1))) (.v 8)
private noncomputable def Bfr299:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 208))
private noncomputable def Bfr300:FQ.R:=.le (.mul 4 (.add (.k 208) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr301:FQ.R:=.le (.v 12) (.mul 16 (.k 26))
private noncomputable def Bfr302:FQ.R:=.le (.mul 16 (.add (.k 26) (.k 1))) (.v 8)
private noncomputable def Bfr303:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 216))
private noncomputable def Bfr304:FQ.R:=.le (.mul 16 (.add (.k 27) (.k 1))) (.v 8)
private noncomputable def Bfr305:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 224))
private noncomputable def Bfr306:FQ.R:=.le (.mul 4 (.add (.k 224) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr307:FQ.R:=.le (.v 12) (.mul 16 (.k 28))
private noncomputable def Bfr308:FQ.R:=.le (.mul 16 (.add (.k 28) (.k 1))) (.v 12)
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr244,Bfr245],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr253,Bfr245,Bfr254],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr52,Bfr53,Bfr54,Bfr55],[2,1,3,2]⟩,⟨[Bfr52,Bfr54,Bfr53,Bfr55],[2,3,1,2]⟩]
private theorem Bfrk2:FQ.allOk 3 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr155,Bfr5,Bfr19,Bfr156,Bfr24],[3,2,1,1,2]⟩]
private theorem Bfrk3:FQ.allOk 4 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr57,Bfr2,Bfr3,Bfr58,Bfr59,Bfr60,Bfr61],[2,7,3,1,1,3,2]⟩,⟨[Bfr52,Bfr88,Bfr89,Bfr90,Bfr91,Bfr92,Bfr93],[8,4,1,2,2,3,2]⟩,⟨[Bfr89,Bfr99,Bfr100,Bfr101,Bfr93],[1,2,3,2,6]⟩,⟨[Bfr89,Bfr99,Bfr101,Bfr103,Bfr104],[1,2,2,3,6]⟩,⟨[Bfr89,Bfr99,Bfr101,Bfr107,Bfr108],[1,2,2,3,6]⟩,⟨[Bfr89,Bfr99,Bfr101,Bfr111,Bfr112],[1,2,2,3,6]⟩,⟨[Bfr89,Bfr99,Bfr101,Bfr115,Bfr116],[1,2,2,3,6]⟩,⟨[Bfr89,Bfr99,Bfr101,Bfr119,Bfr120],[1,2,2,3,6]⟩,⟨[Bfr89,Bfr99,Bfr101,Bfr123,Bfr124],[1,2,2,3,6]⟩,⟨[Bfr89,Bfr99,Bfr101,Bfr127,Bfr128],[1,2,2,3,6]⟩,⟨[Bfr89,Bfr99,Bfr101,Bfr137,Bfr138],[1,2,2,3,6]⟩,⟨[Bfr89,Bfr99,Bfr101,Bfr141,Bfr142],[1,2,2,3,6]⟩,⟨[Bfr52,Bfr89,Bfr91,Bfr177,Bfr178,Bfr104],[4,3,2,2,3,2]⟩,⟨[Bfr58,Bfr195,Bfr196,Bfr89,Bfr197,Bfr198,Bfr199],[4,8,8,(-3),3,1,6]⟩,⟨[Bfr81,Bfr215,Bfr232,Bfr233,Bfr234],[8,1,2,2,2]⟩]
private theorem Bfrk4:FQ.allOk 6 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr81,Bfr4,Bfr82,Bfr83,Bfr84,Bfr85,Bfr86,Bfr87],[8,12,3,6,2,6,5,4]⟩,⟨[Bfr58,Bfr159,Bfr160,Bfr161,Bfr162,Bfr163,Bfr164],[6,2,4,2,3,3,1]⟩,⟨[Bfr2,Bfr82,Bfr84,Bfr85,Bfr174,Bfr175,Bfr176],[4,9,2,6,6,5,4]⟩,⟨[Bfr2,Bfr82,Bfr84,Bfr85,Bfr201,Bfr202,Bfr203],[16,6,3,4,4,5,6]⟩,⟨[Bfr2,Bfr82,Bfr84,Bfr85,Bfr201,Bfr206,Bfr207],[2,2,1,3,3,5,2]⟩,⟨[Bfr81,Bfr212,Bfr82,Bfr213,Bfr214,Bfr215,Bfr216,Bfr217],[2,2,(-1),(-6),2,1,3,2]⟩,⟨[Bfr58,Bfr159,Bfr160,Bfr161,Bfr162,Bfr164,Bfr163],[6,2,4,2,3,1,3]⟩]
private theorem Bfrk5:FQ.allOk 7 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr155,Bfr236,Bfr237,Bfr20,Bfr238,Bfr239,Bfr240,Bfr241,Bfr242],[9,2,6,3,8,3,2,6,8]⟩]
private theorem Bfrk6:FQ.allOk 8 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr58,Bfr159,Bfr179,Bfr180,Bfr181,Bfr182,Bfr183,Bfr184,Bfr185],[6,4,2,2,6,3,4,5,6]⟩,⟨[Bfr16,Bfr248,Bfr180,Bfr249,Bfr20,Bfr182,Bfr183,Bfr250,Bfr251,Bfr252],[47,75,3,18,73,45,60,73,99,90]⟩]
private theorem Bfrk7:FQ.allOk 9 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr258,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr264],[5,29,45,36,108,3,18,(-12),9,43,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr266,Bfr267],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr269,Bfr270],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr272,Bfr273],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr276,Bfr277],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr280,Bfr281],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr284,Bfr285],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr288,Bfr289],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr292,Bfr293],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr294,Bfr295],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr298,Bfr299],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr302,Bfr303],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr16,Bfr2,Bfr257,Bfr58,Bfr259,Bfr260,Bfr261,Bfr262,Bfr263,Bfr304,Bfr305],[5,29,45,36,3,18,(-12),9,43,108,54]⟩]
private theorem Bfrk8:FQ.allOk 10 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11],[3,6376734,5259225,20729126,10990702,80179676,17409535,3209679,6507903,525,8689433,15006419358]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr6,Bfr12,Bfr13,Bfr7,Bfr8,Bfr10,Bfr14],[1,2125578,162112077,60362651,30390301,32529737,5002139611,175,1069893,2169476,(-23830081),80179676]⟩,⟨[Bfr0,Bfr1,Bfr15,Bfr16,Bfr6,Bfr12,Bfr13,Bfr7,Bfr17,Bfr18,Bfr19,Bfr20],[1,2125578,4390744,22078556,2139436,5002139611,175,1069893,6560220,4431007,8860814,30390301]⟩,⟨[Bfr0,Bfr1,Bfr5,Bfr12,Bfr13,Bfr7,Bfr21,Bfr10,Bfr22,Bfr18,Bfr19,Bfr23,Bfr24],[1,2125578,35057084,5002139611,175,175,1069718,6560220,1069718,16339817,30538998,2169476,2527347]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr5,Bfr12,Bfr13,Bfr7,Bfr21,Bfr8,Bfr17,Bfr10,Bfr22,Bfr25],[1,2125578,15953106,32529737,5002139611,175,175,1069718,13812470,16339817,(-9779597),1069718,27982811]⟩,⟨[Bfr0,Bfr1,Bfr16,Bfr5,Bfr12,Bfr7,Bfr10,Bfr22,Bfr26,Bfr27,Bfr28,Bfr29,Bfr30],[1,2125578,2527347,32529737,5002139786,1069893,(-26119414),17409535,30538998,17409535,350,2169476,32679634]⟩,⟨[Bfr0,Bfr1,Bfr3,Bfr5,Bfr6,Bfr12,Bfr13,Bfr7,Bfr21,Bfr8,Bfr10,Bfr31,Bfr32],[2,4251156,12650584,54037359,11022115,10004279222,350,387061,1752725,4338952,23369133,18744661,10248693]⟩,⟨[Bfr188,Bfr1,Bfr15,Bfr16,Bfr189,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr17,Bfr190],[1,1790730,3623932,3592888,120,14443160,1759597,10004117555,5002357838,1178919,5438935,3648362]⟩,⟨[Bfr219,Bfr1,Bfr2,Bfr189,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr17,Bfr190,Bfr10],[1,13774512,205744,7684191,118889768,5946062,10031796555,5018166302,9083151,44449935,2366464,(-10318963)]⟩]
private theorem Bfrk9:FQ.allOk 12 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr15,Bfr2,Bfr3,Bfr5,Bfr33,Bfr13,Bfr7,Bfr21,Bfr34,Bfr17,Bfr35,Bfr36],[2,4251156,26201246,29766776,29764376,65059474,20008558444,10004279572,350,2139436,8709879,30540198,2139436,8709879]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr34,Bfr8,Bfr37,Bfr38],[3,6376734,16249402,31719828,80179676,17409535,30012837666,15006419358,3209679,9840330,6508428,10991227,9840330]⟩,⟨[Bfr219,Bfr1,Bfr15,Bfr2,Bfr3,Bfr5,Bfr33,Bfr13,Bfr7,Bfr21,Bfr34,Bfr17,Bfr35,Bfr36],[2,27549024,105359086,165987432,11892124,249671660,20063593110,10036332604,4536049,13630253,55314315,194258956,13630253,55314315]⟩,⟨[Bfr219,Bfr1,Bfr40,Bfr2,Bfr58,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr34,Bfr37,Bfr38],[6,82647072,266699610,182810036,46105146,573600664,221519462,60190779330,30108997812,54498906,125445489,139737944,125445489]⟩]
private theorem Bfrk10:FQ.allOk 13 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr39,Bfr1,Bfr40,Bfr3,Bfr41,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr34,Bfr42,Bfr19,Bfr43],[1,2125578,2169426,12742752,10991227,30390301,2139436,10004279222,5002139786,1069893,3287122,7012,9238502,3280110]⟩,⟨[Bfr39,Bfr1,Bfr5,Bfr6,Bfr33,Bfr13,Bfr44,Bfr7,Bfr34,Bfr42,Bfr45,Bfr46,Bfr19,Bfr23],[1,2125578,30390301,2139436,10015270449,5002139786,10991227,1069893,7012,7012,12742752,3280110,9238502,14912178]⟩,⟨[Bfr39,Bfr1,Bfr16,Bfr6,Bfr47,Bfr33,Bfr13,Bfr7,Bfr34,Bfr42,Bfr46,Bfr19,Bfr25,Bfr20],[6,12753468,105885294,34819070,21982454,60025675332,30012838716,6419358,42072,42072,8689433,43957708,8965898,160359352]⟩,⟨[Bfr39,Bfr1,Bfr5,Bfr47,Bfr33,Bfr13,Bfr7,Bfr34,Bfr42,Bfr48,Bfr19,Bfr49,Bfr25,Bfr24],[2,4251156,70114168,30540198,20008558444,10004279572,2139786,14024,14024,34819070,61077996,8709879,26201346,5054694]⟩,⟨[Bfr39,Bfr1,Bfr40,Bfr3,Bfr5,Bfr6,Bfr12,Bfr33,Bfr44,Bfr7,Bfr34,Bfr42,Bfr26,Bfr43],[1,2125578,2169426,12742752,30390301,2139436,5002139786,10990877,10991227,1069893,3287122,7012,9238502,3280110]⟩,⟨[Bfr39,Bfr1,Bfr40,Bfr16,Bfr5,Bfr12,Bfr7,Bfr34,Bfr42,Bfr26,Bfr50,Bfr28,Bfr51,Bfr49],[2,4251156,4338852,5054694,65059474,10004279572,2139786,14024,14024,61077996,30540198,700,34819070,8709879]⟩,⟨[Bfr39,Bfr1,Bfr3,Bfr5,Bfr6,Bfr12,Bfr7,Bfr34,Bfr42,Bfr45,Bfr46,Bfr26,Bfr28,Bfr56],[3,6376734,22754080,80179676,17409535,15006419358,3209679,21036,21036,4482949,9840330,(-5258175),1050,10991227]⟩,⟨[Bfr39,Bfr1,Bfr2,Bfr3,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr34,Bfr42,Bfr45,Bfr46,Bfr56],[3,6376734,5258175,22754080,80179676,17409535,30012837666,15006419358,3209679,21036,21036,4482949,9840330,10991227]⟩,⟨[Bfr39,Bfr1,Bfr40,Bfr3,Bfr5,Bfr6,Bfr33,Bfr13,Bfr62,Bfr7,Bfr34,Bfr42,Bfr63,Bfr64],[2,4251156,4338852,25485504,60780602,4278872,20027035448,10004279572,18477004,2139786,4445031,14024,21982454,4431007]⟩,⟨[Bfr39,Bfr1,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr34,Bfr42,Bfr45,Bfr65,Bfr66,Bfr11,Bfr28,Bfr67],[10,21255780,61492158,105156872,237955648,43376814,10698930,415282,44035028,288194,21982454,(-21982454),50021397860,3500,21809873]⟩,⟨[Bfr39,Bfr1,Bfr3,Bfr5,Bfr7,Bfr21,Bfr34,Bfr45,Bfr68,Bfr66,Bfr19,Bfr11,Bfr28,Bfr69,Bfr70],[6,12753468,63211742,195178422,1050,6418308,235099,19663078,32679634,104457210,100359168,30012838716,2100,26129637,78153812]⟩,⟨[Bfr39,Bfr3,Bfr5,Bfr6,Bfr7,Bfr34,Bfr45,Bfr68,Bfr65,Bfr66,Bfr19,Bfr11,Bfr28,Bfr71,Bfr72],[12,130550221,324804549,38966253,12838716,17114752,9069782,21809873,13293021,52136598,17810877,60025677432,4200,(-8557376),(-25506936)]⟩,⟨[Bfr39,Bfr3,Bfr5,Bfr6,Bfr7,Bfr73,Bfr34,Bfr45,Bfr68,Bfr65,Bfr66,Bfr19,Bfr11,Bfr28,Bfr74],[12,130550221,324804549,38966253,12838716,25506936,165192,9069782,21809873,13293021,52136598,17810877,60025677432,4200,(-8557376)]⟩,⟨[Bfr39,Bfr3,Bfr5,Bfr6,Bfr7,Bfr73,Bfr34,Bfr45,Bfr68,Bfr65,Bfr66,Bfr19,Bfr11,Bfr28,Bfr75],[12,130550221,324804549,38966253,12838716,16949560,17279944,9069782,21809873,13293021,52136598,17810877,60025677432,4200,8557376]⟩,⟨[Bfr39,Bfr1,Bfr40,Bfr2,Bfr3,Bfr5,Bfr6,Bfr76,Bfr21,Bfr34,Bfr42,Bfr66,Bfr11,Bfr77,Bfr67],[10,21255780,21694260,61492158,105445066,259938102,65359268,3500,10698930,415282,44035028,(-21982454),50021397860,32681384,21809873]⟩,⟨[Bfr39,Bfr1,Bfr3,Bfr5,Bfr76,Bfr21,Bfr34,Bfr45,Bfr68,Bfr66,Bfr19,Bfr11,Bfr77,Bfr69,Bfr70],[6,12753468,63211742,195178422,2100,6419358,235099,19663078,32679634,104457210,100359168,30012838716,1050,26129637,78153812]⟩,⟨[Bfr39,Bfr40,Bfr3,Bfr5,Bfr6,Bfr76,Bfr21,Bfr34,Bfr68,Bfr66,Bfr19,Bfr11,Bfr77,Bfr71,Bfr72],[12,4223239,139620003,338097570,52259274,4200,12838716,17114752,21809873,52136598,17810877,60025677432,26131737,(-8557376),(-25506936)]⟩,⟨[Bfr39,Bfr40,Bfr3,Bfr5,Bfr6,Bfr76,Bfr21,Bfr73,Bfr34,Bfr68,Bfr66,Bfr19,Bfr11,Bfr77,Bfr74],[12,4223239,139620003,338097570,52259274,4200,12838716,25506936,165192,21809873,52136598,17810877,60025677432,26131737,(-8557376)]⟩,⟨[Bfr39,Bfr40,Bfr3,Bfr5,Bfr6,Bfr76,Bfr21,Bfr73,Bfr34,Bfr68,Bfr66,Bfr19,Bfr11,Bfr77,Bfr75],[12,4223239,139620003,338097570,52259274,4200,12838716,16949560,17279944,21809873,52136598,17810877,60025677432,26131737,8557376]⟩,⟨[Bfr39,Bfr1,Bfr2,Bfr3,Bfr5,Bfr6,Bfr12,Bfr13,Bfr7,Bfr34,Bfr42,Bfr45,Bfr65,Bfr66,Bfr67],[10,21255780,61492158,105156872,237955648,43376814,50021396110,1750,10698930,415282,44035028,288194,21982454,(-21982454),21809873]⟩,⟨[Bfr39,Bfr1,Bfr40,Bfr5,Bfr12,Bfr13,Bfr7,Bfr34,Bfr66,Bfr19,Bfr78,Bfr79,Bfr69,Bfr70,Bfr80],[4,8502312,2071366,130118948,20008558444,700,4279572,8910508,21688407,117101298,29764376,5054694,17419758,43348766,13130663]⟩,⟨[Bfr39,Bfr1,Bfr40,Bfr3,Bfr5,Bfr12,Bfr13,Bfr7,Bfr66,Bfr94,Bfr19,Bfr78,Bfr69,Bfr70,Bfr95],[6,12753468,52114498,11097244,195178422,30012837666,1050,6419358,39097942,26261326,67091440,39097942,26129637,78153812,235099]⟩,⟨[Bfr39,Bfr40,Bfr3,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr34,Bfr65,Bfr66,Bfr19,Bfr78,Bfr71,Bfr72],[6,10855624,37095192,145077980,2158832,30012837666,1050,6419358,8557376,23970805,4258426,41620248,21809873,(-4278688),(-12753468)]⟩,⟨[Bfr39,Bfr2,Bfr3,Bfr5,Bfr6,Bfr12,Bfr13,Bfr7,Bfr73,Bfr34,Bfr45,Bfr65,Bfr66,Bfr74,Bfr96],[10,61492158,105156872,237955648,43376814,50021396110,1750,10698930,21255780,21947533,288194,21982454,(-21982454),(-65290808),21809873]⟩,⟨[Bfr39,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr34,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr97,Bfr98],[16,507500236,12975556,80034233776,2800,17118288,34009248,124455214,66254611,429478524,104010582,7243220,98387782,56703476,62117479]⟩,⟨[Bfr39,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr97,Bfr95,Bfr102],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[Bfr39,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr97,Bfr105,Bfr106],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[Bfr39,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr97,Bfr109,Bfr110],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[Bfr39,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr97,Bfr113,Bfr114],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[Bfr39,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr97,Bfr117,Bfr118],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[Bfr39,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr97,Bfr121,Bfr122],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[Bfr39,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr97,Bfr125,Bfr126],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩]
private theorem Bfrk11:FQ.allOk 14 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr39,Bfr2,Bfr129,Bfr5,Bfr12,Bfr13,Bfr7,Bfr73,Bfr45,Bfr65,Bfr66,Bfr78,Bfr74,Bfr130,Bfr131],[10,68008872,16231006,192406596,50021396110,1750,10698930,21255780,107617304,66445387,(-8166618),28717791,(-37659136),91721628,45791984]⟩,⟨[Bfr39,Bfr40,Bfr5,Bfr12,Bfr13,Bfr21,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr132,Bfr97,Bfr133,Bfr134],[4,58873590,130118948,20008558444,700,4279572,20618514,117101298,27624590,5054694,35540772,2834104,9249587,16340342,32625620]⟩,⟨[Bfr39,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr97,Bfr135,Bfr136],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[Bfr39,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr97,Bfr139,Bfr140],[16,507500236,12975556,80034233776,2800,17118288,34009248,66254611,429478524,104010582,7243220,98387782,56703476,124455214,62117479]⟩,⟨[Bfr39,Bfr2,Bfr129,Bfr5,Bfr12,Bfr13,Bfr7,Bfr73,Bfr45,Bfr65,Bfr66,Bfr78,Bfr74,Bfr143,Bfr144],[10,68008872,16231006,192406596,50021396110,1750,10698930,21255780,107617304,66445387,(-8166618),28717791,(-37659136),91721628,45791984]⟩,⟨[Bfr39,Bfr40,Bfr5,Bfr12,Bfr13,Bfr21,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr132,Bfr97,Bfr145,Bfr146],[4,58873590,130118948,20008558444,700,4279572,20618514,117101298,27624590,5054694,35540772,2834104,9249587,16340342,32625620]⟩,⟨[Bfr39,Bfr3,Bfr5,Bfr12,Bfr13,Bfr7,Bfr73,Bfr66,Bfr19,Bfr78,Bfr79,Bfr74,Bfr97,Bfr147,Bfr148],[6,2071366,195178422,30012837666,1050,6419358,12753468,39097942,172544898,43610881,8617724,65400344,26129637,13130663,82596]⟩,⟨[Bfr39,Bfr40,Bfr2,Bfr3,Bfr129,Bfr12,Bfr13,Bfr7,Bfr73,Bfr65,Bfr66,Bfr74,Bfr149,Bfr150,Bfr151],[6,207295596,387137196,180014340,90721212,30012837666,1050,6419358,12753468,97589211,(-91007240),(-194810020),41298,97261885,71459574]⟩,⟨[Bfr39,Bfr3,Bfr129,Bfr5,Bfr12,Bfr13,Bfr7,Bfr73,Bfr68,Bfr66,Bfr19,Bfr79,Bfr74,Bfr149,Bfr152],[12,193415506,14829250,390356844,60025675332,2100,12838716,25506936,72643046,232219387,170145204,2907266,148275510,26212233,52259274]⟩,⟨[Bfr39,Bfr40,Bfr3,Bfr5,Bfr6,Bfr12,Bfr13,Bfr7,Bfr73,Bfr34,Bfr65,Bfr66,Bfr19,Bfr78,Bfr75],[6,17274982,37095192,151497338,8578190,30012837666,1050,6419358,8474780,8639972,17551447,4258426,41620248,21809873,4278688]⟩,⟨[Bfr39,Bfr1,Bfr40,Bfr16,Bfr2,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr34,Bfr42,Bfr66,Bfr153,Bfr67],[2,4251156,69701620,5056094,36963356,32378790,32680684,10004279222,350,2139786,13155610,61097220,(-30541598),32681384,23970805]⟩,⟨[Bfr39,Bfr1,Bfr40,Bfr5,Bfr12,Bfr13,Bfr7,Bfr21,Bfr34,Bfr68,Bfr66,Bfr19,Bfr154,Bfr69,Bfr70],[6,12753468,104649152,195178422,30012837666,1050,1050,6418308,235099,32679634,104457210,224671398,41437410,26129637,78153812]⟩,⟨[Bfr39,Bfr40,Bfr5,Bfr6,Bfr12,Bfr13,Bfr7,Bfr34,Bfr68,Bfr65,Bfr66,Bfr19,Bfr154,Bfr71,Bfr72],[24,400720445,649609098,77932506,120051350664,4200,25677432,34229504,43619746,26586042,104273196,454481763,139620003,(-17114752),(-51013872)]⟩,⟨[Bfr39,Bfr40,Bfr16,Bfr2,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr34,Bfr66,Bfr153,Bfr74,Bfr96],[2,69701620,5056094,36963356,32378790,32680684,10004279222,350,2139786,4251156,23998337,(-30541598),32681384,(-65348376),23970805]⟩,⟨[Bfr39,Bfr16,Bfr12,Bfr13,Bfr7,Bfr21,Bfr73,Bfr34,Bfr68,Bfr66,Bfr19,Bfr154,Bfr74,Bfr97,Bfr20],[18,376236962,90038512998,3150,3150,19254924,38260404,247788,98038902,313371630,569365042,19663078,196201032,78388911,585535266]⟩,⟨[Bfr39,Bfr40,Bfr5,Bfr6,Bfr12,Bfr13,Bfr7,Bfr73,Bfr34,Bfr68,Bfr65,Bfr66,Bfr19,Bfr154,Bfr75],[24,400720445,649609098,77932506,120051350664,4200,25677432,33899120,34559888,43619746,26586042,104273196,454481763,139620003,17114752]⟩,⟨[Bfr39,Bfr1,Bfr2,Bfr3,Bfr6,Bfr12,Bfr13,Bfr21,Bfr34,Bfr42,Bfr45,Bfr157,Bfr66,Bfr158,Bfr67],[2,4251156,324224154,64342932,65059474,10004279222,350,2139786,13155610,125854800,60721322,32378790,(-62920388),65060174,56349595]⟩,⟨[Bfr39,Bfr1,Bfr5,Bfr12,Bfr13,Bfr21,Bfr34,Bfr45,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr165,Bfr166],[48,102027744,1561427376,240102701328,8400,51354864,159906647,662990160,261434272,1025288706,802881744,303852609,751651180,126426284,189631026]⟩,⟨[Bfr39,Bfr1,Bfr3,Bfr5,Bfr12,Bfr13,Bfr21,Bfr45,Bfr66,Bfr167,Bfr19,Bfr69,Bfr70,Bfr168,Bfr169],[10,21255780,127141426,325297370,50021396110,1750,10698930,10981524,(-5642462),32679284,167267030,35378699,119362092,16341392,13225995]⟩,⟨[Bfr39,Bfr1,Bfr5,Bfr12,Bfr13,Bfr21,Bfr45,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr95,Bfr170,Bfr171],[8,17004624,260237896,40017116888,1400,40163615,78893889,33037555,107670409,165418095,34839516,83134502,21384046,31605871,31604471]⟩,⟨[Bfr39,Bfr1,Bfr3,Bfr5,Bfr12,Bfr13,Bfr172,Bfr45,Bfr68,Bfr167,Bfr19,Bfr69,Bfr70,Bfr95,Bfr173],[6,12753468,63211742,195178422,30012837666,1050,4027413,30108799,1342471,20891442,89913447,26129637,78153812,235099,10446771]⟩,⟨[Bfr39,Bfr1,Bfr3,Bfr5,Bfr12,Bfr13,Bfr21,Bfr45,Bfr68,Bfr66,Bfr19,Bfr70,Bfr165,Bfr186,Bfr187],[3,6376734,14185413,97589211,15006418833,525,3209679,1121835,7629763,26098968,76309746,21657148,350,26129637,21657148]⟩,⟨[Bfr39,Bfr1,Bfr3,Bfr5,Bfr12,Bfr13,Bfr21,Bfr45,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr165,Bfr109],[6,12753468,63210342,195178422,30012837666,1050,6419358,19663428,32679284,104457210,100360218,26129637,78153812,700,235099]⟩,⟨[Bfr39,Bfr2,Bfr3,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr34,Bfr45,Bfr68,Bfr66,Bfr158,Bfr71,Bfr72],[6,30292167,71921621,169048785,26129637,30012837666,1050,6419358,8557376,37085986,23970805,52200036,26131737,(-4278688),(-12753468)]⟩,⟨[Bfr39,Bfr2,Bfr3,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr34,Bfr45,Bfr66,Bfr158,Bfr74,Bfr151],[2,129951414,31964142,32378790,32680684,10004279222,350,2139786,4251156,27532,28342532,(-30541598),32681384,(-65348376),23970805]⟩,⟨[Bfr39,Bfr3,Bfr5,Bfr12,Bfr13,Bfr21,Bfr73,Bfr34,Bfr45,Bfr68,Bfr66,Bfr19,Bfr158,Bfr74,Bfr152],[6,63211742,195178422,30012837666,1050,6419358,12753468,26212233,19666228,32680684,104459310,100356018,2100,65400344,26129637]⟩,⟨[Bfr39,Bfr2,Bfr3,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr34,Bfr45,Bfr68,Bfr66,Bfr158,Bfr75],[6,30292167,71921621,169048785,26129637,30012837666,1050,6419358,8474780,8639972,37085986,23970805,52200036,26131737,4278688]⟩,⟨[Bfr39,Bfr1,Bfr40,Bfr3,Bfr5,Bfr6,Bfr12,Bfr7,Bfr34,Bfr42,Bfr66,Bfr26,Bfr27,Bfr28,Bfr67],[10,21255780,21694260,105445066,259938102,65359268,50021397860,10698930,415282,44035028,(-21982454),(-61492158),(-21982454),3500,21809873]⟩,⟨[Bfr39,Bfr1,Bfr40,Bfr3,Bfr5,Bfr12,Bfr21,Bfr34,Bfr66,Bfr94,Bfr26,Bfr27,Bfr28,Bfr69,Bfr70],[6,12753468,13016556,50195186,195178422,30012838716,6419358,235099,39097942,65359268,(-128398270),32678584,2100,26129637,78153812]⟩,⟨[Bfr39,Bfr40,Bfr3,Bfr5,Bfr6,Bfr12,Bfr7,Bfr21,Bfr34,Bfr66,Bfr94,Bfr26,Bfr28,Bfr71,Bfr72],[6,13016556,58905065,169048785,26129637,30012838716,2160932,4258426,8557376,4258426,21809873,(-67429117),2100,(-4278688),(-12753468)]⟩,⟨[Bfr39,Bfr40,Bfr3,Bfr5,Bfr6,Bfr12,Bfr7,Bfr21,Bfr73,Bfr34,Bfr66,Bfr94,Bfr26,Bfr28,Bfr74],[6,13016556,58905065,169048785,26129637,30012838716,2160932,4258426,12753468,82596,4258426,21809873,(-67429117),2100,(-4278688)]⟩,⟨[Bfr39,Bfr40,Bfr3,Bfr5,Bfr6,Bfr12,Bfr7,Bfr73,Bfr34,Bfr66,Bfr94,Bfr26,Bfr27,Bfr28,Bfr75],[6,13016556,58905065,169048785,26129637,30012838716,6419358,8474780,8639972,4258426,21809873,(-67429117),4258426,2100,4278688]⟩]
private theorem Bfrk12:FQ.allOk 14 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr191,Bfr1,Bfr40,Bfr16,Bfr41,Bfr5,Bfr6,Bfr33,Bfr13,Bfr62,Bfr7,Bfr34,Bfr42,Bfr43],[2,3581460,3629906,7186016,18175314,28886080,3519434,20044583338,10004715676,36348228,2357838,5439585,530,5439055]⟩,⟨[Bfr191,Bfr1,Bfr16,Bfr5,Bfr33,Bfr13,Bfr62,Bfr192,Bfr7,Bfr34,Bfr42,Bfr45,Bfr51,Bfr49],[1,1790730,14385146,16202757,10031145490,5002357838,14420844,12607091,1178919,265,265,10792138,14366808,3584018]⟩,⟨[Bfr191,Bfr1,Bfr16,Bfr189,Bfr5,Bfr6,Bfr33,Bfr13,Bfr192,Bfr7,Bfr34,Bfr42,Bfr46,Bfr19],[1,1790730,2378742,1214266,13842353,2360404,10005932508,5002357838,1814953,1178919,265,265,1204918,15771366]⟩,⟨[Bfr191,Bfr1,Bfr16,Bfr5,Bfr6,Bfr12,Bfr7,Bfr34,Bfr42,Bfr45,Bfr46,Bfr26,Bfr28,Bfr56],[2,3581460,15672986,22827642,9577872,10004715676,2357838,530,530,2428532,5439055,9685944,1196242,6058438]⟩,⟨[Bfr191,Bfr1,Bfr40,Bfr16,Bfr5,Bfr6,Bfr33,Bfr13,Bfr62,Bfr7,Bfr34,Bfr42,Bfr63,Bfr64],[1,1790730,1814953,3593008,14443040,1759717,10022291669,5002357838,18174114,1178919,1824566,265,9087657,1824301]⟩,⟨[Bfr191,Bfr1,Bfr16,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr172,Bfr34,Bfr42,Bfr65,Bfr66,Bfr19,Bfr67],[5,8953650,27052697,44965121,17899134,50020587775,25011789190,5907487,12892,69021,18176639,9074765,(-9087657),18169314,9053809]⟩,⟨[Bfr191,Bfr1,Bfr15,Bfr16,Bfr5,Bfr193,Bfr7,Bfr21,Bfr34,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr11],[6,10744380,16084181,16278897,97216542,1196242,598121,6475393,7814,26973899,86200848,150081650,21504108,64504510,30014147028]⟩,⟨[Bfr191,Bfr1,Bfr16,Bfr5,Bfr12,Bfr13,Bfr7,Bfr34,Bfr68,Bfr66,Bfr94,Bfr19,Bfr69,Bfr70,Bfr78],[6,10744380,32363078,97216542,30012352665,1794363,7073514,7814,21571384,75395818,123364,150784436,21504108,64504510,10681666]⟩,⟨[Bfr191,Bfr1,Bfr16,Bfr5,Bfr12,Bfr13,Bfr7,Bfr21,Bfr34,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr154],[18,32233140,81005053,291649626,90037057995,5383089,5383089,15837453,23442,80921697,258602544,469917857,64512324,193513530,16084181]⟩,⟨[Bfr191,Bfr1,Bfr5,Bfr12,Bfr13,Bfr21,Bfr34,Bfr45,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr158,Bfr194],[6,10744380,97216542,30012352665,1794363,7073514,7814,86193426,61131340,138334191,65084466,21504108,64504510,52133343,16181539]⟩,⟨[Bfr191,Bfr1,Bfr15,Bfr16,Bfr5,Bfr12,Bfr13,Bfr21,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr200,Bfr169],[6,10744380,16682302,14484534,97216542,30012352665,1794363,7073514,27572020,89789574,151277892,21504108,69289478,3588726,4777154]⟩,⟨[Bfr191,Bfr1,Bfr15,Bfr16,Bfr5,Bfr12,Bfr13,Bfr21,Bfr66,Bfr167,Bfr19,Bfr69,Bfr70,Bfr204,Bfr205],[10,17907300,2245038,30122100,162027570,50020587775,2990605,11789190,(-4389304),26375778,252129820,27750933,96721854,16178494,13469055]⟩,⟨[Bfr191,Bfr1,Bfr15,Bfr16,Bfr5,Bfr12,Bfr13,Bfr21,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr208,Bfr209],[10,17907300,27762162,30122100,162027570,50020587775,2990605,11789190,43959630,143652452,252129820,35832366,107497098,1983318,15628]⟩,⟨[Bfr191,Bfr1,Bfr15,Bfr16,Bfr5,Bfr12,Bfr13,Bfr21,Bfr66,Bfr167,Bfr19,Bfr69,Bfr70,Bfr105,Bfr210],[10,17907300,66959014,30122100,162027570,50020587775,2990605,11789190,11789190,26375778,252129820,35840180,96721854,10798686,32356988]⟩,⟨[Bfr191,Bfr16,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr34,Bfr68,Bfr65,Bfr66,Bfr94,Bfr19,Bfr71,Bfr72],[3,14424724,36029014,8924851,30012352665,15007073514,3536757,3584158,3617656,1827203,9025765,1818497,25356742,(-1792079),(-5372190)]⟩,⟨[Bfr191,Bfr16,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr73,Bfr34,Bfr68,Bfr65,Bfr66,Bfr94,Bfr19,Bfr74],[3,14424724,36029014,8924851,30012352665,15007073514,3536757,5372190,4047,3617656,1827203,9025765,1818497,25356742,(-1792079)]⟩,⟨[Bfr191,Bfr16,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr172,Bfr73,Bfr34,Bfr68,Bfr65,Bfr66,Bfr19,Bfr75],[6,27030951,73876525,19668199,60024705330,30014147028,10710508,3636994,7160222,7176410,9053809,1835909,21688524,65261460,3584158]⟩,⟨[Bfr191,Bfr1,Bfr16,Bfr5,Bfr6,Bfr12,Bfr7,Bfr34,Bfr42,Bfr45,Bfr66,Bfr26,Bfr27,Bfr28,Bfr211],[2,3581460,32541838,25237478,7168036,10004715676,2357838,3649132,3649132,14477712,(-1824301),7276108,7229508,1196242,9053809]⟩,⟨[Bfr191,Bfr1,Bfr40,Bfr16,Bfr5,Bfr6,Bfr12,Bfr7,Bfr42,Bfr66,Bfr26,Bfr27,Bfr28,Bfr67,Bfr218],[2,3581460,3721934,10857890,21634360,10771154,10004715676,2357838,7252250,(-3625860),7341348,(-3579846),1196242,3626125,46014]⟩,⟨[Bfr191,Bfr1,Bfr40,Bfr16,Bfr5,Bfr12,Bfr21,Bfr34,Bfr66,Bfr94,Bfr26,Bfr27,Bfr28,Bfr69,Bfr70],[3,5372190,5444859,21626398,48608271,15007073514,3536757,3907,16126525,26973899,(-32256650),12589768,1794363,10752054,32252255]⟩,⟨[Bfr191,Bfr40,Bfr16,Bfr5,Bfr6,Bfr12,Bfr7,Bfr21,Bfr34,Bfr66,Bfr94,Bfr26,Bfr28,Bfr71,Bfr72],[3,5444859,18042380,37856217,10752054,15007073514,1746304,1790453,3584158,1790453,9053809,(-3584506),1794363,(-1792079),(-5372190)]⟩,⟨[Bfr191,Bfr40,Bfr16,Bfr5,Bfr6,Bfr12,Bfr7,Bfr73,Bfr34,Bfr66,Bfr26,Bfr27,Bfr28,Bfr74,Bfr96],[5,9074765,27052697,54039886,26973899,25011789190,5894595,8953650,9060554,(-9087657),18169314,(-9087657),2990605,(-27130289),9053809]⟩,⟨[Bfr191,Bfr40,Bfr16,Bfr5,Bfr12,Bfr21,Bfr73,Bfr34,Bfr66,Bfr94,Bfr26,Bfr27,Bfr28,Bfr74,Bfr97],[3,5444859,21626398,48608271,15007073514,3536757,5372190,4047,16126525,26973899,(-32256650),12589768,1794363,26880065,10752054]⟩,⟨[Bfr191,Bfr40,Bfr16,Bfr5,Bfr6,Bfr12,Bfr7,Bfr73,Bfr34,Bfr66,Bfr94,Bfr26,Bfr27,Bfr28,Bfr75],[3,5444859,18042380,37856217,10752054,15007073514,3536757,3580111,3588205,1790453,9053809,(-3584506),1790453,1794363,1792079]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr16,Bfr41,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr34,Bfr42,Bfr19,Bfr43],[2,27549024,88899770,15368382,139737944,222411154,27260506,20063593110,10036332604,18166302,41815263,100,125380580,41815163]⟩,⟨[Bfr220,Bfr1,Bfr16,Bfr4,Bfr5,Bfr47,Bfr33,Bfr13,Bfr7,Bfr34,Bfr42,Bfr221,Bfr19,Bfr49],[2,27549024,209627338,105359186,249671660,88899770,20063593110,10036332604,18166302,100,100,221519462,234422604,55314315]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr16,Bfr5,Bfr6,Bfr12,Bfr7,Bfr34,Bfr42,Bfr46,Bfr26,Bfr50,Bfr28],[6,82647072,266699310,185843090,527495518,221519462,30108997812,54498906,300,300,55576517,(-182810036),139737944,27216294]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr2,Bfr6,Bfr33,Bfr13,Bfr7,Bfr34,Bfr42,Bfr46,Bfr222,Bfr223,Bfr20],[2,27549024,88899770,377976060,153099666,20063593110,10036332604,18166302,100,100,41815163,125839160,111940376,96571994]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr2,Bfr5,Bfr6,Bfr47,Bfr33,Bfr13,Bfr7,Bfr34,Bfr42,Bfr46,Bfr24],[6,82647072,126961366,182810036,713338608,221519462,139737944,60190779330,30108997812,54498906,300,300,55576517,185843090]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr16,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr34,Bfr42,Bfr46,Bfr222,Bfr224],[2,27549024,88899770,92416036,191066009,58605651,20063593110,10036332604,18166302,100,100,41815163,31345145,77047654]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr58,Bfr5,Bfr6,Bfr33,Bfr13,Bfr62,Bfr7,Bfr34,Bfr42,Bfr63,Bfr64],[2,27549024,88899770,15368382,237779536,27260506,20188973690,10036332604,125380580,18166302,28053909,100,139737944,28053809]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr2,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr34,Bfr42,Bfr65,Bfr66,Bfr67,Bfr225],[6,82647072,96224602,554496216,155809338,35676372,60190779330,30108997812,54498906,43953592,340949716,278764635,(-278764635),148498062,108289927]⟩]
private theorem Bfrk13:FQ.allOk 14 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr220,Bfr1,Bfr16,Bfr2,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr21,Bfr42,Bfr66,Bfr67,Bfr226,Bfr227],[7,96421584,242205991,162500270,628105964,245744846,70222575885,35127164114,25498478,38083579,15921068,126451998,7960534,134412357,88368419]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr2,Bfr5,Bfr6,Bfr33,Bfr13,Bfr21,Bfr73,Bfr42,Bfr66,Bfr67,Bfr228,Bfr169],[12,994537528,444351388,220289656,1091323640,406706320,120381558660,60217995624,108997812,165294144,408438028,(-121571642),190105157,230569454,137066430]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr16,Bfr2,Bfr5,Bfr6,Bfr33,Bfr13,Bfr21,Bfr42,Bfr66,Bfr67,Bfr95,Bfr229],[6,82647072,36129856,222175694,110144828,545661820,203353160,60190779330,30108997812,54498906,121571942,(-60785821),37410215,46751512,115284727]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr2,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr42,Bfr65,Bfr66,Bfr67,Bfr230,Bfr231],[4,55098048,36972744,369664144,103872892,23784248,40127186220,20072665208,36332604,155106526,185843090,(-77553163),77553263,65399037,42890890]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr16,Bfr2,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr42,Bfr65,Bfr66,Bfr67,Bfr105],[10,137745120,304760906,216579854,491000652,692841938,276040474,100317965550,50181663020,90831510,279476388,139737944,(-139737944),139206843,1062702]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr16,Bfr5,Bfr193,Bfr7,Bfr21,Bfr34,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr11],[6,82647072,58810101,5214387,749014980,9072098,4536049,49962857,269199,207889209,664558386,694195714,165942945,497559636,30108997812]⟩,⟨[Bfr220,Bfr1,Bfr16,Bfr5,Bfr12,Bfr13,Bfr7,Bfr34,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr78,Bfr79],[6,82647072,6898412,749014980,30095389665,13608147,54498906,269199,166998450,582776868,642773686,165942945,497559636,21287392,60494126]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr16,Bfr129,Bfr12,Bfr13,Bfr7,Bfr34,Bfr42,Bfr66,Bfr19,Bfr69,Bfr20,Bfr235],[2,27549024,88899770,459298998,194258956,10031796555,4536049,18166302,554460957,388518012,(-194258956),234422604,55314315,249671660,415778418]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr243,Bfr20,Bfr95],[6,82647072,72440354,713338608,30095389665,13608147,54498906,221519462,664558386,703267812,165942945,497559636,27260506,749014980,269199]⟩,⟨[Bfr220,Bfr1,Bfr16,Bfr5,Bfr12,Bfr13,Bfr7,Bfr34,Bfr66,Bfr19,Bfr69,Bfr70,Bfr153,Bfr165,Bfr246],[2,27549024,309013410,249671660,10031796555,4536049,18166302,89733,271212498,284115640,55314315,165853212,49693036,188285842,320905534]⟩,⟨[Bfr220,Bfr1,Bfr16,Bfr5,Bfr12,Bfr13,Bfr21,Bfr34,Bfr66,Bfr19,Bfr69,Bfr70,Bfr154,Bfr247,Bfr79],[6,82647072,173896862,749014980,30095389665,13608147,54498906,269199,248779968,475775236,165942945,497559636,188285842,221497356,415778418]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr16,Bfr5,Bfr12,Bfr13,Bfr21,Bfr66,Bfr167,Bfr19,Bfr69,Bfr70,Bfr168,Bfr169],[4,55098048,114602472,12548356,499343320,20063593110,9072098,36332604,(-13410126),81341264,468845208,85757265,298544604,49742730,41272809]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr5,Bfr12,Bfr13,Bfr21,Bfr68,Bfr66,Bfr167,Bfr19,Bfr69,Bfr70,Bfr95,Bfr255],[2,27549024,17865238,249671660,10031796555,4536049,11892124,64082016,204138172,3476258,234422604,55314315,165853212,89733,6274178]⟩,⟨[Bfr220,Bfr1,Bfr5,Bfr12,Bfr13,Bfr21,Bfr34,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr158,Bfr165,Bfr166],[6,82647072,749014980,30095389665,13608147,54498906,13308479,209627338,689616789,703267812,173766513,507991060,9411267,16366433,15647136]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr5,Bfr12,Bfr13,Bfr21,Bfr66,Bfr167,Bfr19,Bfr69,Bfr70,Bfr256,Bfr168,Bfr169],[4,55098048,95779938,499343320,20063593110,9072098,36332604,(-13410126),81341264,462571030,85757265,298544604,6274178,49742730,41272809]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr5,Bfr12,Bfr13,Bfr21,Bfr68,Bfr66,Bfr19,Bfr69,Bfr70,Bfr256,Bfr165,Bfr95],[6,82647072,26040251,749014980,30095389665,13608147,54498906,203353160,664558386,693856545,165942945,497559636,9411267,9072098,269199]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr34,Bfr68,Bfr65,Bfr66,Bfr19,Bfr71,Bfr72],[4,103343450,58790573,360660881,82574821,40127186220,20072665208,36332604,36802608,46402281,28053809,111153034,26330688,(-18401304),(-55098048)]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr2,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr73,Bfr34,Bfr65,Bfr66,Bfr74,Bfr96],[10,304760906,216579854,491000652,692841938,276040474,100317965550,50181663020,90831510,137745120,139471503,139737944,(-139737944),(-417221508),139206843]⟩,⟨[Bfr220,Bfr40,Bfr5,Bfr6,Bfr193,Bfr7,Bfr73,Bfr34,Bfr68,Bfr65,Bfr66,Bfr19,Bfr74,Bfr243,Bfr11],[6,105296700,461877560,44748470,9072098,54498906,82647072,158796,98998708,121194475,166729551,30423934,(-27601956),58790573,30108997812]⟩,⟨[Bfr220,Bfr16,Bfr6,Bfr12,Bfr13,Bfr7,Bfr73,Bfr34,Bfr65,Bfr66,Bfr19,Bfr74,Bfr78,Bfr20,Bfr23],[2,256128008,18086270,10031796555,4536049,18166302,27549024,52932,37228045,9174236,13165344,(-9200652),46402281,157129300,98074006]⟩,⟨[Bfr220,Bfr16,Bfr129,Bfr12,Bfr13,Bfr7,Bfr73,Bfr34,Bfr66,Bfr19,Bfr74,Bfr97,Bfr79,Bfr20,Bfr25],[2,182113386,55666150,10031796555,4536049,18166302,27549024,52932,82926656,95829798,138304188,55314315,138592806,249671660,188285842]⟩,⟨[Bfr220,Bfr40,Bfr5,Bfr12,Bfr13,Bfr7,Bfr73,Bfr34,Bfr65,Bfr66,Bfr19,Bfr74,Bfr97,Bfr78,Bfr24],[4,232320552,584601096,20063593110,9072098,36332604,55098048,105864,83499225,54521012,134848308,53943776,27129405,138020237,252256226]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr265,Bfr169],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr268,Bfr205],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr271,Bfr187],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr274,Bfr275],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr278,Bfr279],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr282,Bfr283],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr286,Bfr287],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr290,Bfr291],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr133,Bfr134],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr296,Bfr297],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩]
private theorem Bfrk14:FQ.allOk 14 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc15:List FQ.C:=[⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr300,Bfr301],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr145,Bfr146],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr68,Bfr66,Bfr19,Bfr74,Bfr132,Bfr243,Bfr20,Bfr306,Bfr307],[6,957469394,713338608,30095389665,13608147,54498906,221519462,332672496,703267812,221204328,27549024,248517766,749014980,331885890,663612984]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr12,Bfr13,Bfr7,Bfr73,Bfr68,Bfr65,Bfr66,Bfr19,Bfr74,Bfr243,Bfr20,Bfr308],[6,72440354,381452718,30095389665,13608147,54498906,82647072,110890832,165942945,166729551,39496032,(-27601956),82574821,417129090,158796]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr5,Bfr6,Bfr193,Bfr21,Bfr73,Bfr34,Bfr68,Bfr66,Bfr19,Bfr74,Bfr165,Bfr11],[18,503780144,527080143,1749216105,497828835,27216294,163496718,247941216,476388,121302743,500188653,91271802,(-82805868),175015043,90326993436]⟩,⟨[Bfr220,Bfr15,Bfr16,Bfr5,Bfr33,Bfr13,Bfr7,Bfr73,Bfr34,Bfr66,Bfr19,Bfr74,Bfr97,Bfr165,Bfr246],[2,49693036,209627338,249671660,20063593110,10036332604,18166302,27549024,52932,221519462,234422604,138304188,55314315,138592806,221519462]⟩,⟨[Bfr220,Bfr15,Bfr16,Bfr2,Bfr5,Bfr6,Bfr12,Bfr13,Bfr21,Bfr73,Bfr34,Bfr66,Bfr74,Bfr247,Bfr79],[2,3904792,6194146,33236937,194357345,55314315,10031796555,4536049,18166302,27549024,52932,9174236,(-9200652),55394347,46402281]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr2,Bfr5,Bfr6,Bfr12,Bfr13,Bfr73,Bfr34,Bfr66,Bfr74,Bfr247,Bfr151,Bfr255],[10,444498850,216579854,491000652,832579882,415778418,50158982775,22680245,137745120,264660,(-139737944),(-417221508),139737944,139206843,90831510]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr5,Bfr12,Bfr13,Bfr21,Bfr73,Bfr34,Bfr68,Bfr66,Bfr19,Bfr74,Bfr247,Bfr152],[2,19603367,1738129,249671660,10031796555,4536049,18166302,27549024,55367247,69296403,221519462,234422604,138304188,4536049,55314315]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr5,Bfr6,Bfr33,Bfr13,Bfr7,Bfr73,Bfr34,Bfr68,Bfr65,Bfr66,Bfr19,Bfr75],[4,103343450,58790573,360660881,82574821,40127186220,20072665208,36332604,36696744,36908472,46402281,28053809,111153034,26330688,18401304]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr16,Bfr5,Bfr6,Bfr12,Bfr7,Bfr34,Bfr42,Bfr66,Bfr26,Bfr27,Bfr28,Bfr67],[10,137745120,444498850,216579854,832579882,415778418,50181663020,90831510,1062702,279476388,(-139737944),(-491000652),(-139737944),45360490,139206843]⟩,⟨[Bfr220,Bfr1,Bfr40,Bfr16,Bfr5,Bfr12,Bfr21,Bfr34,Bfr66,Bfr94,Bfr26,Bfr27,Bfr28,Bfr69,Bfr70],[2,27549024,88899770,71034532,249671660,10036332604,18166302,89733,82926656,138592806,(-319948620),64760354,9072098,55314315,165853212]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr5,Bfr6,Bfr12,Bfr7,Bfr21,Bfr34,Bfr66,Bfr94,Bfr26,Bfr28,Bfr71,Bfr72],[2,88899770,52596427,194357345,55314315,10036332604,8992066,9174236,18401304,9174236,46402281,(-172443780),9072098,(-9200652),(-27549024)]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr5,Bfr6,Bfr12,Bfr7,Bfr21,Bfr73,Bfr34,Bfr66,Bfr94,Bfr26,Bfr28,Bfr74],[2,88899770,52596427,194357345,55314315,10036332604,8992066,9174236,27549024,52932,9174236,46402281,(-172443780),9072098,(-9200652)]⟩,⟨[Bfr220,Bfr40,Bfr16,Bfr5,Bfr6,Bfr12,Bfr7,Bfr73,Bfr34,Bfr66,Bfr94,Bfr26,Bfr27,Bfr28,Bfr75],[2,88899770,52596427,194357345,55314315,10036332604,18166302,18348372,18454236,9174236,46402281,(-172443780),9174236,9072098,9200652]⟩]
private theorem Bfrk15:FQ.allOk 14 Bfrc15=true:=by decide +kernel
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so yn ez ezr d0x0 d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pole.1 ut yn ez d0x0 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 2 ζ h.q.hc h.q.he.1 h.q.hi h.so h.pay.pole.1 ut yn erz d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 3 ζ h.q.hc h.bi h.pay.pole.1 ut yn ay d0x0 d1x1 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 4 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut yn ay ez erz d0x0 d1x1 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn d0x0 d1x1 d3x0 d3x1 d3x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay hmin erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hmin ez kwz d0x0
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so un ut yn hmin hg d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 1 ζ h.q.hc h.bi h.so un ut uk yn hmin hg ie d0x0 d2x0 d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 2 ζ h.q.hc h.q.hi h.so re un ut yn hmin hg d0x0 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 3 ζ h.q.hc h.bi re un ut yn hmin hg d1x0 d2x0 d3x0 d4x0 d5x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 un uk yn hmin hg d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hmin hg d2x0 d2x2 d2x5 d3x0 d4x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.he.2 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 yn hmin hg ie d0x0 d2x0 d2x5 d4x0
   ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 7 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hmin hg ie d0x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut uv yn hmin hg hw d0x0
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 9 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so yn hmin hg ie la high.eq d1x0 d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 10 ζ h.q.hc h.q.hv.2 h.bi yn ay hmin ie lm high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 11 ζ h.q.hv.2 h.bi h.so yn hmin ie lm la high.eq d0x0 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 12 ζ h.q.hv.2 h.bi h.so yn cm hmin ie lm la high.eq d0x0 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 13 ζ h.q.hv.2 h.bi h.so yn cm hmin ie lm la high.eq d0x0 d1x0 d2x0 d4x1
    ·rcases splitMultiple53 hb0 (by omega) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so um ay hmin hg high.eq d1x0 d2x2 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 15 ζ h.q.hc h.q.hv.2 h.bi um ay hmin ie lm high.eq d0x0 d1x0 d2x2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 16 ζ h.q.he.2 h.q.hv.2 h.bi h.so um ay hmin lm high.eq d0x0 d1x0 d2x2 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 17 ζ h.q.he.2 h.q.hv.2 h.bi h.so um ay cm hmin lm high.eq d0x0 d1x0 d2x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 18 ζ h.q.he.2 h.q.hv.2 h.bi h.so um ay cm hmin lm high.eq d0x0 d1x0 d2x2 d4x1
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 19 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn hmin hg ie la high.eq d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hgap (by decide) (43) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 20 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn hmin high.eq d0x0 d1x1 d1x2 d2x0 d3x0 d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 0 h.q.he.2 h.q.ha high.eq d1x1 d2x0 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 1 h.q.he.2 h.q.ha high.eq d1x1 d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 21 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 ut yn high.eq high.w2 d0x0 d1x1 d2x0 d3x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 22 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay hmin la high.eq d0x0 d1x1 d3x0 d3x1
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 23 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm hmin ie la high.eq d3x0 d4x0
      ·rcases splitMultiple53 hgap (by decide) (128) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 24 ζ h.bi h.so h.pay.pole.1 ut ay cm hmin high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 2 high.eq d3x0 d5x0 d6x0 d7x0
         ·rcases splitMultiple53 hgap (by decide) (136) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 25 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 high.eq d3x0 d6x0 d8x0 d9x0
           ·rcases splitMultiple53 hgap (by decide) (144) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 26 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d9x0 d10x0
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 4 high.eq d3x0 d6x0 d10x0 d11x0
             ·rcases splitMultiple53 hgap (by decide) (152) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 27 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d11x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (19) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 5 high.eq d3x0 d6x0 d12x0 d13x0
               ·rcases splitMultiple53 hgap (by decide) (160) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 28 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d13x0 d14x0
                ·rcases splitMultiple53 h.hd (by decide) (20) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 6 high.eq d3x0 d6x0 d14x0 d15x0
                 ·rcases splitMultiple53 hgap (by decide) (168) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 29 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d15x0 d16x0
                  ·rcases splitMultiple53 h.hd (by decide) (21) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 7 high.eq d3x0 d6x0 d16x0 d17x0
                   ·rcases splitMultiple53 hgap (by decide) (176) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 30 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d17x0 d18x0
                    ·rcases splitMultiple53 h.hd (by decide) (22) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 8 high.eq d3x0 d6x0 d18x0 d19x0
                     ·rcases splitMultiple53 hgap (by decide) (184) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 31 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d19x0 d20x0
                      ·rcases splitMultiple53 h.hd (by decide) (23) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 9 high.eq d3x0 d6x0 d20x0 d21x0
                       ·rcases splitMultiple53 hkpe (by decide) (192) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 0 ζ h.q.hv.1 h.q.ha h.bi h.pay.pole.1 ut yn cm ie la high.eq d1x1 d3x0 d21x0 d22x0
                        ·rcases splitMultiple53 h.hd (by decide) (24) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 1 ζ h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x1 d1x2 d3x0 d3x1 d4x0 d22x0 d23x0
                         ·rcases splitMultiple53 hgap (by decide) (200) with d24x0|d24x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 2 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d23x0 d24x0
                          ·rcases splitMultiple53 h.hd (by decide) (25) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 10 high.eq d3x0 d6x0 d24x0 d25x0
                           ·rcases splitMultiple53 hgap (by decide) (208) with d26x0|d26x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 3 ζ h.bi h.so h.pay.pole.1 ut ay cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d25x0 d26x0
                            ·rcases splitMultiple53 h.hd (by decide) (26) with d27x0|d27x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 11 high.eq d3x0 d6x0 d26x0 d27x0
                             ·rcases splitMultiple53 hkpe (by decide) (216) with d28x0|d28x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 4 ζ h.q.hv.1 h.q.ha h.bi h.pay.pole.1 ut yn cm ie la high.eq d1x1 d3x0 d27x0 d28x0
                              ·rcases splitMultiple53 h.hd (by decide) (27) with d29x0|d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 5 ζ h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x1 d1x2 d3x0 d3x1 d4x0 d28x0 d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 6 ζ h.q.hv.2 h.bi h.pay.pole.1 ut yn cm high.eq d0x0 d1x1 d1x2 d3x0 d4x0 d6x0 d29x0
        ·rcases splitMultiple53 hb0 (by omega) (8) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 7 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.pay.pole.1 ut yn cm la high.eq d3x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 8 ζ h.q.hv.2 h.q.ha h.bi h.pay.pole.1 ut yn cm lm high.eq d0x0 d1x2 d3x0 d5x0 d7x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 9 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm hmin la high.eq d0x0 d1x1 d3x1
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay hmin hg high.eq d1x2 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 11 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn ay hmin lm high.eq d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 12 ζ h.q.he.2 h.bi h.so h.pay.pole.1 ut yn hmin lm la high.eq d0x0 d1x1 d3x0 d3x1
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 13 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay cm hmin high.eq d1x2 d3x0 d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 14 ζ h.q.hi h.pay.pole.1 ut yn ay cm hmin lm high.eq d0x0 d1x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d0x0 d1x1 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 15 ζ h.q.he.2 h.bi h.so h.pay.pole.1 ut yn cm hmin lm la high.eq d0x0 d1x1 d3x1
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 16 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay hmin hg ie hw high.eq d1x1 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x1 d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 17 ζ h.q.hc h.bi h.pay.pole.1 ut ay hmin ie lm high.eq d0x0 d2x0 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 18 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d2x0 d3x0 d5x0 d6x0
        ·rcases splitMultiple53 hgap (by decide) (45) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 19 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d3x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 20 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie lm high.w5 d0x0 d2x0 d3x0 d6x0 d8x0
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.he.1 high.eq d2x0 d3x0 d4x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 12 h.q.he.2 high.eq d3x0 d4x0 d7x0 d9x0
           ·rcases step53 k (239) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 0 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d9x0 d10x0
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 21 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d3x0 d4x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d3x0 d4x0 d11x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 23 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay hmin ie lm high.eq d1x1 d3x0 d3x1
     ·rcases splitMultiple53 hb0 (by omega) (8) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 24 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm hmin ie high.eq d1x1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 25 ζ h.q.hv.2 h.bi h.pay.pole.1 ut ay cm hmin ie lm high.eq d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 26 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm hmin ie lm high.eq d1x1 d3x1
   ·rcases splitMultiple53 hb0 (by omega) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 16 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay hmin hg ie hw high.eq d1x1 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 htri (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x1 d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 17 ζ h.q.hc h.bi h.pay.pole.1 ut ay hmin ie lm high.eq d0x0 d2x0 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 18 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d2x0 d3x0 d5x0 d6x0
        ·rcases splitMultiple53 hgap (by decide) (45) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 19 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d3x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 20 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie lm high.w5 d0x0 d2x0 d3x0 d6x0 d8x0
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.he.1 high.eq d2x0 d3x0 d4x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 12 h.q.he.2 high.eq d3x0 d4x0 d7x0 d9x0
           ·rcases step53 k (239) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 0 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d9x0 d10x0
            ·rcases splitMultiple53 h.hd (by decide) (18) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 21 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d3x0 d4x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d3x0 d4x0 d11x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 23 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay hmin ie lm high.eq d1x1 d3x0 d3x1
     ·rcases splitMultiple53 hb0 (by omega) (8) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 24 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm hmin ie high.eq d1x1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 25 ζ h.q.hv.2 h.bi h.pay.pole.1 ut ay cm hmin ie lm high.eq d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 26 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm hmin ie lm high.eq d1x1 d3x1
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 27 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn hmin hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 28 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 ay hmin high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 29 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn ay hmin high.eq high.w2 d0x0 d0x5 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 30 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn ay cm hmin high.eq high.w2 d0x0 d0x5 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 31 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm hmin high.eq high.w2 d0x0 d0x1 d0x5 d2x1
theorem stE256high0x64 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 7 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so un ut yn erz kz
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (-1) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by omega) (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.so un ut uv yn hmin hg d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 1 ζ h.q.hc h.q.hi h.bi un ut uv ue yn hmin hg ie d1x0 d2x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 2 ζ h.q.hc h.q.hi h.q.hs h.bi h.so un ut ue yn hmin hg d0x0 d2x0
    ·rcases splitMultiple53 hwke (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 1 h.q.he.2 d1x0 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 3 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 yn hmin hg ie d0x0 d2x0 d2x5 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hmin hg hw d0x0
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
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 5 ζ h.q.hc h.q.hi h.bi h.so un ut yn ya hmin hg la high.eq d0x0 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi av yn ay hmin lm high.eq d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut yn hmin lm high.eq high.w2 d0x0 d1x0 d2x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 8 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut yn ay hmin lm high.eq d0x0 d1x0 d2x0 d3x1
     ·rcases splitMultiple53 htri (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay hmin ie lm high.eq d0x0 d1x0 d2x0 d3x1 d4x0
      ·rcases step53 w (342) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 13 h.q.he.1 hmin hg high.eq d3x1 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay lm high.eq d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases splitMultiple53 hkpe (by decide) (57) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 h.q.he.1 high.eq d1x0 d2x0 d4x0 d6x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0
          ·rcases splitMultiple53 hrp (by decide) (-48) with d9x0|d9x0
           ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 4 h.q.he.1 high.eq d1x0 d2x0 d4x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay lm high.eq d0x0 d1x0 d2x0 d4x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d9x0
     ·rcases splitMultiple53 htri (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay hmin ie lm high.eq d0x0 d1x0 d2x0 d3x1 d4x0
      ·rcases step53 w (342) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 13 h.q.he.1 hmin hg high.eq d3x1 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay lm high.eq d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases splitMultiple53 hkpe (by decide) (57) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 h.q.he.1 high.eq d1x0 d2x0 d4x0 d6x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (17) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0
          ·rcases splitMultiple53 hrp (by decide) (-48) with d9x0|d9x0
           ·rcases splitMultiple53 hkpe (by decide) (61) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 4 h.q.he.1 high.eq d1x0 d2x0 d4x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay lm high.eq d0x0 d1x0 d2x0 d4x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d9x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 14 ζ h.q.hi h.bi h.so un ut yn hmin lm la high.eq high.w2 d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 15 ζ h.q.hi h.bi h.so un ut yn cm hmin lm la high.eq high.w2 d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 16 ζ h.q.hi h.bi h.so un ut yn ya cm hmin lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hgap (by decide) (25) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 17 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 yn hmin hg ie high.eq d0x0 d0x1 d0x5 d2x0
    ·rcases splitMultiple53 hkpe (by decide) (40) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 5 h.q.he.2 hg high.eq d0x1 d0x3 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn hg high.eq d0x0 d0x1 d0x5 d1x0 d3x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ay hmin high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 20 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn ay hmin high.eq high.w2 d0x0 d0x5 d2x0 d2x1
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 21 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm hmin high.eq d0x0 d0x1 d0x5 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 22 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 ay cm hmin high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 23 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm hmin high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStationaryE256Bound64
