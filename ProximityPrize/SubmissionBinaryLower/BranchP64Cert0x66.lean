import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsBranchP64Cert0x66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5890677 (.v 3))) (.mul 6394885 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-4225125) (.sub (.v 7) (.v 5)))) (.mul 749309 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 59686 (.v 11))) (.mul 290323 (.v 12))) (.mul 277429 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 64) (.v 10)
private noncomputable def fr16:FQ.R:=.le (.mul 0 (.k 64)) (.v 13)
private noncomputable def fr17:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fr18:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr21:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr22:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fr23:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr24:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fr25:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr26:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr27:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr30:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fr31:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fr32:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr33:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr34:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5890677 (.v 3))) (.mul 6394885 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-4225125) (.sub (.v 7) (.v 5)))) (.mul 749309 (.v 8))) (.mul 9190608 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-2774238) (.v 14))) (.mul 20 (.v 10))) (.mul 59686 (.v 11))) (.mul 290323 (.v 12))) (.mul 277429 (.v 13))) (.k 0)
private noncomputable def fr35:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr36:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 8)
private noncomputable def fr38:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr39:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr40:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr41:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr42:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr43:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr44:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr45:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr46:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr47:FQ.R:=.le (.v 4) (.k 65)
private noncomputable def fr48:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 4)
private noncomputable def fr49:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr50:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr51:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr52:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr53:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fr54:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr55:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fr56:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr57:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr58:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr59:FQ.R:=.le (.mul 1 (.k 64)) (.v 13)
private noncomputable def fr60:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def fr61:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def fr62:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def fr63:FQ.R:=.le (.mul 6 (.k 64)) (.v 13)
private noncomputable def fr64:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def fr65:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr66:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr67:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def fr68:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr69:FQ.R:=.le (.mul 3 (.k 64)) (.v 12)
private noncomputable def fr70:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr71:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr72:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr73:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr75:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr76:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr77:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr78:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr79:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 12)
private noncomputable def fr80:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def fr81:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr82:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr83:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 11)
private noncomputable def fr84:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 64))) (.v 12)
private noncomputable def fr85:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 15))) (.v 13)
private noncomputable def fr86:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr87:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr88:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr89:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr90:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr91:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr92:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr93:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr94:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr95:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr96:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr97:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 15)) (.v 4))
private noncomputable def fr98:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr99:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr100:FQ.R:=.le (.v 7) (.k 76)
private noncomputable def fr101:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr102:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr103:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr105:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr106:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def fr107:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 4 (.k 64))
private noncomputable def fr108:FQ.R:=.le (.add (.k 76) (.k 1)) (.v 2)
private noncomputable def fr109:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr110:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr111:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr112:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr113:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr114:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr115:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr116:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr117:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr118:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr119:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr120:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr121:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr122:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr123:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr124:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fr125:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fr126:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr127:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr128:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr129:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fr130:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 64))
private noncomputable def fr131:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fr132:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr133:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr134:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr135:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr136:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr137:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr138:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr139:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr140:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr141:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr142:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr143:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr144:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr145:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr146:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr147:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr148:FQ.R:=.le (.v 2) (.k 69)
private noncomputable def fr149:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr150:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr151:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fr152:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr153:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr154:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def fr155:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 0))
private noncomputable def fr156:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def fr157:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr158:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr159:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def fr160:FQ.R:=.le (.v 9) (.k 1031)
private noncomputable def fr161:FQ.R:=.le (.v 5) (.k 86)
private noncomputable def fr162:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 7)
private noncomputable def fr163:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr164:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr165:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr166:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr167:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 4)) (.k 0)
private noncomputable def fr168:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr169:FQ.R:=.le (.v 2) (.k 86)
private noncomputable def fr170:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr171:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr172:FQ.R:=.eq (.v 14) (.mul 2 (.k 64))
private noncomputable def fr173:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr174:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def fr176:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr177:FQ.R:=.eq (.v 14) (.mul 3 (.k 64))
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr179:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr180:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def fr181:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 64))
private noncomputable def fr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def fr183:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr184:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr185:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr186:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 80652459 (.sub (.v 0) (.v 1))) (.mul 30323473 (.v 1))) (.mul (-47251074) (.v 2))) (.mul 19304718 (.v 3))) (.mul 19813251 (.sub (.v 4) (.v 5)))) (.mul (-39117368) (.v 6))) (.mul (-12163137) (.sub (.v 7) (.v 5)))) (.mul 2335810 (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 1257436 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 420693 (.v 11))) (.mul 664315 (.v 12))) (.mul 1019641 (.v 13))) (.k 0)
private noncomputable def fr187:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr188:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr189:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr190:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr191:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr192:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr193:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr194:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr195:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr196:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 64))
private noncomputable def fr197:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 15))
private noncomputable def fr198:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 3)))
private noncomputable def fr199:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr200:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr201:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr202:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr203:FQ.R:=.le (.mul 64 (.add (.neg (.k 3)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr204:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr205:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr206:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr207:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr208:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr209:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr210:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr211:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr212:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr213:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr214:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr215:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 80652459 (.sub (.v 0) (.v 1))) (.mul 30323473 (.v 1))) (.mul (-47251074) (.v 2))) (.mul 19304718 (.v 3))) (.mul 19813251 (.sub (.v 4) (.v 5)))) (.mul (-39117368) (.v 6))) (.mul (-12163137) (.sub (.v 7) (.v 5)))) (.mul 2335810 (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 1257436 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-9775631) (.v 14))) (.mul 20 (.v 10))) (.mul 420693 (.v 11))) (.mul 664315 (.v 12))) (.mul 1019641 (.v 13))) (.k 0)
private noncomputable def fr216:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr217:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr218:FQ.R:=.le (.v 3) (.k 32)
private noncomputable def fr219:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr220:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 3)
private noncomputable def fr221:FQ.R:=.le (.mul 4 (.k 64)) (.v 14)
private noncomputable def fr222:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def fr223:FQ.R:=.le (.add (.mul 2 (.v 3)) (.v 4)) (.add (.v 2) (.v 1))
private noncomputable def fr224:FQ.R:=.le (.v 1) (.k 65)
private noncomputable def fr225:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 0)
private noncomputable def fr226:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 32))
private noncomputable def fr227:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr228:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 80652459 (.sub (.v 0) (.v 1))) (.mul 30323473 (.v 1))) (.mul (-47251074) (.v 2))) (.mul 19304718 (.v 3))) (.mul 19813251 (.sub (.v 4) (.v 5)))) (.mul (-39117368) (.v 6))) (.mul (-12163137) (.sub (.v 7) (.v 5)))) (.mul 2335810 (.sub (.add (.sub (.v 15) (.v 17)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 1257436 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-9775631) (.v 14))) (.mul 20 (.v 10))) (.mul 420693 (.v 11))) (.mul 664315 (.v 12))) (.mul 1019641 (.v 13))) (.k 0)
private noncomputable def fr229:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 17))
private noncomputable def fr230:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr231:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr232:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr233:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr234:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr235:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr236:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 11)
private noncomputable def fr237:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr238:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr239:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr240:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr241:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 64))
private noncomputable def fr242:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 31))
private noncomputable def fr243:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr244:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr245:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr246:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr247:FQ.R:=.le (.v 7) (.k 83)
private noncomputable def fr248:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 7)
private noncomputable def fr249:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr250:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr251:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr252:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr253:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr254:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fr255:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr256:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr257:FQ.R:=.le (.v 2) (.k 68)
private noncomputable def fr258:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr260:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr261:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 3)
private noncomputable def fr262:FQ.R:=.eq (.v 4) (.mul 3 (.k 64))
private noncomputable def fr263:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def fr264:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr265:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def fr266:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def fr267:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr268:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr269:FQ.R:=.le (.v 7) (.k 256)
private noncomputable def fr270:FQ.R:=.eq (.v 7) (.mul 3 (.k 64))
private noncomputable def fr271:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 64))
private noncomputable def fr272:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr273:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr274:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr275:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 6)
private noncomputable def fr276:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr277:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr278:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr279:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def fr280:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr232,fr72],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr71,fr72,fr73],[1,1,1]⟩,⟨[fr210,fr211,fr212],[1,1,1]⟩,⟨[fr71,fr225,fr226],[1,1,1]⟩,⟨[fr278,fr72,fr73],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr133,fr4,fr256,fr70,fr219],[3,2,1,1,2]⟩,⟨[fr133,fr4,fr70,fr256,fr219],[3,2,1,1,2]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr105,fr106,fr107,fr108,fr109,fr110],[4,8,1,10,4,2]⟩,⟨[fr20,fr122,fr105,fr123,fr124,fr125],[4,8,(-4),1,4,8]⟩,⟨[fr122,fr222,fr223,fr109,fr110,fr224],[12,1,6,(-6),2,10]⟩,⟨[fr3,fr88,fr231,fr190,fr213,fr232],[4,1,1,1,2,3]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr133,fr2,fr137,fr149,fr138,fr150],[2,1,1,1,(-3),1]⟩,⟨[fr88,fr165,fr122,fr166,fr167,fr168,fr169],[1,1,4,(-2),1,1,3]⟩,⟨[fr152,fr137,fr170,fr138,fr150],[1,1,1,(-5),1]⟩,⟨[fr88,fr194,fr195,fr196,fr197],[4,4,4,1,4]⟩,⟨[fr133,fr88,fr134,fr6,fr249,fr250,fr251],[5,3,3,3,4,1,6]⟩,⟨[fr133,fr88,fr134,fr6,fr250,fr262,fr263],[5,3,3,3,1,(-4),6]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr133,fr134,fr135,fr136,fr137,fr138,fr139,fr140],[3,1,2,(-1),1,(-5),(-1),3]⟩,⟨[fr133,fr134,fr136,fr137,fr180,fr138,fr139,fr181],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[fr3,fr86,fr88,fr238,fr243,fr244,fr241,fr245],[14,4,2,2,2,6,1,2]⟩,⟨[fr133,fr19,fr153,fr136,fr137,fr180,fr267,fr263],[80,24,7,(-3),3,(-34),12,51]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr3,fr86,fr87,fr88,fr89,fr90,fr91,fr92,fr93],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr86,fr87,fr88,fr89,fr90,fr91,fr92,fr94],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr141,fr142,fr143,fr144,fr145,fr146,fr147,fr148],[14,4,12,8,3,6,6,12]⟩,⟨[fr88,fr151,fr152,fr153,fr136,fr154,fr155],[3,1,3,1,2,2,1]⟩,⟨[fr88,fr134,fr157,fr142,fr143,fr144,fr145,fr257],[12,8,4,4,12,8,3,12]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr237,fr3,fr86,fr1,fr88,fr238,fr239,fr240,fr241,fr242],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr3,fr88,fr238,fr240,fr270,fr271,fr272,fr273,fr274,fr275],[5,2,2,13,26,1,3,9,13,19]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr20,fr88,fr156,fr90,fr157,fr143,fr145,fr158,fr159,fr160,fr161],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem frk8:FQ.allOk 10 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,749309,5560224,1199,15675775,20,10002169760,5000000000,2169760,10115202,600,(-5890077),59686,290323,277429]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr15,fr16],[1,749309,5560224,1199,15675775,10002169760,5000000000,2169760,10115202,600,(-5890077),59686,290323,20,277429]⟩,⟨[fr0,fr1,fr17,fr18,fr19,fr2,fr20,fr4,fr5,fr6,fr7,fr8,fr9,fr21,fr22],[4,2997236,238744,1161292,2,22240896,2398,62703100,80,40008674244,20000000000,8676642,40463208,(-5890677),1109716]⟩,⟨[fr0,fr1,fr17,fr18,fr19,fr2,fr20,fr4,fr6,fr7,fr8,fr9,fr21,fr15,fr16],[4,2997236,238744,1161292,2,22240896,2398,62703100,40008674244,20000000000,8676642,40463208,(-5890677),80,1109716]⟩,⟨[fr0,fr1,fr17,fr18,fr19,fr2,fr20,fr4,fr5,fr6,fr7,fr8,fr9,fr23,fr24],[4,2997236,238744,1161292,2,22240896,2398,62703100,80,40008674244,20000000000,8676642,40463208,5890677,1109716]⟩,⟨[fr0,fr1,fr17,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr27,fr28,fr29,fr30,fr31],[4,2997236,238744,4811092,57890612,49215364,13487736,80,39991320960,20000000000,44328756,22166776,6394885,1161292,1109716]⟩,⟨[fr0,fr1,fr17,fr18,fr25,fr2,fr4,fr26,fr6,fr7,fr27,fr28,fr29,fr15,fr16],[4,2997236,238744,1161292,4811092,57890612,49215364,13487736,39991320960,20000000000,44328756,22166776,6394885,80,1109716]⟩,⟨[fr0,fr1,fr17,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr27,fr28,fr32,fr33],[4,2997236,238744,1161292,4811092,57890612,49215364,13487736,80,39991320960,20000000000,44328756,22166776,5285169,1109716]⟩]
private theorem frk9:FQ.allOk 14 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr34,fr17,fr18,fr2,fr35,fr4,fr26,fr5,fr6,fr7,fr36,fr37,fr38,fr39,fr40,fr33],[1,59686,290323,8841519,769575,12560366,3115409,20,10009772643,5000000000,11942403,749309,165886,2024929,3260240,277429]⟩,⟨[fr34,fr17,fr18,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr37,fr38,fr39,fr40,fr41,fr24],[4,238744,1161292,37418276,49215364,13487736,80,40033960072,20000000000,42639112,2997236,1689644,8099716,14067060,853191,1109716]⟩,⟨[fr34,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr37,fr42,fr43,fr12,fr24,fr44],[4,1161292,12377416,13561856,49215364,13487736,80,40035649716,20000000000,44328756,2997236,36233836,853191,238744,1109716,22166776]⟩,⟨[fr34,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr37,fr39,fr40,fr49,fr50,fr24],[4,238744,1161292,11798092,62704104,62703100,80,40089600660,20000000000,98279700,2997236,8099716,579324,40463208,5890677,1109716]⟩,⟨[fr34,fr1,fr2,fr20,fr65,fr4,fr5,fr6,fr7,fr66,fr51,fr67,fr68,fr69,fr63,fr70],[4,2997236,9863480,3898683,5890677,62703100,80,40003698376,20000000000,12377416,1706382,11096952,238744,1161292,1109716,91454172]⟩,⟨[fr34,fr1,fr2,fr4,fr26,fr5,fr74,fr38,fr75,fr67,fr68,fr69,fr63,fr76,fr77,fr78],[1,749309,11379498,12303841,3371934,20,5000000000,2447340,853191,2774238,59686,290323,277429,8634849,2169760,5541694]⟩,⟨[fr34,fr1,fr19,fr2,fr4,fr26,fr5,fr6,fr7,fr67,fr99,fr12,fr30,fr31,fr70,fr104],[4,2997236,9789360,35728632,49215364,13487736,80,39991320960,20000000000,11096952,853191,238744,1161292,1109716,44328756,22166776]⟩,⟨[fr34,fr1,fr17,fr19,fr2,fr4,fr26,fr5,fr6,fr7,fr67,fr111,fr13,fr16,fr113,fr70],[4,2997236,238744,9789360,35728632,49215364,13487736,80,39991320960,20000000000,11096952,853191,1161292,1109716,22166776,44328756]⟩,⟨[fr34,fr1,fr17,fr18,fr25,fr2,fr86,fr4,fr5,fr36,fr117,fr119,fr67,fr120,fr24,fr121],[12,8991708,716232,3483876,5348080,167807852,101085164,188109300,240,26037120,41929204,15892084,96859192,17672031,3329148,60000000000]⟩,⟨[fr34,fr1,fr17,fr18,fr19,fr2,fr4,fr5,fr74,fr7,fr119,fr67,fr120,fr24,fr70,fr164],[20,14986180,1193720,5806460,19039336,111204480,313515500,400,99978302400,21697600,40463208,217337592,29453385,5548580,491398500,83858408]⟩,⟨[fr34,fr1,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr117,fr119,fr67,fr24,fr171],[12,8991708,716232,3483876,5348080,66722688,188109300,240,120101085164,60000000000,127122284,41929204,15892084,96859192,3329148,17672031]⟩,⟨[fr34,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr117,fr119,fr172,fr173,fr31,fr176],[12,716232,3483876,5348080,66722688,188109300,240,120101085164,60000000000,127122284,41929204,15892084,87867484,(-8991708),3329148,17672031]⟩,⟨[fr34,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr117,fr119,fr177,fr178,fr31,fr184],[12,716232,3483876,5348080,66722688,188109300,240,120101085164,60000000000,127122284,41929204,15892084,90864720,2997236,3329148,17672031]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr34,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr45,fr37,fr42,fr43,fr12,fr24,fr46,fr47],[28,8129044,86641912,161442912,300178792,138742908,560,280338205524,140000000000,132986268,20980652,209274524,28136715,1671208,7768012,132986268,66476348]⟩,⟨[fr34,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr37,fr43,fr12,fr24,fr46,fr48],[6,1741938,18566124,49543090,71798117,22256533,120,60057524432,30000000000,52318631,6074787,4495854,2292251,358116,1664574,6074787,23125519]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr42,fr51,fr12,fr30,fr55,fr53,fr56],[2,1498618,6188708,5927737,25460873,5890677,40,20017824858,10000000000,22164378,16618300,853191,119372,580646,5541694,554858,5541694]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr42,fr51,fr60,fr58,fr13,fr59,fr56],[2,1498618,6188708,5927737,25460873,5890677,40,20017824858,10000000000,22164378,16618300,853191,5541694,119372,580646,554858,5541694]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr42,fr51,fr64,fr58,fr62,fr63,fr56],[2,1498618,6188708,5927737,25460873,5890677,40,20017824858,10000000000,22164378,16618300,853191,5541694,119372,580646,554858,5541694]⟩,⟨[fr34,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr37,fr75,fr82,fr83,fr84,fr80,fr85,fr56],[1,3094354,7122424,12303841,3371934,20,10001448509,5000000000,3618269,749309,853191,3731960,59686,290323,1594539,277429,904867]⟩,⟨[fr34,fr1,fr18,fr3,fr86,fr26,fr5,fr6,fr7,fr42,fr38,fr95,fr96,fr97,fr43,fr12,fr24],[12,8991708,3483876,217411548,11092116,45345020,240,119973962880,60000000000,109473424,34249892,71382140,157409716,(-71382140),40691549,716232,3329148]⟩,⟨[fr34,fr1,fr17,fr18,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr42,fr38,fr95,fr97,fr98,fr22],[20,14986180,1193720,5806460,138922856,157409716,23105128,400,200084968228,100000000000,128363428,77515896,4613248,66500328,(-66500328),15349343,5548580]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr45,fr42,fr97,fr99,fr12,fr30,fr31,fr100],[4,2997236,12377416,62704104,62703100,80,40187885156,20000000000,49137452,49142248,87187544,(-49142248),(-5890677),238744,1161292,1109716,89605456]⟩,⟨[fr34,fr1,fr17,fr2,fr4,fr5,fr74,fr38,fr97,fr67,fr111,fr13,fr16,fr113,fr76,fr114,fr77],[4,2997236,238744,139932144,62703100,80,20000000000,77228040,40463208,92023368,(-5890677),1161292,1109716,89605456,21051660,40463208,8679040]⟩,⟨[fr34,fr1,fr18,fr2,fr115,fr4,fr5,fr6,fr7,fr116,fr97,fr117,fr67,fr118,fr12,fr16,fr70],[12,8991708,3483876,61374608,5348080,188109300,240,119973962880,60000000000,37132248,106048664,15340960,96859192,(-17672031),716232,3329148,233475260]⟩,⟨[fr34,fr1,fr18,fr25,fr2,fr4,fr5,fr74,fr97,fr117,fr67,fr118,fr12,fr16,fr76,fr114,fr77],[12,8991708,3483876,37132248,98506856,188109300,240,60000000000,31784168,89605456,96859192,(-17672031),716232,3329148,(-63582724),31784168,26037120]⟩,⟨[fr34,fr1,fr17,fr18,fr4,fr5,fr74,fr7,fr97,fr67,fr120,fr24,fr126,fr127,fr70,fr128,fr129],[4,2997236,238744,1161292,62703100,80,19995660480,4339520,65410494,141917940,5890677,1109716,34058442,31352052,66927648,16268246,90357780]⟩,⟨[fr34,fr1,fr17,fr18,fr2,fr115,fr4,fr5,fr74,fr7,fr97,fr67,fr24,fr130,fr127,fr70,fr131],[8,5994472,477488,2322584,100653376,14867748,125406200,160,39991320960,8679040,(-2490332),17213240,2219432,5978479,12377416,184181984,71039332]⟩,⟨[fr34,fr1,fr17,fr18,fr2,fr4,fr5,fr74,fr7,fr97,fr67,fr120,fr24,fr126,fr127,fr70,fr132],[4,2997236,238744,1161292,60238520,62703100,80,19995660480,4339520,20231604,51560160,5890677,1109716,18998812,1232792,97046908,28910644]⟩,⟨[fr34,fr1,fr17,fr18,fr2,fr4,fr5,fr74,fr38,fr97,fr67,fr120,fr24,fr76,fr114,fr77,fr132],[4,2997236,238744,1161292,139932144,62703100,80,20000000000,77228040,40463208,92023368,5890677,1109716,21051660,40463208,8679040,89605456]⟩,⟨[fr34,fr1,fr17,fr18,fr4,fr5,fr74,fr7,fr38,fr116,fr97,fr67,fr120,fr24,fr70,fr162,fr163],[4,2997236,238744,1161292,62703100,80,19995660480,4339520,12785928,25163344,75490032,61423640,5890677,1109716,85493772,35026824,26347784]⟩,⟨[fr34,fr17,fr18,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr38,fr95,fr97,fr172,fr173,fr31,fr174],[20,1193720,5806460,138922856,157409716,23105128,400,200084968228,100000000000,128363428,4613248,66500328,(-66500328),(-92502076),(-14986180),5548580,15349343]⟩,⟨[fr34,fr18,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr38,fr95,fr97,fr172,fr173,fr31,fr175,fr12],[20,5806460,138922856,157409716,23105128,400,200084968228,100000000000,128363428,4613248,66500328,(-66500328),(-92502076),(-14986180),5548580,15349343,1193720]⟩,⟨[fr34,fr17,fr18,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr38,fr95,fr97,fr177,fr178,fr31,fr179],[60,3581160,17419380,416768568,472229148,69315384,1200,600254904684,300000000000,385090284,13839744,199500984,(-199500984),(-262520048),14986180,16645740,46048029]⟩,⟨[fr34,fr2,fr4,fr26,fr5,fr6,fr7,fr116,fr95,fr97,fr117,fr177,fr178,fr31,fr12,fr30,fr70],[6,37915001,63264245,4553657,120,59986981440,30000000000,5447750,13118374,3224876,4453843,(-1693056),1498618,1664574,358116,1741938,58916054]⟩,⟨[fr34,fr2,fr4,fr5,fr74,fr38,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr76,fr114,fr77,fr183],[12,419796432,188109300,240,60000000000,231684120,121389624,270075632,2997236,3329148,(-17672031),716232,3483876,63154980,121389624,26037120,268816368]⟩,⟨[fr34,fr17,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr37,fr97,fr117,fr185,fr31],[6,358116,1741938,18566124,43362751,76382619,17672031,120,60017656742,30000000000,7663430,7670624,1304180,(-7670624),15349343,3191674,1664574]⟩,⟨[fr186,fr1,fr3,fr4,fr26,fr5,fr6,fr187,fr27,fr8,fr9,fr11,fr12,fr13,fr14,fr121],[1,1257436,31747585,49947325,381661,20,3741816,2335810,762721,8031775,30322872,(-18541396),420693,664315,1019641,5004671620]⟩,⟨[fr186,fr1,fr2,fr4,fr26,fr5,fr74,fr188,fr7,fr187,fr8,fr11,fr12,fr13,fr14,fr189],[1,1257436,9344903,39839701,10489285,20,5001157720,36470401,3513900,2335810,2646967,1673852,420693,664315,1019641,20977969]⟩,⟨[fr186,fr1,fr25,fr3,fr4,fr5,fr74,fr7,fr187,fr27,fr9,fr11,fr12,fr13,fr14,fr190],[1,1257436,6505131,16829018,50328986,20,4998510753,6160867,2335810,1144382,31467855,(-19304718),420693,664315,1019641,7650114]⟩,⟨[fr186,fr1,fr25,fr2,fr3,fr4,fr5,fr74,fr7,fr191,fr9,fr11,fr12,fr13,fr14,fr192,fr193],[1,1257436,9985323,1191428,11013016,50328986,20,4998510753,6160867,2335810,29132045,3002940,420693,664315,1019641,22307658,12321734]⟩,⟨[fr186,fr1,fr3,fr4,fr26,fr6,fr187,fr27,fr8,fr9,fr11,fr12,fr13,fr15,fr16,fr121],[1,1257436,31747585,49947325,381661,3741816,2335810,762721,8031775,30322872,(-18541396),420693,664315,20,1019641,5004671620]⟩,⟨[fr186,fr1,fr2,fr4,fr26,fr74,fr188,fr7,fr187,fr8,fr11,fr12,fr13,fr15,fr16,fr189],[1,1257436,9344903,39839701,10489285,5001157720,36470401,3513900,2335810,2646967,1673852,420693,664315,20,1019641,20977969]⟩,⟨[fr186,fr1,fr25,fr3,fr4,fr74,fr7,fr187,fr27,fr9,fr11,fr12,fr13,fr15,fr16,fr190],[1,1257436,6505131,16829018,50328986,4998510753,6160867,2335810,1144382,31467855,(-19304718),420693,664315,20,1019641,7650114]⟩,⟨[fr186,fr1,fr25,fr2,fr3,fr4,fr74,fr7,fr191,fr9,fr11,fr12,fr13,fr15,fr16,fr192,fr193],[1,1257436,9985323,1191428,11013016,50328986,4998510753,6160867,2335810,29132045,3002940,420693,664315,20,1019641,22307658,12321734]⟩,⟨[fr186,fr1,fr17,fr18,fr3,fr20,fr4,fr5,fr188,fr6,fr7,fr187,fr27,fr9,fr21,fr22],[2,2514872,841386,1328630,33658036,2289966,100657972,40,13010262,19994043012,10009343240,4671620,2288764,62935710,(-9652359),2039282]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr186,fr1,fr17,fr18,fr3,fr20,fr4,fr188,fr6,fr7,fr187,fr27,fr9,fr21,fr15,fr16],[2,2514872,841386,1328630,33658036,2289966,100657972,13010262,19994043012,10009343240,4671620,2288764,62935710,(-9652359),40,2039282]⟩,⟨[fr186,fr1,fr17,fr18,fr3,fr20,fr4,fr5,fr188,fr6,fr7,fr187,fr27,fr9,fr23,fr24],[2,2514872,841386,1328630,33658036,2289966,100657972,40,13010262,19994043012,10009343240,4671620,2288764,62935710,9652359,2039282]⟩,⟨[fr186,fr1,fr17,fr25,fr3,fr4,fr5,fr6,fr7,fr187,fr27,fr10,fr28,fr29,fr30,fr31],[4,5029744,1682772,121291488,97916528,201315944,80,39988086024,20018686480,9343240,35177984,125871420,30600456,19813251,2657260,4078564]⟩,⟨[fr186,fr1,fr17,fr18,fr25,fr3,fr4,fr6,fr7,fr187,fr27,fr10,fr28,fr29,fr15,fr16],[4,5029744,1682772,2657260,121291488,97916528,201315944,39988086024,20018686480,9343240,35177984,125871420,30600456,19813251,80,4078564]⟩,⟨[fr186,fr1,fr17,fr18,fr25,fr3,fr4,fr26,fr5,fr6,fr7,fr187,fr27,fr28,fr33,fr198],[4,5029744,1682772,2657260,121291488,14002248,159358804,41957140,80,39988086024,20018686480,9343240,35177984,72557596,4078564,15734687]⟩,⟨[fr186,fr1,fr17,fr18,fr2,fr4,fr26,fr5,fr199,fr200,fr191,fr27,fr201,fr33,fr202,fr203,fr121],[32,40237952,13462176,21258080,868687576,1416259948,194267604,640,23923756,322524220,74745920,711040196,50822164,32628512,540715580,9301399,160149491840]⟩,⟨[fr186,fr1,fr17,fr18,fr2,fr35,fr4,fr5,fr74,fr7,fr187,fr33,fr202,fr203,fr70,fr204],[4,5029744,1682772,2657260,121291488,2404,201315944,80,19994043012,24643468,9343240,4078564,156469472,23382681,189004296,125869016]⟩,⟨[fr186,fr1,fr17,fr18,fr3,fr86,fr26,fr5,fr74,fr7,fr191,fr27,fr32,fr33,fr205,fr206,fr207],[4,5029744,1682772,2657260,897597476,124868524,201315944,80,19994043012,24643468,246160012,156469472,15734687,4078564,246160012,236816772,724236424]⟩,⟨[fr186,fr1,fr17,fr18,fr86,fr4,fr5,fr74,fr187,fr10,fr32,fr33,fr202,fr76,fr77,fr208],[4,5029744,1682772,2657260,4577528,201315944,80,20018686480,9343240,125871420,8084573,4078564,30600456,(-67316072),49286936,125869016]⟩,⟨[fr186,fr1,fr17,fr18,fr2,fr4,fr5,fr74,fr7,fr28,fr33,fr202,fr203,fr209,fr204,fr70],[4,5029744,1682772,2657260,121291488,201315944,80,19994043012,24643468,2404,4078564,156469472,23382681,9343240,125871420,189004296]⟩,⟨[fr186,fr1,fr17,fr18,fr3,fr4,fr26,fr5,fr74,fr7,fr27,fr32,fr33,fr209,fr207,fr213],[4,5029744,1682772,2657260,522991904,62434262,138881682,80,19994043012,24643468,156469472,15734687,4078564,9343240,169482138,121291488]⟩,⟨[fr186,fr1,fr17,fr18,fr2,fr4,fr26,fr5,fr74,fr7,fr27,fr32,fr33,fr209,fr207,fr214],[4,5029744,1682772,2657260,261495952,193182238,8133706,80,19994043012,24643468,156469472,15734687,4078564,9343240,38734162,140204464]⟩,⟨[fr186,fr1,fr17,fr18,fr25,fr88,fr4,fr26,fr5,fr74,fr7,fr191,fr27,fr32,fr33,fr192,fr193],[3,3772308,1262079,1992945,92127062,57931371,179786284,29132045,60,14995532259,18482601,7007430,25225042,28325327,3058923,125187064,66097247]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr42,fr51,fr12,fr30,fr52,fr53,fr54],[10,7493090,30943540,51805461,127304365,29453385,200,100111291066,50000000000,33238174,33250164,38757948,15349343,596860,2903230,8312541,2774290,8312541]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr42,fr51,fr57,fr58,fr13,fr59,fr54],[10,7493090,30943540,51805461,127304365,29453385,200,100111291066,50000000000,33238174,33250164,38757948,15349343,8312541,596860,2903230,2774290,8312541]⟩,⟨[fr34,fr1,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr42,fr51,fr61,fr58,fr62,fr63,fr54],[10,7493090,30943540,51805461,127304365,29453385,200,100111291066,50000000000,33238174,33250164,38757948,15349343,8312541,596860,2903230,2774290,8312541]⟩,⟨[fr34,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr36,fr45,fr37,fr51,fr12,fr30,fr79,fr80,fr81,fr54],[10,30943540,51805461,127304365,29453385,200,100111291066,50000000000,33238174,33250164,7493090,15349343,596860,139269,2763961,46251038,2774290,8312541]⟩,⟨[fr34,fr1,fr25,fr3,fr88,fr5,fr6,fr7,fr101,fr102,fr42,fr95,fr97,fr99,fr12,fr30,fr31,fr103],[8,5994472,96358328,54255008,1004,160,79982641920,40000000000,44480788,44480788,192174876,62703602,(-107184390),19570447,477488,2322584,2219432,134307098]⟩,⟨[fr34,fr1,fr17,fr25,fr2,fr4,fr5,fr6,fr7,fr101,fr102,fr42,fr95,fr97,fr111,fr13,fr16,fr112],[8,5994472,477488,42103320,27128508,27126500,160,79982641920,40000000000,17353284,17353284,110792364,49139850,(-66493134),12788571,2322584,2219432,66488338]⟩,⟨[fr34,fr1,fr17,fr18,fr25,fr2,fr4,fr5,fr74,fr7,fr101,fr102,fr97,fr67,fr24,fr130,fr70,fr131],[4,2997236,238744,1161292,12377416,62704104,62703100,80,19995660480,4339520,4339520,4339520,(-4339520),2417912,1109716,5310005,98279700,44802728]⟩,⟨[fr215,fr17,fr18,fr25,fr86,fr35,fr4,fr26,fr5,fr6,fr7,fr36,fr101,fr37,fr42,fr33,fr44],[1,420693,664315,39117318,8794496,7214136,42244413,8084573,20,10003139792,5004671620,6118286,2335810,1257436,22951179,1019641,15734687]⟩,⟨[fr215,fr17,fr18,fr25,fr3,fr115,fr88,fr4,fr26,fr5,fr6,fr7,fr101,fr37,fr42,fr216,fr33,fr46],[10,4206930,6643150,391173180,92175852,108836394,20891434,383009646,141171648,200,99970215060,50046716200,23358100,12574360,132490838,12127619,10196410,108836394]⟩,⟨[fr215,fr17,fr18,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr101,fr37,fr42,fr41,fr24,fr44],[1,420693,664315,39117318,3500562,8794496,39839701,10489285,20,9997021506,5004671620,2335810,1257436,27760603,418463,1019641,18139399]⟩,⟨[fr215,fr17,fr18,fr25,fr3,fr115,fr88,fr4,fr26,fr5,fr6,fr7,fr101,fr37,fr42,fr41,fr24,fr46],[10,4206930,6643150,391173180,92175852,108836394,20891434,383009646,141171648,200,99970215060,50046716200,23358100,12574360,132490838,22324029,10196410,108836394]⟩,⟨[fr215,fr18,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr101,fr37,fr42,fr43,fr12,fr24,fr44],[1,664315,39117318,3500562,8794496,39839701,10489285,20,9997021506,5004671620,2335810,1257436,27760603,418463,420693,1019641,18139399]⟩,⟨[fr215,fr1,fr18,fr2,fr3,fr5,fr6,fr7,fr101,fr217,fr40,fr43,fr12,fr24,fr67,fr218,fr147],[4,5029744,2657260,70872204,62733336,80,39988086024,20018686480,9343240,62934408,93534864,(-19304067),1682772,4078564,39102524,125866212,138381536]⟩,⟨[fr215,fr1,fr18,fr25,fr4,fr5,fr6,fr7,fr101,fr40,fr49,fr43,fr12,fr24,fr70,fr67,fr219],[2,2514872,1328630,62934408,161304918,40,19994043012,10009343240,4671620,15300228,62935710,(-9652359),841386,2039282,94502148,19551262,60646946]⟩,⟨[fr215,fr1,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr101,fr40,fr43,fr12,fr24,fr70,fr67,fr220],[4,5029744,2657260,125868816,121293892,201315944,80,39988086024,20018686480,9343240,30600456,12163137,1682772,4078564,189004296,39102524,125871420]⟩,⟨[fr215,fr18,fr25,fr2,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr101,fr43,fr12,fr24,fr46,fr172,fr173],[10,6643150,391173180,20891434,92175852,108836394,362118212,141171648,200,99970215060,50046716200,23358100,22324029,4206930,10196410,108836394,(-132490838),(-12574360)]⟩,⟨[fr215,fr18,fr25,fr2,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr101,fr43,fr12,fr24,fr46,fr177,fr178],[30,19929450,1173519540,62674302,276527556,326509182,1086354636,423514944,600,299910645180,150140148600,70074300,66972087,12620790,30589230,326509182,(-384898154),12574360]⟩,⟨[fr215,fr18,fr25,fr2,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr101,fr43,fr12,fr24,fr46,fr221,fr185],[10,6643150,391173180,20891434,92175852,108836394,362118212,141171648,200,99970215060,50046716200,23358100,22324029,4206930,10196410,108836394,119916478,12574360]⟩,⟨[fr215,fr1,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr43,fr12,fr24,fr76,fr77,fr67,fr227],[1,1257436,664315,20977919,9344903,39839701,10489285,20,5004671620,2335810,418463,420693,1019641,5293934,12321734,9775631,18139399]⟩,⟨[fr215,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr43,fr12,fr24,fr46,fr76,fr114,fr77,fr172,fr173],[10,6643150,391173180,20891434,362118212,141171648,200,50046716200,23358100,22324029,4206930,10196410,108836394,(-92175852),(-108836394),123217340,(-132490838),(-12574360)]⟩,⟨[fr215,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr43,fr12,fr24,fr46,fr76,fr114,fr77,fr177,fr178],[30,19929450,1173519540,62674302,1086354636,423514944,600,150140148600,70074300,66972087,12620790,30589230,326509182,(-276527556),(-326509182),369652020,(-384898154),12574360]⟩,⟨[fr215,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr43,fr12,fr24,fr46,fr76,fr114,fr77,fr221,fr185],[10,6643150,391173180,20891434,362118212,141171648,200,50046716200,23358100,22324029,4206930,10196410,108836394,(-92175852),(-108836394),123217340,119916478,12574360]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr36,fr101,fr37,fr217,fr39,fr49,fr50,fr24],[1,420693,664315,38249237,27719230,49460905,20,10040800256,5004671620,43778750,2335810,1257436,868081,8518195,27995531,4392139,1019641]⟩,⟨[fr215,fr1,fr2,fr20,fr4,fr5,fr188,fr6,fr7,fr101,fr75,fr67,fr68,fr69,fr63,fr70,fr204],[1,1257436,30323473,651,50328986,20,39117318,9997021506,5004671620,2335810,(-19304718),9775631,420693,664315,1019641,47251074,31467855]⟩,⟨[fr215,fr1,fr25,fr26,fr5,fr188,fr6,fr7,fr101,fr75,fr67,fr68,fr69,fr63,fr70,fr147,fr233],[1,1257436,20977919,10489285,20,18139399,9997021506,5004671620,2335810,1673852,9775631,420693,664315,1019641,5293934,39839701,49184604]⟩,⟨[fr215,fr1,fr25,fr2,fr5,fr6,fr7,fr101,fr75,fr67,fr68,fr69,fr63,fr70,fr207,fr147,fr214],[1,1257436,39117318,80652459,20,9997021506,5004671620,2335810,19813251,9775631,420693,664315,1019641,47251074,7650114,50328986,39117969]⟩,⟨[fr215,fr1,fr4,fr5,fr188,fr6,fr7,fr101,fr38,fr75,fr67,fr68,fr69,fr63,fr70,fr219,fr234],[1,1257436,80653110,20,39117969,9997021506,5004671620,2335810,651,(-19304718),9775631,420693,664315,1019641,47250423,30324124,31467855]⟩,⟨[fr215,fr1,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr101,fr75,fr67,fr68,fr69,fr63,fr235],[2,2514872,78234636,79558720,17588992,61540003,39117969,40,19994043012,10009343240,4671620,39626502,19551262,841386,1328630,2039282,54418197]⟩,⟨[fr215,fr1,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr51,fr67,fr68,fr69,fr63,fr76,fr77,fr78],[1,1257436,20977919,8507977,40676627,9652359,20,5004671620,2335810,836926,9775631,420693,664315,1019641,5293934,12321734,18139399]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr3,fr88,fr4,fr26,fr5,fr6,fr7,fr101,fr42,fr95,fr97,fr98,fr22],[10,12574360,4206930,6643150,282336786,92175852,20891434,274173252,32335254,200,99970215060,50046716200,23358100,119916478,108836394,(-108836394),22324029,10196410]⟩,⟨[fr215,fr1,fr25,fr3,fr86,fr4,fr5,fr6,fr7,fr101,fr42,fr95,fr97,fr99,fr12,fr30,fr31,fr103],[4,5029744,125868816,67316072,4577528,75444524,80,39988086024,20018686480,9343240,86768896,62935710,(-62935710),12163137,1682772,2657260,4078564,32335254]⟩,⟨[fr215,fr1,fr25,fr88,fr4,fr26,fr5,fr6,fr7,fr36,fr246,fr97,fr67,fr99,fr12,fr30,fr31,fr104],[3,3772308,51254707,32706329,154561242,29132045,60,30016289560,15014014860,25225042,7007430,7007430,43341753,87484,1262079,1992945,3058923,66097247]⟩]
private theorem frk13:FQ.allOk 17 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr215,fr1,fr17,fr25,fr3,fr88,fr4,fr5,fr6,fr7,fr101,fr42,fr95,fr97,fr111,fr13,fr16,fr247],[1,1257436,420693,26077995,4906218,4244827,28495167,20,9997021506,5004671620,2335810,16303015,13039323,(-13039323),1693482,664315,1019641,5389209]⟩,⟨[fr215,fr1,fr17,fr25,fr3,fr4,fr26,fr5,fr6,fr7,fr101,fr38,fr67,fr111,fr13,fr16,fr248],[4,5029744,1682772,191647256,159117440,123080006,78235938,80,39988086024,20018686480,9343240,35177984,39102524,19813251,2657260,4078564,108836394]⟩,⟨[fr215,fr1,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr101,fr246,fr116,fr97,fr117,fr67,fr118,fr12,fr16],[4,5029744,2657260,133037593,3747781,201315944,80,39988086024,20018686480,1017931,8325309,23431679,78620346,47251074,102616500,(-19304718),1682772,4078564]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr86,fr4,fr5,fr36,fr45,fr246,fr116,fr97,fr117,fr67,fr120,fr24,fr121],[18,22633848,7572474,11957670,576917522,4886632,905921748,360,142794204,26332336,42044580,127194202,397294850,169126540,461774250,86871231,18353538,90084089160]⟩,⟨[fr215,fr1,fr17,fr18,fr4,fr5,fr74,fr7,fr101,fr116,fr97,fr67,fr120,fr24,fr252,fr70,fr253,fr254],[24,30178464,10096632,15943560,1207895664,480,119964258072,147860808,56059440,242587784,984075908,1232415824,173040155,24471384,696227848,1134025776,256312556,228847388]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr2,fr115,fr4,fr5,fr74,fr7,fr101,fr97,fr67,fr24,fr130,fr70,fr131],[2,2514872,841386,1328630,78234636,60646946,7650114,100657972,40,9997021506,12321734,4671620,(-7650114),4251034,2039282,7994097,94502148,70585824]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr4,fr5,fr74,fr7,fr101,fr97,fr67,fr120,fr24,fr126,fr127,fr70,fr255],[2,2514872,841386,1328630,34321433,100657972,40,9997021506,12321734,4671620,15878494,51308250,9652359,2039282,16733743,30323473,64178675,31178722]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr2,fr4,fr5,fr74,fr101,fr97,fr117,fr67,fr120,fr24,fr76,fr114,fr77],[2,2514872,841386,1328630,78234636,13589730,100657972,40,10009343240,4671620,15878494,47057216,51308250,9652359,2039282,(-93726716),15878494,24643468]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr2,fr115,fr5,fr74,fr7,fr101,fr97,fr67,fr24,fr130,fr70,fr147,fr131],[2,2514872,841386,1328630,78234636,161304918,7650114,40,9997021506,12321734,4671620,(-7650114),4251034,2039282,7994097,94502148,100657972,70585824]⟩,⟨[fr215,fr1,fr17,fr18,fr4,fr5,fr74,fr7,fr38,fr116,fr97,fr67,fr24,fr130,fr258,fr259,fr260,fr261],[36,45267696,15144948,23915340,1811843496,720,179946387108,221791212,1066717516,296573416,614316144,394261340,36707076,24740223,275404104,634321148,84089160,793930740]⟩,⟨[fr215,fr1,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr101,fr246,fr116,fr97,fr117,fr67,fr24,fr171],[4,5029744,1682772,2657260,133037593,3747781,201315944,80,39988086024,20018686480,1017931,8325309,23431679,78620346,47251074,102616500,4078564,19304718]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr3,fr4,fr26,fr5,fr6,fr7,fr101,fr95,fr97,fr172,fr173,fr31,fr174],[10,4206930,6643150,282336786,20891434,92175852,253281818,32335254,200,99970215060,50046716200,23358100,108836394,(-108836394),(-132490838),(-12574360),10196410,22324029]⟩,⟨[fr215,fr18,fr25,fr2,fr3,fr4,fr26,fr5,fr6,fr7,fr101,fr95,fr97,fr172,fr173,fr31,fr175,fr12],[10,6643150,282336786,20891434,92175852,253281818,32335254,200,99970215060,50046716200,23358100,108836394,(-108836394),(-132490838),(-12574360),10196410,22324029,4206930]⟩,⟨[fr215,fr17,fr18,fr25,fr86,fr4,fr5,fr6,fr7,fr101,fr116,fr97,fr117,fr172,fr173,fr31,fr70,fr176],[2,841386,1328630,62356142,2288764,100657972,40,19994043012,10009343240,4671620,15878494,47635482,15300228,48793378,(-2514872),2039282,31012472,9652359]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr97,fr172,fr173,fr31,fr76,fr114,fr77,fr174],[10,4206930,6643150,391173180,20891434,362118212,141171648,200,50046716200,23358100,(-108836394),(-132490838),(-12574360),10196410,(-92175852),(-108836394),123217340,22324029]⟩,⟨[fr215,fr18,fr25,fr2,fr4,fr26,fr5,fr74,fr101,fr97,fr172,fr173,fr31,fr76,fr114,fr77,fr175,fr12],[10,6643150,391173180,20891434,362118212,141171648,200,50046716200,23358100,(-108836394),(-132490838),(-12574360),10196410,(-92175852),(-108836394),123217340,22324029,4206930]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr4,fr5,fr74,fr101,fr97,fr117,fr172,fr173,fr31,fr76,fr114,fr77,fr176],[2,841386,1328630,78234636,13589730,100657972,40,10009343240,4671620,15878494,47057216,48793378,(-2514872),2039282,(-93726716),15878494,24643468,9652359]⟩,⟨[fr215,fr17,fr18,fr25,fr3,fr88,fr4,fr26,fr5,fr6,fr7,fr101,fr95,fr97,fr177,fr178,fr31,fr179],[30,12620790,19929450,847010358,276527556,62674302,822519756,97005762,600,299910645180,150140148600,70074300,326509182,(-326509182),(-384898154),12574360,30589230,66972087]⟩,⟨[fr215,fr25,fr4,fr26,fr5,fr45,fr101,fr116,fr95,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr70,fr121],[6,185688966,214217140,31509760,120,24643468,14014860,20891434,28123508,9907326,(-10127042),2514872,6117846,859557,2524158,3985890,20329904,30028029720]⟩,⟨[fr215,fr3,fr4,fr5,fr74,fr7,fr101,fr38,fr117,fr177,fr178,fr31,fr182,fr12,fr30,fr264,fr265],[6,478588368,301973916,120,29991064518,36965202,14014860,6866292,188807130,53624042,2514872,6117846,(-28957077),2524158,3985890,241570200,384476646]⟩,⟨[fr215,fr25,fr4,fr5,fr74,fr7,fr101,fr246,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr70,fr127,fr266],[6,52763070,301973916,120,29991064518,36965202,7148568,6866292,97836711,249297464,2514872,6117846,(-28957077),2524158,3985890,192536025,90970419,150603687]⟩,⟨[fr215,fr2,fr5,fr74,fr7,fr101,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr70,fr268,fr147,fr264,fr269],[6,483922566,120,29991064518,36965202,14014860,(-3906),53616230,2514872,6117846,(-28957077),2524158,3985890,283510350,3906,301973916,234711720,188814942]⟩,⟨[fr215,fr2,fr5,fr74,fr7,fr246,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr70,fr276,fr147,fr277,fr127],[6,233331050,120,29991064518,36965202,14014860,47635482,148895006,2514872,6117846,(-28957077),2524158,3985890,158214592,15879796,301973916,107551026,141171648]⟩,⟨[fr215,fr25,fr3,fr26,fr5,fr74,fr7,fr116,fr177,fr178,fr31,fr182,fr12,fr30,fr147,fr277,fr260,fr279],[84,2871443508,3406340376,1843857648,1680,419874903252,517512828,414411204,(-906908228),35208208,85649844,(-205538535),35338212,55802460,2383777176,1243233612,196208040,2888273124]⟩,⟨[fr215,fr25,fr2,fr5,fr74,fr7,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr70,fr147,fr277,fr260,fr280],[6,234703908,483914754,120,29991064518,36965202,(-22950342),7723358,2514872,6117846,23982291,2524158,3985890,283506444,301973916,22950342,14014860,211757472]⟩,⟨[fr215,fr3,fr86,fr26,fr5,fr74,fr7,fr246,fr38,fr116,fr97,fr177,fr178,fr31,fr182,fr12,fr30,fr258],[6,1367075376,294592690,301973916,120,29991064518,36965202,14014860,148093466,6893054,(-341210298),(-656368770),2514872,6117846,122029881,2524158,3985890,375904320]⟩,⟨[fr215,fr25,fr2,fr4,fr5,fr74,fr101,fr97,fr117,fr177,fr178,fr31,fr182,fr12,fr30,fr76,fr114,fr77],[6,234703908,40769190,301973916,120,30028029720,14014860,47635482,141171648,148895006,2514872,6117846,(-28957077),2524158,3985890,(-281180148),47635482,73930404]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr4,fr5,fr6,fr7,fr101,fr246,fr116,fr97,fr117,fr177,fr178,fr31,fr184],[12,5048316,7971780,399112779,11243343,603947832,240,119964258072,60056059440,3053793,24975927,70295037,235861038,141753222,297790012,5029744,12235692,57914154]⟩,⟨[fr215,fr17,fr18,fr25,fr2,fr4,fr26,fr5,fr6,fr7,fr101,fr116,fr95,fr97,fr117,fr221,fr185,fr31],[4,1682772,2657260,115623278,3747781,132422381,8325309,80,39988086024,20018686480,9343240,10561867,30284127,1401474,8641638,341996,5029744,4078564]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr228,fr1,fr25,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr51,fr12,fr30,fr52,fr53,fr54],[20,25148720,782346360,184351704,217672788,766019292,240560428,400,199940430120,100093432400,46716200,239832956,95026496,41782868,8413860,13286300,54418197,20392820,54418197]⟩,⟨[fr228,fr1,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr12,fr30,fr52,fr53,fr230],[2,2514872,78234636,7001124,17588992,79679402,20978570,40,19994043012,10009343240,4671620,53006334,3347704,841386,1328630,18139399,2039282,18139399]⟩,⟨[fr228,fr1,fr25,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr51,fr57,fr58,fr13,fr59,fr54],[20,25148720,782346360,184351704,217672788,766019292,240560428,400,199940430120,100093432400,46716200,239832956,95026496,41782868,54418197,8413860,13286300,20392820,54418197]⟩,⟨[fr228,fr1,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr57,fr58,fr13,fr59,fr230],[2,2514872,78234636,7001124,17588992,79679402,20978570,40,19994043012,10009343240,4671620,53006334,3347704,18139399,841386,1328630,2039282,18139399]⟩,⟨[fr228,fr1,fr25,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr51,fr61,fr58,fr62,fr63,fr54],[20,25148720,782346360,184351704,217672788,766019292,240560428,400,199940430120,100093432400,46716200,239832956,95026496,41782868,54418197,8413860,13286300,20392820,54418197]⟩,⟨[fr228,fr1,fr25,fr3,fr86,fr4,fr26,fr5,fr6,fr7,fr229,fr42,fr75,fr61,fr58,fr62,fr63,fr230],[2,2514872,78234636,7001124,17588992,79679402,20978570,40,19994043012,10009343240,4671620,53006334,3347704,18139399,841386,1328630,2039282,18139399]⟩,⟨[fr228,fr25,fr2,fr3,fr115,fr4,fr26,fr5,fr6,fr7,fr229,fr37,fr75,fr30,fr236,fr79,fr80,fr81,fr54],[20,782346360,41782868,184351704,217672788,724236424,282343296,400,199940430120,100093432400,46716200,25148720,178592232,8067603,8413860,5218697,264981676,20392820,54418197]⟩,⟨[fr228,fr25,fr4,fr26,fr5,fr188,fr6,fr7,fr66,fr229,fr37,fr75,fr82,fr236,fr79,fr80,fr81,fr230],[1,29873466,39839701,10489285,20,6147529,10000117829,5004671620,3096323,2335810,1257436,1673852,2646967,420693,664315,3978965,1019641,3124290]⟩]
private theorem frk15:FQ.allOk 18 frc15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperP640x66:Rules53 .p 64 ⟨31351801,15676026,-24569925,5890677,6394885,-12284962,-4225125,0,749309,9190608,0,5000000000,-2774238,20,59686,290323,277429⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi un ut ezr erz kz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi un ut ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so un ut ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.so h.cz un ut uv cm ie gr her z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv cm ie gr her z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 z0x2 d0x0
   ·rcases step53 r (65) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut av cm hg z0x0 z0x1 z0x2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hs g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 3 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hs hL hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv hg ie la high.eq wax0 wax1
   ·rcases step53 w (76) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut uv av hg high.eq wax0 wax1 wax2 wax3 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz un ut yn ya hg la high.eq wax0 wax1 wax2 wax3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 high.eq g0x0 wax0 d0x0 d1x1 d1x3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut yn ya hg la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d1x5
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz un ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 k (69) with d3x0|d3x0
        ·rcases step53 w (85) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.ha hg high.eq wax0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 d0x1 d0x2 d1x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax1 eq7 d0x2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 d0x1 d0x2 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d1x1 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d1x0 d1x1 d1x5 d2x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya high.eq g0x0 wax1 eq7 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d2x0
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d0x3 d2x0 d3x0 d4x0
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d1x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.w5 g0x0 wax0 wax1 d1x0 d5x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.1 ya hg high.eq d0x1 d2x0 d4x0
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d1x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.w5 g0x0 wax0 wax1 d1x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 ie high.w2 d0x1 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d2x0
       ·rcases step53 p (1031) with d3x0|d3x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d0x3 d2x0 d3x0 d4x0
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d1x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.w5 g0x0 wax0 wax1 d1x0 d5x0
        ·rcases step53 w (86) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.1 ya hg high.eq d0x1 d2x0 d4x0
         ·rcases step53 r (44) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d1x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.w5 g0x0 wax0 wax1 d1x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 ie high.w2 d0x1 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 17 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 18 ζ h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 19 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hi h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y d0x1 d0x2 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (64) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 21 ζ h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm high.eq high.w2 g0x1 y
theorem capP64volumex65:Rules53 .p 64 ⟨80652459,30323473,-47251074,19304718,19813251,-39117368,-12163137,2335810,1257436,50,0,5000000000,-9775631,20,420693,664315,1019641⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz un yn ez ezr erz z0x0 z0x1 z0x2 z0x3 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 24 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 re ut yn ezr z0x0 z0x1 z0x2 z0x3 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 25 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut yn ez erz z0x0 z0x1 z0x2 z0x3 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 27 ζ h.q.hc h.q.hv.1 h.bi h.so un yn ez ezr erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x0
   ·rcases step53 r (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 28 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 re ut yn ezr z0x0 z0x1 z0x2 z0x3 z0x4 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 29 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.pay.pole.1 ut yn ez erz z0x0 z0x1 z0x2 z0x3 z0x4 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay erz z0x0 z0x1 z0x2 z0x3 z0x4 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re un ut yn ez erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi re un ut yn ez erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re un ut yn ez erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz un ut yn ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi un ut yn ez kz kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases splitMultiple53 hb0 (by decide) (-3) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut yn ez kwz z0x1 d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz av uk ay ez az z0x1 d0x0 d1x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pole.1 ut yn z0x1 d0x0 d1x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d3x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 yn kz z0x0 z0x1 d0x0 d4x0 d4x5 ve
      ·rcases step53 w (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut kwz z0x1 d0x0 d1x0 d3x0 d4x0 d5x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ya d3x0 d5x1
       ·rcases step53 k (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.so h.cz h.pay.pole.1 ut ay ez z0x0 z0x1 d2x1 d2x2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv yn cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn cm hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.bi h.so h.cz un ut yn cm hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 11 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn cm hg z0x0 z0x1 z0x2 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases step53 k (32) with d3x0|d3x0
      ·rcases step53 b (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 12 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.cz un ut yn ef her z0x0 z0x1 z0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 13 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz un ut yn her hw z0x0 z0x1 z0x2 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn her z0x0 z0x1 z0x2 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 15 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 16 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 17 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
    ·rcases step53 r (65) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 hg z0x0 d0x0 d1x1 d1x3 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (32) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn z0x0 z0x1 z0x2 d1x0 d1x5 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 19 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 20 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 21 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv yn cm ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 23 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz re un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 k (0) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.hv.1 h.b0 h.so d1x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 24 ζ h.q.hc h.q.he.2 h.so h.cz re un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 25 ζ h.q.hc h.q.he.2 h.q.hi h.cz un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
      ·rcases step53 w (1) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 26 ζ h.q.hc h.bi h.cz re un ut yn ie hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 27 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut yn hk g0x0 wax0 wax1 wax2 d3x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 6 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut yn cm hk hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 7 ζ h.q.he.2 h.bi h.so h.cz re un ut ue yn cm hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.cz un ut yn hg la high.eq wax0 wax1
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 30 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut yn hg la high.eq wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 31 ζ h.q.hc h.q.he.2 h.b0 h.bi h.so h.cz un ut uv ay high.eq g0x0 wax0 wax1 wax2 wax3 d0x0
   ·rcases step53 w (83) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.bi h.cz un ut yn hg la high.eq wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz un ut yn ie g0x0 wax0 wax1 wax2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ay lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz uv av ay lm high.eq high.w2 g0x0 wax0 wax1 d0x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 a (0) with d3x0|d3x0
        ·rcases step53 k (69) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut yn lm high.eq g0x0 wax0 wax1 d1x0 d2x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut yn high.eq g0x0 wax1 eq7 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 d0x1 d0x2 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 b (0) with d2x0|d2x0
       ·rcases step53 k (69) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut yn high.eq g0x0 wax1 eq7 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 h.q.he.2 h.bi d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d1x0
      ·rcases step53 k (68) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 9 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax1 eq7 d0x1 d0x2 d1x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d1x0
      ·rcases step53 k (68) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 9 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax1 eq7 d0x1 d0x2 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ay lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut yn la high.eq g0x0 g0x1 y d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 12 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut yn la high.eq g0x0 g0x1 y d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut yn lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 15 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 yn high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.cz un ut yn la high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 18 ζ h.q.he.2 h.bi h.so h.cz av yn lm la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·rcases step53 r (128) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 19 ζ h.q.hv.1 h.bi h.cz h.pay.pole.1 ut yn ie high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 20 ζ h.q.he.2 h.bi h.cz h.pay.pole.1 ut yn ay high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x2 d4x0
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d2x1 d4x0
       ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x0 d5x0
        ·rcases step53 w (256) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 21 ζ h.q.hi h.cz h.pay.pole.1 ut yn high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x2 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d2x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 22 ζ h.q.hi h.cz h.pay.pole.1 ut ay high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x1 d3x0 d5x1 d5x2
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d5x1 d6x0
         ·rcases step53 k (128) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 23 ζ h.q.he.2 h.q.hv.1 h.so h.cz h.pay.pole.1 ut lm g0x0 g0x1 y d0x0 d0x1 d0x2 d3x0 d5x1 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 24 ζ h.q.he.2 h.q.hi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x0 d5x1 d6x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 1 h.q.he.2 h.bi d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 25 ζ h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 25 ζ h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 ut ay ie lm high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 26 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 27 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut yn ay lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut yn lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchP64Cert0x66

section ProofsBranchE32Cert1x66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 224498208 (.sub (.v 0) (.v 1))) (.mul 107239096 (.v 1))) (.mul (-115101627) (.v 2))) (.mul 56126839 (.v 3))) (.mul 36880999 (.sub (.v 4) (.v 5)))) (.mul (-64544320) (.v 6))) (.mul (-54025440) (.sub (.v 7) (.v 5)))) (.mul 1456666 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15043643 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def Bfr8:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def Bfr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr10:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def Bfr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr12:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr15:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr16:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr17:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr18:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr19:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def Bfr20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr21:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr22:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr23:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr24:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr25:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def Bfr26:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def Bfr27:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr28:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr29:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr30:FQ.R:=.le (.k 32) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr31:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def Bfr32:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 224498208 (.sub (.v 0) (.v 1))) (.mul 107239096 (.v 1))) (.mul (-115101627) (.v 2))) (.mul 56126839 (.v 3))) (.mul 36880999 (.sub (.v 4) (.v 5)))) (.mul (-64544320) (.v 6))) (.mul (-54025440) (.sub (.v 7) (.v 5)))) (.mul 1456666 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15043643 (.v 11))) (.mul 75076288 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def Bfr33:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr34:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def Bfr35:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr36:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr37:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def Bfr38:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr39:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr40:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def Bfr41:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 1))
private noncomputable def Bfr42:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def Bfr43:FQ.R:=.le (.v 7) (.k 38)
private noncomputable def Bfr44:FQ.R:=.le (.mul 32 (.add (.k 1) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr45:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 2))
private noncomputable def Bfr46:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 7)
private noncomputable def Bfr47:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr48:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr49:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr50:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 2))
private noncomputable def Bfr51:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 6)
private noncomputable def Bfr52:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def Bfr53:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def Bfr54:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr55:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr56:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 12))
private noncomputable def Bfr57:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def Bfr58:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 2)
private noncomputable def Bfr59:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr60:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def Bfr61:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr62:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr63:FQ.R:=.eq (.v 12) (.mul 2 (.k 32))
private noncomputable def Bfr64:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def Bfr65:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr66:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr67:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr68:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 32 (.k 2))
private noncomputable def Bfr69:FQ.R:=.eq (.v 7) (.mul 3 (.k 32))
private noncomputable def Bfr70:FQ.R:=.le (.mul 4 (.k 32)) (.v 7)
private noncomputable def Bfr71:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def Bfr72:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr73:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr74:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def Bfr75:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr76:FQ.R:=.le (.v 3) (.k 19)
private noncomputable def Bfr77:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 13))
private noncomputable def Bfr78:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 3)
private noncomputable def Bfr79:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr80:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def Bfr81:FQ.R:=.le (.mul 2 (.add (.k 13) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr82:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr83:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr84:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr85:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr86:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def Bfr87:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def Bfr88:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr89:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def Bfr90:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def Bfr91:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def Bfr92:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr93:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def Bfr94:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr95:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr96:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr97:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 10))
private noncomputable def Bfr98:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr99:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def Bfr100:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr101:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr102:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr103:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr104:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr105:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr106:FQ.R:=.le (.v 8) (.mul 4 (.k 0))
private noncomputable def Bfr107:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr108:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr109:FQ.R:=.le (.v 5) (.mul 4 (.k 0))
private noncomputable def Bfr110:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def Bfr111:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 0)
private noncomputable def Bfr112:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr113:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def Bfr114:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def Bfr115:FQ.R:=.le (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5))
private noncomputable def Bfr116:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 11))
private noncomputable def Bfr117:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr118:FQ.R:=.le (.v 0) (.mul 4 (.k 0))
private noncomputable def Bfr119:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 8)
private noncomputable def Bfr120:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr121:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr122:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def Bfr123:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr124:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def Bfr125:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr126:FQ.R:=.le (.v 2) (.k 26)
private noncomputable def Bfr127:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 13))
private noncomputable def Bfr128:FQ.R:=.le (.v 8) (.k 3)
private noncomputable def Bfr129:FQ.R:=.le (.v 13) (.k 53)
private noncomputable def Bfr130:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def Bfr131:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr132:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr133:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def Bfr134:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 1))
private noncomputable def Bfr135:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 4)
private noncomputable def Bfr136:FQ.R:=.le (.v 2) (.k 23)
private noncomputable def Bfr137:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr138:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 0)
private noncomputable def Bfr139:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 11))
private noncomputable def Bfr140:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 7 (.v 0))) (.mul 2 (.v 10)))
private noncomputable def Bfr141:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 4)
private noncomputable def Bfr142:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr143:FQ.R:=.le (.v 5) (.mul 4 (.k 1))
private noncomputable def Bfr144:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 8)
private noncomputable def Bfr145:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def Bfr146:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def Bfr147:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def Bfr148:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def Bfr149:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def Bfr150:FQ.R:=.eq (.v 5) (.k 32)
private noncomputable def Bfr151:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def Bfr152:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def Bfr153:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr154:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr155:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr156:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr157:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 7 (.v 0))) (.mul 2 (.v 6)))
private noncomputable def Bfr158:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr159:FQ.R:=.le (.v 2) (.k 27)
private noncomputable def Bfr160:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 3)
private noncomputable def Bfr161:FQ.R:=.le (.v 3) (.mul 4 (.k 1))
private noncomputable def Bfr162:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 0)
private noncomputable def Bfr163:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 3))
private noncomputable def Bfr164:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr165:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr166:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 5)
private noncomputable def Bfr167:FQ.R:=.le (.v 2) (.k 25)
private noncomputable def Bfr168:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr169:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 4)
private noncomputable def Bfr170:FQ.R:=.le (.v 8) (.mul 4 (.k 2))
private noncomputable def Bfr171:FQ.R:=.le (.add (.mul 4 (.k 2)) (.k 4)) (.v 0)
private noncomputable def Bfr172:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 5))
private noncomputable def Bfr173:FQ.R:=.le (.add (.mul 4 (.k 2)) (.k 4)) (.v 8)
private noncomputable def Bfr174:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr175:FQ.R:=.le (.v 3) (.k 27)
private noncomputable def Bfr176:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 7))
private noncomputable def Bfr177:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr178:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr179:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def Bfr180:FQ.R:=.eq (.v 12) (.mul 3 (.k 32))
private noncomputable def Bfr181:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def Bfr182:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def Bfr183:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 164165031 (.sub (.v 0) (.v 1))) (.mul 107239096 (.v 1))) (.mul (-132001973) (.v 2))) (.mul 56126839 (.v 3))) (.mul 36880999 (.sub (.v 4) (.v 5)))) (.mul (-64544320) (.v 6))) (.mul (-54025440) (.sub (.v 7) (.v 5)))) (.mul 1456666 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15043643 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr184:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 164165031 (.sub (.v 0) (.v 1))) (.mul 107239096 (.v 1))) (.mul (-132001973) (.v 2))) (.mul 56126839 (.v 3))) (.mul 36880999 (.sub (.v 4) (.v 5)))) (.mul (-64544320) (.v 6))) (.mul (-54025440) (.sub (.v 7) (.v 5)))) (.mul 1456666 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15043643 (.v 11))) (.mul 75076288 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def Bfr185:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr186:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 228331811 (.sub (.v 0) (.v 1))) (.mul 109155732 (.v 1))) (.mul (-136448701) (.v 2))) (.mul 56819618 (.v 3))) (.mul 37708716 (.sub (.v 4) (.v 5)))) (.mul (-66580389) (.v 6))) (.mul (-54969961) (.sub (.v 7) (.v 5)))) (.mul 1643961 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15412189 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr187:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr188:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 228331811 (.sub (.v 0) (.v 1))) (.mul 109155732 (.v 1))) (.mul (-136448701) (.v 2))) (.mul 56819618 (.v 3))) (.mul 37708716 (.sub (.v 4) (.v 5)))) (.mul (-66580389) (.v 6))) (.mul (-54969961) (.sub (.v 7) (.v 5)))) (.mul 1643961 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 15412189 (.v 11))) (.mul 80554161 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr72,Bfr80],[1,1]⟩,⟨[Bfr110,Bfr111],[1,1]⟩,⟨[Bfr112,Bfr72],[1,1]⟩,⟨[Bfr72,Bfr118],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr71,Bfr72,Bfr73],[1,1,1]⟩,⟨[Bfr71,Bfr133,Bfr134],[1,1,1]⟩,⟨[Bfr137,Bfr138,Bfr139],[1,1,1]⟩,⟨[Bfr71,Bfr111,Bfr134],[1,1,1]⟩,⟨[Bfr71,Bfr134,Bfr111],[1,1,1]⟩,⟨[Bfr71,Bfr162,Bfr163],[1,1,1]⟩,⟨[Bfr71,Bfr171,Bfr172],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr13,Bfr95,Bfr131,Bfr79],[2,1,1,3]⟩]
private theorem Bfrk2:FQ.allOk 3 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr57,Bfr58,Bfr59,Bfr60,Bfr61,Bfr62],[1,1,1,2,1,1]⟩,⟨[Bfr3,Bfr57,Bfr60,Bfr151,Bfr153,Bfr161],[4,1,2,1,3,2]⟩]
private theorem Bfrk3:FQ.allOk 5 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr59,Bfr33,Bfr93,Bfr94,Bfr95,Bfr96,Bfr97],[19,6,8,2,3,3,12]⟩,⟨[Bfr59,Bfr93,Bfr94,Bfr95,Bfr96,Bfr135,Bfr136],[7,8,2,3,3,6,12]⟩,⟨[Bfr59,Bfr93,Bfr94,Bfr95,Bfr96,Bfr141,Bfr116],[19,8,2,3,3,6,12]⟩,⟨[Bfr3,Bfr148,Bfr149,Bfr150,Bfr151,Bfr152,Bfr153],[4,2,1,2,1,2,3]⟩]
private theorem Bfrk4:FQ.allOk 6 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr13,Bfr98,Bfr99,Bfr95,Bfr100,Bfr96,Bfr101,Bfr102],[8,3,6,4,6,1,3,9]⟩,⟨[Bfr3,Bfr103,Bfr104,Bfr98,Bfr100,Bfr105],[3,3,1,2,1,2]⟩,⟨[Bfr3,Bfr103,Bfr104,Bfr98,Bfr109,Bfr105],[3,3,1,2,1,2]⟩,⟨[Bfr3,Bfr113,Bfr103,Bfr98,Bfr114,Bfr115,Bfr105,Bfr116],[12,2,8,(-1),2,4,3,3]⟩,⟨[Bfr13,Bfr98,Bfr99,Bfr95,Bfr101,Bfr96,Bfr142,Bfr143],[8,3,6,4,3,1,9,6]⟩,⟨[Bfr3,Bfr164,Bfr113,Bfr103,Bfr98,Bfr165,Bfr166,Bfr167],[5,3,6,2,(-5),1,5,9]⟩]
private theorem Bfrk5:FQ.allOk 7 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr2,Bfr55,Bfr28,Bfr3,Bfr65,Bfr66,Bfr67,Bfr68,Bfr69],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[Bfr2,Bfr55,Bfr28,Bfr3,Bfr65,Bfr66,Bfr67,Bfr68,Bfr70],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[Bfr120,Bfr121,Bfr122,Bfr123,Bfr124,Bfr95,Bfr125,Bfr126],[7,2,6,3,4,3,3,6]⟩,⟨[Bfr3,Bfr154,Bfr123,Bfr124,Bfr155,Bfr156,Bfr157,Bfr158,Bfr159],[14,14,5,8,4,2,2,12,10]⟩]
private theorem Bfrk6:FQ.allOk 8 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr2,Bfr3,Bfr47,Bfr48,Bfr49,Bfr50,Bfr51,Bfr52,Bfr53,Bfr54],[7,1,1,3,2,1,5,2,4,3]⟩]
private theorem Bfrk7:FQ.allOk 9 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12],[1,15043643,70914049,11318576,114345929,14231759,14231109,325,1456341,64544320,1456341,(-27663321),5002913332]⟩,⟨[Bfr0,Bfr1,Bfr13,Bfr2,Bfr4,Bfr14,Bfr6,Bfr7,Bfr15,Bfr16,Bfr11,Bfr17],[1,15043643,78775578,13987013,117259112,5002913332,143319749,1456666,64544320,28463518,(-27663321),110152279]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr5,Bfr14,Bfr6,Bfr8,Bfr18,Bfr9,Bfr11,Bfr19,Bfr20,Bfr21],[1,15043643,713170685,117259112,5002913332,14231109,1456666,204598040,77318912,176934719,1456666,320400635,217372632]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr9,Bfr19,Bfr23],[2,30087286,55326642,89412188,54670471,231605190,57583505,10005826664,28462218,2913332,44640711,2913332,29121287]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr9,Bfr10,Bfr11,Bfr24,Bfr25],[3,45130929,167467843,320400635,31376701,15008739996,42693327,10028311,193632960,32665463,(-82989963),22637152,5658313]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr26,Bfr11,Bfr24,Bfr27],[5,75218215,322721600,237132333,129875246,513010689,203160117,25014566660,71155545,58718956,184404995,58718956,66002286]⟩,⟨[Bfr0,Bfr1,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr8,Bfr9,Bfr10,Bfr30],[2,30087286,2600,141828098,22635852,228691858,28462218,20040115546,10005826664,2913332,129091240,2913332,27664621]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr16,Bfr31],[6,90261858,387265920,190608470,85387548,568637662,220304558,60120346638,30017479992,8739996,117437912,110642997]⟩,⟨[Bfr183,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12],[1,15043643,54013703,11318576,54012752,14231759,14231109,325,1456341,64544320,1456341,(-27663321),5002913332]⟩,⟨[Bfr183,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr15,Bfr16,Bfr11,Bfr17],[2,30087286,2913333,160464489,113851870,10005826664,292466164,2913332,132001973,54013703,(-58239975),220304558]⟩,⟨[Bfr183,Bfr1,Bfr2,Bfr5,Bfr14,Bfr6,Bfr8,Bfr18,Bfr9,Bfr11,Bfr19,Bfr20,Bfr21],[1,15043643,334271277,56925935,5002913332,14231109,1456666,83931686,77318912,56268365,1456666,139401104,96706278]⟩,⟨[Bfr183,Bfr1,Bfr22,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr9,Bfr19,Bfr23],[2,30087286,55326642,55611496,54670471,110938836,57583505,10005826664,28462218,2913332,44640711,2913332,29121287]⟩,⟨[Bfr183,Bfr1,Bfr2,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr9,Bfr10,Bfr11,Bfr24,Bfr25],[3,45130929,116766805,139401104,31376701,15008739996,42693327,10028311,193632960,32665463,(-82989963),22637152,5658313]⟩,⟨[Bfr183,Bfr1,Bfr22,Bfr13,Bfr2,Bfr4,Bfr5,Bfr14,Bfr6,Bfr26,Bfr11,Bfr24,Bfr27],[5,75218215,322721600,129875246,152630603,81469558,203160117,25014566660,71155545,58718956,184404995,58718956,66002286]⟩,⟨[Bfr183,Bfr1,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr8,Bfr9,Bfr10,Bfr30],[2,30087286,2600,108027406,22635852,108025504,28462218,20040115546,10005826664,2913332,129091240,2913332,27664621]⟩,⟨[Bfr183,Bfr1,Bfr22,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr16,Bfr31],[6,90261858,387265920,89206394,85387548,206638600,220304558,60120346638,30017479992,8739996,117437912,110642997]⟩,⟨[Bfr186,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12],[4,61648756,210431868,45360502,466168928,55895890,55893292,1299,6574545,266321556,6574545,(-115486692),20013151688]⟩,⟨[Bfr186,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr15,Bfr16,Bfr11,Bfr17],[2,30824378,3287923,165703497,238352158,10006575844,300844048,3287922,136448701,52607967,(-61031269),223579158]⟩,⟨[Bfr186,Bfr1,Bfr2,Bfr5,Bfr14,Bfr6,Bfr8,Bfr18,Bfr9,Bfr11,Bfr19,Bfr20,Bfr21],[1,15412189,708143519,119176079,5003287922,13973323,1643961,208760252,79563826,179888579,1643961,326946445,221743689]⟩,⟨[Bfr186,Bfr1,Bfr22,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr9,Bfr19,Bfr23],[2,30824378,57743346,50757912,56483807,236372386,58463579,10006575844,27946646,3287922,44900499,3287922,30516933]⟩,⟨[Bfr186,Bfr1,Bfr2,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr9,Bfr10,Bfr11,Bfr24,Bfr25],[6,92473134,224926798,653892890,61163584,30019727532,83839938,21201943,399482334,66562445,(-173230038),45360502,11338177]⟩,⟨[Bfr186,Bfr1,Bfr22,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr26,Bfr11,Bfr24,Bfr27],[5,77060945,332901945,143028147,133142834,522705316,206317913,25016439610,69866615,60005844,188543580,60005844,68225649]⟩,⟨[Bfr186,Bfr1,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr8,Bfr9,Bfr10,Bfr30],[1,15412189,1299,52607967,11339476,116542232,13973323,10020549167,5003287922,1643961,66581688,1643961,14436486]⟩,⟨[Bfr186,Bfr1,Bfr22,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr187,Bfr31],[1,15412189,66580389,52607967,14627398,116542232,17261245,10020549167,5003287922,1643961,60005844,18854358]⟩]
private theorem Bfrk8:FQ.allOk 12 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr32,Bfr1,Bfr28,Bfr13,Bfr33,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr34,Bfr35,Bfr36],[2,30087286,15368038,55996371,21837957,178391385,56126839,20040115546,10005826664,2913332,100,5695898,51924041]⟩,⟨[Bfr32,Bfr22,Bfr2,Bfr5,Bfr6,Bfr29,Bfr7,Bfr37,Bfr34,Bfr35,Bfr38,Bfr39,Bfr40,Bfr41],[2,33264978,561969214,101031996,20040115546,10005826664,2913332,30087286,163573614,121072028,66743114,216277658,(-66743114),111648271]⟩,⟨[Bfr32,Bfr13,Bfr4,Bfr5,Bfr6,Bfr29,Bfr42,Bfr7,Bfr37,Bfr34,Bfr35,Bfr40,Bfr43,Bfr44],[2,212418486,222956403,11561821,20528791648,10005826664,162892034,2913332,30087286,355871454,21063936,(-162892034),348511129,44565018]⟩,⟨[Bfr32,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr8,Bfr37,Bfr34,Bfr40,Bfr45,Bfr46,Bfr12],[2,21063936,147654762,25549184,165602904,94464504,28462218,2913332,30087286,24260722,2913332,38337665,66002286,10005826664]⟩,⟨[Bfr32,Bfr1,Bfr22,Bfr2,Bfr55,Bfr6,Bfr29,Bfr7,Bfr34,Bfr38,Bfr40,Bfr45,Bfr46,Bfr56],[2,30087286,27438612,258873226,20040032,20040115546,10005826664,2913332,234518324,117259112,(-117259112),61132273,14213666,165761660]⟩,⟨[Bfr32,Bfr22,Bfr2,Bfr5,Bfr6,Bfr29,Bfr7,Bfr35,Bfr38,Bfr39,Bfr40,Bfr45,Bfr63,Bfr64],[2,33264978,561969214,101031996,20040115546,10005826664,2913332,121072028,66743114,216277658,(-66743114),111648271,(-163573614),(-30087286)]⟩,⟨[Bfr32,Bfr2,Bfr4,Bfr5,Bfr14,Bfr6,Bfr37,Bfr34,Bfr35,Bfr40,Bfr45,Bfr74,Bfr75,Bfr76],[4,523889876,233494320,235542128,20011653328,56924436,60174572,227139136,42127872,(-83482182),32020907,83482182,5826664,182535086]⟩,⟨[Bfr32,Bfr22,Bfr13,Bfr4,Bfr14,Bfr6,Bfr37,Bfr34,Bfr45,Bfr75,Bfr77,Bfr78,Bfr79],[1,6612473,107239096,117259112,5002913332,14231109,15043643,15043693,27012720,1456666,17144441,110152279,115101627]⟩,⟨[Bfr32,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr37,Bfr40,Bfr45,Bfr81,Bfr25],[6,255848185,130433698,232912846,731206653,205260865,30017479992,85386654,45131079,90261858,45131079,36880348,192656377,36391083]⟩,⟨[Bfr32,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr37,Bfr34,Bfr45,Bfr81,Bfr27],[6,180629720,190608470,202825460,686075574,220304558,30017479992,85386654,90261858,90262158,51924041,117437912,8739996]⟩,⟨[Bfr32,Bfr22,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr37,Bfr34,Bfr40,Bfr45,Bfr82],[2,242945208,279659334,157553756,231605190,160466790,10005826664,28462218,2913332,30087286,288269866,(-129091240),104339951,132004572]⟩,⟨[Bfr32,Bfr1,Bfr28,Bfr4,Bfr6,Bfr8,Bfr35,Bfr83,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr12],[2,30087286,100102050,234518224,28462218,2913332,2913034,25026712,77993468,28462218,56126839,169728860,227290220,10005826664]⟩,⟨[Bfr32,Bfr1,Bfr28,Bfr13,Bfr4,Bfr6,Bfr7,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr87,Bfr12],[2,30087286,88783975,11318075,234518224,28462218,2913332,67720039,220304558,56126839,169728860,230203254,17144441,10005826664]⟩,⟨[Bfr32,Bfr1,Bfr2,Bfr4,Bfr14,Bfr6,Bfr7,Bfr40,Bfr88,Bfr85,Bfr86,Bfr89,Bfr90,Bfr91],[10,150436430,1544625604,1172591120,50029133320,142311090,14566660,242269053,616984684,280634195,484537606,14565915,227703138,546160041]⟩,⟨[Bfr32,Bfr1,Bfr13,Bfr2,Bfr4,Bfr14,Bfr6,Bfr7,Bfr35,Bfr40,Bfr85,Bfr86,Bfr87,Bfr92],[2,30087286,641862362,197180916,234518224,10005826664,28462218,2913332,427384170,220304558,56126839,440609016,220304558,406320234]⟩,⟨[Bfr32,Bfr1,Bfr28,Bfr13,Bfr4,Bfr6,Bfr7,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr106,Bfr12],[2,30087286,88783975,11318075,234518224,28462218,2913332,67720039,220304558,56126839,169728860,230203254,17144441,10005826664]⟩,⟨[Bfr32,Bfr1,Bfr55,Bfr107,Bfr4,Bfr14,Bfr6,Bfr7,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr91],[2,30087286,41952310,36125944,234518224,10005826664,28462218,2913332,85476834,220304558,56126839,98701680,188250944,106540770]⟩,⟨[Bfr32,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr40,Bfr85,Bfr86,Bfr79,Bfr106,Bfr92],[2,30087286,427384170,214478192,234518224,10005826664,28462218,2913332,220304558,56126839,440609016,230203254,220304558,406320234]⟩,⟨[Bfr32,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr106,Bfr108],[6,90261858,211522175,703554672,30017479992,85386654,8739996,203160117,660913674,168380517,509186580,779393737,51433323,88783975]⟩,⟨[Bfr32,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr74,Bfr90,Bfr89],[6,90261858,414682292,703554672,30017479992,85386654,8739996,254593440,168380517,509186580,576233620,160466790,114376142,291944092]⟩,⟨[Bfr32,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr74,Bfr90,Bfr108],[6,90261858,414682292,703554672,30017479992,85386654,8739996,254593440,168380517,509186580,576233620,160466790,406320234,291944092]⟩,⟨[Bfr32,Bfr1,Bfr28,Bfr4,Bfr14,Bfr6,Bfr8,Bfr35,Bfr40,Bfr85,Bfr86,Bfr79,Bfr90,Bfr117],[2,30087286,315775523,234518224,10005826664,28462218,2913332,2913034,111608945,56126839,223217790,118594607,108695613,80233395]⟩,⟨[Bfr32,Bfr1,Bfr28,Bfr4,Bfr14,Bfr6,Bfr8,Bfr35,Bfr40,Bfr85,Bfr86,Bfr79,Bfr90,Bfr119],[2,30087286,235542128,234518224,10005826664,28462218,2913332,56401964,84864480,56126839,169728860,38361212,135440078,53488930]⟩,⟨[Bfr32,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr74,Bfr89,Bfr90],[6,90261858,414682292,703554672,30017479992,85386654,8739996,254593440,168380517,509186580,576233620,160466790,291944092,114376142]⟩,⟨[Bfr32,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr83,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr128,Bfr132],[2,30087286,234518224,10005826664,28462218,2913332,33765814,107123808,22636150,56126839,169728860,230203254,2913034,100102050]⟩,⟨[Bfr32,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr108,Bfr140,Bfr117],[50,752182150,5862955600,248958997574,711555450,72833300,72833300,493621617,1403170975,4493488620,6384828788,629747438,593334513,375400680]⟩,⟨[Bfr32,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr108,Bfr117,Bfr140],[50,752182150,5862955600,248958997574,711555450,72833300,72833300,493621617,1403170975,4493488620,6384828788,629747438,375400680,593334513]⟩,⟨[Bfr32,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr108,Bfr144],[18,270785574,566846486,2110664016,90052439976,256159962,26219988,(-48860148),406320234,505141551,1527559740,2405901250,334071964,75080136]⟩,⟨[Bfr32,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr35,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr25,Bfr145],[4,60174572,469036448,20011653328,56924436,34288882,277670000,235542128,740915266,262406753,539661820,182736508,28462218,300306150]⟩,⟨[Bfr32,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr86,Bfr79,Bfr74,Bfr146,Bfr140,Bfr130,Bfr147],[28,421222004,3283255136,139223660528,398471052,40786648,(-376986585),961850966,3222845556,162690218,255083015,428956384,1571551492,549978119]⟩,⟨[Bfr32,Bfr1,Bfr4,Bfr14,Bfr6,Bfr26,Bfr35,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr27,Bfr147],[12,180523716,1407109344,60034959984,170773308,282828557,317786753,(-282828557),320931181,336761034,718067010,1063432771,300308549,450459225]⟩,⟨[Bfr32,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr140,Bfr160],[2,30087286,21063936,15242666,234518224,9948902228,28462218,2913332,2913332,18586771,119675436,230203254,28462218,75080136]⟩]
private theorem Bfrk9:FQ.allOk 13 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr32,Bfr1,Bfr55,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr117,Bfr132],[10,150436430,14565170,1172591120,50029133320,142311090,14566660,14566660,217391226,280634195,898697724,1136451100,75080136,615182268]⟩,⟨[Bfr32,Bfr1,Bfr4,Bfr14,Bfr6,Bfr35,Bfr85,Bfr86,Bfr79,Bfr168,Bfr169,Bfr140,Bfr155],[10,150436430,1172591120,49588524204,142311090,469740946,280634195,881217732,681275324,14566660,48860148,220304558,364421266]⟩,⟨[Bfr32,Bfr1,Bfr55,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr169,Bfr132],[10,150436430,14565170,1172591120,50029133320,142311090,14566660,14566660,217391226,280634195,898697724,1136451100,75080136,540102132]⟩,⟨[Bfr32,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr40,Bfr85,Bfr86,Bfr79,Bfr168,Bfr169,Bfr170],[2,30087286,21063936,214478192,234518224,10005826664,28462218,220304558,56126839,440609016,230203254,2913332,406320234,220304558]⟩,⟨[Bfr32,Bfr1,Bfr4,Bfr14,Bfr6,Bfr35,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr173,Bfr174,Bfr175],[12,180523716,1407109344,60034959984,170773308,1068552128,(-132675482),471084256,787220259,1618985460,312667396,132675482,17479992,900918450]⟩,⟨[Bfr32,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr86,Bfr79,Bfr160,Bfr176],[9,135392787,276600590,510619669,1055332008,45026219988,128079981,31696765,31696765,90906439,427018836,1035914643,505141551,18586771]⟩,⟨[Bfr32,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr84,Bfr85,Bfr86,Bfr79,Bfr160,Bfr177],[2,30087286,89641700,43033782,234518224,10005826664,28462218,34288882,31696765,137155428,230203254,48860148,2913332]⟩,⟨[Bfr32,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr35,Bfr40,Bfr88,Bfr85,Bfr86,Bfr178,Bfr179],[2,30087286,100102050,234518224,10005826664,28462218,2913332,21063936,84864480,135440078,56126839,169728860,(-332620994),84864480]⟩,⟨[Bfr32,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr83,Bfr40,Bfr88,Bfr63,Bfr64],[6,93277892,244967790,150901419,686075574,168380517,60120346638,30017479992,8739996,30086084,90258252,65513871,(-30089990),(-90261858)]⟩,⟨[Bfr32,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr83,Bfr40,Bfr88,Bfr180,Bfr181],[6,93277892,244967790,150901419,686075574,168380517,60120346638,30017479992,8739996,30086084,90258252,65513871,(-2704),30087286]⟩,⟨[Bfr32,Bfr28,Bfr13,Bfr2,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr37,Bfr83,Bfr40,Bfr88,Bfr182],[6,93277892,150901419,244967790,535174155,168380517,60120346638,30017479992,8739996,60171868,30086084,90258252,65513871,30089990]⟩,⟨[Bfr184,Bfr1,Bfr33,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr185,Bfr7,Bfr34,Bfr35,Bfr36],[2,30087286,3405303,71364409,129089440,56126839,20058548200,10005826664,18432654,2913332,100,39496590,51924041]⟩,⟨[Bfr184,Bfr2,Bfr107,Bfr3,Bfr5,Bfr6,Bfr29,Bfr7,Bfr37,Bfr34,Bfr35,Bfr39,Bfr40,Bfr41],[2,222918654,41087892,2612796,116464666,20040115546,10005826664,2913332,30087286,112263170,21063936,88001548,(-41087892),60337827]⟩,⟨[Bfr184,Bfr13,Bfr4,Bfr5,Bfr6,Bfr29,Bfr42,Bfr7,Bfr37,Bfr34,Bfr35,Bfr40,Bfr43,Bfr44],[2,178617794,85389703,28462167,20427389572,10005826664,129091342,2913332,30087286,288270070,21063936,(-129091342),264009399,27664672]⟩,⟨[Bfr184,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr8,Bfr37,Bfr34,Bfr40,Bfr45,Bfr46,Bfr12],[2,21063936,113854070,25549184,44936550,94464504,28462218,2913332,30087286,24260722,2913332,38337665,66002286,10005826664]⟩,⟨[Bfr184,Bfr1,Bfr22,Bfr2,Bfr5,Bfr6,Bfr29,Bfr7,Bfr34,Bfr38,Bfr40,Bfr45,Bfr46,Bfr56],[2,30087286,7398580,164952438,100626322,20040115546,10005826664,2913332,13225648,6612774,(-6612774),51112257,94799956,35075290]⟩,⟨[Bfr184,Bfr2,Bfr107,Bfr3,Bfr5,Bfr6,Bfr29,Bfr7,Bfr35,Bfr39,Bfr40,Bfr45,Bfr63,Bfr64],[2,222918654,41087892,2612796,116464666,20040115546,10005826664,2913332,21063936,88001548,(-41087892),60337827,(-112263170),(-30087286)]⟩,⟨[Bfr184,Bfr2,Bfr3,Bfr5,Bfr14,Bfr6,Bfr37,Bfr34,Bfr35,Bfr40,Bfr45,Bfr74,Bfr75,Bfr76],[2,222918654,2612796,116464666,10005826664,28462218,30087286,112263170,21063936,(-41087892),16337053,41087892,2913332,88001548]⟩,⟨[Bfr184,Bfr22,Bfr13,Bfr4,Bfr14,Bfr6,Bfr37,Bfr34,Bfr45,Bfr75,Bfr77,Bfr78,Bfr79],[1,6612473,107239096,56925935,5002913332,14231109,15043643,15043693,27012720,1456666,17144441,110152279,132001973]⟩,⟨[Bfr184,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr37,Bfr40,Bfr45,Bfr81,Bfr25],[6,255848185,29031622,232912846,369207591,205260865,30017479992,85386654,45131079,90261858,45131079,36880348,192656377,36391083]⟩,⟨[Bfr184,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr26,Bfr37,Bfr34,Bfr40,Bfr45,Bfr27],[10,105319680,305261206,259750492,422689608,406320234,50029133320,142311090,117437912,150436430,385312754,(-117437912),125686039,132004572]⟩,⟨[Bfr184,Bfr22,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr37,Bfr34,Bfr40,Bfr45,Bfr82],[2,242945208,245858642,157553756,110938836,160466790,10005826664,28462218,2913332,30087286,288269866,(-129091240),104339951,132004572]⟩,⟨[Bfr184,Bfr1,Bfr28,Bfr4,Bfr6,Bfr8,Bfr35,Bfr83,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr12],[2,30087286,100102050,113851870,28462218,2913332,2913034,25026712,77993468,28462218,56126839,169728860,261090912,10005826664]⟩,⟨[Bfr184,Bfr1,Bfr28,Bfr13,Bfr4,Bfr6,Bfr7,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr87,Bfr12],[2,30087286,88783975,11318075,113851870,28462218,2913332,67720039,220304558,56126839,169728860,264003946,17144441,10005826664]⟩,⟨[Bfr184,Bfr1,Bfr2,Bfr4,Bfr14,Bfr6,Bfr7,Bfr40,Bfr88,Bfr85,Bfr86,Bfr89,Bfr90,Bfr91],[10,150436430,1375622144,569259350,50029133320,142311090,14566660,242269053,616984684,280634195,484537606,14565915,227703138,546160041]⟩,⟨[Bfr184,Bfr1,Bfr13,Bfr2,Bfr4,Bfr14,Bfr6,Bfr7,Bfr35,Bfr40,Bfr85,Bfr86,Bfr87,Bfr92],[2,30087286,641862362,163380224,113851870,10005826664,28462218,2913332,427384170,220304558,56126839,440609016,220304558,406320234]⟩,⟨[Bfr184,Bfr1,Bfr28,Bfr13,Bfr2,Bfr4,Bfr6,Bfr7,Bfr40,Bfr88,Bfr85,Bfr86,Bfr106,Bfr12],[2,30087286,21063936,79038114,277756366,113851870,28462218,2913332,84864480,135440078,56126839,169728860,84864480,10005826664]⟩,⟨[Bfr184,Bfr1,Bfr2,Bfr4,Bfr14,Bfr6,Bfr7,Bfr40,Bfr88,Bfr85,Bfr86,Bfr106,Bfr90,Bfr91],[10,150436430,1457191268,569259350,50029133320,142311090,14566660,245182236,640290148,280634195,490363972,29131830,216050406,537420492]⟩,⟨[Bfr184,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr40,Bfr85,Bfr86,Bfr79,Bfr106,Bfr92],[2,30087286,427384170,214478192,113851870,10005826664,28462218,2913332,220304558,56126839,440609016,264003946,220304558,406320234]⟩,⟨[Bfr184,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr106,Bfr108],[6,90261858,211522175,341555610,30017479992,85386654,8739996,203160117,660913674,168380517,509186580,880795813,51433323,88783975]⟩,⟨[Bfr184,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr74,Bfr90,Bfr89],[6,90261858,414682292,341555610,30017479992,85386654,8739996,254593440,168380517,509186580,677635696,160466790,114376142,291944092]⟩,⟨[Bfr184,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr74,Bfr90,Bfr108],[6,90261858,414682292,341555610,30017479992,85386654,8739996,254593440,168380517,509186580,677635696,160466790,406320234,291944092]⟩]
private theorem Bfrk10:FQ.allOk 13 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr184,Bfr1,Bfr13,Bfr2,Bfr4,Bfr14,Bfr6,Bfr8,Bfr35,Bfr40,Bfr85,Bfr86,Bfr90,Bfr117],[2,30087286,315775523,163380224,113851870,10005826664,28462218,2913332,318688557,111608945,56126839,223217790,108695613,80233395]⟩,⟨[Bfr184,Bfr1,Bfr28,Bfr4,Bfr14,Bfr6,Bfr8,Bfr35,Bfr40,Bfr85,Bfr86,Bfr79,Bfr90,Bfr119],[2,30087286,235542128,113851870,10005826664,28462218,2913332,56401964,84864480,56126839,169728860,72161904,135440078,53488930]⟩,⟨[Bfr184,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr74,Bfr89,Bfr90],[6,90261858,414682292,341555610,30017479992,85386654,8739996,254593440,168380517,509186580,677635696,160466790,291944092,114376142]⟩,⟨[Bfr184,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr83,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr128,Bfr132],[2,30087286,113851870,10005826664,28462218,2913332,33765814,107123808,22636150,56126839,169728860,264003946,2913034,100102050]⟩,⟨[Bfr184,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr108,Bfr140,Bfr117],[50,752182150,2846296750,248958997574,711555450,72833300,72833300,493621617,1403170975,4493488620,7229846088,629747438,593334513,375400680]⟩,⟨[Bfr184,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr108,Bfr117,Bfr140],[50,752182150,2846296750,248958997574,711555450,72833300,72833300,493621617,1403170975,4493488620,7229846088,629747438,375400680,593334513]⟩,⟨[Bfr184,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr108,Bfr144],[18,270785574,566846486,1024666830,90052439976,256159962,26219988,(-48860148),406320234,505141551,1527559740,2710107478,334071964,75080136]⟩,⟨[Bfr184,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr35,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr25,Bfr145],[4,60174572,227703740,20011653328,56924436,34288882,277670000,235542128,740915266,262406753,539661820,250337892,28462218,300306150]⟩,⟨[Bfr184,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr86,Bfr79,Bfr74,Bfr146,Bfr140,Bfr130,Bfr147],[28,421222004,1593926180,139223660528,398471052,40786648,(-376986585),961850966,3696055244,162690218,255083015,428956384,1571551492,549978119]⟩,⟨[Bfr184,Bfr1,Bfr4,Bfr14,Bfr6,Bfr26,Bfr35,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr27,Bfr147],[12,180523716,683111220,60034959984,170773308,282828557,317786753,(-282828557),320931181,336761034,718067010,1266236923,300308549,450459225]⟩,⟨[Bfr184,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr140,Bfr160],[2,30087286,21063936,15242666,113851870,9948902228,28462218,2913332,2913332,18586771,119675436,264003946,28462218,75080136]⟩,⟨[Bfr184,Bfr1,Bfr55,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr117,Bfr132],[10,150436430,14565170,569259350,50029133320,142311090,14566660,14566660,217391226,280634195,898697724,1305454560,75080136,615182268]⟩,⟨[Bfr184,Bfr1,Bfr4,Bfr14,Bfr6,Bfr35,Bfr85,Bfr86,Bfr79,Bfr168,Bfr169,Bfr140,Bfr155],[10,150436430,569259350,49588524204,142311090,469740946,280634195,881217732,850278784,14566660,48860148,220304558,364421266]⟩,⟨[Bfr184,Bfr1,Bfr55,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr169,Bfr132],[10,150436430,14565170,569259350,50029133320,142311090,14566660,14566660,217391226,280634195,898697724,1305454560,75080136,540102132]⟩,⟨[Bfr184,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr40,Bfr85,Bfr86,Bfr79,Bfr168,Bfr169,Bfr170],[2,30087286,21063936,214478192,113851870,10005826664,28462218,220304558,56126839,440609016,264003946,2913332,406320234,220304558]⟩,⟨[Bfr184,Bfr1,Bfr4,Bfr14,Bfr6,Bfr35,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr173,Bfr174,Bfr175],[12,180523716,683111220,60034959984,170773308,1068552128,(-132675482),471084256,787220259,1618985460,515471548,132675482,17479992,900918450]⟩,⟨[Bfr184,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr86,Bfr79,Bfr160,Bfr176],[9,135392787,276600590,510619669,512333415,45026219988,128079981,31696765,31696765,90906439,427018836,1188017757,505141551,18586771]⟩,⟨[Bfr184,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr84,Bfr85,Bfr86,Bfr79,Bfr160,Bfr177],[2,30087286,89641700,43033782,113851870,10005826664,28462218,34288882,31696765,137155428,264003946,48860148,2913332]⟩,⟨[Bfr184,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr35,Bfr40,Bfr88,Bfr85,Bfr86,Bfr178,Bfr179],[2,30087286,100102050,113851870,10005826664,28462218,2913332,21063936,84864480,135440078,56126839,169728860,(-298820302),84864480]⟩,⟨[Bfr184,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr83,Bfr40,Bfr88,Bfr63,Bfr64],[6,93277892,143565714,150901419,324076512,168380517,60120346638,30017479992,8739996,30086084,90258252,65513871,(-30089990),(-90261858)]⟩,⟨[Bfr184,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr83,Bfr40,Bfr88,Bfr180,Bfr181],[6,93277892,143565714,150901419,324076512,168380517,60120346638,30017479992,8739996,30086084,90258252,65513871,(-2704),30087286]⟩,⟨[Bfr184,Bfr28,Bfr13,Bfr2,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr37,Bfr83,Bfr40,Bfr88,Bfr182],[6,93277892,150901419,143565714,173175093,168380517,60120346638,30017479992,8739996,60171868,30086084,90258252,65513871,30089990]⟩,⟨[Bfr188,Bfr1,Bfr13,Bfr33,Bfr4,Bfr5,Bfr6,Bfr29,Bfr185,Bfr7,Bfr34,Bfr35,Bfr36],[1,15412189,39749734,2312871,90766270,28409809,10029384860,5003287922,8835693,1643961,50,22809465,26560152]⟩,⟨[Bfr188,Bfr22,Bfr2,Bfr5,Bfr6,Bfr29,Bfr7,Bfr37,Bfr34,Bfr35,Bfr38,Bfr39,Bfr40,Bfr41],[3,39923460,796867119,153698569,30061647501,15009863766,4931883,46236567,250066385,183759610,101914834,329556638,(-101914834),170383976]⟩,⟨[Bfr188,Bfr13,Bfr4,Bfr5,Bfr6,Bfr29,Bfr42,Bfr7,Bfr37,Bfr34,Bfr35,Bfr40,Bfr43,Bfr44],[2,190365818,210405563,27946595,20440588768,10006575844,133163478,3287922,30824378,297151434,27947544,(-133163478),272902851,28873023]⟩,⟨[Bfr188,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr8,Bfr37,Bfr34,Bfr40,Bfr45,Bfr46,Bfr12],[2,27947544,111791778,25966874,168146737,96172295,27946646,3287922,30824378,24248634,3287922,39352677,68225649,10006575844]⟩,⟨[Bfr188,Bfr1,Bfr22,Bfr2,Bfr55,Bfr6,Bfr29,Bfr7,Bfr34,Bfr38,Bfr40,Bfr45,Bfr46,Bfr56],[2,30824378,21347946,223847608,20040694,20041098334,10006575844,3287922,238352258,119176079,(-119176079),62356461,14773000,168471569]⟩,⟨[Bfr188,Bfr22,Bfr2,Bfr5,Bfr6,Bfr29,Bfr7,Bfr35,Bfr38,Bfr39,Bfr40,Bfr45,Bfr63,Bfr64],[3,39923460,796867119,153698569,30061647501,15009863766,4931883,183759610,101914834,329556638,(-101914834),170383976,(-250066385),(-46236567)]⟩,⟨[Bfr188,Bfr2,Bfr4,Bfr5,Bfr14,Bfr6,Bfr37,Bfr34,Bfr35,Bfr40,Bfr45,Bfr74,Bfr75,Bfr76],[4,495136316,230445308,246259008,20013151688,55893292,61648756,238862984,55895088,(-88607014),31113925,88607014,6575844,203011694]⟩,⟨[Bfr188,Bfr22,Bfr13,Bfr4,Bfr14,Bfr6,Bfr37,Bfr34,Bfr45,Bfr75,Bfr77,Bfr78,Bfr79],[2,6574946,218311464,238352158,10006575844,27946646,30824378,30824478,54969961,3287922,34522490,223579158,272897402]⟩,⟨[Bfr188,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr37,Bfr40,Bfr45,Bfr81,Bfr25],[2,93638505,4658490,79533518,248496703,69388973,10006575844,27946646,15412239,30824378,15412239,12569355,65690961,12124317]⟩,⟨[Bfr188,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr37,Bfr34,Bfr45,Bfr81,Bfr27],[1,33975720,12604071,34629346,116542232,37263193,5003287922,13973323,15412189,15412239,8853384,20001948,1643961]⟩]
private theorem Bfrk11:FQ.allOk 13 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr188,Bfr22,Bfr2,Bfr3,Bfr4,Bfr5,Bfr14,Bfr6,Bfr8,Bfr37,Bfr34,Bfr40,Bfr45,Bfr82],[1,122477526,124121538,81209086,118186193,82198972,5003287922,13973323,1643961,15412189,148575615,(-66581688),53789163,68225649]⟩,⟨[Bfr188,Bfr1,Bfr28,Bfr4,Bfr6,Bfr8,Bfr35,Bfr83,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr12],[3,46236567,163070599,357528237,41919969,4931883,2969658,40279003,125768892,41919969,85229427,258101498,406376445,15009863766]⟩,⟨[Bfr188,Bfr1,Bfr28,Bfr13,Bfr4,Bfr6,Bfr7,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr87,Bfr12],[6,92473134,290160545,35980653,715056474,83839938,9863766,206317913,670737474,170458854,516202996,818692206,51783735,30019727532]⟩,⟨[Bfr188,Bfr1,Bfr107,Bfr4,Bfr14,Bfr6,Bfr7,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr89,Bfr91],[4,61648756,66195542,476704316,20013151688,55893292,6575844,145540976,408792851,113639236,235421598,545794804,38365465,163070599]⟩,⟨[Bfr188,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr40,Bfr85,Bfr86,Bfr79,Bfr87,Bfr89,Bfr92],[4,61648756,436622928,476704316,20013151688,55893292,6575844,226866631,113639236,453733062,545794804,6574946,220291685,164396597]⟩,⟨[Bfr188,Bfr1,Bfr28,Bfr13,Bfr4,Bfr6,Bfr7,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr106,Bfr12],[6,92473134,290160545,35980653,715056474,83839938,9863766,206317913,670737474,170458854,516202996,818692206,51783735,30019727532]⟩,⟨[Bfr188,Bfr1,Bfr55,Bfr107,Bfr4,Bfr14,Bfr6,Bfr7,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr91],[1,15412189,23019279,20385432,119176079,5003287922,13973323,1643961,44058337,111789579,28409809,47345760,113429422,58032109]⟩,⟨[Bfr188,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr40,Bfr85,Bfr86,Bfr79,Bfr106,Bfr92],[1,15412189,220291685,109155732,119176079,5003287922,13973323,1643961,111789579,28409809,223579108,136448701,111789579,206317913]⟩,⟨[Bfr188,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr106,Bfr108],[18,277419402,688263049,2145169422,90059182596,251519814,29591298,618953739,2012212422,511376562,1548608988,2746237163,155351205,290160545]⟩,⟨[Bfr188,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr74,Bfr90,Bfr89],[9,138709701,653608394,1072584711,45029591298,125759907,14795649,387152472,255688281,774304494,1063641712,246596916,164396597,454557142]⟩,⟨[Bfr188,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr74,Bfr90,Bfr108],[9,138709701,653608394,1072584711,45029591298,125759907,14795649,387152472,255688281,774304494,1063641712,246596916,618953739,454557142]⟩,⟨[Bfr188,Bfr1,Bfr28,Bfr4,Bfr14,Bfr6,Bfr8,Bfr35,Bfr40,Bfr85,Bfr86,Bfr79,Bfr90,Bfr117],[1,15412189,164228990,119176079,5003287922,13973323,1643961,989886,56716770,28409809,113433490,80386006,55072809,41099486]⟩,⟨[Bfr188,Bfr1,Bfr28,Bfr4,Bfr14,Bfr6,Bfr8,Bfr35,Bfr40,Bfr85,Bfr86,Bfr79,Bfr90,Bfr119],[3,46236567,369388512,357528237,15009863766,41919969,4931883,85168630,129050824,85229427,258101498,117859560,206317913,82198972]⟩,⟨[Bfr188,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr74,Bfr89,Bfr90],[9,138709701,653608394,1072584711,45029591298,125759907,14795649,387152472,255688281,774304494,1063641712,246596916,454557142,164396597]⟩,⟨[Bfr188,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr83,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr128,Bfr132],[3,46236567,357528237,15009863766,41919969,4931883,49187977,155465472,35980653,85229427,258101498,409346103,2969658,163070599]⟩,⟨[Bfr188,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr108,Bfr140,Bfr117],[25,385304725,2979401975,124436168142,349333075,41099025,41099025,227713136,710245225,2285109160,3746606054,335388529,323014954,201395015]⟩,⟨[Bfr188,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr108,Bfr117,Bfr140],[25,385304725,2979401975,124436168142,349333075,41099025,41099025,227713136,710245225,2285109160,3746606054,335388529,201395015,323014954]⟩,⟨[Bfr188,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr108,Bfr144],[27,416129103,929235617,3217754133,135088773894,377279721,44386947,(-76450062),618953739,767064843,2322913482,4222514701,538399774,120837009]⟩,⟨[Bfr188,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr35,Bfr83,Bfr40,Bfr85,Bfr86,Bfr79,Bfr25,Bfr145],[4,61648756,476704316,20013151688,55893292,34522490,302154096,246259008,773299514,276709835,561562796,243640708,27946646,326141198]⟩,⟨[Bfr188,Bfr1,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr86,Bfr79,Bfr74,Bfr146,Bfr140,Bfr130,Bfr147],[4,61648756,476704316,19888402280,55893292,6575844,(-58303041),132892534,545794804,31188250,33690635,62374704,227278472,89585723]⟩,⟨[Bfr188,Bfr1,Bfr4,Bfr14,Bfr6,Bfr26,Bfr35,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr27,Bfr147],[12,184946268,1430112948,60039455064,167679876,305762137,337368301,(-305762137),329447417,340917708,706264794,1300016111,325489669,489211797]⟩,⟨[Bfr188,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr85,Bfr86,Bfr79,Bfr140,Bfr160],[2,30824378,27947544,22684942,238352158,9950682552,27946646,3287922,3287922,16540615,118362328,272897402,27946646,80558006]⟩,⟨[Bfr188,Bfr1,Bfr55,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr117,Bfr132],[5,77060945,4949430,595880395,25016439610,69866615,8219805,8219805,110145618,142049045,457021832,677294075,40279003,330439099]⟩,⟨[Bfr188,Bfr1,Bfr4,Bfr14,Bfr6,Bfr35,Bfr85,Bfr86,Bfr79,Bfr168,Bfr169,Bfr140,Bfr155],[5,77060945,595880395,24792860452,69866615,236748393,142049045,447158066,445495112,8219805,25483354,111789579,166879533]⟩,⟨[Bfr188,Bfr1,Bfr55,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr169,Bfr132],[5,77060945,4949430,595880395,25016439610,69866615,8219805,8219805,110145618,142049045,457021832,677294075,40279003,290160096]⟩,⟨[Bfr188,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr40,Bfr85,Bfr86,Bfr79,Bfr168,Bfr169,Bfr170],[1,15412189,13973772,109155732,119176079,5003287922,13973323,111789579,28409809,223579108,136448701,1643961,206317913,111789579]⟩,⟨[Bfr188,Bfr1,Bfr4,Bfr14,Bfr6,Bfr35,Bfr40,Bfr84,Bfr85,Bfr86,Bfr79,Bfr173,Bfr174,Bfr175],[4,61648756,476704316,20013151688,55893292,384240432,(-47563846),164172672,276709835,561562796,161554372,47563846,6575844,326141198]⟩,⟨[Bfr188,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr8,Bfr40,Bfr84,Bfr86,Bfr79,Bfr160,Bfr176],[9,138709701,311121302,519008203,1072584711,45029591298,125759907,31336264,31336264,92678677,433386786,1228038309,511376562,16540615]⟩,⟨[Bfr188,Bfr1,Bfr28,Bfr13,Bfr4,Bfr14,Bfr6,Bfr84,Bfr85,Bfr86,Bfr79,Bfr160,Bfr177],[1,15412189,48496262,22849507,119176079,5003287922,13973323,17261245,15668132,69044930,136448701,25483354,1643961]⟩,⟨[Bfr188,Bfr1,Bfr13,Bfr4,Bfr14,Bfr6,Bfr7,Bfr35,Bfr40,Bfr88,Bfr85,Bfr86,Bfr178,Bfr179],[3,46236567,163070599,357528237,15009863766,41919969,4931883,41921316,129050824,206317913,85229427,258101498,(-457846865),129050824]⟩,⟨[Bfr188,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr83,Bfr40,Bfr88,Bfr63,Bfr64],[1,19110968,21784791,25775962,116542232,28409809,10020549167,5003287922,1643961,5137196,15411588,11148564,(-5137847),(-15412189)]⟩,⟨[Bfr188,Bfr28,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr83,Bfr40,Bfr88,Bfr180,Bfr181],[3,57332904,65354373,77327886,349626696,85229427,30061647501,15009863766,4931883,15411588,46234764,33445692,(-1352),15412189]⟩]
private theorem Bfrk12:FQ.allOk 13 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr188,Bfr28,Bfr13,Bfr2,Bfr4,Bfr5,Bfr6,Bfr29,Bfr7,Bfr37,Bfr83,Bfr40,Bfr88,Bfr182],[1,19110968,25775962,21784791,90766270,28409809,10020549167,5003287922,1643961,10274342,5137196,15411588,11148564,5137847]⟩]
private theorem Bfrk13:FQ.allOk 13 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr32,Bfr1,Bfr22,Bfr4,Bfr14,Bfr6,Bfr8,Bfr83,Bfr40,Bfr86,Bfr79,Bfr127,Bfr128,Bfr129,Bfr130],[72,1083142296,11743713866,8442656064,360209759904,1024639848,104879952,2326594798,11304136860,13301890928,15701622324,370715259,7926625104,741430518,18869742768]⟩,⟨[Bfr184,Bfr1,Bfr22,Bfr4,Bfr14,Bfr6,Bfr8,Bfr83,Bfr40,Bfr86,Bfr79,Bfr127,Bfr128,Bfr129,Bfr130],[72,1083142296,11743713866,4098667320,360209759904,1024639848,104879952,2326594798,11304136860,13301890928,16918447236,370715259,7926625104,741430518,18869742768]⟩,⟨[Bfr188,Bfr1,Bfr22,Bfr4,Bfr14,Bfr6,Bfr8,Bfr83,Bfr40,Bfr86,Bfr79,Bfr127,Bfr128,Bfr129,Bfr130],[72,1109677608,11701350862,8580677688,360236730384,1006079256,118365192,2368471994,11495804412,13517717248,17362273692,376898361,8041006848,753796722,19166946936]⟩]
private theorem Bfrk14:FQ.allOk 14 Bfrc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem peakE32gap0x66:EvenRules53 32 ⟨224498208,107239096,-115101627,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 0 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay erz d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so un ut yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 1 ζ h.q.he.2 h.q.hv.1 h.so un ut yn cm hg ie la hw high.eq d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 2 ζ h.q.hi h.bi h.so un ut av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 3 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ay cm hg high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 un ut yn hg la high.eq d0x0 d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 high.eq d1x0 d2x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 5 ζ h.q.he.2 h.q.hv.1 h.so un ut yn ie la hw high.eq d0x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d2x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 6 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 un cm hg ie high.eq d0x0 d2x1 d3x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 7 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 un cm hg d0x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d2x1 d6x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 8 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm high.eq d0x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 9 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un cm hg d0x0 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 10 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm hg high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 11 ζ h.q.hc h.q.he.1 h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 13 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d1x0 d5x1 d5x2 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 14 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ie high.eq d0x0 d1x0 d3x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 h.q.he.2 h.q.ha hg lm d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 0 h.q.hi high.eq d1x0 d2x0 d3x0 d5x1 d5x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 16 ζ h.q.hc h.q.hv.2 h.q.ha h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 2 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 20 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 21 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 21 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 22 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 0 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d1x0 d2x0 d3x3 d6x0 d7x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 24 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 ay d6x0 d7x0
         ·rcases step53 r (23) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 1 h.q.he.2 hg lm d2x0 d4x1 d6x0 d8x0
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 25 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 25 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 3 ay d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 2 h.q.he.2 hg lm d2x0 d4x1 d5x0 d7x0
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 26 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 4 h.q.hi high.eq d1x0 d2x0 d3x2 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 27 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d8x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 28 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 29 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 30 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 0 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 1 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 2 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 4 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 28 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 29 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 30 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk9 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 0 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 1 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 2 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 4 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 8 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 9 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 10 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 d1x1
theorem peakE32gap1x66:EvenRules53 32 ⟨164165031,107239096,-132001973,56126839,36880999,-64544320,-54025440,1456666,15043643,75076288,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 8 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 10 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay erz d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 14 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 11 ζ h.q.hc h.q.hr h.b0 h.bi h.so un ut ue yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 12 ζ h.q.hv.1 h.q.ha h.b0 h.so un ut yn cm hg ie hw high.eq d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 13 ζ h.q.hi h.bi h.so un ut av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 14 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ay cm hg high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so un ut yn hg la high.eq d0x0 d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 high.eq d1x0 d2x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 16 ζ h.q.hv.1 h.q.ha h.b0 h.so un ut yn ie hw high.eq d0x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d2x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 17 ζ h.q.hv.1 h.b0 h.so h.pay.pole.1 un cm hg ie high.eq d0x0 d2x1 d3x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 18 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 un cm hg d0x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d2x1 d6x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 19 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm high.eq d0x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 20 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya cm hg high.eq d0x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 21 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm hg high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 22 ζ h.q.hc h.q.he.1 h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 24 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d1x0 d5x1 d5x2 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 25 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ie high.eq d0x0 d1x0 d3x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 h.q.he.2 h.q.ha hg lm d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 0 h.q.hi high.eq d1x0 d2x0 d3x0 d5x1 d5x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 26 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un yn high.eq high.w2 d0x0 d1x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 27 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d1x0 d4x0 d5x2 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 2 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 30 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 31 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 1 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 1 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d1x0 d2x0 d3x3 d6x0 d7x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 3 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 ay d6x0 d7x0
         ·rcases step53 r (23) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 1 h.q.he.2 hg lm d2x0 d4x1 d6x0 d8x0
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 3 ay d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 2 h.q.he.2 hg lm d2x0 d4x1 d5x0 d7x0
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 5 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 4 h.q.hi high.eq d1x0 d2x0 d3x2 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d8x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 7 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 8 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 12 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 13 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 15 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 7 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 8 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 12 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 13 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 15 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 19 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 20 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 21 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 d1x1
theorem peakE32gap2x66:EvenRules53 32 ⟨228331811,109155732,-136448701,56819618,37708716,-66580389,-54969961,1643961,15412189,80554161,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 16 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 18 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 19 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay erz d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 22 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk8 23 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 22 ζ h.q.hc h.q.hi h.q.hr h.bi h.so un ut ue yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 23 ζ h.q.he.2 h.q.hv.1 h.so un ut yn cm hg ie la hw high.eq d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 24 ζ h.q.hi h.bi h.so un ut av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 25 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ay cm hg high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 un ut yn hg la high.eq d0x0 d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 high.eq d1x0 d2x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 27 ζ h.q.he.2 h.q.hv.1 h.so un ut yn ie la hw high.eq d0x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d2x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 28 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 un cm hg ie high.eq d0x0 d2x1 d3x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 29 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 un cm hg d0x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d2x1 d6x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 30 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm high.eq d0x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 31 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un cm hg d0x0 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 0 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm hg high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 1 ζ h.q.hc h.q.he.1 h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 3 ζ h.q.hc h.q.ha h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d3x0 d5x1 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 h.q.he.2 h.q.ha hg lm d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 0 h.q.hi high.eq d1x0 d2x0 d3x0 d5x1 d5x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 6 ζ h.q.hc h.q.hv.2 h.q.ha h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 8 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 2 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 9 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 10 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 11 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 11 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 12 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 2 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d1x0 d2x0 d3x3 d6x0 d7x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 14 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 ay d6x0 d7x0
         ·rcases step53 r (23) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 1 h.q.he.2 hg lm d2x0 d4x1 d6x0 d8x0
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 3 ay d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 2 h.q.he.2 hg lm d2x0 d4x1 d5x0 d7x0
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 16 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 4 h.q.hi high.eq d1x0 d2x0 d3x2 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d8x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 18 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 19 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 23 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 24 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 26 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 27 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 18 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 19 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 3 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 23 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 24 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 26 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 27 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 30 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 31 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE32Cert1x66
