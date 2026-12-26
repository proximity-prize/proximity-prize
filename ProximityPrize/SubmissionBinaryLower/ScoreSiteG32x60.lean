import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 245977845 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 93948152 (.v 3))) (.mul 113733752 (.sub (.v 4) (.v 5)))) (.mul (-70781547) (.v 6))) (.mul (-55979498) (.sub (.v 7) (.v 5)))) (.mul 2561144 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 6278476 (.v 11))) (.mul 3988781 (.v 12))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.eq (.v 13) (.k 32)
private noncomputable def fr15:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr16:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def fr17:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def fr18:FQ.R:=.le (.mul (-4) (.v 13)) (.v 12)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr20:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr21:FQ.R:=.le (.mul (-8) (.v 13)) (.v 12)
private noncomputable def fr22:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr23:FQ.R:=.le (.mul 3 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr24:FQ.R:=.le (.mul (-12) (.v 13)) (.v 12)
private noncomputable def fr25:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr26:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr27:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def fr28:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr29:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 245977845 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 93948152 (.v 3))) (.mul 113733752 (.sub (.v 4) (.v 5)))) (.mul (-70781547) (.v 6))) (.mul (-55979498) (.sub (.v 7) (.v 5)))) (.mul 2561144 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-61012905) (.v 14))) (.mul 20 (.v 10))) (.mul 6278476 (.v 11))) (.mul 3988781 (.v 12))) (.k 0)
private noncomputable def fr30:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr31:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr32:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr33:FQ.R:=.le (.v 13) (.v 14)
private noncomputable def fr34:FQ.R:=.le (.add (.mul (-12) (.v 13)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fr35:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr36:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 245977845 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 93948152 (.v 3))) (.mul 113733752 (.sub (.v 4) (.v 5)))) (.mul (-70781547) (.v 6))) (.mul (-55979498) (.sub (.v 7) (.v 5)))) (.mul 2561144 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-61012905) (.v 15))) (.mul 20 (.v 10))) (.mul 6278476 (.v 11))) (.mul 3988781 (.v 12))) (.k 0)
private noncomputable def fr37:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr38:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr39:FQ.R:=.le (.v 13) (.v 15)
private noncomputable def fr40:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr41:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 245977845 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 93948152 (.v 3))) (.mul 113733752 (.sub (.v 4) (.v 5)))) (.mul (-70781547) (.v 6))) (.mul (-55979498) (.sub (.v 7) (.v 5)))) (.mul 2561144 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-61012905) (.v 16))) (.mul 20 (.v 10))) (.mul 6278476 (.v 11))) (.mul 3988781 (.v 12))) (.k 0)
private noncomputable def fr42:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr43:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 8)
private noncomputable def fr44:FQ.R:=.le (.add (.v 13) (.v 6)) (.v 4)
private noncomputable def fr45:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr46:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr47:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 16))
private noncomputable def fr48:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 17))
private noncomputable def fr49:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr51:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr52:FQ.R:=.le (.mul 2 (.add (.k 16) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr53:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr54:FQ.R:=.le (.v 7) (.k 29)
private noncomputable def fr55:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 8)
private noncomputable def fr56:FQ.R:=.eq (.v 15) (.v 13)
private noncomputable def fr57:FQ.R:=.le (.add (.k 29) (.k 1)) (.v 7)
private noncomputable def fr58:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr59:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def fr60:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fr61:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr62:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr63:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr64:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr65:FQ.R:=.eq (.v 15) (.mul 2 (.v 13))
private noncomputable def fr66:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr67:FQ.R:=.eq (.v 15) (.mul 3 (.v 13))
private noncomputable def fr68:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr69:FQ.R:=.le (.mul 4 (.v 13)) (.v 15)
private noncomputable def fr70:FQ.R:=.le (.mul 4 (.v 13)) (.v 8)
private noncomputable def fr71:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def fr72:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr73:FQ.R:=.le (.v 4) (.v 6)
private noncomputable def fr74:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.v 4)
private noncomputable def fr75:FQ.R:=.le (.add (.mul 2 (.v 6)) (.v 5)) (.add (.v 3) (.v 1))
private noncomputable def fr76:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 17))
private noncomputable def fr77:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr78:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr79:FQ.R:=.le (.mul 2 (.add (.k 17) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr80:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr81:FQ.R:=.le (.v 7) (.k 28)
private noncomputable def fr82:FQ.R:=.le (.sub (.v 14) (.v 13)) (.v 8)
private noncomputable def fr83:FQ.R:=.eq (.v 14) (.v 13)
private noncomputable def fr84:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr85:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 7)
private noncomputable def fr86:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr87:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr88:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr89:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr90:FQ.R:=.le (.mul 2 (.v 13)) (.v 14)
private noncomputable def fr91:FQ.R:=.lt (.v 3) (.mul (-9) (.v 4))
private noncomputable def fr92:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.v 4))
private noncomputable def fr93:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))) (.mul 15 (.v 4))) (.v 3)
private noncomputable def fr94:FQ.R:=.le (.mul (-9) (.v 13)) (.v 12)
private noncomputable def fr95:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 13))) (.v 12)
private noncomputable def fr96:FQ.R:=.le (.mul 7 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr97:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr98:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr99:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 11)
private noncomputable def fr100:FQ.R:=.le (.v 16) (.v 13)
private noncomputable def fr101:FQ.R:=.le (.mul (-5) (.v 13)) (.v 12)
private noncomputable def fr102:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr103:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 11)
private noncomputable def fr104:FQ.R:=.le (.v 15) (.v 13)
private noncomputable def fr105:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr106:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr107:FQ.R:=.le (.v 16) (.mul 2 (.v 13))
private noncomputable def fr108:FQ.R:=.le (.mul 2 (.v 13)) (.v 11)
private noncomputable def fr109:FQ.R:=.le (.mul 2 (.v 13)) (.v 12)
private noncomputable def fr110:FQ.R:=.le (.v 15) (.mul 2 (.v 13))
private noncomputable def fr111:FQ.R:=.le (.mul 9 (.v 13)) (.v 12)
private noncomputable def fr112:FQ.R:=.le (.v 15) (.mul 3 (.v 13))
private noncomputable def fr113:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fr114:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr115:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr116:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr117:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr118:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 16))) (.v 12)
private noncomputable def fr119:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr120:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 15))) (.v 12)
private noncomputable def fr121:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr122:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr123:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr124:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr125:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 13))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr127:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 13))
private noncomputable def fr128:FQ.R:=.le (.mul (-6) (.v 13)) (.v 12)
private noncomputable def fr129:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 13))
private noncomputable def fr130:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 1))
private noncomputable def fr131:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.v 4))
private noncomputable def fr132:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 14))
private noncomputable def fr133:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr134:FQ.R:=.le (.mul (-3) (.v 13)) (.v 12)
private noncomputable def fr135:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 13))
private noncomputable def fr136:FQ.R:=.le (.mul 0 (.v 13)) (.v 12)
private noncomputable def fr137:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 13))
private noncomputable def fr138:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr139:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr140:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def fr141:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def fr142:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr143:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr144:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 13))
private noncomputable def fr145:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr146:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr147:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 13))
private noncomputable def fr148:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr149:FQ.R:=.le (.mul 8 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr150:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 13))
private noncomputable def fr151:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 13))
private noncomputable def fr152:FQ.R:=.le (.mul 11 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr153:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr154:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr155:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr156:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr157:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 14)) (.v 4))
private noncomputable def fr158:FQ.R:=.eq (.v 16) (.mul 2 (.v 13))
private noncomputable def fr159:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr160:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr161:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr162:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr163:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr164:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr165:FQ.R:=.eq (.v 14) (.mul 2 (.v 13))
private noncomputable def fr166:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr167:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr168:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 13))
private noncomputable def fr169:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 13))
private noncomputable def fr170:FQ.R:=.le (.mul 17 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr171:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032950539 (.sub (.v 0) (.v 1))) (.mul 792508551 (.v 1))) (.mul (-954105272) (.v 2))) (.mul 245203487 (.v 3))) (.mul 549186489 (.sub (.v 4) (.v 5)))) (.mul (-273167331) (.v 6))) (.mul (-266524267) (.sub (.v 7) (.v 5)))) (.mul (-137093273) (.sub (.add (.sub (.v 13) (.v 14)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17001943 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 21889642 (.v 11))) (.mul 652568 (.v 15))) (.mul 9526523 (.v 12))) (.k 0)
private noncomputable def fr172:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 14))
private noncomputable def fr173:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr174:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr175:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032950539 (.sub (.v 0) (.v 1))) (.mul 792508551 (.v 1))) (.mul (-954105272) (.v 2))) (.mul 245203487 (.v 3))) (.mul 549186489 (.sub (.v 4) (.v 5)))) (.mul (-273167331) (.v 6))) (.mul (-266524267) (.sub (.v 7) (.v 5)))) (.mul (-137093273) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17001943 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 21889642 (.v 11))) (.mul 652568 (.v 16))) (.mul 9526523 (.v 12))) (.k 0)
private noncomputable def fr176:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr177:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr178:FQ.R:=.le (.mul (-2) (.v 13)) (.v 16)
private noncomputable def fr179:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr180:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr181:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032950539 (.sub (.v 0) (.v 1))) (.mul 792508551 (.v 1))) (.mul (-954105272) (.v 2))) (.mul 245203487 (.v 3))) (.mul 549186489 (.sub (.v 4) (.v 5)))) (.mul (-273167331) (.v 6))) (.mul (-266524267) (.sub (.v 7) (.v 5)))) (.mul (-137093273) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17001943 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-175254952) (.v 16))) (.mul 20 (.v 10))) (.mul 21889642 (.v 11))) (.mul 652568 (.v 17))) (.mul 9526523 (.v 12))) (.k 0)
private noncomputable def fr182:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr183:FQ.R:=.le (.mul (-2) (.v 13)) (.v 17)
private noncomputable def fr184:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (-9))
private noncomputable def fr185:FQ.R:=.le (.v 13) (.v 16)
private noncomputable def fr186:FQ.R:=.le (.mulr (.v 13) (-8)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr188:FQ.R:=.le (.mul 2 (.v 13)) (.v 16)
private noncomputable def fr189:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 13))
private noncomputable def fr190:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr191:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032950539 (.sub (.v 0) (.v 1))) (.mul 792508551 (.v 1))) (.mul (-954105272) (.v 2))) (.mul 245203487 (.v 3))) (.mul 549186489 (.sub (.v 4) (.v 5)))) (.mul (-273167331) (.v 6))) (.mul (-266524267) (.sub (.v 7) (.v 5)))) (.mul (-137093273) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17001943 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-175254952) (.v 16))) (.mul 20 (.v 10))) (.mul 21889642 (.v 11))) (.mul 652568 (.v 18))) (.mul 9526523 (.v 12))) (.k 0)
private noncomputable def fr192:FQ.R:=.le (.sub (.v 17) (.v 13)) (.v 11)
private noncomputable def fr193:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 13))) (.v 18)
private noncomputable def fr194:FQ.R:=.le (.v 17) (.v 13)
private noncomputable def fr195:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr196:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr197:FQ.R:=.le (.v 17) (.mul 2 (.v 13))
private noncomputable def fr198:FQ.R:=.le (.neg (.v 13)) (.v 18)
private noncomputable def fr199:FQ.R:=.eq (.v 16) (.v 13)
private noncomputable def fr200:FQ.R:=.le (.v 17) (.mul 3 (.v 13))
private noncomputable def fr201:FQ.R:=.le (.mul 3 (.v 13)) (.v 17)
private noncomputable def fr202:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr203:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr204:FQ.R:=.le (.mul 3 (.v 4)) (.sub (.add (.mul 2 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 1)))
private noncomputable def fr205:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr206:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 0))
private noncomputable def fr207:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr208:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr209:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 17))) (.v 12)
private noncomputable def fr210:FQ.R:=.le (.neg (.v 13)) (.v 17)
private noncomputable def fr211:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 1))
private noncomputable def fr212:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr213:FQ.R:=.eq (.v 16) (.mul 3 (.v 13))
private noncomputable def fr214:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr215:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 13))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr216:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr217:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr218:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 16))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr219:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 14))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr220:FQ.R:=.le (.mul (-2) (.v 13)) (.v 14)
private noncomputable def fr221:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-56204987) (.v 14))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 15))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr222:FQ.R:=.le (.mul (-2) (.v 13)) (.v 15)
private noncomputable def fr223:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-56204987) (.v 15))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 16))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr224:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr225:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr226:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr227:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr228:FQ.R:=.le (.v 7) (.v 9)
private noncomputable def fr229:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.v 7)
private noncomputable def fr230:FQ.R:=.le (.add (.mul 2 (.v 9)) (.v 8)) (.add (.v 6) (.v 4))
private noncomputable def fr231:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 17))
private noncomputable def fr232:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-56204987) (.v 15))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 17))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr233:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 13))) (.v 17)
private noncomputable def fr234:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-56204987) (.v 14))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 16))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr235:FQ.R:=.le (.sub (.v 15) (.mul 2 (.v 13))) (.v 16)
private noncomputable def fr236:FQ.R:=.le (.v 13) (.v 17)
private noncomputable def fr237:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr238:FQ.R:=.le (.mul 3 (.v 13)) (.v 15)
private noncomputable def fr239:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 14)) (.v 13))
private noncomputable def fr240:FQ.R:=.le (.neg (.v 13)) (.v 16)
private noncomputable def fr241:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr242:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def fr243:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fr244:FQ.R:=.eq (.v 3) (.k 32)
private noncomputable def fr245:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 2))
private noncomputable def fr246:FQ.R:=.eq (.v 5) (.mul 2 (.v 3))
private noncomputable def fr247:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 21))
private noncomputable def fr248:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-56204987) (.v 16))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 17))) (.mul 3728944 (.v 12))) (.k 0)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr86,fr87,fr88],[1,1,1]⟩,⟨[fr114,fr115,fr116],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr91,fr92,fr93],[1,(-3),1]⟩,⟨[fr126,fr203,fr204,fr205,fr49,fr206],[4,2,1,3,3,2]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr244,fr72,fr245,fr246,fr49,fr205,fr247],[(-8),5,1,(-4),3,3,6]⟩]
private theorem frk2:FQ.allOk 6 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr71,fr72,fr73,fr74,fr75,fr76,fr77,fr78],[(-11),10,12,1,6,10,(-6),2]⟩,⟨[fr71,fr72,fr73,fr130,fr131,fr132,fr77,fr78],[(-9),10,12,(-6),1,10,(-6),2]⟩,⟨[fr71,fr72,fr73,fr130,fr140,fr141,fr77,fr78],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem frk3:FQ.allOk 7 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr225,fr126,fr176,fr7,fr226,fr227,fr228,fr229,fr230,fr231,fr49],[(-11),2,8,6,10,2,12,1,6,10,6]⟩]
private theorem frk4:FQ.allOk 10 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[2,192100390,101,85904309,80219542,10000000000,275947390,5122288,40,195727949,31739454,27457220,12556952,7977562]⟩]
private theorem frk5:FQ.allOk 13 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr0,fr14,fr1,fr15,fr2,fr3,fr5,fr6,fr7,fr8,fr16,fr9,fr10,fr17,fr18],[1,(-1253438),136159966,40109771,20054936,116845421,5000000000,17644382,2561144,20,6278476,37699318,149927650,(-23487038),3988781]⟩,⟨[fr0,fr14,fr1,fr15,fr4,fr5,fr7,fr8,fr16,fr25,fr9,fr11,fr26,fr27,fr28],[4,(-11877349),522174374,108329912,22465490,20000000000,10244576,80,25113904,167617680,115508508,532314130,137973998,36991253,15955124]⟩,⟨[fr215,fr42,fr1,fr5,fr6,fr38,fr7,fr8,fr9,fr10,fr26,fr216,fr12,fr217,fr13],[2,51143733,198002064,10000004800,100338529,15539485,892332,640,100339809,264684440,1280,(-167661408),11407028,338472,7457888]⟩]
private theorem frk6:FQ.allOk 14 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr29,fr14,fr1,fr15,fr30,fr31,fr4,fr5,fr6,fr32,fr7,fr8,fr16,fr33,fr34,fr35],[1,(-16580007),128045840,97864025,125585272,70781547,8114126,5000000000,227288924,285043178,2561144,20,6278476,70723855,3988781,65868380]⟩,⟨[fr29,fr14,fr1,fr15,fr31,fr4,fr5,fr32,fr82,fr8,fr16,fr17,fr24,fr83,fr84,fr85],[3,430770573,174766232,137973695,212344641,233713666,15000000000,173262762,7683432,60,18835428,85300314,11966343,175355283,77809190,484785618]⟩,⟨[fr29,fr14,fr42,fr1,fr31,fr4,fr5,fr6,fr32,fr82,fr8,fr16,fr89,fr17,fr24,fr90],[3,(-121052571),29598337,258552248,212344641,149927650,15000000000,473117759,646380521,7683432,60,18835428,323190412,4502711,11966343,147835129]⟩,⟨[fr29,fr14,fr42,fr1,fr31,fr4,fr5,fr6,fr32,fr82,fr8,fr63,fr89,fr44,fr94,fr12],[1,(-7816396),6864305,89185890,15499556,37968654,5000000000,169713149,227467403,2561144,20,9005422,58451761,46276569,3988781,6278476]⟩,⟨[fr29,fr14,fr42,fr1,fr31,fr4,fr5,fr6,fr32,fr82,fr8,fr16,fr89,fr44,fr23,fr95],[3,(-36010078),29598337,258552248,64509512,149927650,15000000000,473117759,646380521,7683432,60,18835428,175355283,147835129,31396318,11966343]⟩,⟨[fr29,fr14,fr1,fr31,fr4,fr5,fr6,fr32,fr38,fr82,fr8,fr16,fr63,fr89,fr44,fr18],[1,(-14617520),89185890,15499556,37968654,5000000000,176577454,227467403,6864305,2561144,20,6278476,9005422,58451761,39412264,3988781]⟩,⟨[fr29,fr14,fr42,fr1,fr15,fr4,fr5,fr32,fr82,fr8,fr16,fr63,fr89,fr44,fr96,fr24],[1,(-8946022),199826788,96935668,200712261,6969542,5000000000,57754254,2561144,20,6278476,32254756,58451761,38526791,3874889,3988781]⟩,⟨[fr29,fr14,fr1,fr106,fr4,fr5,fr58,fr38,fr82,fr8,fr97,fr98,fr113,fr111,fr83,fr51],[6,(-168),535115340,383503452,281844456,29847330153,152669847,41185830,15366864,120,18010844,221691542,37670856,23932686,350710566,849377958]⟩,⟨[fr29,fr14,fr42,fr1,fr15,fr4,fr5,fr32,fr82,fr8,fr97,fr98,fr113,fr111,fr83,fr117],[3,(-84),272019132,267557670,251426217,140922228,15000000000,173262762,7683432,60,9005422,110845771,18835428,11966343,175355283,212344641]⟩,⟨[fr29,fr14,fr42,fr1,fr15,fr4,fr5,fr32,fr82,fr8,fr16,fr50,fr83,fr136,fr137,fr142],[3,224387698,502716096,258552248,362271988,149927650,15000000000,173262762,7683432,60,18835428,110845771,175355283,11966343,4502711,323190412]⟩,⟨[fr29,fr14,fr1,fr15,fr31,fr5,fr58,fr82,fr8,fr16,fr123,fr146,fr83,fr21,fr147,fr51],[3,(-11276119),408479898,120329313,120171245,14913368619,86631381,7683432,60,18835428,219349460,46086698,359702075,11966343,(-70461114),248363968]⟩,⟨[fr29,fr14,fr1,fr15,fr31,fr5,fr6,fr32,fr82,fr8,fr16,fr123,fr146,fr83,fr24,fr149],[3,(-33871861),408479898,120329313,120171245,15000000000,75101206,248363968,7683432,60,18835428,219349460,46086698,359702075,11966343,70461114]⟩,⟨[fr29,fr14,fr1,fr5,fr58,fr8,fr16,fr50,fr123,fr146,fr165,fr166,fr134,fr152,fr51,fr167],[4,319422548,544639864,19884491492,115508508,80,25113904,160439084,92048815,101532357,639936472,(-10244576),15955124,93948152,1132820484,240500558]⟩,⟨[fr29,fr14,fr1,fr15,fr31,fr5,fr58,fr8,fr16,fr123,fr165,fr166,fr134,fr152,fr145,fr164],[1,(-123209077),136159966,40109771,162954943,4971122873,28877127,20,6278476,149927650,58451761,(-2561144),3988781,23487038,(-224456664),92173396]⟩,⟨[fr219,fr14,fr42,fr1,fr5,fr6,fr38,fr7,fr8,fr16,fr220,fr9,fr10,fr26,fr20,fr21],[2,(-12083628),51143733,198002064,10000004800,100338529,15539485,892332,640,11407028,338472,100339809,264684440,1280,(-41915352),7457888]⟩,⟨[fr219,fr14,fr42,fr1,fr5,fr6,fr38,fr7,fr8,fr16,fr220,fr9,fr10,fr26,fr23,fr24],[2,(-24167428),51143733,198002064,10000004800,100338529,15539485,892332,640,11407028,338472,100339809,264684440,1280,41915352,7457888]⟩,⟨[fr219,fr14,fr42,fr1,fr31,fr5,fr32,fr7,fr8,fr16,fr220,fr25,fr11,fr26,fr27,fr28],[4,(-37535891),71205936,396004128,591529380,20000009600,231761148,1784664,1280,22814056,676944,169598088,529368880,231761148,61703835,14915776]⟩]
private theorem frk7:FQ.allOk 15 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr14,fr1,fr15,fr2,fr3,fr5,fr19,fr7,fr8,fr16,fr9,fr10,fr20,fr21,fr22],[1,(-8785352),136159966,57754153,11232745,108023230,5000000000,8822191,2561144,20,6278476,28877127,149927650,(-23487038),3988781,8822191]⟩,⟨[fr0,fr14,fr1,fr15,fr2,fr3,fr5,fr19,fr7,fr8,fr16,fr9,fr10,fr23,fr24,fr22],[1,(-16317266),136159966,57754153,11232745,108023230,5000000000,8822191,2561144,20,6278476,28877127,149927650,23487038,3988781,8822191]⟩,⟨[fr36,fr14,fr1,fr15,fr37,fr31,fr4,fr5,fr6,fr32,fr38,fr7,fr8,fr16,fr39,fr34,fr40],[1,(-10428519),65253204,35071389,62792636,67705803,70906762,5000000000,41986760,96665270,3075744,2561144,20,6278476,64572367,3988781,62792636]⟩,⟨[fr36,fr14,fr1,fr15,fr37,fr31,fr4,fr5,fr46,fr7,fr8,fr16,fr39,fr17,fr24,fr40,fr47],[3,(-216732917),155514814,176476531,251358048,404341399,252965084,15000000000,57754254,7683432,60,18835428,435185889,56021428,11966343,309112302,191996758]⟩,⟨[fr36,fr14,fr1,fr37,fr31,fr4,fr5,fr46,fr7,fr8,fr16,fr39,fr17,fr24,fr40,fr48,fr49],[8,(-1225035059),297055150,1023241190,1666498834,792224578,40000000000,154011344,20489152,160,50227808,1866401828,208215985,31910248,1177252534,1100246458,705906124]⟩,⟨[fr36,fr14,fr1,fr37,fr5,fr46,fr7,fr8,fr16,fr50,fr17,fr24,fr40,fr51,fr52,fr53,fr54],[2,61313620,272319932,22510069,10000000000,38502836,5122288,40,12556952,212787809,(-46974076),7977562,61012905,579436769,354350903,432423567,360868205]⟩,⟨[fr36,fr14,fr1,fr15,fr31,fr4,fr5,fr46,fr55,fr8,fr16,fr17,fr24,fr40,fr52,fr56,fr57],[3,285983179,155514814,176476531,152983351,252965084,15000000000,57754254,7683432,60,18835428,56021428,11966343,57754254,59361290,59846775,251358048]⟩,⟨[fr36,fr14,fr1,fr15,fr31,fr4,fr5,fr58,fr7,fr8,fr16,fr39,fr17,fr24,fr40,fr51,fr59],[5,(-9227472),323190276,166129713,353907735,357609554,24855614365,144385635,12805720,100,31392380,341316299,61369587,19943905,323190412,480250606,323190412]⟩,⟨[fr36,fr14,fr1,fr15,fr37,fr5,fr32,fr8,fr16,fr63,fr64,fr24,fr40,fr51,fr52,fr65,fr66],[1,9205652,89185890,31104349,37968654,5000000000,57754254,20,6278476,46974076,4983551,3988781,37968654,138608800,23807471,(-22469098),(-2561144)]⟩,⟨[fr36,fr14,fr1,fr15,fr37,fr5,fr32,fr8,fr16,fr63,fr64,fr24,fr40,fr51,fr52,fr67,fr68],[3,(-32106906),267557670,93313047,113905962,15000000000,173262762,60,18835428,140922228,14950653,11966343,113905962,415826400,71422413,(-64846150),2561144]⟩,⟨[fr36,fr14,fr1,fr15,fr37,fr5,fr32,fr8,fr16,fr63,fr64,fr24,fr40,fr51,fr52,fr69,fr70],[1,(-35732544),89185890,31104349,37968654,5000000000,57754254,20,6278476,46974076,4983551,3988781,37968654,138608800,23807471,19907954,2561144]⟩,⟨[fr36,fr14,fr1,fr15,fr37,fr4,fr5,fr32,fr55,fr8,fr16,fr17,fr24,fr40,fr79,fr56,fr51],[10,760142073,787943646,49133238,221691542,573656014,50000000000,577542540,25611440,200,62784760,51957627,39887810,221691542,707815470,141134526,1232337236]⟩,⟨[fr36,fr14,fr42,fr1,fr15,fr5,fr32,fr55,fr8,fr16,fr50,fr17,fr24,fr40,fr79,fr80,fr81],[2,66435908,934854664,272319932,499869953,10000000000,115508508,5122288,40,12556952,215348953,(-46974076),7977562,58451761,356912047,(-58451761),358307061]⟩,⟨[fr36,fr14,fr42,fr1,fr15,fr37,fr31,fr4,fr5,fr32,fr8,fr16,fr17,fr24,fr40,fr65,fr66],[5,(-376155211),191479336,323190276,357609049,323190412,353907735,357609554,25000000000,288771270,100,31392380,61369587,19943905,323190412,(-354122019),(-12805720)]⟩,⟨[fr36,fr14,fr42,fr1,fr15,fr37,fr5,fr32,fr8,fr16,fr63,fr17,fr24,fr40,fr79,fr67,fr68],[12,(-183246685),1593535886,1060263578,1996689380,495492256,60000000000,693051048,240,75341712,573656014,4983551,47865372,495492256,275722550,(-279318804),10244576]⟩,⟨[fr36,fr14,fr42,fr1,fr15,fr37,fr5,fr32,fr8,fr16,fr63,fr17,fr24,fr40,fr79,fr69,fr70],[12,(-503543793),1593535886,1060263578,1996689380,495492256,60000000000,693051048,240,75341712,573656014,4983551,47865372,495492256,275722550,258829652,30733728]⟩,⟨[fr29,fr14,fr1,fr15,fr31,fr4,fr5,fr6,fr32,fr7,fr8,fr33,fr97,fr103,fr104,fr101,fr105],[3,(-241915188),267557670,302597497,212344641,140922228,15000000000,170520262,343783024,7683432,60,463342109,9005422,18835428,142759778,11966343,161595206]⟩,⟨[fr29,fr14,fr1,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr33,fr97,fr98,fr110,fr108,fr109,fr105],[3,(-31234977),267557670,132077235,212344641,140922228,15000000000,173262762,7683432,60,122301585,9005422,170520262,76335075,18835428,11966343,76335075]⟩,⟨[fr29,fr14,fr1,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr33,fr97,fr98,fr103,fr112,fr111,fr105],[3,(-38664303),267557670,132077235,212344641,140922228,15000000000,173262762,7683432,60,122301585,9005422,170520262,18835428,57499647,11966343,76335075]⟩,⟨[fr29,fr14,fr1,fr15,fr31,fr106,fr4,fr5,fr32,fr7,fr8,fr97,fr98,fr103,fr90,fr120,fr105],[3,(-17063769),267557670,88875999,190744023,21600618,140922228,15000000000,173262762,7683432,60,9005422,192120880,18835428,35899113,11966343,54734457]⟩,⟨[fr36,fr14,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr39,fr121,fr122,fr123,fr124,fr24,fr125,fr12],[7,(-117254437),296407971,55769641,73717386,35000000000,404279778,17928008,140,452312041,(-439701188),89356960,38295976,439701188,27921467,92300021,43949332]⟩,⟨[fr36,fr14,fr126,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr16,fr39,fr121,fr122,fr124,fr24,fr127],[5,(-21992752),38295976,255486809,17952043,47184422,25000000000,288771270,12805720,100,31392380,366846859,(-335955692),63826400,335955692,19943905,74134867]⟩,⟨[fr36,fr14,fr126,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr39,fr121,fr122,fr124,fr94,fr20,fr12],[5,(-39081980),38295976,255486809,17952043,47184422,25000000000,288771270,12805720,100,366846859,(-335955692),63826400,335955692,19943905,74134867,31392380]⟩,⟨[fr36,fr14,fr126,fr15,fr31,fr4,fr5,fr58,fr7,fr8,fr16,fr39,fr121,fr124,fr128,fr129,fr51],[5,(-6151728),136,166129849,30717323,34419142,24855614365,144385635,12805720,100,31392380,341316299,(-323190412),323190412,19943905,61369587,480250470]⟩,⟨[fr36,fr14,fr1,fr4,fr5,fr32,fr7,fr8,fr16,fr39,fr50,fr121,fr124,fr128,fr129,fr133,fr51],[2,86120475,78738760,53137064,10000000000,115508508,5122288,40,12556952,18418298,27082478,(-70222054),70222054,7977562,14705483,98423518,194699956]⟩,⟨[fr36,fr14,fr42,fr1,fr15,fr5,fr32,fr55,fr8,fr16,fr50,fr121,fr56,fr128,fr129,fr133,fr80],[1,320618253,467427332,136159966,70781446,5000000000,57754254,2561144,20,6278476,286828007,149927650,358307061,3988781,(-23487038),357609554,149927650]⟩,⟨[fr36,fr14,fr15,fr31,fr4,fr5,fr6,fr32,fr7,fr8,fr39,fr121,fr123,fr124,fr134,fr135,fr12],[7,(-50408676),232581571,43004361,48186826,35000000000,268070880,672350658,17928008,140,477842601,(-452466468),136,452466468,27921467,85917381,43949332]⟩,⟨[fr36,fr14,fr126,fr15,fr31,fr5,fr58,fr46,fr7,fr8,fr16,fr39,fr121,fr124,fr136,fr137,fr138],[10,(-342327297),260938744,785298358,376796738,49896121586,103878414,123261904,25611440,200,62784760,1258933162,(-934531106),811269202,39887810,170764221,480250470]⟩,⟨[fr36,fr14,fr1,fr4,fr5,fr58,fr7,fr8,fr16,fr39,fr50,fr121,fr124,fr136,fr137,fr51,fr139],[2,67666069,78738760,53137064,9942245746,57754254,5122288,40,12556952,18418298,27082478,(-70222054),70222054,7977562,14705483,310208464,98423518]⟩,⟨[fr36,fr14,fr1,fr15,fr31,fr5,fr58,fr55,fr8,fr121,fr123,fr143,fr56,fr18,fr144,fr12,fr51],[3,(-7515805),408479898,120329313,120171245,14913368619,86631381,7683432,60,276520188,173262762,92173396,359702075,11966343,(-70461114),18835428,432710760]⟩,⟨[fr36,fr14,fr1,fr15,fr31,fr5,fr58,fr55,fr8,fr121,fr123,fr56,fr18,fr144,fr12,fr145,fr80],[3,(-7515805),408479898,28155917,212344641,14913368619,86631381,7683432,60,92173396,357609554,359702075,11966343,(-70461114),18835428,(-212503012),92173396]⟩,⟨[fr36,fr14,fr1,fr15,fr31,fr5,fr58,fr55,fr8,fr16,fr121,fr123,fr148,fr56,fr21,fr147,fr80],[15,(-56380595),2042399490,353282597,849220193,74566843095,433156905,38417160,300,94177140,248363968,1469293252,106251506,1798510375,59831715,(-352305570),248363968]⟩]
private theorem frk8:FQ.allOk 16 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr36,fr14,fr42,fr15,fr31,fr4,fr5,fr32,fr8,fr16,fr121,fr123,fr124,fr65,fr66,fr134,fr150],[7,(-90571056),268070880,500652451,43004361,48186826,35000000000,404279778,140,43949332,(-452466468),136,452466468,(-495770609),(-17928008),27921467,85917381]⟩,⟨[fr36,fr14,fr42,fr15,fr31,fr4,fr5,fr32,fr8,fr121,fr123,fr124,fr65,fr66,fr134,fr151,fr12],[7,(-48603007),268070880,500652451,43004361,48186826,35000000000,404279778,140,(-452466468),136,452466468,(-495770609),(-17928008),27921467,85917381,43949332]⟩,⟨[fr36,fr14,fr1,fr15,fr37,fr31,fr5,fr58,fr8,fr16,fr123,fr148,fr143,fr66,fr134,fr152,fr153],[68,(-16327656732),9258877688,8928050056,6200585628,12829789992,338036355364,1963644636,1360,426936368,4829170505,1073181939,2066861876,(-174157792),271237108,1597118584,12229870550]⟩,⟨[fr36,fr14,fr1,fr5,fr58,fr8,fr16,fr50,fr121,fr123,fr143,fr65,fr66,fr134,fr152,fr51,fr154],[3,(-933647),408479898,14913368619,86631381,60,18835428,120329313,276520188,173262762,92173396,359702075,(-7683432),11966343,70461114,432710760,240500558]⟩,⟨[fr36,fr14,fr1,fr37,fr5,fr46,fr8,fr16,fr121,fr143,fr65,fr66,fr134,fr152,fr51,fr155,fr49],[5,87883559,680799830,14588681,25000000000,96257090,100,31392380,749638250,286828007,644223277,(-12805720),19943905,117435190,1980561445,67079728,311394626]⟩,⟨[fr36,fr14,fr42,fr1,fr31,fr5,fr58,fr8,fr16,fr121,fr123,fr65,fr66,fr134,fr152,fr80,fr167],[4,244551264,23907809,544639864,98779093,19884491492,115508508,80,25113904,184346893,415363707,602500830,(-10244576),15955124,93948152,184346893,184347095]⟩,⟨[fr36,fr14,fr42,fr15,fr31,fr4,fr5,fr32,fr8,fr16,fr121,fr123,fr124,fr67,fr68,fr134,fr168],[21,(-158728113),804212640,1501957353,129013083,144560478,105000000000,1212839334,420,131847996,(-1357399404),408,1357399404,(-1469383819),17928008,83764401,257752143]⟩,⟨[fr36,fr14,fr1,fr15,fr31,fr5,fr58,fr8,fr121,fr123,fr143,fr124,fr67,fr68,fr134,fr12,fr51],[3,(-4689138),126635442,120329313,26223093,14913368619,86631381,60,(-5324268),32340534,45199320,140922228,(-13529389),2561144,11966343,18835428,432710760]⟩,⟨[fr36,fr14,fr1,fr31,fr5,fr58,fr55,fr8,fr121,fr123,fr67,fr134,fr169,fr12,fr145,fr80,fr84],[10,(-15630460),1361599660,707815470,49711228730,288771270,25611440,200,232162208,1098178790,1048842026,39887810,(-206714463),62784760,(-239078090),232162208,56311834]⟩,⟨[fr36,fr14,fr1,fr15,fr31,fr4,fr5,fr58,fr55,fr8,fr16,fr121,fr123,fr124,fr67,fr134,fr170],[7,(-25149750),672350658,136531477,427204737,144236920,34797860111,202139889,17928008,140,43949332,(-68266092),480250606,68266092,272630143,27921467,58157760]⟩,⟨[fr36,fr14,fr1,fr15,fr31,fr4,fr5,fr58,fr32,fr8,fr16,fr121,fr123,fr124,fr69,fr70,fr134],[1,(-3209225),57278254,25043331,38873911,15066440,4990508793,9491207,38771840,20,6278476,(-31907636),40913058,31907636,2802367,2561144,3988781]⟩,⟨[fr171,fr42,fr1,fr4,fr5,fr172,fr7,fr8,fr9,fr10,fr11,fr26,fr12,fr173,fr13,fr174],[1,2356413,201529032,38912956,4725813454,916306,17001943,20,4237838,268929493,126059393,41318182,21889642,652568,9526523,138009579]⟩,⟨[fr221,fr14,fr1,fr15,fr30,fr31,fr5,fr6,fr32,fr7,fr8,fr16,fr222,fr33,fr34,fr35,fr184],[1,(-17354256),99001032,24598038,132342220,190281867,5000002400,282485924,340426211,446166,320,5703514,169236,59675587,3728944,57940287,940887]⟩,⟨[fr221,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr16,fr222,fr33,fr34,fr35,fr186],[3,(-49240107),318088892,164660876,391883006,570845601,132342220,15000007200,173820861,1338498,960,17110542,507708,443711201,11186832,306163081,30262894]⟩,⟨[fr221,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr82,fr8,fr16,fr63,fr44,fr24,fr173,fr35],[2,(-42159081),373599569,114170720,278842548,223420229,70640936,10000004800,115880574,892332,640,11407028,13190408,143953097,7457888,338472,55758821]⟩,⟨[fr221,fr14,fr1,fr31,fr4,fr5,fr58,fr32,fr82,fr8,fr16,fr17,fr24,fr173,fr83,fr84,fr85],[4,533074479,64635190,761127468,331368938,19951439648,48569952,134621244,1784664,1280,22814056,106451163,14915776,676944,223035284,49196076,612326162]⟩,⟨[fr221,fr14,fr42,fr1,fr31,fr4,fr5,fr6,fr32,fr82,fr8,fr16,fr222,fr89,fr17,fr24,fr90],[3,(-120769194),232368967,164660876,570845601,132342220,15000007200,391883006,565703867,1338498,960,17110542,507708,306163081,3297602,11186832,138886618]⟩,⟨[fr221,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr82,fr8,fr16,fr222,fr63,fr44,fr94,fr35],[2,(-63855801),373599569,114170720,278842548,223420229,70640936,10000004800,115880574,892332,640,11407028,338472,13190408,143953097,7457888,55758821]⟩,⟨[fr221,fr14,fr42,fr1,fr31,fr4,fr5,fr6,fr32,fr82,fr8,fr16,fr222,fr89,fr44,fr23,fr95],[3,(-42408364),232368967,164660876,431958983,132342220,15000007200,391883006,565703867,1338498,960,17110542,507708,167276463,138886618,30262894,11186832]⟩,⟨[fr221,fr14,fr42,fr1,fr31,fr4,fr5,fr6,fr32,fr82,fr8,fr16,fr222,fr63,fr89,fr44,fr18],[1,(-22693210),75257921,57085360,139589525,35320468,5000002400,139421274,197361561,446166,320,5703514,169236,6595204,55758821,44097138,3728944]⟩,⟨[fr221,fr14,fr42,fr1,fr15,fr31,fr5,fr32,fr82,fr8,fr16,fr222,fr63,fr89,fr44,fr96,fr24],[2,(-29873901),482339092,131830954,349483484,243858582,10000004800,115880574,892332,640,11407028,338472,66171110,111517642,70534042,8830117,7457888]⟩,⟨[fr221,fr14,fr1,fr106,fr4,fr5,fr6,fr38,fr82,fr8,fr237,fr113,fr238,fr111,fr83,fr51,fr202],[1,(-677273),99000712,24598038,320,5000002400,107743542,165683829,446166,320,(-83830704),5703514,169236,3728944,55758821,365022969,132341260]⟩,⟨[fr221,fr14,fr42,fr1,fr31,fr4,fr5,fr38,fr82,fr8,fr97,fr113,fr238,fr111,fr83,fr51,fr117],[3,(-2031819),51952902,171256080,264682520,125747016,15000007200,173820861,1338498,960,6595204,17110542,507708,11186832,167276463,565703867,132342220]⟩,⟨[fr221,fr14,fr1,fr31,fr106,fr4,fr5,fr58,fr82,fr8,fr97,fr113,fr238,fr111,fr83,fr51,fr53],[6,(-4063638),342512160,529365040,612326162,251494032,29826193539,173820861,2676996,1920,13190408,34221084,1015416,22373664,334552926,1131407734,451547526]⟩,⟨[fr221,fr14,fr42,fr1,fr15,fr4,fr5,fr32,fr82,fr8,fr237,fr113,fr238,fr111,fr83,fr117,fr202],[1,(-677273),472766511,99000712,307082682,320,5000002400,57940287,446166,320,(-83830704),5703514,169236,3728944,55758821,190281867,132341260]⟩,⟨[fr221,fr14,fr1,fr15,fr31,fr4,fr5,fr58,fr82,fr8,fr97,fr113,fr238,fr111,fr83,fr84,fr207],[4,(-2709092),290584363,186808632,761127468,105419765,19884129026,115880574,1784664,1280,212902326,22814056,676944,14915776,223035284,62242923,612326162]⟩,⟨[fr221,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr82,fr8,fr16,fr83,fr136,fr137,fr173,fr142],[3,202213513,624251973,164660876,391883006,264682520,132342220,15000007200,173820861,1338498,960,17110542,167276463,11186832,3297602,507708,306163081]⟩,⟨[fr221,fr14,fr42,fr1,fr31,fr5,fr6,fr32,fr82,fr8,fr16,fr222,fr123,fr146,fr83,fr24,fr149],[6,(-66402590),200053494,594006192,992887336,30000014400,154329152,501970874,2676996,1920,34221084,1015416,422043655,74401933,632160658,22373664,125747016]⟩,⟨[fr221,fr14,fr42,fr1,fr5,fr58,fr8,fr16,fr222,fr123,fr146,fr165,fr166,fr134,fr152,fr51,fr154],[6,(-15522952),200053494,594006192,29826193539,173820861,1920,34221084,1015416,422043655,74401933,632160658,(-2676996),22373664,125747016,501970874,992887336]⟩,⟨[fr221,fr14,fr42,fr1,fr31,fr5,fr58,fr8,fr16,fr222,fr146,fr165,fr166,fr134,fr152,fr51,fr167],[2,219915632,66684498,198002064,105872496,9942064513,57940287,640,11407028,338472,52936888,323265194,(-892332),7457888,41915672,730048498,168817462]⟩,⟨[fr221,fr14,fr42,fr1,fr31,fr5,fr58,fr8,fr16,fr222,fr123,fr165,fr166,fr134,fr152,fr145,fr164],[2,(-203579472),66684498,198002064,529367600,9942064513,57940287,640,11407028,338472,264684440,111517642,(-892332),7457888,41915672,(-328689262),148803866]⟩]
private theorem frk9:FQ.allOk 16 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr41,fr14,fr42,fr1,fr15,fr4,fr5,fr32,fr19,fr43,fr8,fr16,fr44,fr17,fr24,fr22,fr45],[12,(-150907816),1567481300,1034208992,1892471036,599710600,60000000000,693051048,46336259,30733728,240,75341712,849378564,18010844,47865372,46336259,350710566]⟩,⟨[fr41,fr14,fr1,fr15,fr31,fr4,fr5,fr58,fr60,fr43,fr8,fr16,fr17,fr24,fr61,fr51,fr52,fr62],[4,252307503,305768490,38471232,47044842,238871374,19884491492,115508508,116903522,10244576,80,25113904,25487535,15955124,116903522,667498100,236081346,116903522]⟩,⟨[fr36,fr14,fr1,fr15,fr37,fr31,fr4,fr5,fr32,fr7,fr8,fr39,fr97,fr98,fr99,fr100,fr101,fr102],[6,(-48604665),535115340,264154470,305340300,424689282,281844456,30000000000,346525524,15366864,120,244603170,119790944,137480324,37670856,38664219,23932686,76335075]⟩,⟨[fr36,fr14,fr1,fr15,fr37,fr31,fr106,fr4,fr5,fr32,fr7,fr8,fr97,fr98,fr107,fr108,fr109,fr102],[24,(-126750906),2140461360,567411540,732154860,1454153958,244603170,1127377824,120000000000,1386102096,61467456,480,316094996,1120662026,183038715,150683424,95730744,183038715]⟩,⟨[fr36,fr14,fr1,fr15,fr37,fr31,fr106,fr4,fr5,fr32,fr55,fr8,fr97,fr98,fr99,fr111,fr56,fr102],[3,(-56506368),267557670,54748797,75341712,173680422,38664219,140922228,15000000000,173262762,7683432,60,34119326,158956673,18835428,11966343,24671859,18835428]⟩,⟨[fr36,fr14,fr1,fr15,fr37,fr31,fr4,fr5,fr32,fr7,fr8,fr16,fr39,fr97,fr98,fr118,fr119,fr102],[3,(-49419060),267557670,126027879,146620794,212344641,140922228,15000000000,173262762,7683432,60,18835428,104153517,56870794,77814196,11966343,3024678,35899029]⟩,⟨[fr41,fr14,fr1,fr5,fr58,fr156,fr8,fr16,fr157,fr158,fr159,fr134,fr152,fr51,fr155,fr160,fr161,fr53],[1,476501523,136159966,4971122873,28877127,149927650,20,6278476,149927650,358307061,(-2561144),3988781,23487038,415363707,357609554,149927650,286828007,109817879]⟩,⟨[fr41,fr14,fr1,fr15,fr31,fr5,fr58,fr60,fr8,fr16,fr162,fr163,fr158,fr159,fr134,fr152,fr62,fr164],[3,(-2652005999),408479898,1246091121,1645481789,14913368619,86631381,1125761808,60,18835428,89956590,375253936,(-965834101),(-7683432),11966343,70461114,1125761808,1988304264]⟩,⟨[fr175,fr14,fr1,fr176,fr2,fr3,fr5,fr177,fr19,fr7,fr8,fr16,fr178,fr10,fr17,fr18,fr22],[4,(-7),961767952,277400944,7525700,954241692,18903253816,16951352,4712826,68007772,80,87558568,2610272,2046911016,(-245203487),38106092,553085918]⟩,⟨[fr175,fr14,fr1,fr2,fr3,fr4,fr5,fr177,fr7,fr8,fr16,fr178,fr10,fr179,fr180,fr20,fr21,fr22],[12,(-158488210),2765454688,170703224,2206925324,119849168,56709761448,50854056,204023316,240,262675704,7830816,5484933296,148126124,148126124,(-675685877),114318276,1645119276]⟩,⟨[fr175,fr14,fr1,fr2,fr3,fr4,fr5,fr177,fr7,fr8,fr16,fr178,fr10,fr179,fr180,fr23,fr24,fr22],[12,(-376900983),2765454688,170703224,2206925324,119849168,56709761448,50854056,204023316,240,262675704,7830816,5484933296,148126124,148126124,675685877,114318276,1645119276]⟩,⟨[fr175,fr14,fr1,fr31,fr4,fr5,fr38,fr7,fr8,fr16,fr178,fr25,fr11,fr26,fr27,fr28,fr22],[4,(-59426879),819304630,1051240920,142463322,18903253816,33902704,68007772,80,87558568,2610272,7525700,1619521050,142463322,152205991,38106092,548373092]⟩,⟨[fr218,fr14,fr42,fr1,fr5,fr6,fr38,fr19,fr7,fr8,fr16,fr178,fr9,fr10,fr17,fr18,fr22],[2,(-148),51143733,198002064,10000004800,100338529,15539485,640,892332,640,11407028,338472,100339809,264684440,(-41915672),7457888,640]⟩,⟨[fr223,fr14,fr42,fr1,fr37,fr31,fr4,fr5,fr6,fr32,fr38,fr7,fr8,fr16,fr178,fr39,fr34,fr40],[1,(-14057275),35927750,34711696,60525788,189103820,64289336,5000002400,51104665,107866905,1178047,446166,320,5703514,169236,64846589,3728944,60525788]⟩,⟨[fr223,fr14,fr1,fr37,fr31,fr4,fr5,fr46,fr7,fr8,fr16,fr39,fr17,fr24,fr224,fr40,fr51,fr47],[4,(-420999427),64635190,387484218,1127473250,331368938,20000009600,77253716,1784664,1280,22814056,704655920,81853125,14915776,676944,464737934,57367528,366345782]⟩,⟨[fr223,fr14,fr1,fr37,fr31,fr4,fr5,fr46,fr55,fr8,fr16,fr17,fr24,fr224,fr40,fr51,fr52,fr53],[12,679713325,547125862,102791778,1616318290,640886522,60000028800,231761148,5353992,3840,68442168,68949229,44747328,2030832,334552926,1584983752,667064114,706440584]⟩,⟨[fr223,fr14,fr42,fr1,fr37,fr31,fr5,fr32,fr8,fr16,fr63,fr24,fr224,fr40,fr51,fr52,fr65,fr66],[1,20686612,39937453,57085360,35320468,119151172,5000002400,57940287,320,5703514,41915672,3728944,169236,35320468,139421274,29215023,(-14882115),(-446166)]⟩,⟨[fr223,fr14,fr42,fr1,fr37,fr31,fr5,fr32,fr8,fr16,fr63,fr17,fr24,fr224,fr40,fr51,fr67,fr68],[14,(-1285596799),383834204,740764994,728206736,2018696684,70000033600,811164018,4480,79849196,645249454,29215023,52205216,2369304,728206736,1718177652,(-673707870),2082108]⟩,⟨[fr223,fr14,fr42,fr1,fr37,fr31,fr5,fr32,fr8,fr16,fr63,fr17,fr24,fr224,fr40,fr51,fr69,fr70],[14,(-1967633101),383834204,740764994,728206736,2018696684,70000033600,811164018,4480,79849196,645249454,29215023,52205216,2369304,728206736,1718177652,669543654,6246324]⟩,⟨[fr223,fr14,fr42,fr1,fr31,fr4,fr5,fr32,fr7,fr8,fr16,fr39,fr17,fr24,fr224,fr40,fr48,fr80],[4,(-287432059),48569952,88920166,1006048370,307083962,20000009600,231761148,1784664,1280,22814056,558946064,69710637,14915776,676944,391883006,244920902,(-391883006)]⟩,⟨[fr223,fr14,fr42,fr1,fr37,fr31,fr4,fr5,fr46,fr55,fr8,fr16,fr17,fr24,fr224,fr40,fr79,fr51],[12,679713325,706440584,547125862,102791778,1616318290,640886522,60000028800,231761148,5353992,3840,68442168,68949229,44747328,2030832,334552926,667064114,1584983752]⟩,⟨[fr223,fr14,fr42,fr1,fr31,fr5,fr6,fr32,fr55,fr8,fr16,fr17,fr24,fr224,fr40,fr79,fr80,fr81],[2,59878344,331368938,198002064,55757541,10000004800,614167924,730048498,892332,640,11407028,(-41915672),7457888,338472,55758821,324806193,(-55758821),320443261]⟩,⟨[fr223,fr14,fr42,fr1,fr37,fr31,fr4,fr5,fr6,fr32,fr8,fr16,fr17,fr24,fr224,fr40,fr65,fr66],[10,(-716573441),366345782,344760866,612326162,1902818670,645249454,50000024000,489841804,1069244674,3200,57035140,113046367,37289440,1692360,612326162,(-667064114),(-4461660)]⟩,⟨[fr223,fr14,fr42,fr1,fr15,fr37,fr31,fr5,fr32,fr8,fr16,fr63,fr24,fr224,fr40,fr79,fr67,fr68],[1,6250663,179358727,57085360,139421274,35320468,119151172,5000002400,57940287,320,5703514,41915672,3728944,169236,35320468,29215023,(-14733393),148722]⟩,⟨[fr223,fr14,fr42,fr1,fr15,fr37,fr31,fr5,fr32,fr8,fr16,fr63,fr24,fr224,fr40,fr79,fr69,fr70],[1,(-9077618),179358727,57085360,139421274,35320468,119151172,5000002400,57940287,320,5703514,41915672,3728944,169236,35320468,29215023,14435949,446166]⟩,⟨[fr223,fr14,fr42,fr1,fr15,fr37,fr31,fr4,fr5,fr32,fr55,fr8,fr178,fr63,fr44,fr94,fr12,fr40],[2,(-19504008),373599569,114170720,278842548,55758821,223420229,14882115,10000004800,115880574,892332,640,338472,68949229,88194276,7457888,11407028,55758821]⟩,⟨[fr234,fr14,fr1,fr31,fr4,fr5,fr6,fr32,fr7,fr8,fr33,fr97,fr98,fr103,fr235,fr104,fr101,fr105],[6,(-227207631),342512160,1141691202,251494032,30000014400,462208740,809850462,2676996,1920,565865130,13190408,160778636,34221084,1015416,190537263,22373664,225773763]⟩,⟨[fr234,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr33,fr97,fr235,fr110,fr108,fr109,fr105],[6,(-388285736),622987376,342512160,783766012,1141691202,251494032,30000014400,347641722,2676996,1920,887422402,13190408,1015416,305147665,34221084,22373664,306163081]⟩,⟨[fr234,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr33,fr97,fr103,fr235,fr112,fr111,fr105],[6,(-239753719),622987376,342512160,783766012,1141691202,251494032,30000014400,347641722,2676996,1920,887422402,13190408,34221084,1015416,270926581,22373664,306163081]⟩,⟨[fr234,fr14,fr42,fr1,fr31,fr4,fr5,fr32,fr82,fr8,fr97,fr98,fr103,fr235,fr90,fr120,fr105,fr239],[3,(-25784133),115552185,171256080,570845601,125747016,15000007200,173820861,1338498,960,6595204,195941503,17110542,507708,37438521,11186832,55110789,3932043]⟩,⟨[fr234,fr14,fr42,fr1,fr31,fr4,fr5,fr32,fr38,fr7,fr8,fr97,fr98,fr240,fr90,fr120,fr105,fr241],[3,(-34070178),129919047,171256080,542111877,125747016,15000007200,145087137,28733724,1338498,960,6595204,210308365,507708,34069191,11186832,33560496,17110542]⟩,⟨[fr223,fr14,fr126,fr31,fr4,fr5,fr32,fr7,fr8,fr39,fr121,fr122,fr123,fr124,fr24,fr125,fr12,fr240],[8,(-92807896),185094862,1071364784,75322814,40000019200,463522296,3569328,2560,452140408,(-450890152),156965944,87954958,450890152,29831552,95443795,45628112,1353888]⟩]
private theorem frk10:FQ.allOk 17 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr223,fr14,fr126,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr16,fr39,fr121,fr122,fr124,fr24,fr127,fr224],[10,(-84289153),385289754,175909916,1251251022,72164778,50000024000,579402870,4461660,3200,57035140,741085426,(-651567648),196207430,651567648,37289440,152287853,1692360]⟩,⟨[fr223,fr14,fr126,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr178,fr39,fr121,fr122,fr124,fr94,fr20,fr12],[10,(-97520040),385289754,175909916,1251251022,72164778,50000024000,579402870,4461660,3200,1692360,741085426,(-651567648),196207430,651567648,37289440,152287853,57035140]⟩,⟨[fr223,fr14,fr42,fr126,fr31,fr5,fr58,fr7,fr8,fr16,fr178,fr39,fr121,fr124,fr128,fr129,fr242,fr51],[2,(-22676852),2122,66682376,264683160,9942064513,57940287,892332,640,11407028,338472,152274466,(-132342220),132342220,7457888,24255438,16461646,200679618]⟩,⟨[fr223,fr14,fr42,fr1,fr31,fr4,fr5,fr32,fr7,fr8,fr16,fr178,fr121,fr124,fr128,fr129,fr133,fr51],[12,549173985,704655920,209003608,1283550028,304548932,60000028800,695283444,5353992,3840,68442168,2030832,(-337229922),337229922,44747328,69395395,662602454,1117892128]⟩,⟨[fr223,fr14,fr42,fr1,fr15,fr5,fr32,fr55,fr8,fr16,fr178,fr121,fr124,fr56,fr128,fr129,fr133,fr80],[2,275091703,548508282,65659204,349482204,10000004800,115880574,892332,640,11407028,338472,66170150,66171430,243857942,7457888,(-8829957),314392304,132341580]⟩,⟨[fr223,fr14,fr42,fr126,fr31,fr4,fr5,fr6,fr32,fr7,fr8,fr39,fr121,fr124,fr134,fr135,fr12,fr240],[10,(-96856306),98780486,267565296,1290492508,32923292,50000024000,489841804,1069244674,4461660,3200,662602454,(-612326162),612326162,37289440,113046367,57035140,1692360]⟩,⟨[fr223,fr14,fr42,fr126,fr31,fr4,fr5,fr58,fr7,fr8,fr16,fr39,fr121,fr124,fr136,fr137,fr224,fr51],[10,(-40335479),98780486,267565296,1290492508,32923292,49710322565,289701435,4461660,3200,57035140,662602454,(-612326162),612326162,37289440,113046367,1692360,1069244674]⟩,⟨[fr223,fr14,fr1,fr37,fr31,fr5,fr46,fr55,fr8,fr178,fr121,fr148,fr143,fr56,fr18,fr144,fr12,fr51],[3,(-14059477),297003096,42086460,396416921,15000007200,57940287,1338498,960,507708,265863495,26232633,121963414,316080329,11186832,(-62873508),17110542,1037132460]⟩,⟨[fr223,fr14,fr42,fr1,fr31,fr5,fr58,fr55,fr8,fr178,fr121,fr123,fr56,fr18,fr144,fr12,fr145,fr80],[6,(-28118954),348857360,594006192,1141691202,29826193539,173820861,2676996,1920,1015416,148803866,645249454,632160658,22373664,(-125747016),34221084,(-390852322),148803866]⟩,⟨[fr223,fr14,fr1,fr37,fr31,fr5,fr46,fr55,fr8,fr16,fr178,fr121,fr148,fr143,fr56,fr21,fr147,fr51],[3,(-15075115),297003096,42086460,396416921,15000007200,57940287,1338498,960,17110542,507708,265863495,26232633,121963414,316080329,11186832,(-62873508),1037132460]⟩,⟨[fr223,fr14,fr42,fr1,fr31,fr5,fr58,fr55,fr8,fr16,fr178,fr121,fr123,fr56,fr21,fr147,fr145,fr80],[6,(-30150230),348857360,594006192,1141691202,29826193539,173820861,2676996,1920,34221084,1015416,148803866,645249454,632160658,22373664,(-125747016),(-390852322),148803866]⟩,⟨[fr223,fr14,fr42,fr126,fr15,fr31,fr4,fr5,fr32,fr8,fr16,fr178,fr121,fr124,fr65,fr66,fr134,fr150],[10,(-144422745),588622290,267565296,489841804,1290492508,32923292,50000024000,579402870,3200,57035140,1692360,(-612326162),612326162,(-667064114),(-4461660),37289440,113046367]⟩,⟨[fr223,fr14,fr42,fr126,fr15,fr31,fr4,fr5,fr32,fr8,fr178,fr121,fr124,fr65,fr66,fr134,fr151,fr12],[10,(-88411518),588622290,267565296,489841804,1290492508,32923292,50000024000,579402870,3200,1692360,(-612326162),612326162,(-667064114),(-4461660),37289440,113046367,57035140]⟩,⟨[fr223,fr14,fr1,fr37,fr31,fr5,fr58,fr8,fr16,fr178,fr123,fr148,fr143,fr124,fr66,fr134,fr152,fr153],[4,(-521943898),275536632,133368996,1010034284,19884129026,115880574,1280,22814056,676944,304790501,8775427,64534248,60233748,(-1784664),14915776,53714470,391225666]⟩,⟨[fr223,fr14,fr42,fr1,fr5,fr58,fr8,fr16,fr178,fr121,fr65,fr66,fr134,fr152,fr51,fr155,fr161,fr243],[2,855158288,331368938,198002064,9942064513,57940287,640,11407028,338472,264684440,640886522,(-892332),7457888,41915672,730048498,645249454,264685720,264684440]⟩,⟨[fr223,fr14,fr42,fr1,fr15,fr5,fr32,fr8,fr16,fr178,fr121,fr123,fr65,fr66,fr134,fr152,fr80,fr167],[3,753365992,756590993,297003096,391880446,15000007200,173820861,960,17110542,507708,264683800,132342860,696644063,(-1338498),11186832,62873508,264683800,570845601]⟩,⟨[fr223,fr14,fr42,fr15,fr31,fr4,fr5,fr32,fr8,fr16,fr178,fr121,fr123,fr124,fr67,fr68,fr134,fr168],[14,(-99976207),824071206,257674052,2020741748,99605668,70000033600,811164018,4480,79849196,2369304,(-643204390),267565296,643204390,(-503703178),2082108,52205216,77995325]⟩,⟨[fr223,fr14,fr42,fr1,fr31,fr4,fr5,fr32,fr8,fr121,fr123,fr143,fr124,fr67,fr68,fr134,fr12,fr240],[12,(-89313756),513091209,295020477,1876417738,112984221,60000028800,695283444,3840,(-339121374),418263822,16960823,390003843,(-75195524),1784664,44747328,68442168,2030832]⟩,⟨[fr223,fr14,fr42,fr1,fr31,fr4,fr5,fr58,fr55,fr8,fr16,fr178,fr121,fr123,fr124,fr67,fr134,fr170],[16,(-165020223),800002186,1068838070,2920183752,266526202,79536516104,463522296,7138656,5120,91256224,2707776,(-124326120),1069244674,124326120,643488896,59663104,139899215]⟩,⟨[fr223,fr14,fr42,fr1,fr31,fr4,fr5,fr32,fr8,fr16,fr178,fr121,fr123,fr143,fr124,fr69,fr70,fr134],[12,(-101174936),513091209,295020477,1876417738,112984221,60000028800,695283444,3840,68442168,2030832,(-339121374),418263822,16960823,390003843,71626196,5353992,44747328]⟩]
private theorem frk11:FQ.allOk 17 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr181,fr14,fr1,fr15,fr30,fr31,fr4,fr5,fr182,fr7,fr8,fr16,fr183,fr34,fr22,fr45,fr184,fr51],[4,(-107435503),645160752,7525700,1063186712,1092669324,316607200,18903253816,33902704,68007772,80,87558568,2610272,38106092,548373092,350509904,73054191,2542466588]⟩,⟨[fr181,fr14,fr42,fr1,fr15,fr30,fr4,fr5,fr32,fr60,fr43,fr8,fr16,fr183,fr44,fr34,fr22,fr45,fr80],[4,(-474609336),2432366152,352943988,1347222528,220439124,608823964,18903253816,33902704,383224337,68007772,80,87558568,2610272,1092669324,38106092,165148755,316506018,383224337]⟩,⟨[fr181,fr14,fr1,fr15,fr30,fr31,fr4,fr5,fr182,fr7,fr8,fr16,fr183,fr185,fr34,fr22,fr45,fr51],[1,(-8595328),88235997,1881425,46634105,273167331,152205991,4725813454,8475676,17001943,20,21889642,652568,146108382,9526523,137093273,160681667,343399883]⟩,⟨[fr181,fr14,fr42,fr1,fr15,fr4,fr5,fr32,fr60,fr43,fr8,fr16,fr183,fr44,fr34,fr22,fr45,fr186,fr80],[4,(-327649920),2138447320,279464280,1053303696,682303672,18903253816,33902704,346484483,68007772,80,87558568,2610272,1092669324,38106092,201888609,316506018,18369927,346484483]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr4,fr5,fr6,fr32,fr60,fr43,fr8,fr16,fr183,fr63,fr44,fr34,fr22,fr61],[2,(-67443121),530963274,121362213,66718319,256378535,9451626908,453172140,470123492,158253009,34003886,40,43779284,1305136,103143228,376473115,19053046,115933537,158253009]⟩,⟨[fr181,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr16,fr185,fr17,fr24,fr187,fr22,fr45],[4,(-90612923),1045777996,279464280,1053303696,1092669324,682303672,18903253816,33902704,68007772,80,87558568,731392944,95948349,38106092,2610272,548373092,716206376]⟩,⟨[fr181,fr14,fr42,fr1,fr15,fr4,fr5,fr32,fr60,fr7,fr8,fr16,fr63,fr44,fr17,fr24,fr187,fr22,fr61],[2,(-34469047),1075711921,146220401,552604892,139943840,9451626908,16951352,175254952,34003886,40,43779284,194719735,351614927,44730044,19053046,1305136,98931594,175254952]⟩,⟨[fr181,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr16,fr183,fr17,fr24,fr188,fr22,fr45],[4,(-816785323),1045777996,279464280,1053303696,1092669324,682303672,18903253816,33902704,68007772,80,87558568,2610272,95948349,38106092,731392944,548373092,716206376]⟩,⟨[fr181,fr14,fr42,fr1,fr15,fr4,fr5,fr32,fr60,fr7,fr8,fr16,fr183,fr63,fr44,fr17,fr24,fr22,fr61],[2,(-31858775),1075711921,146220401,552604892,139943840,9451626908,16951352,175254952,34003886,40,43779284,1305136,194719735,351614927,44730044,19053046,98931594,175254952]⟩,⟨[fr181,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr183,fr185,fr20,fr94,fr12,fr22,fr45],[4,(-191320874),1045777996,279464280,1053303696,1092669324,682303672,18903253816,33902704,68007772,80,2610272,731392944,95948349,38106092,87558568,548373092,716206376]⟩,⟨[fr181,fr14,fr42,fr1,fr15,fr4,fr5,fr32,fr60,fr43,fr8,fr183,fr63,fr44,fr20,fr94,fr12,fr22,fr61],[8,(-216253068),4336851570,618885490,2346435112,491767588,37806507632,67805408,633012036,136015544,160,5220544,812882826,1372455822,161918233,76212184,175117136,463734148,633012036]⟩,⟨[fr181,fr14,fr1,fr31,fr4,fr5,fr6,fr32,fr7,fr8,fr16,fr183,fr185,fr44,fr23,fr95,fr22,fr45],[4,(-114606533),279464280,1085143624,682303672,18903253816,1053303696,1087206400,68007772,80,87558568,2610272,716341544,7525700,18369927,38106092,548373092,708680676]⟩,⟨[fr181,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr60,fr7,fr8,fr16,fr183,fr63,fr44,fr95,fr22,fr61],[2,(-44287869),1001137357,121362213,453172140,49716376,239376592,9451626908,16951352,175254952,34003886,40,43779284,1305136,120145171,376473115,19053046,98931594,175254952]⟩,⟨[fr181,fr14,fr1,fr31,fr5,fr6,fr32,fr7,fr8,fr16,fr183,fr185,fr63,fr44,fr189,fr18,fr22,fr45],[2,(-36774794),225020099,286707935,9451626908,867803684,884755036,34003886,40,43779284,1305136,187594854,255863877,3762850,5330195,19053046,274186546,269052379]⟩,⟨[fr181,fr14,fr42,fr1,fr15,fr5,fr32,fr60,fr7,fr8,fr16,fr183,fr50,fr63,fr44,fr189,fr18,fr22,fr61],[2,(-30604843),1180669801,181206361,622576812,9451626908,16951352,175254952,34003886,40,43779284,1305136,69971920,299677615,316628967,27237064,19053046,98931594,175254952]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr5,fr6,fr32,fr43,fr8,fr16,fr183,fr190,fr63,fr96,fr24,fr22,fr45],[2,(-54626411),454486030,339582319,405033005,9451626908,1326052564,1343003916,34003886,40,43779284,1305136,458248880,141301657,51950915,19053046,274186546,158253009]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr5,fr6,fr32,fr60,fr7,fr8,fr16,fr183,fr185,fr190,fr63,fr44,fr24,fr61],[2,(-184991919),849406641,235680489,38976336,9451626908,910445244,927396596,274186546,34003886,40,43779284,1305136,197863188,316828106,245203487,262154839,19053046,274186546]⟩,⟨[fr181,fr14,fr1,fr106,fr4,fr5,fr6,fr38,fr43,fr8,fr97,fr113,fr201,fr111,fr199,fr22,fr51,fr202],[2,(-54),235680489,5595462,245203487,9451626908,523787848,540739200,34003886,40,1832612,43779284,1305136,19053046,316506018,274186546,920066148,282347211]⟩,⟨[fr181,fr14,fr1,fr31,fr4,fr5,fr38,fr43,fr8,fr97,fr113,fr201,fr111,fr199,fr22,fr51,fr207,fr117],[6,(-162),707041467,1047575696,735610461,28354880724,50854056,102011658,120,529285684,131337852,3915408,57159138,949518054,822559638,665047052,724321911,540574234]⟩,⟨[fr181,fr14,fr1,fr31,fr106,fr4,fr5,fr38,fr43,fr8,fr97,fr113,fr201,fr111,fr199,fr22,fr51,fr53],[2,(-54),235680489,188231474,341151836,245203487,9451626908,16951352,34003886,40,95948349,43779284,1305136,19053046,316506018,274186546,543603200,241440637]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr4,fr5,fr38,fr60,fr43,fr8,fr97,fr98,fr113,fr201,fr111,fr199,fr80,fr208],[2,(-54),789813729,235680489,529383310,245203487,9451626908,16951352,274186546,34003886,40,95948349,271801600,43779284,1305136,19053046,316506018,274186546,617723328]⟩,⟨[fr181,fr14,fr42,fr31,fr4,fr5,fr38,fr60,fr7,fr8,fr185,fr157,fr123,fr163,fr124,fr24,fr125,fr12,fr210],[6,(-186121568),1526850042,1002255490,715578954,28354880724,50854056,822559638,102011658,120,875946632,(-519022266),352042467,222357953,363536487,57159138,171752490,131337852,3915408]⟩,⟨[fr181,fr14,fr42,fr126,fr31,fr4,fr5,fr32,fr60,fr7,fr8,fr16,fr185,fr157,fr163,fr124,fr24,fr127,fr187],[4,(-437374713),556985748,473627794,520182684,455863446,18903253816,33902704,548373092,68007772,80,87558568,1209817696,(-789977772),82720490,489766150,38106092,227611311,2610272]⟩,⟨[fr181,fr14,fr42,fr126,fr31,fr4,fr5,fr32,fr60,fr7,fr8,fr183,fr185,fr157,fr163,fr124,fr94,fr20,fr12],[4,(-406419702),556985748,473627794,520182684,455863446,18903253816,33902704,548373092,68007772,80,2610272,1209817696,(-789977772),82720490,489766150,38106092,227611311,87558568]⟩,⟨[fr181,fr14,fr42,fr126,fr31,fr4,fr5,fr32,fr60,fr7,fr8,fr16,fr183,fr185,fr157,fr163,fr124,fr128,fr129],[4,(-205568099),556985748,473627794,520182684,455863446,18903253816,33902704,548373092,68007772,80,87558568,2610272,1209817696,(-789977772),82720490,489766150,38106092,227611311]⟩,⟨[fr181,fr14,fr42,fr31,fr4,fr5,fr32,fr60,fr7,fr8,fr185,fr157,fr123,fr163,fr124,fr134,fr135,fr12,fr210],[24,(-147407836),6183681252,4068351692,2735180676,113419522896,203416224,3290238552,408046632,480,3469883824,(-1898099868),1420883382,969950734,1517713518,228636552,655226175,525351408,15661632]⟩,⟨[fr181,fr14,fr126,fr176,fr31,fr4,fr5,fr58,fr60,fr7,fr8,fr16,fr185,fr157,fr124,fr136,fr137,fr187,fr138],[4,(-267750681),927672116,668303088,705844600,352922020,18886302464,16951352,548373092,68007772,80,87558568,1932244424,(-1316632116),768259024,38106092,315387035,2610272,381434300]⟩,⟨[fr181,fr14,fr42,fr126,fr176,fr5,fr58,fr60,fr7,fr8,fr16,fr185,fr157,fr124,fr136,fr137,fr187,fr139,fr160],[8,82113153,1120,2208265692,630761016,37772604928,33902704,37979564,136015544,160,175117136,2805721108,(-2103880362),2065900798,76212184,542543425,5220544,119437850,1058766620]⟩,⟨[fr181,fr14,fr42,fr126,fr176,fr31,fr4,fr5,fr58,fr60,fr7,fr8,fr16,fr185,fr157,fr136,fr137,fr187,fr62],[4,(-746671),997119604,83126232,363155648,1092669324,1044894184,18886302464,16951352,1087771536,68007772,80,87558568,1474523264,(-1087771536),38106092,277243605,2610272,539398444]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr4,fr5,fr32,fr60,fr7,fr8,fr16,fr185,fr157,fr123,fr136,fr137,fr187,fr142],[4,527882897,1399577352,136940696,354741704,824827256,18903253816,33902704,548373092,68007772,80,87558568,395726376,(-548373092),120802340,38106092,167210141,2610272,737927620]⟩,⟨[fr181,fr14,fr1,fr37,fr31,fr5,fr46,fr60,fr7,fr8,fr183,fr157,fr123,fr162,fr163,fr18,fr144,fr12,fr138],[12,(-3940728030),2885303856,1690347584,6863543640,56709761448,33902704,1645119276,204023316,240,7830816,1800607488,2853840140,297257084,1723325684,114318276,(-735610461),262675704,5903375520]⟩,⟨[fr181,fr14,fr42,fr1,fr5,fr58,fr60,fr43,fr8,fr183,fr157,fr163,fr199,fr18,fr144,fr12,fr51,fr139,fr211],[20,879122766,3454766232,4808839760,94431512320,84756760,2160849708,340038860,400,13051360,10234555080,4131801596,7106963956,190530460,(-1226017435),437792840,19082105440,1331545024,581015752]⟩]
private theorem frk12:FQ.allOk 18 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr181,fr14,fr42,fr1,fr31,fr5,fr58,fr60,fr43,fr8,fr183,fr162,fr163,fr199,fr18,fr144,fr12,fr51,fr212],[60,(-25721750),5296614636,14426519280,258496036,283294536960,254270280,11550233184,1020116580,1200,39154080,6140733048,3850077728,18657801820,571591380,(-3678052305),1313378520,57246316320,3324636804]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr5,fr58,fr60,fr43,fr8,fr183,fr157,fr123,fr199,fr18,fr144,fr12,fr145,fr80],[12,(-5144350),4285631692,2885303856,3278007972,56658907392,50854056,1645119276,204023316,240,7830816,916262128,5224470920,3731560364,114318276,(-735610461),262675704,(-9448620416),2561381404]⟩,⟨[fr181,fr14,fr42,fr1,fr37,fr31,fr5,fr46,fr60,fr43,fr8,fr16,fr183,fr157,fr163,fr199,fr21,fr147,fr51],[12,(-20806003),1673396232,2885303856,16951352,665772512,56709761448,33902704,1645119276,204023316,240,262675704,7830816,6140733048,2612235460,3731560364,114318276,(-735610461),11415360560]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr5,fr58,fr60,fr43,fr8,fr16,fr183,fr157,fr123,fr199,fr21,fr147,fr145,fr80],[12,(-20806003),4285631692,2885303856,3278007972,56658907392,50854056,1645119276,204023316,240,262675704,7830816,916262128,5224470920,3731560364,114318276,(-735610461),(-9448620416),2561381404]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr5,fr6,fr32,fr60,fr43,fr8,fr16,fr183,fr157,fr123,fr162,fr199,fr24,fr149],[12,(-299143360),1724250288,2885303856,716626568,56709761448,5817959896,5919668008,1645119276,204023316,240,262675704,7830816,(-1645119276),1382398814,1280690702,3731560364,114318276,735610461]⟩,⟨[fr181,fr14,fr42,fr31,fr4,fr5,fr32,fr60,fr8,fr16,fr183,fr157,fr123,fr163,fr124,fr158,fr159,fr134,fr150],[24,(-616241009),6183681252,4068351692,2735180676,113419522896,203416224,3290238552,480,525351408,15661632,(-1898099868),1420883382,969950734,1517713518,(-3877930456),(-408046632),228636552,655226175]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr4,fr5,fr58,fr60,fr8,fr183,fr123,fr163,fr124,fr158,fr159,fr134,fr151,fr12],[12,(-80770294),3104554140,987190476,2384428528,1380303852,56658907392,50854056,1645119276,240,7830816,1223107200,634674680,258904764,(-639662612),(-204023316),114318276,83993847,262675704]⟩,⟨[fr181,fr14,fr1,fr37,fr31,fr5,fr46,fr60,fr8,fr16,fr183,fr123,fr162,fr163,fr124,fr159,fr134,fr152,fr153],[264,(-162861924555),62935819596,37187646848,140398338468,1247614751856,745859488,36192624072,5280,5778865488,172277952,62514050462,14354155748,24798854342,270432618,(-4488512952),2515002072,16048213833,122059761540]⟩,⟨[fr181,fr14,fr42,fr1,fr5,fr58,fr60,fr8,fr16,fr183,fr157,fr123,fr163,fr158,fr159,fr134,fr152,fr160,fr154],[12,(-7302179),3104554140,2885303856,56658907392,50854056,264815424,240,262675704,7830816,3278417232,2862315816,1181077552,3731560364,(-204023316),114318276,735610461,1380303852,2096930420]⟩,⟨[fr181,fr14,fr42,fr1,fr5,fr58,fr8,fr16,fr183,fr157,fr163,fr158,fr159,fr134,fr152,fr51,fr155,fr160,fr161],[4,1505097791,1123123188,961767952,18886302464,16951352,80,87558568,2610272,2046911016,682303672,1997619380,(-68007772),38106092,245203487,3816421088,1130648888,548373092,720283236]⟩,⟨[fr181,fr14,fr1,fr31,fr5,fr58,fr60,fr8,fr16,fr183,fr162,fr163,fr158,fr159,fr134,fr152,fr51,fr62,fr164],[20,(-4720272197),4808839760,3028729032,94431512320,84756760,5615615940,400,437792840,13051360,2046911016,1871871980,3865216324,(-340038860),190530460,1226017435,19082105440,2873750480,3531076424]⟩,⟨[fr181,fr14,fr42,fr1,fr5,fr58,fr60,fr8,fr16,fr183,fr157,fr162,fr163,fr158,fr159,fr134,fr152,fr51,fr167],[4,236441463,574750096,961767952,18886302464,16951352,548373092,80,87558568,2610272,1320641326,145253938,623004806,1363291216,(-68007772),38106092,245203487,3816421088,179156642]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr5,fr58,fr60,fr8,fr16,fr183,fr157,fr123,fr158,fr159,fr134,fr152,fr145,fr80],[12,(-7302179),4285631692,2885303856,3278007972,56658907392,50854056,1645119276,240,262675704,7830816,916262128,5224470920,3731560364,(-204023316),114318276,735610461,(-9448620416),2561381404]⟩,⟨[fr181,fr14,fr42,fr31,fr4,fr5,fr32,fr60,fr8,fr16,fr183,fr157,fr123,fr163,fr124,fr213,fr214,fr134,fr168],[24,(-154767783),6183681252,4068351692,2735180676,113419522896,203416224,3290238552,480,525351408,15661632,(-1898099868),1420883382,969950734,1517713518,(-3741914912),136015544,228636552,655226175]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr5,fr58,fr60,fr43,fr8,fr157,fr163,fr124,fr213,fr134,fr169,fr12,fr210,fr51],[4,(-6759108),574750096,893962544,216273720,18886302464,16951352,548373092,68007772,80,1945202904,842492900,33902704,1153446244,38106092,(-228252135),87558568,2610272,3680810272]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr5,fr58,fr60,fr8,fr157,fr123,fr124,fr213,fr214,fr134,fr12,fr210,fr80,fr84],[6,(-10138662),3278953515,1352772162,1594064103,28329453696,25427028,822559638,120,(-522682884),1386218025,44939883,(-61843828),34003886,57159138,131337852,3915408,344816637,690670578]⟩,⟨[fr181,fr14,fr42,fr1,fr15,fr31,fr5,fr32,fr60,fr43,fr8,fr16,fr183,fr157,fr123,fr162,fr213,fr134,fr170],[12,(-485381265),7542210184,2885303856,5817959896,716626568,56709761448,101708112,1645119276,204023316,240,262675704,7830816,(-1645119276),1382398814,1280690702,3731560364,114318276,735610461]⟩,⟨[fr181,fr14,fr42,fr1,fr31,fr4,fr5,fr32,fr60,fr43,fr8,fr16,fr183,fr123,fr162,fr163,fr124,fr70,fr134],[10,(-110968050),2546416987,1061926757,1998927344,1109541747,47258134540,84756760,1370932730,10273240,200,218896420,6525680,1138056555,60233736,495802806,116475688,159746190,95265230]⟩,⟨[fr232,fr14,fr42,fr1,fr15,fr37,fr31,fr4,fr5,fr32,fr7,fr8,fr39,fr97,fr99,fr233,fr100,fr101,fr102],[20,(-642762707),1260189704,1141707200,979683608,1224652324,3805637340,838313440,100000048000,1158805740,8923320,6400,1325204908,452185468,114070280,3384720,188708081,74578880,306163081]⟩,⟨[fr232,fr14,fr42,fr1,fr37,fr31,fr4,fr5,fr32,fr7,fr8,fr39,fr97,fr98,fr233,fr107,fr108,fr109,fr102],[6,(-106624308),231104370,342512160,220443156,1141691202,251494032,30000014400,347641722,2676996,1920,103656390,86671460,244920902,1015416,54095373,34221084,22373664,55110789]⟩,⟨[fr232,fr14,fr42,fr1,fr37,fr31,fr4,fr5,fr32,fr38,fr55,fr8,fr97,fr98,fr99,fr236,fr111,fr56,fr102],[3,(-52348029),129478655,171256080,68442168,542992661,125747016,15000007200,145967921,27852940,1338498,960,29409260,164239861,17110542,507708,11186832,30392127,17110542]⟩,⟨[fr232,fr14,fr42,fr1,fr37,fr31,fr4,fr5,fr6,fr32,fr7,fr8,fr16,fr183,fr39,fr97,fr98,fr118,fr102],[3,(-48182553),91531779,171256080,134241984,570845601,125747016,15000007200,48040812,221861673,1338498,960,17110542,507708,99869007,51342532,82426441,11186832,33560496]⟩,⟨[fr248,fr14,fr1,fr5,fr58,fr156,fr8,fr16,fr183,fr157,fr163,fr158,fr159,fr134,fr152,fr51,fr155,fr160,fr53],[2,431661136,198002064,9942064513,57940287,105873008,640,11407028,338472,264684440,52937144,429137946,(-892332),7457888,41915672,730048498,327626590,105873008,172557506]⟩,⟨[fr248,fr14,fr42,fr1,fr31,fr5,fr58,fr60,fr8,fr16,fr183,fr157,fr163,fr158,fr159,fr134,fr152,fr51,fr62],[6,(-15522952),26232633,594006192,819066475,29826193539,173820861,173820861,1920,34221084,1015416,794053320,322624727,632160658,(-2676996),22373664,125747016,2190145494,173820861]⟩]
private theorem frk13:FQ.allOk 18 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr191,fr14,fr42,fr1,fr31,fr4,fr5,fr6,fr38,fr60,fr7,fr8,fr185,fr97,fr98,fr192,fr193,fr194,fr101,fr195],[12,(-196477113),1032542406,1414082934,1115079168,1471220922,56709761448,2061220692,2162928804,1645119276,204023316,240,1187179128,1124063186,534063416,262675704,7830816,140773299,114318276,411279819]⟩,⟨[fr191,fr14,fr1,fr15,fr31,fr4,fr5,fr6,fr32,fr7,fr8,fr185,fr97,fr192,fr193,fr194,fr101,fr22,fr196],[2,(-90074512),235680489,99711199,546334662,245203487,9451626908,426940649,443892001,34003886,40,365696472,95948349,43779284,1305136,133967174,19053046,274186546,179051594]⟩,⟨[fr191,fr14,fr42,fr1,fr31,fr106,fr4,fr5,fr38,fr60,fr7,fr8,fr185,fr97,fr98,fr192,fr193,fr197,fr109,fr195],[12,(-855931746),3093763098,1414082934,1115079168,2061220692,1471220922,56709761448,101708112,1645119276,204023316,240,1187179128,1124063186,534063416,262675704,7830816,140773299,114318276,411279819]⟩,⟨[fr191,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr185,fr97,fr193,fr197,fr108,fr109,fr22,fr196],[2,(-133257944),426940649,235680489,526651848,546334662,245203487,9451626908,16951352,34003886,40,365696472,95948349,1305136,177746458,43779284,19053046,274186546,179051594]⟩,⟨[fr191,fr14,fr42,fr1,fr31,fr106,fr4,fr5,fr38,fr60,fr43,fr8,fr97,fr98,fr198,fr192,fr111,fr199,fr22,fr195],[6,(-378352086),1249673319,707041467,854747814,733402116,735610461,28354880724,50854056,525351408,102011658,120,462962183,465170528,3915408,131337852,57159138,(-101184762),297208230,131337852]⟩,⟨[fr191,fr14,fr42,fr1,fr15,fr31,fr4,fr5,fr32,fr7,fr8,fr185,fr97,fr192,fr193,fr200,fr111,fr22,fr196],[2,(-88882808),426940649,235680489,526651848,546334662,245203487,9451626908,16951352,34003886,40,365696472,95948349,43779284,1305136,133967174,19053046,274186546,179051594]⟩,⟨[fr191,fr14,fr42,fr1,fr31,fr4,fr5,fr6,fr38,fr60,fr7,fr8,fr185,fr97,fr98,fr12,fr198,fr209,fr22,fr195],[2,(-48298926),172090401,235680489,231396522,245203487,9451626908,297986788,314938140,228636552,34003886,40,106763200,172160533,119377232,43779284,1305136,19053046,45549994,57159138]⟩,⟨[fr191,fr14,fr42,fr1,fr31,fr4,fr5,fr6,fr32,fr43,fr8,fr97,fr98,fr198,fr192,fr188,fr209,fr22,fr196],[2,(-38247896),56515145,235680489,546334662,245203487,9451626908,214199160,231150512,34003886,40,95948349,156226344,1305136,43779284,87247670,19053046,274186546,100938422]⟩]
private theorem frk14:FQ.allOk 19 frc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem siteG32x0x60:Rules53 .g 32 ⟨245977845,109817879,-415363707,93948152,113733752,-70781547,-55979498,0,2561144,0,0,5000000000,-61012905,20,6278476,0,3988781⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.he.1
  have D:=h.q.hv.2
  have F:=h.oddLimit
  have I:=h.q.hr
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.bi
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 0 ζ M I B h.so A un J N ezr erz kz l y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 0 ζ lev M D I B A un J N K ezr erz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 0 ζ lev M D I B A yn J N K ezr erz t y F
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 1 ζ lev M D I B A yn J N K ezr erz t y F
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 1 ζ lev M D h.so A J N K ez ezr kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.hL
  have F:=h.q.he.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have M:=h.q.hi
  have N:=h.q.ha
  have Q:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 0 ζ lev I B h.q.hK F J A un uv Q K D hg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 2 ζ lev I B N F J A un uv ue Q K D hg y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 0 ζ lev M I B J A uv yn cm K D her t y h.oddLimit s0
    ·rcases splitGap53 h.q.hp (by decide) (17) with s1|s1
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 h.q.hp (by decide) (16) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 3 ζ lev I B N F J A av Q K D hg t y s0 s3
       ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
        ·rcases step53 i 0 with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 4 ζ lev I N F J A av Q K D hg t y s0 s1 s5
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
          ·rcases step53 a (0) with s7|s7
           ·rcases step53 w (29) with s8|s8
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 5 ζ lev I N A av Q K D ie t y s0 s2 s3 s5 s8
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 6 ζ lev I B F J A av cm K D t y s0 s3 s4 s8
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 7 ζ lev I B F J A ut Q K D hg t y s0 s2 s7
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 1 ζ lev I B F J A ut ya cm K D t y s0 s2 s3 s6
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 8 ζ lev I B N A uv K D ef gr y s0 s2 s3 s4 s41
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 9 ζ lev I B N A uv K D ef gr y s0 s2 s3 s4 s41
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 10 ζ lev I B N A uv K D ef gr y s0 s2 s3 s4 s41
      ·have s26:1≤e:=by have:=M;omega
       exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 0 lev F hg t s0 s1 s21 s23
     ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 11 ζ lev I B N J A uv cm K D t y s0 s1 s2 s3
       ·have s36:1≤e:=by have:=M;omega
        rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·rcases step53 w (28) with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 12 ζ lev M I B A uv cm K D ie t y s0 s1 s31 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 1 ζ lev I B F J A uv cm K D t y s2 s33 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ya s31 s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 13 ζ lev M I B N F J A uv K D t y s0 s2 s21
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 14 ζ lev M I B N A uv K D ef t y s0 s1 s2 s21
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 15 ζ lev M I B N A uv K D ef t y s0 s1 s2 s21
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 2 ζ lev M I F J A un uv cm K D gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 3 ζ lev M I F J A un uv cm K ef gr her y2 l
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 4 ζ lev M I F J A un uv cm K D gr her z3 y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 5 ζ lev I F J A un uv ue cm K D ef gr her y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 6 ζ lev M I B J A uv cm K D ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hi
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=N;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 2 ζ lev I B Q D J A uv F K hg hs rv lmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 16 ζ lev I B D J A un uv F K hg hs lmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 3 ζ lev I B Q D re J A uv F K hs rv t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 17 ζ lev I B D J A uv F K hg hs rv t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 4 ζ lev I B Q D re J A uv cm K hs rv lmu y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 18 ζ lev I B D J A uv F K hg hs rv lmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 7 ζ lev I re J A ut ue cm K hs rv l y g s0
    ·have s06:1≤e:=by have:=N;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 D s07 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 8 ζ lev N I B J A uv cm K hs rv l y g s1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 5 ζ lev I B Q D J A uv F K h.q.hL hg hs rv y h.limit s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 19 ζ lev I B D re J A uv F K hs rv lmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.bi
  have K:=h.q.hi
  have M:=h.q.hc
  have N:=h.vCases
  have Q:=h.so
  have R:=h.q.hp
  have S:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 20 ζ lev B D Q A uv M I hg high.eq hw high.w2 la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 21 ζ lev S B D Q A uv M I F hg high.eq hw la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 22 ζ lev S B D Q A uv M I hg high.eq hw la y t l
   ·rcases splitGap53 R (by decide) (14) with s0|s0
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 23 ζ lev S B D Q A ut M I F hg high.eq la y t s1
     ·have s16:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 1 lev D hg high.eq t s0 s11 s13
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 24 ζ lev J Q A uv M I F hg ie high.eq la y t s0 s1
     ·have s16:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 25 ζ lev K J B A uv cm I F ie high.eq g y t s0 s11
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 26 ζ lev B D Q A un uv M I hg high.eq high.w2 la y t l
   ·rcases splitGap53 R (by decide) (11) with s0|s0
    ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 R (by decide) (10) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 27 ζ lev S B D A ut av M I F hg high.eq la y t s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 28 ζ lev J Q A ut M I F hg ie high.eq la y t s1 s2
     ·have s16:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 2 lev D hg high.eq t s0 s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 9 ζ lev K J B Q A uv cm I F ie g y t s0
   ·rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 29 ζ lev J B D A ut cm I high.eq high.w2 lm g y t l s0
    ·have s06:1≤e:=by have:=K;omega
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 30 ζ lev J B D A ut cm I high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases N with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 10 ζ lev J B D A ut cm I F high.w2 high.w5 g y7 eq7 s0
     ·have s06:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 31 ζ lev J B D A ut cm I F high.eq high.w2 high.w5 g y7 eq7 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 11 ζ lev J B D A un uv cm I F high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 0 ζ lev K B D Q A uv I F high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 1 ζ lev K B D Q A uv I high.eq high.w2 la g cg y s0 s02
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 R (by decide) (20) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 2 ζ lev J B h.q.ha D A ut I F high.w2 high.w5 lm cg y s0 s2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 3 ζ lev J A ut I F ie high.eq high.w2 lm g cg y s0 s1 s4
       ·rcases step53 i 0 with s5|s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 4 ζ lev J h.q.ha A av I F high.eq lm g cg y s0 s1 s2 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 6 ζ lev J A ut ay I F high.eq g cg y s0 s1 s2 s3 s4 s5
      ·rcases splitGap53 R (by decide) (21) with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 7 ζ lev J B D A ut ya I F high.w5 lm g cg y s0 s3 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 12 ζ lev J A ut I F ie high.w2 high.w5 g cg y s0 s1 s4
    ·have s16:1≤e:=by have:=K;omega
     rcases splitGap53 R (by decide) (21) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 13 ζ lev J B D A ut I F high.w2 g cg y s0 s1 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 5 ζ lev K J D A ut I F high.eq high.w2 g cg y s0 s11 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 6 ζ lev K B D Q A uv I F high.eq high.w2 la g cg y s0
   ·rcases N with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 7 ζ lev J B D A ut I high.eq high.w2 lm la g cg y s02 s1
    ·have s16:1≤e:=by have:=K;omega
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 8 ζ lev J D A ut cm I high.eq high.w2 g y s0 s02 s1 s11 s13
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 9 ζ lev J B D Q A ut cm I F high.eq high.w2 la g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 10 ζ lev J B D Q A ut uv I F high.eq high.w2 la g cg y
theorem siteG32x1x60:Rules53 .g 32 ⟨1032950539,792508551,-954105272,245203487,549186489,-273167331,-266524267,-137093273,17001943,0,0,5000000000,-175254952,20,21889642,652568,9526523⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.he.1
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 11 ζ h.q.hi K h.so A yn D M ezr erz kz kwz l x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 8 ζ lev K h.q.hv.1 h.q.hr F A ur yn D M I J erz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 9 ζ lev K h.q.hr F h.so A ur D M I J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 10 ζ lev K h.q.hr F h.so A ur D M I J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 11 ζ lev K h.q.he.2 h.so A ue D M I J ez kz kwz t y B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hv.2
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.q.hc
  have N:=h.bi
  have Q:=h.cz
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-9) with s1|s1
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 0 ζ lev N I h.q.hK D R A uk M Q J K y B s0 s1 s2
     ·have s26:1≤e:=by have:=F;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 1 ζ lev F N I h.q.hK R A uv ya cm Q J K her y B s0 s21
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 2 ζ lev N I h.q.hK D R A uk M Q J K hg y B s0 s2
     ·have s26:1≤e:=by have:=F;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 3 ζ lev F N I R A uv ya cm Q J K her y B s0 s1 s21
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 4 ζ lev F N D R A un uv ya cm Q J K ef her y B s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 5 ζ lev F N I D R A uv M Q J hg t y x B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 6 ζ lev F N I R A uv ya M Q J ef her t y x B s0
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 7 ζ lev F N I D R A uv M Q J K t y x B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 8 ζ lev F N I R A uv ya M Q J K ef her t y B s0
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 9 ζ lev F N I D R A uv M Q K hg z2 y2 l B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 10 ζ lev F N I R A uv ya cm Q K ef her z2 y2 l B s0
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 11 ζ lev N D R A un uv M Q J K hg her z3 y B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 12 ζ lev F N I D R A uv ya M Q J K ef her y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 13 ζ lev N D A un uv M Q J K hg ef her j y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 14 ζ lev F N I A uv ya M Q J K ie ef her j y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 15 ζ lev F N D A un uv cm Q J K hw ef t y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 16 ζ lev F N D A un uv ya M Q J K hg hw ef her y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 0 ζ lev F I D J A un ue ya N K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 1 ζ lev I Q D J A un uv N K hg hs lmu xmu t y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 2 ζ lev F I D re J A ue ya N K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 3 ζ lev F I Q D J A uv N K hg hs xmu t l y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 4 ζ lev F I D re J A ue ya cm K hs rv hX lmu y g B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 5 ζ lev F I Q D J A uv N K hg hs lmu xmu t y B s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 17 ζ lev I re J A un ue cm K hs l x y g B s0 s1
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 1 h.q.hv.1 D hs s1 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 18 ζ lev I D J A ue cm K hs l x y g B s0 s1 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 19 ζ lev I D re J A ue cm K hs l x y g B s0 s2
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 20 ζ lev F I D J A ue ya cm K hs rv l x y g s01 s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 6 ζ lev F I D J A un ue ya N K hg hs rv hL hX y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 7 ζ lev F I D J A un uv cm K hs rv hX lmu g y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.bi
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.vCases
  have R:=h.q.hp
  have S:=h.b0
  have U:=h.q.hv.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 21 ζ lev D B N A ue ya M J hg high.eq high.w2 lm la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 22 ζ lev D S B N A uv ya M J F hg high.eq lm la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 23 ζ lev D S B N A uv ya M J I hg high.eq lm la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 24 ζ lev D S B N A uv ya M J F I hg high.eq lm la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 25 ζ lev D B N A uv ya M J hg high.eq high.w2 lm la y t l x
   ·rcases splitGap53 R (by decide) (11) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 R (by decide) (10) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 26 ζ lev S U B N A ut ya M J F hg high.eq la y t x s2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 27 ζ lev D S U A ut ya M J F hg high.eq la y t x s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 28 ζ lev D S U B N A ut ya M J F hg high.eq y t x s3
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 2 lev B hg high.eq t s0 s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 29 ζ lev D K B N A uv ya M J F hg high.eq high.w2 y t x s0
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 R (by decide) (10) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 30 ζ lev K h.q.ha B A av ya M J I high.eq high.w2 high.w5 lm y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 31 ζ lev D K A ut ya cm J I high.eq lm g y t l s0 s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 0 ζ lev D K B A ut ya cm J I high.w5 lm g y t l s0 s2
    ·have s06:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 1 ζ lev D K B A ut ya cm J I high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 2 ζ lev D K h.q.ha B A av ya cm J F I high.eq lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 3 ζ lev D K B A ut ya cm J F I high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 4 ζ lev D K B A un uv ya cm J F I high.eq high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 5 ζ lev D B N A uv ya J F I high.eq high.w2 lm la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 6 ζ lev D K B N A ut ya J I high.w2 lm la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 R (by decide) (20) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 7 ζ lev K h.q.ha B A av ya J F I high.w2 high.w5 lm la cg y s0 s2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 8 ζ lev D K A ut ya J F I high.eq high.w2 lm g cg y s0 s3 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 9 ζ lev D K A ut J F I high.eq lm g cg y s0 s1 s2 s3 s4
      ·rcases splitGap53 R (by decide) (21) with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 10 ζ lev K B A ut ya J F I high.w5 lm g cg y s0 s1 s3 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 11 ζ lev D K A ut ya J F I high.eq high.w5 lm g cg y s0 s1 s4
    ·have s16:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 12 ζ lev D K B A ut ya J F I high.eq high.w2 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 13 ζ lev D B N A uv ya J F I high.eq high.w2 lm la g cg y s0
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 14 ζ lev D K B A ut ya cm J high.eq lm la g y s0 s02 s03 s1
    ·have s16:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 15 ζ lev D K B A ut ya J high.eq high.w2 la g cg y s02 s03 s11 s13
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 16 ζ lev D K h.q.hv.2 B A uv ya cm J F I high.eq high.w2 high.w5 g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 17 ζ lev D K B N A uv ya cm J F I high.w2 high.w5 lm la cg y
theorem siteG32x2x60:Rules53 .g 32 ⟨264685501,165684469,-365024249,83831344,106451163,-190281867,-48510876,0,446166,0,0,5000002400,-56204987,320,5703514,169236,3728944⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 2 ζ B J A un ue D K ezr erz kwz t l x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 12 ζ lev B J A un ue yn D K F I ezr erz t y h.oddLimit
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 14 ζ lev B J A un ue D K F I ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 15 ζ lev B J A un ue D K F I ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 16 ζ lev B J h.q.he.2 A uv D K F I ez kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.cz
  have J:=h.bi
  have K:=h.so
  have M:=h.q.hv.2
  have N:=h.q.ha
  have Q:=h.q.hX
  have R:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-9) with s1|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 12 ζ lev J M h.q.hK B A un uv R I D Q hg y s0 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 13 ζ lev F J M B K A uv R I D Q hg y s0 s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 13 ζ lev F J N B K A un uv ue R I D Q hg y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 14 ζ lev F J M B K A uv cm I D ef her y x s0
    ·rcases splitGap53 h.q.hp (by decide) (17) with s1|s1
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 h.q.hp (by decide) (16) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 14 ζ lev J N B K A av R I D hg t y x s0 s2 s3
       ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
        ·rcases step53 i 0 with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk4 0 lev h.b0 h.q.hv.1 N B K hg t s0 s1 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 15 ζ lev J N B K A av cm I D t y x s0 s2 s3 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 16 ζ lev F J N B A uv I D ef y x s0 s2 s3 s4 s41
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 17 ζ lev F J N B A uv I D ef t y x s0 s2 s4 s41
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 18 ζ lev F J N B A uv I D ef t y x s0 s2 s4 s41
      ·have s26:1≤e:=by have:=F;omega
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 19 ζ lev F J B K A uv R I D hg t y x s0 s1 s21
     ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 20 ζ lev F J N B K A av cm I D t y x s0 s1 s3
       ·have s36:1≤e:=by have:=F;omega
        rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·rcases step53 w (28) with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 21 ζ lev F J B A un uv cm I D t y x s0 s1 s31 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 15 ζ lev J B K A ut uv cm I D t y x s2 s33 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ya s31 s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 22 ζ lev F J N B K A un uv I D t y x s0 s2 s21
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 23 ζ lev F J M N B A uv I D ef y x s0 s1 s2 s21
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 24 ζ lev F J M N B A uv I D ef y x s0 s1 s2 s21
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 16 ζ lev F J B K A un uv cm I D Q gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 17 ζ lev F J M B K A uv cm I D Q ef her y2 s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 25 ζ lev F J M N B K A uv cm I Q ef her y2 l s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 18 ζ lev F J B K A un uv cm I D Q gr her z3 y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 19 ζ lev F J B K A un uv cm I D Q ef gr her y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 20 ζ lev F J M B A uv cm I D Q ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hv.2
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=D;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 18 ζ lev D F K Q B I A uv N J hg hs lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 26 ζ lev F B I A un uv N J hg hs rv lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 19 ζ lev D F Q B I A uv N J hg hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 27 ζ lev D F K B I A uv N J hg hs xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 20 ζ lev D F Q B I A uv ue cm J hs rv lmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 28 ζ lev D F K B I A uv N J hg hs lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 21 ζ lev F re I A un ue cm J hk l x y g s0 s1
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 1 h.q.hv.1 B hs s1 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 22 ζ lev D F B I A ue cm J hs l x y g s0 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 23 ζ lev F B re I A ut cm J hs l x y g s0 s2
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 B s07 s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 24 ζ lev D F K I A uv cm J hk l x y g s1 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 25 ζ lev F K B I A ut cm J hs l x y g s03 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 21 ζ lev D F Q B I A un uv N J h.q.hL h.q.hX hg hs rv y s0
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 29 ζ lev D F B I A uv cm J hs rv lmu xmu g y s0 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 30 ζ lev D F B I A uv ue N J hs rv hX g y s0 s1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.bi
  have N:=h.so
  have Q:=h.q.hc
  have R:=h.vCases
  have S:=h.b0
  have U:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 31 ζ lev S B N A uv Q J hg high.eq hw high.w2 la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 0 ζ lev S K B N A uv Q J F hg high.eq hw la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 1 ζ lev S K B N A uv Q J I hg high.eq hw la y t l
   ·rcases splitGap53 U (by decide) (14) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 2 ζ lev D S B A ut Q J F I hg high.eq la y t s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 1 lev B hg high.eq t s0 s11 s13
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 3 ζ lev D M B N A uv Q J F I high.eq la y t s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 4 ζ lev D M K A uv cm J F I high.eq la g y t s0 s11
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 5 ζ lev D S B N A un uv Q J hg high.eq la y t l x
   ·rcases splitGap53 U (by decide) (11) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 6 ζ lev D S B N A ut Q J F hg high.eq la y t x s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 2 lev B hg high.eq t s0 s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 26 ζ lev D M K B N A uv cm J F g y t x s0
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 7 ζ lev M h.q.ha B A av cm J I high.eq high.w5 lm g y t l s0
    ·have s06:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 8 ζ lev D M B A ut cm J I high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 9 ζ lev M h.q.ha B A av cm J F I high.eq high.w5 lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 10 ζ lev D M B A ut cm J F I high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 27 ζ lev D M B A un uv cm J F I high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 11 ζ lev D S K B N A uv J F I high.eq la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 12 ζ lev D S K B N A uv J I high.eq la g cg y s0 s02
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 U (by decide) (20) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 13 ζ lev M h.q.ha B A ut J F I high.w2 high.w5 lm la cg y s0 s2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 28 ζ lev D M A ut J F I high.w2 high.w5 g cg y s0 s1 s4
       ·rcases step53 i 0 with s5|s5
        ·rcases step53 a (0) with s6|s6
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 14 ζ lev D M A ut J F I high.eq g cg y s0 s1 s2 s4 s6
         ·rcases splitGap53 U (by decide) (21) with s7|s7
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 lev B lm g s5 s6 s7
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 29 ζ lev D M B A ut J F I high.w5 g cg y s0 s1 s7
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 22 ζ lev M A ut ay J F I high.eq lm g cg y s0 s1 s2 s3 s5
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 23 ζ lev D M B A ut ya J F I high.eq lm g cg y s0 s1 s3
    ·have s16:1≤e:=by have:=D;omega
     rcases splitGap53 U (by decide) (21) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 30 ζ lev D M B A ut J F I high.w2 g cg y s0 s1 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 15 ζ lev D M K A uv J F I high.eq high.w2 g cg y s0 s11 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 16 ζ lev D K B N A uv J F I high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 17 ζ lev D M B N A uv J high.eq high.w2 lm la g cg y s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 18 ζ lev D M B N A ut cm J F I high.eq high.w2 la g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 19 ζ lev D M B N A uv J F I high.eq high.w2 lm la g cg y
