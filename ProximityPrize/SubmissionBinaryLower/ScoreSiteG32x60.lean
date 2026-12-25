import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option linter.all false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032950539 (.sub (.v 0) (.v 1))) (.mul 792508551 (.v 1))) (.mul (-954105272) (.v 2))) (.mul 245203487 (.v 3))) (.mul 549186489 (.sub (.v 4) (.v 5)))) (.mul (-273167331) (.v 6))) (.mul (-266524267) (.sub (.v 7) (.v 5)))) (.mul (-137093273) (.sub (.add (.sub (.v 13) (.v 14)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17001943 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 21889642 (.v 11))) (.mul 652568 (.v 15))) (.mul 9526523 (.v 12))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 14))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr15:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr16:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032950539 (.sub (.v 0) (.v 1))) (.mul 792508551 (.v 1))) (.mul (-954105272) (.v 2))) (.mul 245203487 (.v 3))) (.mul 549186489 (.sub (.v 4) (.v 5)))) (.mul (-273167331) (.v 6))) (.mul (-266524267) (.sub (.v 7) (.v 5)))) (.mul (-137093273) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17001943 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 21889642 (.v 11))) (.mul 652568 (.v 16))) (.mul 9526523 (.v 12))) (.k 0)
private noncomputable def fr17:FQ.R:=.eq (.v 13) (.k 32)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr21:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr23:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def fr24:FQ.R:=.le (.mul (-2) (.v 13)) (.v 16)
private noncomputable def fr25:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def fr26:FQ.R:=.le (.mul (-4) (.v 13)) (.v 12)
private noncomputable def fr27:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr28:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr29:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr30:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr31:FQ.R:=.le (.mul (-8) (.v 13)) (.v 12)
private noncomputable def fr32:FQ.R:=.le (.mul 3 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr33:FQ.R:=.le (.mul (-12) (.v 13)) (.v 12)
private noncomputable def fr34:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr36:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def fr38:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr39:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032950539 (.sub (.v 0) (.v 1))) (.mul 792508551 (.v 1))) (.mul (-954105272) (.v 2))) (.mul 245203487 (.v 3))) (.mul 549186489 (.sub (.v 4) (.v 5)))) (.mul (-273167331) (.v 6))) (.mul (-266524267) (.sub (.v 7) (.v 5)))) (.mul (-137093273) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17001943 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-175254952) (.v 16))) (.mul 20 (.v 10))) (.mul 21889642 (.v 11))) (.mul 652568 (.v 17))) (.mul 9526523 (.v 12))) (.k 0)
private noncomputable def fr40:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr41:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr42:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr43:FQ.R:=.le (.mul (-2) (.v 13)) (.v 17)
private noncomputable def fr44:FQ.R:=.le (.add (.mul (-12) (.v 13)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fr45:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr46:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (-9))
private noncomputable def fr47:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr48:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr49:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fr50:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 8)
private noncomputable def fr51:FQ.R:=.le (.add (.v 13) (.v 6)) (.v 4)
private noncomputable def fr52:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr53:FQ.R:=.le (.v 13) (.v 16)
private noncomputable def fr54:FQ.R:=.le (.mulr (.v 13) (-8)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr56:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr57:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr59:FQ.R:=.le (.mul 2 (.v 13)) (.v 16)
private noncomputable def fr60:FQ.R:=.lt (.v 3) (.mul (-9) (.v 4))
private noncomputable def fr61:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.v 4))
private noncomputable def fr62:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))) (.mul 15 (.v 4))) (.v 3)
private noncomputable def fr63:FQ.R:=.le (.mul (-9) (.v 13)) (.v 12)
private noncomputable def fr64:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 13))) (.v 12)
private noncomputable def fr65:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 13))
private noncomputable def fr66:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr67:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr68:FQ.R:=.le (.mul 7 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr69:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032950539 (.sub (.v 0) (.v 1))) (.mul 792508551 (.v 1))) (.mul (-954105272) (.v 2))) (.mul 245203487 (.v 3))) (.mul 549186489 (.sub (.v 4) (.v 5)))) (.mul (-273167331) (.v 6))) (.mul (-266524267) (.sub (.v 7) (.v 5)))) (.mul (-137093273) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17001943 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-175254952) (.v 16))) (.mul 20 (.v 10))) (.mul 21889642 (.v 11))) (.mul 652568 (.v 18))) (.mul 9526523 (.v 12))) (.k 0)
private noncomputable def fr70:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr71:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr72:FQ.R:=.le (.sub (.v 17) (.v 13)) (.v 11)
private noncomputable def fr73:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 13))) (.v 18)
private noncomputable def fr74:FQ.R:=.le (.v 17) (.v 13)
private noncomputable def fr75:FQ.R:=.le (.mul (-5) (.v 13)) (.v 12)
private noncomputable def fr76:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr77:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr78:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr79:FQ.R:=.le (.v 17) (.mul 2 (.v 13))
private noncomputable def fr80:FQ.R:=.le (.mul 2 (.v 13)) (.v 12)
private noncomputable def fr81:FQ.R:=.le (.mul 2 (.v 13)) (.v 11)
private noncomputable def fr82:FQ.R:=.le (.neg (.v 13)) (.v 18)
private noncomputable def fr83:FQ.R:=.le (.mul 9 (.v 13)) (.v 12)
private noncomputable def fr84:FQ.R:=.eq (.v 16) (.v 13)
private noncomputable def fr85:FQ.R:=.le (.v 17) (.mul 3 (.v 13))
private noncomputable def fr86:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fr87:FQ.R:=.le (.mul 3 (.v 13)) (.v 17)
private noncomputable def fr88:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr89:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr90:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr91:FQ.R:=.le (.mul 3 (.v 4)) (.sub (.add (.mul 2 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 1)))
private noncomputable def fr92:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr93:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr94:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 0))
private noncomputable def fr95:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr96:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr97:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr98:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr99:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 17))) (.v 12)
private noncomputable def fr100:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 14)) (.v 4))
private noncomputable def fr101:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr102:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr103:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr104:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 13))
private noncomputable def fr105:FQ.R:=.le (.neg (.v 13)) (.v 17)
private noncomputable def fr106:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 13))
private noncomputable def fr107:FQ.R:=.le (.mul (-6) (.v 13)) (.v 12)
private noncomputable def fr108:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 13))
private noncomputable def fr109:FQ.R:=.le (.mul (-3) (.v 13)) (.v 12)
private noncomputable def fr110:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 13))
private noncomputable def fr111:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr112:FQ.R:=.le (.mul 0 (.v 13)) (.v 12)
private noncomputable def fr113:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 13))
private noncomputable def fr114:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr115:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr116:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr117:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr118:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def fr119:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr120:FQ.R:=.le (.v 4) (.v 6)
private noncomputable def fr121:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 1))
private noncomputable def fr122:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def fr123:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def fr124:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr125:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr126:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr128:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr129:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr130:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 13))
private noncomputable def fr131:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 1))
private noncomputable def fr132:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr133:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr134:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 13))
private noncomputable def fr135:FQ.R:=.le (.mul 8 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr136:FQ.R:=.eq (.v 16) (.mul 2 (.v 13))
private noncomputable def fr137:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr138:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 13))
private noncomputable def fr139:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 13))
private noncomputable def fr140:FQ.R:=.le (.mul 11 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr141:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr142:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr143:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr144:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr145:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr146:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr147:FQ.R:=.eq (.v 16) (.mul 3 (.v 13))
private noncomputable def fr148:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr149:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 13))
private noncomputable def fr150:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 13))
private noncomputable def fr151:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr152:FQ.R:=.le (.mul 17 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr153:FQ.R:=.le (.mul 4 (.v 13)) (.v 8)
private noncomputable def fr154:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 13))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr155:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr156:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr157:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 16))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr158:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 14))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr159:FQ.R:=.le (.mul (-2) (.v 13)) (.v 14)
private noncomputable def fr160:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-56204987) (.v 14))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 15))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr161:FQ.R:=.le (.mul (-2) (.v 13)) (.v 15)
private noncomputable def fr162:FQ.R:=.le (.v 13) (.v 14)
private noncomputable def fr163:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr164:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-56204987) (.v 15))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 16))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr165:FQ.R:=.le (.v 13) (.v 15)
private noncomputable def fr166:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr167:FQ.R:=.le (.sub (.v 14) (.v 13)) (.v 8)
private noncomputable def fr168:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr169:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 16))
private noncomputable def fr170:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr171:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr172:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr173:FQ.R:=.le (.v 7) (.v 9)
private noncomputable def fr174:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.v 7)
private noncomputable def fr175:FQ.R:=.le (.add (.mul 2 (.v 9)) (.v 8)) (.add (.v 6) (.v 4))
private noncomputable def fr176:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 17))
private noncomputable def fr177:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 8)
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.add (.k 16) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr179:FQ.R:=.eq (.v 15) (.mul 2 (.v 13))
private noncomputable def fr180:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr181:FQ.R:=.eq (.v 15) (.mul 3 (.v 13))
private noncomputable def fr182:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr183:FQ.R:=.le (.mul 4 (.v 13)) (.v 15)
private noncomputable def fr184:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 17))
private noncomputable def fr185:FQ.R:=.le (.mul 2 (.add (.k 17) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr186:FQ.R:=.le (.v 7) (.k 28)
private noncomputable def fr187:FQ.R:=.eq (.v 14) (.v 13)
private noncomputable def fr188:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 7)
private noncomputable def fr189:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr190:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr191:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr192:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr193:FQ.R:=.le (.mul 2 (.v 13)) (.v 14)
private noncomputable def fr194:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-56204987) (.v 15))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 17))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr195:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 11)
private noncomputable def fr196:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 13))) (.v 17)
private noncomputable def fr197:FQ.R:=.le (.v 16) (.v 13)
private noncomputable def fr198:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr199:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-56204987) (.v 14))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 16))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr200:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 11)
private noncomputable def fr201:FQ.R:=.le (.sub (.v 15) (.mul 2 (.v 13))) (.v 16)
private noncomputable def fr202:FQ.R:=.le (.v 15) (.v 13)
private noncomputable def fr203:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr204:FQ.R:=.le (.v 16) (.mul 2 (.v 13))
private noncomputable def fr205:FQ.R:=.le (.v 15) (.mul 2 (.v 13))
private noncomputable def fr206:FQ.R:=.le (.v 13) (.v 17)
private noncomputable def fr207:FQ.R:=.eq (.v 15) (.v 13)
private noncomputable def fr208:FQ.R:=.le (.v 15) (.mul 3 (.v 13))
private noncomputable def fr209:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr210:FQ.R:=.le (.mul 3 (.v 13)) (.v 15)
private noncomputable def fr211:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr212:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr213:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr214:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 16))) (.v 12)
private noncomputable def fr215:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 15))) (.v 12)
private noncomputable def fr216:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 14)) (.v 13))
private noncomputable def fr217:FQ.R:=.le (.neg (.v 13)) (.v 16)
private noncomputable def fr218:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr219:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr220:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr221:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def fr222:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.v 4))
private noncomputable def fr223:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 14))
private noncomputable def fr224:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr225:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr226:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr227:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr228:FQ.R:=.eq (.v 14) (.mul 2 (.v 13))
private noncomputable def fr229:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr230:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fr231:FQ.R:=.eq (.v 3) (.k 32)
private noncomputable def fr232:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 2))
private noncomputable def fr233:FQ.R:=.eq (.v 5) (.mul 2 (.v 3))
private noncomputable def fr234:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 21))
private noncomputable def fr235:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 264685501 (.sub (.v 0) (.v 1))) (.mul 165684469 (.v 1))) (.mul (-365024249) (.v 2))) (.mul 83831344 (.v 3))) (.mul 106451163 (.sub (.v 4) (.v 5)))) (.mul (-190281867) (.v 6))) (.mul (-48510876) (.sub (.v 7) (.v 5)))) (.mul 446166 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-56204987) (.v 16))) (.mul 320 (.v 10))) (.mul 5703514 (.v 11))) (.mul 169236 (.v 17))) (.mul 3728944 (.v 12))) (.k 0)
private noncomputable def fr236:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr189,fr190,fr191],[1,1,1]⟩,⟨[fr211,fr212,fr213],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr60,fr61,fr62],[1,(-3),1]⟩,⟨[fr89,fr90,fr91,fr92,fr93,fr94],[4,2,1,3,3,2]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr231,fr119,fr232,fr233,fr93,fr92,fr234],[(-8),5,1,(-4),3,3,6]⟩]
private theorem frk2:FQ.allOk 6 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr118,fr119,fr120,fr121,fr122,fr123,fr124,fr125],[(-7),10,12,(-6),1,10,(-6),2]⟩,⟨[fr118,fr119,fr120,fr121,fr222,fr223,fr124,fr125],[(-9),10,12,(-6),1,10,(-6),2]⟩]
private theorem frk3:FQ.allOk 7 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr170,fr89,fr18,fr6,fr171,fr172,fr173,fr174,fr175,fr176,fr93],[(-11),2,8,6,10,2,12,1,6,10,6]⟩]
private theorem frk4:FQ.allOk 10 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr154,fr1,fr2,fr4,fr55,fr35,fr6,fr7,fr8,fr9,fr11,fr155,fr12,fr156,fr14],[2,51143733,198002064,10000004800,100338529,15539485,892332,640,100339809,264684440,1280,(-167661408),11407028,338472,7457888]⟩]
private theorem frk5:FQ.allOk 14 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr158,fr17,fr1,fr2,fr4,fr55,fr35,fr6,fr7,fr23,fr159,fr8,fr9,fr11,fr30,fr31],[2,(-12083628),51143733,198002064,10000004800,100338529,15539485,892332,640,11407028,338472,100339809,264684440,1280,(-41915352),7457888]⟩,⟨[fr158,fr17,fr1,fr2,fr4,fr55,fr35,fr6,fr7,fr23,fr159,fr8,fr9,fr11,fr32,fr33],[2,(-24167428),51143733,198002064,10000004800,100338529,15539485,892332,640,11407028,338472,100339809,264684440,1280,41915352,7457888]⟩,⟨[fr158,fr17,fr1,fr2,fr34,fr4,fr48,fr6,fr7,fr23,fr159,fr36,fr10,fr11,fr37,fr38],[4,(-37535891),71205936,396004128,591529380,20000009600,231761148,1784664,1280,22814056,676944,169598088,529368880,231761148,61703835,14915776]⟩]
private theorem frk6:FQ.allOk 15 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[1,2356413,201529032,38912956,4725813454,916306,17001943,20,4237838,268929493,126059393,41318182,21889642,652568,9526523,138009579]⟩,⟨[fr160,fr17,fr2,fr40,fr41,fr34,fr4,fr55,fr48,fr6,fr7,fr23,fr161,fr162,fr44,fr163,fr46],[1,(-17354256),99001032,24598038,132342220,190281867,5000002400,282485924,340426211,446166,320,5703514,169236,59675587,3728944,57940287,940887]⟩,⟨[fr160,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr6,fr7,fr23,fr161,fr162,fr44,fr163,fr54],[3,(-49240107),318088892,164660876,391883006,570845601,132342220,15000007200,173820861,1338498,960,17110542,507708,443711201,11186832,306163081,30262894]⟩,⟨[fr160,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr167,fr7,fr23,fr56,fr51,fr33,fr13,fr163],[2,(-42159081),373599569,114170720,278842548,223420229,70640936,10000004800,115880574,892332,640,11407028,13190408,143953097,7457888,338472,55758821]⟩,⟨[fr160,fr17,fr2,fr34,fr3,fr4,fr111,fr48,fr167,fr7,fr23,fr25,fr33,fr13,fr187,fr151,fr188],[4,533074479,64635190,761127468,331368938,19951439648,48569952,134621244,1784664,1280,22814056,106451163,14915776,676944,223035284,49196076,612326162]⟩,⟨[fr160,fr17,fr1,fr2,fr34,fr3,fr4,fr55,fr48,fr167,fr7,fr23,fr161,fr192,fr25,fr33,fr193],[3,(-120769194),232368967,164660876,570845601,132342220,15000007200,391883006,565703867,1338498,960,17110542,507708,306163081,3297602,11186832,138886618]⟩,⟨[fr160,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr167,fr7,fr23,fr161,fr56,fr51,fr63,fr163],[2,(-63855801),373599569,114170720,278842548,223420229,70640936,10000004800,115880574,892332,640,11407028,338472,13190408,143953097,7457888,55758821]⟩,⟨[fr160,fr17,fr1,fr2,fr34,fr3,fr4,fr55,fr48,fr167,fr7,fr23,fr161,fr192,fr51,fr32,fr64],[3,(-42408364),232368967,164660876,431958983,132342220,15000007200,391883006,565703867,1338498,960,17110542,507708,167276463,138886618,30262894,11186832]⟩,⟨[fr160,fr17,fr1,fr2,fr34,fr3,fr4,fr55,fr48,fr167,fr7,fr23,fr161,fr56,fr192,fr51,fr26],[1,(-22693210),75257921,57085360,139589525,35320468,5000002400,139421274,197361561,446166,320,5703514,169236,6595204,55758821,44097138,3728944]⟩,⟨[fr160,fr17,fr1,fr2,fr40,fr34,fr4,fr48,fr167,fr7,fr23,fr161,fr56,fr192,fr51,fr68,fr33],[2,(-29873901),482339092,131830954,349483484,243858582,10000004800,115880574,892332,640,11407028,338472,66171110,111517642,70534042,8830117,7457888]⟩,⟨[fr160,fr17,fr2,fr78,fr3,fr4,fr55,fr35,fr167,fr7,fr209,fr86,fr210,fr83,fr187,fr47,fr88],[1,(-677273),99000712,24598038,320,5000002400,107743542,165683829,446166,320,(-83830704),5703514,169236,3728944,55758821,365022969,132341260]⟩,⟨[fr160,fr17,fr1,fr2,fr34,fr3,fr4,fr35,fr167,fr7,fr70,fr86,fr210,fr83,fr187,fr47,fr96],[3,(-2031819),51952902,171256080,264682520,125747016,15000007200,173820861,1338498,960,6595204,17110542,507708,11186832,167276463,565703867,132342220]⟩,⟨[fr160,fr17,fr2,fr34,fr78,fr3,fr4,fr111,fr167,fr7,fr70,fr86,fr210,fr83,fr187,fr47,fr97],[6,(-4063638),342512160,529365040,612326162,251494032,29826193539,173820861,2676996,1920,13190408,34221084,1015416,22373664,334552926,1131407734,451547526]⟩,⟨[fr160,fr17,fr1,fr2,fr40,fr3,fr4,fr48,fr167,fr7,fr209,fr86,fr210,fr83,fr187,fr96,fr88],[1,(-677273),472766511,99000712,307082682,320,5000002400,57940287,446166,320,(-83830704),5703514,169236,3728944,55758821,190281867,132341260]⟩,⟨[fr160,fr17,fr2,fr40,fr34,fr3,fr4,fr111,fr167,fr7,fr70,fr86,fr210,fr83,fr187,fr151,fr95],[4,(-2709092),290584363,186808632,761127468,105419765,19884129026,115880574,1784664,1280,212902326,22814056,676944,14915776,223035284,62242923,612326162]⟩,⟨[fr160,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr167,fr7,fr23,fr187,fr112,fr113,fr13,fr126],[3,202213513,624251973,164660876,391883006,264682520,132342220,15000007200,173820861,1338498,960,17110542,167276463,11186832,3297602,507708,306163081]⟩,⟨[fr160,fr17,fr1,fr2,fr34,fr4,fr55,fr48,fr167,fr7,fr23,fr161,fr101,fr227,fr187,fr33,fr135],[6,(-66402590),200053494,594006192,992887336,30000014400,154329152,501970874,2676996,1920,34221084,1015416,422043655,74401933,632160658,22373664,125747016]⟩,⟨[fr160,fr17,fr1,fr2,fr4,fr111,fr7,fr23,fr161,fr101,fr227,fr228,fr229,fr109,fr140,fr47,fr142],[6,(-15522952),200053494,594006192,29826193539,173820861,1920,34221084,1015416,422043655,74401933,632160658,(-2676996),22373664,125747016,501970874,992887336]⟩,⟨[fr160,fr17,fr1,fr2,fr34,fr4,fr111,fr7,fr23,fr161,fr227,fr228,fr229,fr109,fr140,fr47,fr146],[2,219915632,66684498,198002064,105872496,9942064513,57940287,640,11407028,338472,52936888,323265194,(-892332),7457888,41915672,730048498,168817462]⟩,⟨[fr160,fr17,fr1,fr2,fr34,fr4,fr111,fr7,fr23,fr161,fr101,fr228,fr229,fr109,fr140,fr133,fr145],[2,(-203579472),66684498,198002064,529367600,9942064513,57940287,640,11407028,338472,264684440,111517642,(-892332),7457888,41915672,(-328689262),148803866]⟩]
private theorem frk7:FQ.allOk 16 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr16,fr17,fr2,fr18,fr19,fr20,fr4,fr21,fr22,fr6,fr7,fr23,fr24,fr9,fr25,fr26,fr27],[4,(-7),961767952,277400944,7525700,954241692,18903253816,16951352,4712826,68007772,80,87558568,2610272,2046911016,(-245203487),38106092,553085918]⟩,⟨[fr16,fr17,fr2,fr19,fr20,fr3,fr4,fr21,fr6,fr7,fr23,fr24,fr9,fr28,fr29,fr30,fr31,fr27],[12,(-158488210),2765454688,170703224,2206925324,119849168,56709761448,50854056,204023316,240,262675704,7830816,5484933296,148126124,148126124,(-675685877),114318276,1645119276]⟩,⟨[fr16,fr17,fr2,fr19,fr20,fr3,fr4,fr21,fr6,fr7,fr23,fr24,fr9,fr28,fr29,fr32,fr33,fr27],[12,(-376900983),2765454688,170703224,2206925324,119849168,56709761448,50854056,204023316,240,262675704,7830816,5484933296,148126124,148126124,675685877,114318276,1645119276]⟩,⟨[fr16,fr17,fr2,fr34,fr3,fr4,fr35,fr6,fr7,fr23,fr24,fr36,fr10,fr11,fr37,fr38,fr27],[4,(-59426879),819304630,1051240920,142463322,18903253816,33902704,68007772,80,87558568,2610272,7525700,1619521050,142463322,152205991,38106092,548373092]⟩,⟨[fr157,fr17,fr1,fr2,fr4,fr55,fr35,fr22,fr6,fr7,fr23,fr24,fr8,fr9,fr25,fr26,fr27],[2,(-148),51143733,198002064,10000004800,100338529,15539485,640,892332,640,11407028,338472,100339809,264684440,(-41915672),7457888,640]⟩,⟨[fr164,fr17,fr1,fr2,fr127,fr34,fr3,fr4,fr55,fr48,fr35,fr6,fr7,fr23,fr24,fr165,fr44,fr166],[1,(-14057275),35927750,34711696,60525788,189103820,64289336,5000002400,51104665,107866905,1178047,446166,320,5703514,169236,64846589,3728944,60525788]⟩,⟨[fr164,fr17,fr2,fr127,fr34,fr3,fr4,fr128,fr6,fr7,fr23,fr165,fr25,fr33,fr168,fr166,fr47,fr169],[4,(-420999427),64635190,387484218,1127473250,331368938,20000009600,77253716,1784664,1280,22814056,704655920,81853125,14915776,676944,464737934,57367528,366345782]⟩,⟨[fr164,fr17,fr2,fr127,fr34,fr3,fr4,fr128,fr177,fr7,fr23,fr25,fr33,fr168,fr166,fr47,fr178,fr97],[12,679713325,547125862,102791778,1616318290,640886522,60000028800,231761148,5353992,3840,68442168,68949229,44747328,2030832,334552926,1584983752,667064114,706440584]⟩,⟨[fr164,fr17,fr1,fr2,fr127,fr34,fr4,fr48,fr7,fr23,fr56,fr33,fr168,fr166,fr47,fr178,fr179,fr180],[1,20686612,39937453,57085360,35320468,119151172,5000002400,57940287,320,5703514,41915672,3728944,169236,35320468,139421274,29215023,(-14882115),(-446166)]⟩,⟨[fr164,fr17,fr1,fr2,fr127,fr34,fr4,fr48,fr7,fr23,fr56,fr25,fr33,fr168,fr166,fr47,fr181,fr182],[14,(-1285596799),383834204,740764994,728206736,2018696684,70000033600,811164018,4480,79849196,645249454,29215023,52205216,2369304,728206736,1718177652,(-673707870),2082108]⟩,⟨[fr164,fr17,fr1,fr2,fr127,fr34,fr4,fr48,fr7,fr23,fr56,fr25,fr33,fr168,fr166,fr47,fr183,fr153],[14,(-1967633101),383834204,740764994,728206736,2018696684,70000033600,811164018,4480,79849196,645249454,29215023,52205216,2369304,728206736,1718177652,669543654,6246324]⟩,⟨[fr164,fr17,fr1,fr2,fr34,fr3,fr4,fr48,fr6,fr7,fr23,fr165,fr25,fr33,fr168,fr166,fr184,fr52],[4,(-287432059),48569952,88920166,1006048370,307083962,20000009600,231761148,1784664,1280,22814056,558946064,69710637,14915776,676944,391883006,244920902,(-391883006)]⟩,⟨[fr164,fr17,fr1,fr2,fr127,fr34,fr3,fr4,fr128,fr177,fr7,fr23,fr25,fr33,fr168,fr166,fr185,fr47],[12,679713325,706440584,547125862,102791778,1616318290,640886522,60000028800,231761148,5353992,3840,68442168,68949229,44747328,2030832,334552926,667064114,1584983752]⟩,⟨[fr164,fr17,fr1,fr2,fr34,fr4,fr55,fr48,fr177,fr7,fr23,fr25,fr33,fr168,fr166,fr185,fr52,fr186],[2,59878344,331368938,198002064,55757541,10000004800,614167924,730048498,892332,640,11407028,(-41915672),7457888,338472,55758821,324806193,(-55758821),320443261]⟩,⟨[fr164,fr17,fr1,fr2,fr127,fr34,fr3,fr4,fr55,fr48,fr7,fr23,fr25,fr33,fr168,fr166,fr179,fr180],[10,(-716573441),366345782,344760866,612326162,1902818670,645249454,50000024000,489841804,1069244674,3200,57035140,113046367,37289440,1692360,612326162,(-667064114),(-4461660)]⟩,⟨[fr164,fr17,fr1,fr2,fr40,fr127,fr34,fr4,fr48,fr7,fr23,fr56,fr33,fr168,fr166,fr185,fr181,fr182],[1,6250663,179358727,57085360,139421274,35320468,119151172,5000002400,57940287,320,5703514,41915672,3728944,169236,35320468,29215023,(-14733393),148722]⟩,⟨[fr164,fr17,fr1,fr2,fr40,fr127,fr34,fr4,fr48,fr7,fr23,fr56,fr33,fr168,fr166,fr185,fr183,fr153],[1,(-9077618),179358727,57085360,139421274,35320468,119151172,5000002400,57940287,320,5703514,41915672,3728944,169236,35320468,29215023,14435949,446166]⟩,⟨[fr164,fr17,fr1,fr2,fr40,fr127,fr34,fr3,fr4,fr48,fr177,fr7,fr24,fr56,fr51,fr63,fr12,fr166],[2,(-19504008),373599569,114170720,278842548,55758821,223420229,14882115,10000004800,115880574,892332,640,338472,68949229,88194276,7457888,11407028,55758821]⟩,⟨[fr199,fr17,fr2,fr34,fr3,fr4,fr55,fr48,fr6,fr7,fr162,fr70,fr71,fr200,fr201,fr202,fr75,fr203],[6,(-227207631),342512160,1141691202,251494032,30000014400,462208740,809850462,2676996,1920,565865130,13190408,160778636,34221084,1015416,190537263,22373664,225773763]⟩,⟨[fr199,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr6,fr7,fr162,fr70,fr201,fr205,fr81,fr80,fr203],[6,(-388285736),622987376,342512160,783766012,1141691202,251494032,30000014400,347641722,2676996,1920,887422402,13190408,1015416,305147665,34221084,22373664,306163081]⟩,⟨[fr199,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr6,fr7,fr162,fr70,fr200,fr201,fr208,fr83,fr203],[6,(-239753719),622987376,342512160,783766012,1141691202,251494032,30000014400,347641722,2676996,1920,887422402,13190408,34221084,1015416,270926581,22373664,306163081]⟩,⟨[fr199,fr17,fr1,fr2,fr34,fr3,fr4,fr48,fr167,fr7,fr70,fr71,fr200,fr201,fr193,fr215,fr203,fr216],[3,(-25784133),115552185,171256080,570845601,125747016,15000007200,173820861,1338498,960,6595204,195941503,17110542,507708,37438521,11186832,55110789,3932043]⟩,⟨[fr199,fr17,fr1,fr2,fr34,fr3,fr4,fr48,fr35,fr6,fr7,fr70,fr71,fr217,fr193,fr215,fr203,fr218],[3,(-34070178),129919047,171256080,542111877,125747016,15000007200,145087137,28733724,1338498,960,6595204,210308365,507708,34069191,11186832,33560496,17110542]⟩,⟨[fr164,fr17,fr89,fr34,fr3,fr4,fr48,fr6,fr7,fr165,fr219,fr220,fr101,fr103,fr33,fr104,fr12,fr217],[8,(-92807896),185094862,1071364784,75322814,40000019200,463522296,3569328,2560,452140408,(-450890152),156965944,87954958,450890152,29831552,95443795,45628112,1353888]⟩,⟨[fr164,fr17,fr89,fr40,fr34,fr3,fr4,fr48,fr6,fr7,fr23,fr165,fr219,fr220,fr103,fr33,fr106,fr168],[10,(-84289153),385289754,175909916,1251251022,72164778,50000024000,579402870,4461660,3200,57035140,741085426,(-651567648),196207430,651567648,37289440,152287853,1692360]⟩,⟨[fr164,fr17,fr89,fr40,fr34,fr3,fr4,fr48,fr6,fr7,fr24,fr165,fr219,fr220,fr103,fr63,fr30,fr12],[10,(-97520040),385289754,175909916,1251251022,72164778,50000024000,579402870,4461660,3200,1692360,741085426,(-651567648),196207430,651567648,37289440,152287853,57035140]⟩,⟨[fr164,fr17,fr1,fr89,fr34,fr4,fr111,fr6,fr7,fr23,fr24,fr165,fr219,fr103,fr107,fr108,fr221,fr47],[2,(-22676852),2122,66682376,264683160,9942064513,57940287,892332,640,11407028,338472,152274466,(-132342220),132342220,7457888,24255438,16461646,200679618]⟩,⟨[fr164,fr17,fr1,fr2,fr34,fr3,fr4,fr48,fr6,fr7,fr23,fr24,fr219,fr103,fr107,fr108,fr224,fr47],[12,549173985,704655920,209003608,1283550028,304548932,60000028800,695283444,5353992,3840,68442168,2030832,(-337229922),337229922,44747328,69395395,662602454,1117892128]⟩,⟨[fr164,fr17,fr1,fr2,fr40,fr4,fr48,fr177,fr7,fr23,fr24,fr219,fr103,fr207,fr107,fr108,fr224,fr52],[2,275091703,548508282,65659204,349482204,10000004800,115880574,892332,640,11407028,338472,66170150,66171430,243857942,7457888,(-8829957),314392304,132341580]⟩,⟨[fr164,fr17,fr1,fr89,fr34,fr3,fr4,fr55,fr48,fr6,fr7,fr165,fr219,fr103,fr109,fr110,fr12,fr217],[10,(-96856306),98780486,267565296,1290492508,32923292,50000024000,489841804,1069244674,4461660,3200,662602454,(-612326162),612326162,37289440,113046367,57035140,1692360]⟩,⟨[fr164,fr17,fr1,fr89,fr34,fr3,fr4,fr111,fr6,fr7,fr23,fr165,fr219,fr103,fr112,fr113,fr168,fr47],[10,(-40335479),98780486,267565296,1290492508,32923292,49710322565,289701435,4461660,3200,57035140,662602454,(-612326162),612326162,37289440,113046367,1692360,1069244674]⟩,⟨[fr164,fr17,fr2,fr127,fr34,fr4,fr128,fr177,fr7,fr24,fr219,fr225,fr226,fr207,fr26,fr130,fr12,fr47],[3,(-14059477),297003096,42086460,396416921,15000007200,57940287,1338498,960,507708,265863495,26232633,121963414,316080329,11186832,(-62873508),17110542,1037132460]⟩]
private theorem frk8:FQ.allOk 17 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr164,fr17,fr1,fr2,fr34,fr4,fr111,fr177,fr7,fr24,fr219,fr101,fr207,fr26,fr130,fr12,fr133,fr52],[6,(-28118954),348857360,594006192,1141691202,29826193539,173820861,2676996,1920,1015416,148803866,645249454,632160658,22373664,(-125747016),34221084,(-390852322),148803866]⟩,⟨[fr164,fr17,fr2,fr127,fr34,fr4,fr128,fr177,fr7,fr23,fr24,fr219,fr225,fr226,fr207,fr31,fr134,fr47],[3,(-15075115),297003096,42086460,396416921,15000007200,57940287,1338498,960,17110542,507708,265863495,26232633,121963414,316080329,11186832,(-62873508),1037132460]⟩,⟨[fr164,fr17,fr1,fr2,fr34,fr4,fr111,fr177,fr7,fr23,fr24,fr219,fr101,fr207,fr31,fr134,fr133,fr52],[6,(-30150230),348857360,594006192,1141691202,29826193539,173820861,2676996,1920,34221084,1015416,148803866,645249454,632160658,22373664,(-125747016),(-390852322),148803866]⟩,⟨[fr164,fr17,fr1,fr89,fr40,fr34,fr3,fr4,fr48,fr7,fr23,fr24,fr219,fr103,fr179,fr180,fr109,fr138],[10,(-144422745),588622290,267565296,489841804,1290492508,32923292,50000024000,579402870,3200,57035140,1692360,(-612326162),612326162,(-667064114),(-4461660),37289440,113046367]⟩,⟨[fr164,fr17,fr1,fr89,fr40,fr34,fr3,fr4,fr48,fr7,fr24,fr219,fr103,fr179,fr180,fr109,fr139,fr12],[10,(-88411518),588622290,267565296,489841804,1290492508,32923292,50000024000,579402870,3200,1692360,(-612326162),612326162,(-667064114),(-4461660),37289440,113046367,57035140]⟩,⟨[fr164,fr17,fr2,fr127,fr34,fr4,fr111,fr7,fr23,fr24,fr101,fr225,fr226,fr103,fr180,fr109,fr140,fr141],[4,(-521943898),275536632,133368996,1010034284,19884129026,115880574,1280,22814056,676944,304790501,8775427,64534248,60233748,(-1784664),14915776,53714470,391225666]⟩,⟨[fr164,fr17,fr1,fr2,fr4,fr111,fr7,fr23,fr24,fr219,fr179,fr180,fr109,fr140,fr47,fr143,fr144,fr230],[2,855158288,331368938,198002064,9942064513,57940287,640,11407028,338472,264684440,640886522,(-892332),7457888,41915672,730048498,645249454,264685720,264684440]⟩,⟨[fr164,fr17,fr1,fr2,fr40,fr4,fr48,fr7,fr23,fr24,fr219,fr101,fr179,fr180,fr109,fr140,fr52,fr146],[3,753365992,756590993,297003096,391880446,15000007200,173820861,960,17110542,507708,264683800,132342860,696644063,(-1338498),11186832,62873508,264683800,570845601]⟩,⟨[fr164,fr17,fr1,fr40,fr34,fr3,fr4,fr48,fr7,fr23,fr24,fr219,fr101,fr103,fr181,fr182,fr109,fr149],[14,(-99976207),824071206,257674052,2020741748,99605668,70000033600,811164018,4480,79849196,2369304,(-643204390),267565296,643204390,(-503703178),2082108,52205216,77995325]⟩,⟨[fr164,fr17,fr1,fr2,fr34,fr3,fr4,fr48,fr7,fr219,fr101,fr226,fr103,fr181,fr182,fr109,fr12,fr217],[12,(-89313756),513091209,295020477,1876417738,112984221,60000028800,695283444,3840,(-339121374),418263822,16960823,390003843,(-75195524),1784664,44747328,68442168,2030832]⟩,⟨[fr164,fr17,fr1,fr2,fr34,fr3,fr4,fr111,fr177,fr7,fr23,fr24,fr219,fr101,fr103,fr181,fr109,fr152],[16,(-165020223),800002186,1068838070,2920183752,266526202,79536516104,463522296,7138656,5120,91256224,2707776,(-124326120),1069244674,124326120,643488896,59663104,139899215]⟩,⟨[fr164,fr17,fr1,fr2,fr34,fr3,fr4,fr48,fr7,fr23,fr24,fr219,fr101,fr226,fr103,fr183,fr153,fr109],[12,(-101174936),513091209,295020477,1876417738,112984221,60000028800,695283444,3840,68442168,2030832,(-339121374),418263822,16960823,390003843,71626196,5353992,44747328]⟩]
private theorem frk9:FQ.allOk 17 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr39,fr17,fr2,fr40,fr41,fr34,fr3,fr4,fr42,fr6,fr7,fr23,fr43,fr44,fr27,fr45,fr46,fr47],[4,(-107435503),645160752,7525700,1063186712,1092669324,316607200,18903253816,33902704,68007772,80,87558568,2610272,38106092,548373092,350509904,73054191,2542466588]⟩,⟨[fr39,fr17,fr1,fr2,fr40,fr41,fr3,fr4,fr48,fr49,fr50,fr7,fr23,fr43,fr51,fr44,fr27,fr45,fr52],[4,(-474609336),2432366152,352943988,1347222528,220439124,608823964,18903253816,33902704,383224337,68007772,80,87558568,2610272,1092669324,38106092,165148755,316506018,383224337]⟩,⟨[fr39,fr17,fr2,fr40,fr41,fr34,fr3,fr4,fr42,fr6,fr7,fr23,fr43,fr53,fr44,fr27,fr45,fr47],[1,(-8595328),88235997,1881425,46634105,273167331,152205991,4725813454,8475676,17001943,20,21889642,652568,146108382,9526523,137093273,160681667,343399883]⟩,⟨[fr39,fr17,fr1,fr2,fr40,fr3,fr4,fr48,fr49,fr50,fr7,fr23,fr43,fr51,fr44,fr27,fr45,fr54,fr52],[4,(-327649920),2138447320,279464280,1053303696,682303672,18903253816,33902704,346484483,68007772,80,87558568,2610272,1092669324,38106092,201888609,316506018,18369927,346484483]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr3,fr4,fr55,fr48,fr49,fr50,fr7,fr23,fr43,fr56,fr51,fr44,fr27,fr57],[2,(-67443121),530963274,121362213,66718319,256378535,9451626908,453172140,470123492,158253009,34003886,40,43779284,1305136,103143228,376473115,19053046,115933537,158253009]⟩,⟨[fr39,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr6,fr7,fr23,fr53,fr25,fr33,fr58,fr27,fr45],[4,(-90612923),1045777996,279464280,1053303696,1092669324,682303672,18903253816,33902704,68007772,80,87558568,731392944,95948349,38106092,2610272,548373092,716206376]⟩,⟨[fr39,fr17,fr1,fr2,fr40,fr3,fr4,fr48,fr49,fr6,fr7,fr23,fr56,fr51,fr25,fr33,fr58,fr27,fr57],[2,(-34469047),1075711921,146220401,552604892,139943840,9451626908,16951352,175254952,34003886,40,43779284,194719735,351614927,44730044,19053046,1305136,98931594,175254952]⟩,⟨[fr39,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr6,fr7,fr23,fr43,fr25,fr33,fr59,fr27,fr45],[4,(-816785323),1045777996,279464280,1053303696,1092669324,682303672,18903253816,33902704,68007772,80,87558568,2610272,95948349,38106092,731392944,548373092,716206376]⟩,⟨[fr39,fr17,fr1,fr2,fr40,fr3,fr4,fr48,fr49,fr6,fr7,fr23,fr43,fr56,fr51,fr25,fr33,fr27,fr57],[2,(-31858775),1075711921,146220401,552604892,139943840,9451626908,16951352,175254952,34003886,40,43779284,1305136,194719735,351614927,44730044,19053046,98931594,175254952]⟩,⟨[fr39,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr6,fr7,fr43,fr53,fr30,fr63,fr12,fr27,fr45],[4,(-191320874),1045777996,279464280,1053303696,1092669324,682303672,18903253816,33902704,68007772,80,2610272,731392944,95948349,38106092,87558568,548373092,716206376]⟩,⟨[fr39,fr17,fr1,fr2,fr40,fr3,fr4,fr48,fr49,fr50,fr7,fr43,fr56,fr51,fr30,fr63,fr12,fr27,fr57],[8,(-216253068),4336851570,618885490,2346435112,491767588,37806507632,67805408,633012036,136015544,160,5220544,812882826,1372455822,161918233,76212184,175117136,463734148,633012036]⟩,⟨[fr39,fr17,fr2,fr34,fr3,fr4,fr55,fr48,fr6,fr7,fr23,fr43,fr53,fr51,fr32,fr64,fr27,fr45],[4,(-114606533),279464280,1085143624,682303672,18903253816,1053303696,1087206400,68007772,80,87558568,2610272,716341544,7525700,18369927,38106092,548373092,708680676]⟩,⟨[fr39,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr49,fr6,fr7,fr23,fr43,fr56,fr51,fr64,fr27,fr57],[2,(-44287869),1001137357,121362213,453172140,49716376,239376592,9451626908,16951352,175254952,34003886,40,43779284,1305136,120145171,376473115,19053046,98931594,175254952]⟩,⟨[fr39,fr17,fr2,fr34,fr4,fr55,fr48,fr6,fr7,fr23,fr43,fr53,fr56,fr51,fr65,fr26,fr27,fr45],[2,(-36774794),225020099,286707935,9451626908,867803684,884755036,34003886,40,43779284,1305136,187594854,255863877,3762850,5330195,19053046,274186546,269052379]⟩,⟨[fr39,fr17,fr1,fr2,fr40,fr4,fr48,fr49,fr6,fr7,fr23,fr43,fr66,fr56,fr51,fr65,fr26,fr27,fr57],[2,(-30604843),1180669801,181206361,622576812,9451626908,16951352,175254952,34003886,40,43779284,1305136,69971920,299677615,316628967,27237064,19053046,98931594,175254952]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr4,fr55,fr48,fr50,fr7,fr23,fr43,fr67,fr56,fr68,fr33,fr27,fr45],[2,(-54626411),454486030,339582319,405033005,9451626908,1326052564,1343003916,34003886,40,43779284,1305136,458248880,141301657,51950915,19053046,274186546,158253009]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr4,fr55,fr48,fr49,fr6,fr7,fr23,fr43,fr53,fr67,fr56,fr51,fr33,fr57],[2,(-184991919),849406641,235680489,38976336,9451626908,910445244,927396596,274186546,34003886,40,43779284,1305136,197863188,316828106,245203487,262154839,19053046,274186546]⟩,⟨[fr39,fr17,fr2,fr78,fr3,fr4,fr55,fr35,fr50,fr7,fr70,fr86,fr87,fr83,fr84,fr27,fr47,fr88],[2,(-54),235680489,5595462,245203487,9451626908,523787848,540739200,34003886,40,1832612,43779284,1305136,19053046,316506018,274186546,920066148,282347211]⟩,⟨[fr39,fr17,fr2,fr34,fr3,fr4,fr35,fr50,fr7,fr70,fr86,fr87,fr83,fr84,fr27,fr47,fr95,fr96],[6,(-162),707041467,1047575696,735610461,28354880724,50854056,102011658,120,529285684,131337852,3915408,57159138,949518054,822559638,665047052,724321911,540574234]⟩,⟨[fr39,fr17,fr2,fr34,fr78,fr3,fr4,fr35,fr50,fr7,fr70,fr86,fr87,fr83,fr84,fr27,fr47,fr97],[2,(-54),235680489,188231474,341151836,245203487,9451626908,16951352,34003886,40,95948349,43779284,1305136,19053046,316506018,274186546,543603200,241440637]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr3,fr4,fr35,fr49,fr50,fr7,fr70,fr71,fr86,fr87,fr83,fr84,fr52,fr98],[2,(-54),789813729,235680489,529383310,245203487,9451626908,16951352,274186546,34003886,40,95948349,271801600,43779284,1305136,19053046,316506018,274186546,617723328]⟩,⟨[fr39,fr17,fr1,fr34,fr3,fr4,fr35,fr49,fr6,fr7,fr53,fr100,fr101,fr102,fr103,fr33,fr104,fr12,fr105],[6,(-186121568),1526850042,1002255490,715578954,28354880724,50854056,822559638,102011658,120,875946632,(-519022266),352042467,222357953,363536487,57159138,171752490,131337852,3915408]⟩,⟨[fr39,fr17,fr1,fr89,fr34,fr3,fr4,fr48,fr49,fr6,fr7,fr23,fr53,fr100,fr102,fr103,fr33,fr106,fr58],[4,(-437374713),556985748,473627794,520182684,455863446,18903253816,33902704,548373092,68007772,80,87558568,1209817696,(-789977772),82720490,489766150,38106092,227611311,2610272]⟩,⟨[fr39,fr17,fr1,fr89,fr34,fr3,fr4,fr48,fr49,fr6,fr7,fr43,fr53,fr100,fr102,fr103,fr63,fr30,fr12],[4,(-406419702),556985748,473627794,520182684,455863446,18903253816,33902704,548373092,68007772,80,2610272,1209817696,(-789977772),82720490,489766150,38106092,227611311,87558568]⟩,⟨[fr39,fr17,fr1,fr89,fr34,fr3,fr4,fr48,fr49,fr6,fr7,fr23,fr43,fr53,fr100,fr102,fr103,fr107,fr108],[4,(-205568099),556985748,473627794,520182684,455863446,18903253816,33902704,548373092,68007772,80,87558568,2610272,1209817696,(-789977772),82720490,489766150,38106092,227611311]⟩,⟨[fr39,fr17,fr1,fr34,fr3,fr4,fr48,fr49,fr6,fr7,fr53,fr100,fr101,fr102,fr103,fr109,fr110,fr12,fr105],[24,(-147407836),6183681252,4068351692,2735180676,113419522896,203416224,3290238552,408046632,480,3469883824,(-1898099868),1420883382,969950734,1517713518,228636552,655226175,525351408,15661632]⟩,⟨[fr39,fr17,fr89,fr18,fr34,fr3,fr4,fr111,fr49,fr6,fr7,fr23,fr53,fr100,fr103,fr112,fr113,fr58,fr114],[4,(-267750681),927672116,668303088,705844600,352922020,18886302464,16951352,548373092,68007772,80,87558568,1932244424,(-1316632116),768259024,38106092,315387035,2610272,381434300]⟩,⟨[fr39,fr17,fr1,fr89,fr18,fr4,fr111,fr49,fr6,fr7,fr23,fr53,fr100,fr103,fr112,fr113,fr58,fr115,fr116],[8,82113153,1120,2208265692,630761016,37772604928,33902704,37979564,136015544,160,175117136,2805721108,(-2103880362),2065900798,76212184,542543425,5220544,119437850,1058766620]⟩,⟨[fr39,fr17,fr1,fr89,fr18,fr34,fr3,fr4,fr111,fr49,fr6,fr7,fr23,fr53,fr100,fr112,fr113,fr58,fr117],[4,(-746671),997119604,83126232,363155648,1092669324,1044894184,18886302464,16951352,1087771536,68007772,80,87558568,1474523264,(-1087771536),38106092,277243605,2610272,539398444]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr3,fr4,fr48,fr49,fr6,fr7,fr23,fr53,fr100,fr101,fr112,fr113,fr58,fr126],[4,527882897,1399577352,136940696,354741704,824827256,18903253816,33902704,548373092,68007772,80,87558568,395726376,(-548373092),120802340,38106092,167210141,2610272,737927620]⟩,⟨[fr39,fr17,fr2,fr127,fr34,fr4,fr128,fr49,fr6,fr7,fr43,fr100,fr101,fr129,fr102,fr26,fr130,fr12,fr114],[12,(-3940728030),2885303856,1690347584,6863543640,56709761448,33902704,1645119276,204023316,240,7830816,1800607488,2853840140,297257084,1723325684,114318276,(-735610461),262675704,5903375520]⟩,⟨[fr39,fr17,fr1,fr2,fr4,fr111,fr49,fr50,fr7,fr43,fr100,fr102,fr84,fr26,fr130,fr12,fr47,fr115,fr131],[20,879122766,3454766232,4808839760,94431512320,84756760,2160849708,340038860,400,13051360,10234555080,4131801596,7106963956,190530460,(-1226017435),437792840,19082105440,1331545024,581015752]⟩]
private theorem frk10:FQ.allOk 18 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr39,fr17,fr1,fr2,fr34,fr4,fr111,fr49,fr50,fr7,fr43,fr129,fr102,fr84,fr26,fr130,fr12,fr47,fr132],[60,(-25721750),5296614636,14426519280,258496036,283294536960,254270280,11550233184,1020116580,1200,39154080,6140733048,3850077728,18657801820,571591380,(-3678052305),1313378520,57246316320,3324636804]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr4,fr111,fr49,fr50,fr7,fr43,fr100,fr101,fr84,fr26,fr130,fr12,fr133,fr52],[12,(-5144350),4285631692,2885303856,3278007972,56658907392,50854056,1645119276,204023316,240,7830816,916262128,5224470920,3731560364,114318276,(-735610461),262675704,(-9448620416),2561381404]⟩,⟨[fr39,fr17,fr1,fr2,fr127,fr34,fr4,fr128,fr49,fr50,fr7,fr23,fr43,fr100,fr102,fr84,fr31,fr134,fr47],[12,(-20806003),1673396232,2885303856,16951352,665772512,56709761448,33902704,1645119276,204023316,240,262675704,7830816,6140733048,2612235460,3731560364,114318276,(-735610461),11415360560]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr4,fr111,fr49,fr50,fr7,fr23,fr43,fr100,fr101,fr84,fr31,fr134,fr133,fr52],[12,(-20806003),4285631692,2885303856,3278007972,56658907392,50854056,1645119276,204023316,240,262675704,7830816,916262128,5224470920,3731560364,114318276,(-735610461),(-9448620416),2561381404]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr4,fr55,fr48,fr49,fr50,fr7,fr23,fr43,fr100,fr101,fr129,fr84,fr33,fr135],[12,(-299143360),1724250288,2885303856,716626568,56709761448,5817959896,5919668008,1645119276,204023316,240,262675704,7830816,(-1645119276),1382398814,1280690702,3731560364,114318276,735610461]⟩,⟨[fr39,fr17,fr1,fr34,fr3,fr4,fr48,fr49,fr7,fr23,fr43,fr100,fr101,fr102,fr103,fr136,fr137,fr109,fr138],[24,(-616241009),6183681252,4068351692,2735180676,113419522896,203416224,3290238552,480,525351408,15661632,(-1898099868),1420883382,969950734,1517713518,(-3877930456),(-408046632),228636552,655226175]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr3,fr4,fr111,fr49,fr7,fr43,fr101,fr102,fr103,fr136,fr137,fr109,fr139,fr12],[12,(-80770294),3104554140,987190476,2384428528,1380303852,56658907392,50854056,1645119276,240,7830816,1223107200,634674680,258904764,(-639662612),(-204023316),114318276,83993847,262675704]⟩,⟨[fr39,fr17,fr2,fr127,fr34,fr4,fr128,fr49,fr7,fr23,fr43,fr101,fr129,fr102,fr103,fr137,fr109,fr140,fr141],[264,(-162861924555),62935819596,37187646848,140398338468,1247614751856,745859488,36192624072,5280,5778865488,172277952,62514050462,14354155748,24798854342,270432618,(-4488512952),2515002072,16048213833,122059761540]⟩,⟨[fr39,fr17,fr1,fr2,fr4,fr111,fr49,fr7,fr23,fr43,fr100,fr101,fr102,fr136,fr137,fr109,fr140,fr116,fr142],[12,(-7302179),3104554140,2885303856,56658907392,50854056,264815424,240,262675704,7830816,3278417232,2862315816,1181077552,3731560364,(-204023316),114318276,735610461,1380303852,2096930420]⟩,⟨[fr39,fr17,fr1,fr2,fr4,fr111,fr7,fr23,fr43,fr100,fr102,fr136,fr137,fr109,fr140,fr47,fr143,fr116,fr144],[4,1505097791,1123123188,961767952,18886302464,16951352,80,87558568,2610272,2046911016,682303672,1997619380,(-68007772),38106092,245203487,3816421088,1130648888,548373092,720283236]⟩,⟨[fr39,fr17,fr2,fr34,fr4,fr111,fr49,fr7,fr23,fr43,fr129,fr102,fr136,fr137,fr109,fr140,fr47,fr117,fr145],[20,(-4720272197),4808839760,3028729032,94431512320,84756760,5615615940,400,437792840,13051360,2046911016,1871871980,3865216324,(-340038860),190530460,1226017435,19082105440,2873750480,3531076424]⟩,⟨[fr39,fr17,fr1,fr2,fr4,fr111,fr49,fr7,fr23,fr43,fr100,fr129,fr102,fr136,fr137,fr109,fr140,fr47,fr146],[4,236441463,574750096,961767952,18886302464,16951352,548373092,80,87558568,2610272,1320641326,145253938,623004806,1363291216,(-68007772),38106092,245203487,3816421088,179156642]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr4,fr111,fr49,fr7,fr23,fr43,fr100,fr101,fr136,fr137,fr109,fr140,fr133,fr52],[12,(-7302179),4285631692,2885303856,3278007972,56658907392,50854056,1645119276,240,262675704,7830816,916262128,5224470920,3731560364,(-204023316),114318276,735610461,(-9448620416),2561381404]⟩,⟨[fr39,fr17,fr1,fr34,fr3,fr4,fr48,fr49,fr7,fr23,fr43,fr100,fr101,fr102,fr103,fr147,fr148,fr109,fr149],[24,(-154767783),6183681252,4068351692,2735180676,113419522896,203416224,3290238552,480,525351408,15661632,(-1898099868),1420883382,969950734,1517713518,(-3741914912),136015544,228636552,655226175]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr4,fr111,fr49,fr50,fr7,fr100,fr102,fr103,fr147,fr109,fr150,fr12,fr105,fr47],[4,(-6759108),574750096,893962544,216273720,18886302464,16951352,548373092,68007772,80,1945202904,842492900,33902704,1153446244,38106092,(-228252135),87558568,2610272,3680810272]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr4,fr111,fr49,fr7,fr100,fr101,fr103,fr147,fr148,fr109,fr12,fr105,fr52,fr151],[6,(-10138662),3278953515,1352772162,1594064103,28329453696,25427028,822559638,120,(-522682884),1386218025,44939883,(-61843828),34003886,57159138,131337852,3915408,344816637,690670578]⟩,⟨[fr39,fr17,fr1,fr2,fr40,fr34,fr4,fr48,fr49,fr50,fr7,fr23,fr43,fr100,fr101,fr129,fr147,fr109,fr152],[12,(-485381265),7542210184,2885303856,5817959896,716626568,56709761448,101708112,1645119276,204023316,240,262675704,7830816,(-1645119276),1382398814,1280690702,3731560364,114318276,735610461]⟩,⟨[fr39,fr17,fr1,fr2,fr34,fr3,fr4,fr48,fr49,fr50,fr7,fr23,fr43,fr101,fr129,fr102,fr103,fr153,fr109],[10,(-110968050),2546416987,1061926757,1998927344,1109541747,47258134540,84756760,1370932730,10273240,200,218896420,6525680,1138056555,60233736,495802806,116475688,159746190,95265230]⟩,⟨[fr194,fr17,fr1,fr2,fr40,fr127,fr34,fr3,fr4,fr48,fr6,fr7,fr165,fr70,fr195,fr196,fr197,fr75,fr198],[20,(-642762707),1260189704,1141707200,979683608,1224652324,3805637340,838313440,100000048000,1158805740,8923320,6400,1325204908,452185468,114070280,3384720,188708081,74578880,306163081]⟩,⟨[fr194,fr17,fr1,fr2,fr127,fr34,fr3,fr4,fr48,fr6,fr7,fr165,fr70,fr71,fr196,fr204,fr81,fr80,fr198],[6,(-106624308),231104370,342512160,220443156,1141691202,251494032,30000014400,347641722,2676996,1920,103656390,86671460,244920902,1015416,54095373,34221084,22373664,55110789]⟩,⟨[fr194,fr17,fr1,fr2,fr127,fr34,fr3,fr4,fr48,fr35,fr177,fr7,fr70,fr71,fr195,fr206,fr83,fr207,fr198],[3,(-52348029),129478655,171256080,68442168,542992661,125747016,15000007200,145967921,27852940,1338498,960,29409260,164239861,17110542,507708,11186832,30392127,17110542]⟩,⟨[fr194,fr17,fr1,fr2,fr127,fr34,fr3,fr4,fr55,fr48,fr6,fr7,fr23,fr43,fr165,fr70,fr71,fr214,fr198],[3,(-48182553),91531779,171256080,134241984,570845601,125747016,15000007200,48040812,221861673,1338498,960,17110542,507708,99869007,51342532,82426441,11186832,33560496]⟩,⟨[fr235,fr17,fr2,fr4,fr111,fr236,fr7,fr23,fr43,fr100,fr102,fr136,fr137,fr109,fr140,fr47,fr143,fr116,fr97],[2,431661136,198002064,9942064513,57940287,105873008,640,11407028,338472,264684440,52937144,429137946,(-892332),7457888,41915672,730048498,327626590,105873008,172557506]⟩,⟨[fr235,fr17,fr1,fr2,fr34,fr4,fr111,fr49,fr7,fr23,fr43,fr100,fr102,fr136,fr137,fr109,fr140,fr47,fr117],[6,(-15522952),26232633,594006192,819066475,29826193539,173820861,173820861,1920,34221084,1015416,794053320,322624727,632160658,(-2676996),22373664,125747016,2190145494,173820861]⟩]
private theorem frk11:FQ.allOk 18 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr69,fr17,fr1,fr2,fr34,fr3,fr4,fr55,fr35,fr49,fr6,fr7,fr53,fr70,fr71,fr72,fr73,fr74,fr75,fr76],[12,(-196477113),1032542406,1414082934,1115079168,1471220922,56709761448,2061220692,2162928804,1645119276,204023316,240,1187179128,1124063186,534063416,262675704,7830816,140773299,114318276,411279819]⟩,⟨[fr69,fr17,fr2,fr40,fr34,fr3,fr4,fr55,fr48,fr6,fr7,fr53,fr70,fr72,fr73,fr74,fr75,fr27,fr77],[2,(-90074512),235680489,99711199,546334662,245203487,9451626908,426940649,443892001,34003886,40,365696472,95948349,43779284,1305136,133967174,19053046,274186546,179051594]⟩,⟨[fr69,fr17,fr1,fr2,fr34,fr78,fr3,fr4,fr35,fr49,fr6,fr7,fr53,fr70,fr71,fr72,fr73,fr79,fr80,fr76],[12,(-855931746),3093763098,1414082934,1115079168,2061220692,1471220922,56709761448,101708112,1645119276,204023316,240,1187179128,1124063186,534063416,262675704,7830816,140773299,114318276,411279819]⟩,⟨[fr69,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr6,fr7,fr53,fr70,fr73,fr79,fr81,fr80,fr27,fr77],[2,(-133257944),426940649,235680489,526651848,546334662,245203487,9451626908,16951352,34003886,40,365696472,95948349,1305136,177746458,43779284,19053046,274186546,179051594]⟩,⟨[fr69,fr17,fr1,fr2,fr34,fr78,fr3,fr4,fr35,fr49,fr50,fr7,fr70,fr71,fr82,fr72,fr83,fr84,fr27,fr76],[6,(-378352086),1249673319,707041467,854747814,733402116,735610461,28354880724,50854056,525351408,102011658,120,462962183,465170528,3915408,131337852,57159138,(-101184762),297208230,131337852]⟩,⟨[fr69,fr17,fr1,fr2,fr40,fr34,fr3,fr4,fr48,fr6,fr7,fr53,fr70,fr72,fr73,fr85,fr83,fr27,fr77],[2,(-88882808),426940649,235680489,526651848,546334662,245203487,9451626908,16951352,34003886,40,365696472,95948349,43779284,1305136,133967174,19053046,274186546,179051594]⟩,⟨[fr69,fr17,fr1,fr2,fr34,fr3,fr4,fr55,fr35,fr49,fr6,fr7,fr53,fr70,fr71,fr12,fr82,fr99,fr27,fr76],[2,(-48298926),172090401,235680489,231396522,245203487,9451626908,297986788,314938140,228636552,34003886,40,106763200,172160533,119377232,43779284,1305136,19053046,45549994,57159138]⟩,⟨[fr69,fr17,fr1,fr2,fr34,fr3,fr4,fr55,fr48,fr50,fr7,fr70,fr71,fr82,fr72,fr59,fr99,fr27,fr77],[2,(-38247896),56515145,235680489,546334662,245203487,9451626908,214199160,231150512,34003886,40,95948349,156226344,1305136,43779284,87247670,19053046,274186546,100938422]⟩]
private theorem frk12:FQ.allOk 19 frc12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 0 ζ h.q.hi K h.so A yn D M ezr erz kz kwz l x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 0 ζ lev K h.q.hv.1 h.q.hr F A ur yn D M I J erz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 1 ζ lev K h.q.hr F h.so A ur D M I J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 2 ζ lev K h.q.hr F h.so A ur D M I J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 3 ζ lev K h.q.he.2 h.so A ue D M I J ez kz kwz t y B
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 0 ζ lev N I h.q.hK D R A uk M Q J K y B s0 s1 s2
     ·have s26:1≤e:=by have:=F;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 1 ζ lev F N I h.q.hK R A uv ya cm Q J K her y B s0 s21
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 2 ζ lev N I h.q.hK D R A uk M Q J K hg y B s0 s2
     ·have s26:1≤e:=by have:=F;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 3 ζ lev F N I R A uv ya cm Q J K her y B s0 s1 s21
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 4 ζ lev F N D R A un uv ya cm Q J K ef her y B s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 5 ζ lev F N I D R A uv M Q J hg t y x B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 6 ζ lev F N I R A uv ya M Q J ef her t y x B s0
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 7 ζ lev F N I D R A uv M Q J K t y x B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 8 ζ lev F N I R A uv ya M Q J K ef her t y B s0
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 9 ζ lev F N I D R A uv M Q K hg z2 y2 l B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 10 ζ lev F N I R A uv ya cm Q K ef her z2 y2 l B s0
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 11 ζ lev N D R A un uv M Q J K hg her z3 y B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 12 ζ lev F N I D R A uv ya M Q J K ef her y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 13 ζ lev N D A un uv M Q J K hg ef her j y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 14 ζ lev F N I A uv ya M Q J K ie ef her j y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 15 ζ lev F N D A un uv cm Q J K hw ef t y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 16 ζ lev F N D A un uv ya M Q J K hg hw ef her y s0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 0 ζ lev F I D J A un ue ya N K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 1 ζ lev I Q D J A un uv N K hg hs lmu xmu t y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 2 ζ lev F I D re J A ue ya N K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 3 ζ lev F I Q D J A uv N K hg hs xmu t l y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 4 ζ lev F I D re J A ue ya cm K hs rv hX lmu y g B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 5 ζ lev F I Q D J A uv N K hg hs lmu xmu t y B s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 17 ζ lev I re J A un ue cm K hs l x y g B s0 s1
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 1 h.q.hv.1 D hs s1 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 18 ζ lev I D J A ue cm K hs l x y g B s0 s1 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 19 ζ lev I D re J A ue cm K hs l x y g B s0 s2
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 20 ζ lev F I D J A ue ya cm K hs rv l x y g s01 s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 6 ζ lev F I D J A un ue ya N K hg hs rv hL hX y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 7 ζ lev F I D J A un uv cm K hs rv hX lmu g y B s0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 21 ζ lev D B N A ue ya M J hg high.eq high.w2 lm la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 22 ζ lev D S B N A uv ya M J F hg high.eq lm la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 23 ζ lev D S B N A uv ya M J I hg high.eq lm la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 24 ζ lev D S B N A uv ya M J F I hg high.eq lm la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 25 ζ lev D B N A uv ya M J hg high.eq high.w2 lm la y t l x
   ·rcases splitGap53 R (by decide) (11) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 R (by decide) (10) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 26 ζ lev S U B N A ut ya M J F hg high.eq la y t x s2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 27 ζ lev D S U A ut ya M J F hg high.eq la y t x s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 28 ζ lev D S U B N A ut ya M J F hg high.eq y t x s3
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 0 lev B hg high.eq t s0 s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 29 ζ lev D K B N A uv ya M J F hg high.eq high.w2 y t x s0
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 R (by decide) (10) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 30 ζ lev K h.q.ha B A av ya M J I high.eq high.w2 high.w5 lm y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 31 ζ lev D K A ut ya cm J I high.eq lm g y t l s0 s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 0 ζ lev D K B A ut ya cm J I high.w5 lm g y t l s0 s2
    ·have s06:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 1 ζ lev D K B A ut ya cm J I high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 2 ζ lev D K h.q.ha B A av ya cm J F I high.eq lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 3 ζ lev D K B A ut ya cm J F I high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 4 ζ lev D K B A un uv ya cm J F I high.eq high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 5 ζ lev D B N A uv ya J F I high.eq high.w2 lm la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 6 ζ lev D K B N A ut ya J I high.w2 lm la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 R (by decide) (20) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 7 ζ lev K h.q.ha B A av ya J F I high.w2 high.w5 lm la cg y s0 s2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 8 ζ lev D K A ut ya J F I high.eq high.w2 lm g cg y s0 s3 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 9 ζ lev D K A ut J F I high.eq lm g cg y s0 s1 s2 s3 s4
      ·rcases splitGap53 R (by decide) (21) with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 10 ζ lev K B A ut ya J F I high.w5 lm g cg y s0 s1 s3 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 11 ζ lev D K A ut ya J F I high.eq high.w5 lm g cg y s0 s1 s4
    ·have s16:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 12 ζ lev D K B A ut ya J F I high.eq high.w2 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 13 ζ lev D B N A uv ya J F I high.eq high.w2 lm la g cg y s0
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 14 ζ lev D K B A ut ya cm J high.eq lm la g y s0 s02 s03 s1
    ·have s16:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 15 ζ lev D K B A ut ya J high.eq high.w2 la g cg y s02 s03 s11 s13
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 16 ζ lev D K h.q.hv.2 B A uv ya cm J F I high.eq high.w2 high.w5 g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 17 ζ lev D K B N A uv ya cm J F I high.w2 high.w5 lm la cg y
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 0 ζ B J A un ue D K ezr erz kwz t l x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 4 ζ lev B J A un ue yn D K F I ezr erz t y h.oddLimit
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 0 ζ lev B J A un ue D K F I ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 1 ζ lev B J A un ue D K F I ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 2 ζ lev B J h.q.he.2 A uv D K F I ez kz kwz t y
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 1 ζ lev J M h.q.hK B A un uv R I D Q hg y s0 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 2 ζ lev F J M B K A uv R I D Q hg y s0 s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 5 ζ lev F J N B K A un uv ue R I D Q hg y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 3 ζ lev F J M B K A uv cm I D ef her y x s0
    ·rcases splitGap53 h.q.hp (by decide) (17) with s1|s1
     ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
      ·rcases splitGap53 h.q.hp (by decide) (16) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 6 ζ lev J N B K A av R I D hg t y x s0 s2 s3
       ·rcases h.bucket hg with s4|⟨s4,s41⟩|⟨s4,s41⟩|⟨s4,s41⟩
        ·rcases step53 i 0 with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk4 0 lev h.b0 h.q.hv.1 N B K hg t s0 s1 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 7 ζ lev J N B K A av cm I D t y x s0 s2 s3 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 8 ζ lev F J N B A uv I D ef y x s0 s2 s3 s4 s41
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 9 ζ lev F J N B A uv I D ef t y x s0 s2 s4 s41
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 10 ζ lev F J N B A uv I D ef t y x s0 s2 s4 s41
      ·have s26:1≤e:=by have:=F;omega
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 11 ζ lev F J B K A uv R I D hg t y x s0 s1 s21
     ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
      ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 12 ζ lev F J N B K A av cm I D t y x s0 s1 s3
       ·have s36:1≤e:=by have:=F;omega
        rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
        ·rcases step53 w (28) with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 13 ζ lev F J B A un uv cm I D t y x s0 s1 s31 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 4 ζ lev J B K A ut uv cm I D t y x s2 s33 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ya s31 s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 14 ζ lev F J N B K A un uv I D t y x s0 s2 s21
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 15 ζ lev F J M N B A uv I D ef y x s0 s1 s2 s21
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 16 ζ lev F J M N B A uv I D ef y x s0 s1 s2 s21
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 5 ζ lev F J B K A un uv cm I D Q gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 6 ζ lev F J M B K A uv cm I D Q ef her y2 s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 17 ζ lev F J M N B K A uv cm I Q ef her y2 l s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 7 ζ lev F J B K A un uv cm I D Q gr her z3 y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 8 ζ lev F J B K A un uv cm I D Q ef gr her y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 9 ζ lev F J M B A uv cm I D Q ef gr her t y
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 18 ζ lev D F K Q B I A uv N J hg hs lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 18 ζ lev F B I A un uv N J hg hs rv lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 19 ζ lev D F Q B I A uv N J hg hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 19 ζ lev D F K B I A uv N J hg hs xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 20 ζ lev D F Q B I A uv ue cm J hs rv lmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 20 ζ lev D F K B I A uv N J hg hs lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 10 ζ lev F re I A un ue cm J hk l x y g s0 s1
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 1 h.q.hv.1 B hs s1 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 11 ζ lev D F B I A ue cm J hs l x y g s0 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 12 ζ lev F B re I A ut cm J hs l x y g s0 s2
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 B s07 s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 13 ζ lev D F K I A uv cm J hk l x y g s1 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 14 ζ lev F K B I A ut cm J hs l x y g s03 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 21 ζ lev D F Q B I A un uv N J h.q.hL h.q.hX hg hs rv y s0
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 21 ζ lev D F B I A uv cm J hs rv lmu xmu g y s0 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 22 ζ lev D F B I A uv ue N J hs rv hX g y s0 s1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 23 ζ lev S B N A uv Q J hg high.eq hw high.w2 la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 24 ζ lev S K B N A uv Q J F hg high.eq hw la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 25 ζ lev S K B N A uv Q J I hg high.eq hw la y t l
   ·rcases splitGap53 U (by decide) (14) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 26 ζ lev D S B A ut Q J F I hg high.eq la y t s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 1 lev B hg high.eq t s0 s11 s13
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 27 ζ lev D M B N A uv Q J F I high.eq la y t s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 28 ζ lev D M K A uv cm J F I high.eq la g y t s0 s11
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 29 ζ lev D S B N A un uv Q J hg high.eq la y t l x
   ·rcases splitGap53 U (by decide) (11) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 30 ζ lev D S B N A ut Q J F hg high.eq la y t x s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk3 0 lev B hg high.eq t s0 s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 15 ζ lev D M K B N A uv cm J F g y t x s0
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 31 ζ lev M h.q.ha B A av cm J I high.eq high.w5 lm g y t l s0
    ·have s06:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 0 ζ lev D M B A ut cm J I high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 1 ζ lev M h.q.ha B A av cm J F I high.eq high.w5 lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 2 ζ lev D M B A ut cm J F I high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 16 ζ lev D M B A un uv cm J F I high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 3 ζ lev D S K B N A uv J F I high.eq la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 4 ζ lev D S K B N A uv J I high.eq la g cg y s0 s02
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 U (by decide) (20) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 5 ζ lev M h.q.ha B A ut J F I high.w2 high.w5 lm la cg y s0 s2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 17 ζ lev D M A ut J F I high.w2 high.w5 g cg y s0 s1 s4
       ·rcases step53 i 0 with s5|s5
        ·rcases step53 a (0) with s6|s6
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 6 ζ lev D M A ut J F I high.eq g cg y s0 s1 s2 s4 s6
         ·rcases splitGap53 U (by decide) (21) with s7|s7
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk2 0 lev B lm g s5 s6 s7
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 18 ζ lev D M B A ut J F I high.w5 g cg y s0 s1 s7
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 22 ζ lev M A ut ay J F I high.eq lm g cg y s0 s1 s2 s3 s5
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 23 ζ lev D M B A ut ya J F I high.eq lm g cg y s0 s1 s3
    ·have s16:1≤e:=by have:=D;omega
     rcases splitGap53 U (by decide) (21) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 19 ζ lev D M B A ut J F I high.w2 g cg y s0 s1 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 7 ζ lev D M K A uv J F I high.eq high.w2 g cg y s0 s11 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 8 ζ lev D K B N A uv J F I high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 9 ζ lev D M B N A uv J high.eq high.w2 lm la g cg y s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 10 ζ lev D M B N A ut cm J F I high.eq high.w2 la g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 11 ζ lev D M B N A uv J F I high.eq high.w2 lm la g cg y
