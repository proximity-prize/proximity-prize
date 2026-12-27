import ProximityPrize.SubmissionBinaryLower.LocalPay71ScoreCaseP32x60x824
import ProximityPrize.SubmissionBinaryLower.BranchP32variationi0b268
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofG25663x97y0r12
import ProximityPrize.SubmissionBinaryLower.LocalPay71ScoreCaseP32x60x828p2r0
import ProximityPrize.SubmissionBinaryLower.JoinRanges70
import ProximityPrize.SubmissionBinaryLower.BranchF32Cert0x66
import ProximityPrize.SubmissionBinaryLower.StableP3263
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 208886676 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 100737469 (.v 3))) (.mul 106944434 (.sub (.v 4) (.v 5)))) (.mul (-97864184) (.v 6))) (.mul (-64681041) (.sub (.v 7) (.v 5)))) (.mul 6327776 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 13765039 (.v 10))) (.mul 3525289 (.v 11))) (.mul 1745602 (.v 12))) (.mul 5476782 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr3:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr11:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr14:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr15:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr16:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr17:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr18:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr20:FQ.R:=.eq (.v 14) (.k 32)
private noncomputable def fr21:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr22:FQ.R:=.le (.sub (.k 0) (.v 14)) (.v 8)
private noncomputable def fr23:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def fr24:FQ.R:=.le (.mul 0 (.v 14)) (.v 13)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr26:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr27:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def fr28:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def fr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr30:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fr31:FQ.R:=.le (.mul 2 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr32:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fr33:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr34:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fr35:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fr36:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def fr37:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr38:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 14))
private noncomputable def fr39:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr40:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr42:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr43:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr44:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 208886676 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 100737469 (.v 3))) (.mul 106944434 (.sub (.v 4) (.v 5)))) (.mul (-97864184) (.v 6))) (.mul (-64681041) (.sub (.v 7) (.v 5)))) (.mul 6327776 (.v 8))) (.mul 44851929 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-52198629) (.v 15))) (.mul 13765039 (.v 10))) (.mul 3525289 (.v 11))) (.mul 1745602 (.v 12))) (.mul 5476782 (.v 13))) (.k 0)
private noncomputable def fr45:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr46:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fr47:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fr48:FQ.R:=.le (.sub (.v 16) (.v 17)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr49:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr50:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr51:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 8)
private noncomputable def fr52:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr54:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr55:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr56:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr57:FQ.R:=.le (.v 14) (.v 15)
private noncomputable def fr58:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr59:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr60:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr61:FQ.R:=.le (.mul 3 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr62:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr63:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr64:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 11)
private noncomputable def fr65:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr66:FQ.R:=.le (.v 17) (.v 14)
private noncomputable def fr67:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def fr68:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr69:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 11)
private noncomputable def fr70:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr71:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def fr72:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr73:FQ.R:=.le (.v 17) (.mul 2 (.v 14))
private noncomputable def fr74:FQ.R:=.le (.mul 2 (.v 14)) (.v 11)
private noncomputable def fr75:FQ.R:=.le (.mul 1 (.v 14)) (.v 13)
private noncomputable def fr76:FQ.R:=.le (.v 16) (.mul 2 (.v 14))
private noncomputable def fr77:FQ.R:=.le (.v 14) (.v 12)
private noncomputable def fr78:FQ.R:=.le (.mul 6 (.v 14)) (.v 13)
private noncomputable def fr79:FQ.R:=.eq (.v 15) (.v 14)
private noncomputable def fr80:FQ.R:=.le (.v 16) (.mul 3 (.v 14))
private noncomputable def fr81:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr82:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr83:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr84:FQ.R:=.le (.mul 3 (.v 14)) (.v 12)
private noncomputable def fr85:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr86:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr87:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr88:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr89:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr90:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 17))) (.v 13)
private noncomputable def fr91:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr92:FQ.R:=.le (.mul 2 (.v 14)) (.v 15)
private noncomputable def fr93:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr94:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr95:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 16)) (.v 4))
private noncomputable def fr96:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr97:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr98:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr99:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 14))
private noncomputable def fr100:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 14))
private noncomputable def fr101:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 14))
private noncomputable def fr102:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 14))
private noncomputable def fr103:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 14))
private noncomputable def fr104:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr105:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr106:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def fr107:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr108:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def fr109:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 1))
private noncomputable def fr110:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def fr111:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def fr112:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr113:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr114:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr115:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr116:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr117:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr118:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 14))
private noncomputable def fr119:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr120:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr121:FQ.R:=.le (.mul 8 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr122:FQ.R:=.eq (.v 15) (.mul 2 (.v 14))
private noncomputable def fr123:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr124:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 14))
private noncomputable def fr125:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 14))
private noncomputable def fr126:FQ.R:=.le (.mul 11 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr127:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr128:FQ.R:=.eq (.v 15) (.mul 3 (.v 14))
private noncomputable def fr129:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr130:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 14))
private noncomputable def fr131:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 14))
private noncomputable def fr132:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 31))
private noncomputable def fr133:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr134:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 32))
private noncomputable def fr135:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr136:FQ.R:=.le (.mul 17 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr137:FQ.R:=.le (.mul 4 (.v 14)) (.v 8)
private noncomputable def fr138:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1520269646 (.sub (.v 0) (.v 1))) (.mul 1086464867 (.v 1))) (.mul (-1276942795) (.v 2))) (.mul 439809118 (.v 3))) (.mul 623376032 (.sub (.v 4) (.v 5)))) (.mul (-278787106) (.v 6))) (.mul (-393115467) (.sub (.v 7) (.v 5)))) (.mul (-115130273) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 62319272 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 22407424 (.v 10))) (.mul 6025724 (.v 11))) (.mul 25981638 (.v 12))) (.mul 17321092 (.v 13))) (.k 0)
private noncomputable def fr139:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr140:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr141:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr142:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr143:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1520269646 (.sub (.v 0) (.v 1))) (.mul 1086464867 (.v 1))) (.mul (-1276942795) (.v 2))) (.mul 439809118 (.v 3))) (.mul 623376032 (.sub (.v 4) (.v 5)))) (.mul (-278787106) (.v 6))) (.mul (-393115467) (.sub (.v 7) (.v 5)))) (.mul (-115130273) (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 62319272 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 22407424 (.v 10))) (.mul 6025724 (.v 11))) (.mul 25981638 (.v 12))) (.mul 17321092 (.v 13))) (.k 0)
private noncomputable def fr144:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr145:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr147:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr148:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr149:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr150:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr151:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 14) (-3))
private noncomputable def fr152:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr153:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr154:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1520269646 (.sub (.v 0) (.v 1))) (.mul 1086464867 (.v 1))) (.mul (-1276942795) (.v 2))) (.mul 439809118 (.v 3))) (.mul 623376032 (.sub (.v 4) (.v 5)))) (.mul (-278787106) (.v 6))) (.mul (-393115467) (.sub (.v 7) (.v 5)))) (.mul (-115130273) (.sub (.add (.sub (.v 16) (.v 17)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 62319272 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-205974338) (.v 15))) (.mul 22407424 (.v 10))) (.mul 6025724 (.v 11))) (.mul 25981638 (.v 12))) (.mul 17321092 (.v 13))) (.k 0)
private noncomputable def fr155:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr156:FQ.R:=.le (.sub (.v 18) (.v 14)) (.v 11)
private noncomputable def fr157:FQ.R:=.le (.sub (.v 18) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr158:FQ.R:=.le (.v 18) (.v 14)
private noncomputable def fr159:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr160:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr161:FQ.R:=.le (.v 18) (.mul 2 (.v 14))
private noncomputable def fr162:FQ.R:=.le (.v 18) (.mul 3 (.v 14))
private noncomputable def fr163:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr164:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr165:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 18))) (.v 13)
private noncomputable def fr166:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr167:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr168:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr169:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 (.sub (.v 0) (.v 1))) (.mul 119959276 (.v 1))) (.mul (-302609309) (.v 2))) (.mul 71572176 (.v 3))) (.mul 79732529 (.sub (.v 4) (.v 5)))) (.mul (-151304665) (.v 6))) (.mul (-42853124) (.sub (.v 7) (.v 5)))) (.mul 1588771 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 1948290 (.v 10))) (.mul 3364455 (.v 11))) (.mul 1363816 (.v 12))) (.mul 3933651 (.v 13))) (.k 0)
private noncomputable def fr170:FQ.R:=.le (.mulr (.v 14) (-2)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr171:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr172:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 (.sub (.v 0) (.v 1))) (.mul 119959276 (.v 1))) (.mul (-302609309) (.v 2))) (.mul 71572176 (.v 3))) (.mul 79732529 (.sub (.v 4) (.v 5)))) (.mul (-151304665) (.v 6))) (.mul (-42853124) (.sub (.v 7) (.v 5)))) (.mul 1588771 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-39939497) (.v 15))) (.mul 1948290 (.v 10))) (.mul 3364455 (.v 11))) (.mul 1363816 (.v 12))) (.mul 3933651 (.v 13))) (.k 0)
private noncomputable def fr173:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr174:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr175:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr176:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr177:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr179:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr180:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr181:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr182:FQ.R:=.le (.v 7) (.v 8)
private noncomputable def fr183:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 4))
private noncomputable def fr184:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.v 7))
private noncomputable def fr185:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr186:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr187:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr188:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr189:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr190:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr191:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr192:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr193:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr194:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr195:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr196:FQ.R:=.le (.mul 4 (.v 14)) (.v 15)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr86,fr87,fr88],[1,1,1]⟩,⟨[fr176,fr177,fr178],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr106,fr107,fr108,fr109,fr110,fr111,fr112,fr113],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem frk1:FQ.allOk 7 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr179,fr94,fr146,fr21,fr4,fr180,fr181,fr182,fr183,fr184,fr185],[(-7),2,14,6,6,10,2,12,(-6),1,10]⟩]
private theorem frk2:FQ.allOk 10 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[4,176639849,198,219635339,20000000000,613858224,25311104,55060156,391455898,838,36320802,14101156,6982408,21907128,2767185]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr15,fr8,fr9,fr10,fr11,fr12,fr13,fr16],[4,125484997,102309902,270790191,20000000000,25311104,55060156,204619408,84526786,102310542,138630506,14101156,6982408,21907128,253007075]⟩,⟨[fr0,fr1,fr17,fr3,fr4,fr6,fr7,fr15,fr8,fr9,fr18,fr11,fr12,fr13,fr19],[2,189246036,51154951,8891558,10000000000,12655552,27530078,102309704,42263393,120470524,183691822,7050578,3491204,10953564,120470204]⟩,⟨[fr169,fr41,fr1,fr4,fr5,fr140,fr6,fr7,fr8,fr9,fr33,fr10,fr11,fr12,fr13],[2,11067851,62691218,10000000000,73758629,21,3177542,3896580,73758709,228850600,80,(-143144272),6728910,2727632,7867302]⟩]
private theorem frk3:FQ.allOk 14 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr20,fr1,fr21,fr2,fr3,fr4,fr22,fr15,fr8,fr9,fr18,fr11,fr12,fr23,fr24],[2,(-14874526),189246036,69315253,51154951,8891558,10000000000,12655552,32994451,42263393,120470524,183691822,7050578,3491204,27530078,10953564]⟩,⟨[fr0,fr20,fr1,fr21,fr2,fr25,fr4,fr26,fr6,fr7,fr27,fr28,fr8,fr9,fr29,fr30],[4,(-6950113),396275188,222402524,111201460,328069416,19973325326,26674674,25311104,55060156,14101156,6982408,57852112,661674040,(-100737469),21907128]⟩,⟨[fr0,fr20,fr1,fr21,fr2,fr17,fr3,fr4,fr6,fr27,fr28,fr8,fr9,fr18,fr23,fr24],[2,(-13497092),189246036,102309704,18160500,32994451,8891558,10000000000,12655552,7050578,3491204,42263393,120470524,183691822,27530078,10953564]⟩,⟨[fr0,fr20,fr1,fr21,fr2,fr25,fr3,fr4,fr6,fr7,fr27,fr28,fr8,fr9,fr31,fr32],[4,(-24183082),378492072,204619408,102309902,301394742,17783116,20000000000,25311104,55060156,14101156,6982408,84526786,608324692,91845911,21907128]⟩,⟨[fr0,fr20,fr1,fr3,fr4,fr6,fr7,fr27,fr15,fr8,fr9,fr18,fr33,fr34,fr35,fr36],[8,(-41829515),654674242,137876134,40000000000,50622208,110120312,28202312,613858620,169053572,1280,909718398,306929706,171625155,13964816,43814256]⟩,⟨[fr0,fr20,fr1,fr37,fr3,fr4,fr26,fr6,fr7,fr27,fr28,fr15,fr33,fr38,fr39,fr40],[12,(-613347634),527151524,1920,661674040,59746419642,253580358,75933312,165180468,42303468,20947224,2337668324,2332134792,545936927,65721384,1163300036]⟩,⟨[fr0,fr20,fr41,fr1,fr4,fr26,fr42,fr6,fr7,fr27,fr28,fr15,fr18,fr38,fr39,fr43],[4,73960914,640,396275188,19973325006,26674994,115703584,25311104,55060156,14101156,6982408,222403164,661674040,42773913,21907128,169053572]⟩,⟨[fr169,fr20,fr41,fr1,fr4,fr6,fr15,fr8,fr9,fr18,fr33,fr10,fr11,fr12,fr23,fr24],[2,(-3896580),47947155,62691218,10000000000,3177542,73758608,36879405,191971317,36879283,36879405,(-69385664),6728910,2727632,3896580,7867302]⟩,⟨[fr169,fr20,fr41,fr1,fr4,fr22,fr27,fr28,fr15,fr8,fr9,fr18,fr33,fr29,fr23,fr24],[2,(-5881280),47947155,62691218,10000000000,3177542,6728910,2727632,73758608,36879405,191971317,36879283,36879405,(-17346416),3896580,7867302]⟩,⟨[fr169,fr20,fr41,fr1,fr4,fr5,fr6,fr7,fr27,fr28,fr15,fr8,fr9,fr33,fr31,fr32],[4,(-24368258),22135744,125382436,20000000000,147517132,6355084,7793160,13457820,5455264,84,147517376,457701200,244,71572115,15734604]⟩,⟨[fr169,fr20,fr41,fr1,fr37,fr4,fr42,fr6,fr7,fr27,fr15,fr18,fr33,fr34,fr35,fr36],[4,(-29350237),22135500,125382436,457701444,20000000000,147517620,6355084,7793160,13457820,147517216,457701200,147517620,79732529,5455264,15734604]⟩,⟨[fr169,fr20,fr41,fr3,fr4,fr140,fr6,fr27,fr28,fr15,fr8,fr9,fr33,fr34,fr23,fr24],[12,(-60081529),1091601416,376147308,60000000000,103247740,19065252,40373460,16365792,1298094004,169652560,244661676,545799868,109807093,23379480,47203812]⟩,⟨[fr169,fr20,fr37,fr3,fr4,fr26,fr6,fr7,fr27,fr28,fr15,fr18,fr33,fr38,fr39,fr40],[4,(-219428874),479836944,125382436,19926241190,73758810,6355084,7793160,13457820,5455264,545799708,81553892,693318048,169102423,15734604,420417992]⟩,⟨[fr169,fr20,fr41,fr1,fr37,fr4,fr42,fr6,fr7,fr27,fr28,fr15,fr18,fr39,fr43,fr151],[1,9355103,42413280,31345609,77545956,5000000000,36879405,1588771,1948290,3364455,1363816,36879304,114425300,3933651,36879405,6779630]⟩,⟨[fr169,fr20,fr41,fr37,fr3,fr4,fr26,fr6,fr7,fr27,fr28,fr39,fr43,fr85,fr170,fr14],[2,84003548,114536116,125382356,62691218,9963120595,36879405,3177542,3896580,6728910,2727632,7867302,177226974,354453746,12307781,40776946]⟩,⟨[fr169,fr20,fr41,fr94,fr37,fr3,fr4,fr26,fr6,fr7,fr27,fr28,fr39,fr43,fr85,fr16],[2,59387986,40689430,24615562,174613480,87306780,9963120595,36879405,3177542,3896580,6728910,2727632,7867302,127995850,255991498,33069740]⟩,⟨[fr169,fr20,fr41,fr1,fr4,fr42,fr6,fr7,fr27,fr28,fr15,fr18,fr38,fr39,fr43,fr171],[1,16134733,42413280,31345609,5000000000,36879405,1588771,1948290,3364455,1363816,36879304,114425300,6779630,3933651,36879405,77545956]⟩]
private theorem frk4:FQ.allOk 15 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr44,fr20,fr41,fr1,fr21,fr4,fr42,fr51,fr7,fr27,fr28,fr58,fr59,fr60,fr47,fr61,fr32],[2,(-23171504),569498381,141517879,519721768,10000000000,84526786,12655552,27530078,7050578,3491204,104358160,56619715,91741706,49404795,22058877,10953564]⟩,⟨[fr44,fr20,fr1,fr17,fr3,fr4,fr26,fr51,fr7,fr81,fr82,fr63,fr83,fr84,fr78,fr79,fr85],[6,(-150),263575762,320840296,330837020,29873209821,126790179,37966656,82590234,2766766,57249226,263577082,21151734,10473612,32860692,275225118,638913232]⟩,⟨[fr44,fr20,fr1,fr21,fr3,fr4,fr5,fr42,fr51,fr7,fr62,fr63,fr83,fr84,fr78,fr79,fr89],[6,(-150),292200375,31391379,302212407,30000000000,351174729,604755087,37966656,82590234,28624613,266343848,21151734,10473612,32860692,275225118,318073530]⟩,⟨[fr44,fr20,fr41,fr1,fr21,fr3,fr4,fr42,fr51,fr7,fr27,fr81,fr79,fr24,fr103,fr12,fr114],[12,811810081,1824974076,527151524,1297819912,661674040,60000000000,507160716,75933312,165180468,42303468,532687696,550450236,65721384,28624613,20947224,1168834756]⟩,⟨[fr44,fr20,fr1,fr21,fr37,fr3,fr4,fr26,fr51,fr7,fr28,fr97,fr115,fr79,fr24,fr116,fr11],[52,(-257849506),3848304332,1587959700,2359646048,1303273112,258901151782,1098848218,329044352,715782028,90771304,3699465154,198495606,3179266780,284792664,(-657950541),183315028]⟩,⟨[fr44,fr20,fr1,fr21,fr37,fr3,fr4,fr42,fr51,fr7,fr27,fr28,fr97,fr115,fr79,fr32,fr121],[52,(-357893864),4355465048,2095120416,1683431760,796112396,260000000000,2197696436,329044352,715782028,183315028,90771304,3530411582,536602750,4531695356,284792664,911530899]⟩,⟨[fr44,fr20,fr41,fr1,fr3,fr4,fr5,fr42,fr51,fr7,fr81,fr97,fr128,fr36,fr11,fr35,fr135],[2,313279002,40151339,97400125,100737469,10000000000,178137168,262663954,12655552,27530078,50615132,28624613,91741706,10953564,7050578,3491204,156639642]⟩,⟨[fr138,fr41,fr1,fr139,fr3,fr4,fr140,fr141,fr6,fr7,fr9,fr33,fr11,fr12,fr13,fr142],[48,1000538158,12190205940,116888258,8632423452,228947493792,912,2685436991,2991325056,1075556352,13381780176,3378437728,289234752,1247118624,831412416,8211690095]⟩,⟨[fr172,fr20,fr41,fr1,fr45,fr37,fr3,fr4,fr5,fr42,fr51,fr7,fr27,fr28,fr47,fr39,fr49],[1,(-13539798),13477133,4227089,33069740,106482103,27118520,5000000000,157255824,194135229,1588771,1948290,3364455,1363816,44822562,3933651,19175363]⟩,⟨[fr172,fr20,fr41,fr94,fr21,fr37,fr3,fr4,fr42,fr51,fr7,fr27,fr28,fr59,fr47,fr32,fr49],[1,(-22207366),140289774,4440479,122585552,90747499,28719052,5000000000,36879405,1588771,1948290,3364455,1363816,7067036,53490130,3933651,19175363]⟩,⟨[fr172,fr20,fr41,fr1,fr21,fr37,fr4,fr42,fr51,fr7,fr27,fr28,fr58,fr59,fr60,fr61,fr32],[2,(-40378773),750779866,59748576,519689240,299666688,10000000000,73758810,3177542,3896580,6728910,2727632,217080032,2942642,76701452,34314767,7867302]⟩,⟨[fr172,fr20,fr1,fr17,fr3,fr4,fr5,fr140,fr51,fr7,fr82,fr83,fr84,fr78,fr79,fr85,fr14],[1,(-1211677),31345589,31345429,20,5000000000,83079831,119959236,1588771,1948290,(-71572136),3364455,1363816,3933651,38350726,302609229,114425240]⟩,⟨[fr172,fr20,fr94,fr37,fr17,fr3,fr4,fr26,fr51,fr7,fr62,fr83,fr84,fr78,fr79,fr173,fr16],[4,(-4846708),17761916,605218458,202,143144352,19926241190,73758810,6355084,7793160,159464957,13457820,5455264,15734604,153402904,302608387,450126727]⟩,⟨[fr172,fr20,fr94,fr37,fr17,fr3,fr4,fr26,fr51,fr7,fr83,fr84,fr78,fr79,fr85,fr163,fr174],[2,(-2423354),8880958,143144272,159465058,71572176,9963120595,36879405,3177542,3896580,6728910,2727632,7867302,76701452,318929914,87893242,14134072]⟩,⟨[fr172,fr20,fr94,fr37,fr17,fr3,fr4,fr26,fr51,fr7,fr62,fr83,fr84,fr78,fr79,fr85,fr175],[6,(-7270062),26642874,605219300,302608690,214716528,29889361785,110638215,9532626,11689740,87893242,20186730,8182896,23601906,230104356,605216774,221277510]⟩,⟨[fr172,fr20,fr41,fr1,fr21,fr3,fr4,fr42,fr51,fr7,fr82,fr83,fr84,fr78,fr79,fr89,fr14],[1,(-1211677),385689060,31345589,265729824,20,5000000000,36879405,1588771,1948290,(-71572136),3364455,1363816,3933651,38350726,151304665,114425240]⟩,⟨[fr172,fr20,fr1,fr21,fr37,fr3,fr4,fr26,fr51,fr7,fr62,fr83,fr84,fr78,fr79,fr127,fr16],[12,(-14540124),89137841,569693144,1815655980,287009467,59778723570,221276430,19065252,23379480,478395174,40373460,16365792,47203812,460208712,142423589,1350381090]⟩,⟨[fr172,fr20,fr41,fr94,fr21,fr37,fr3,fr4,fr42,fr51,fr7,fr27,fr79,fr24,fr103,fr12,fr114],[3,147579446,450127267,20388473,339488512,228850480,114425300,15000000000,110638215,4766313,5844870,10093365,115052178,11800953,3533518,4091448,225063515]⟩,⟨[fr172,fr20,fr41,fr1,fr37,fr4,fr5,fr42,fr51,fr7,fr27,fr28,fr97,fr115,fr79,fr32,fr121],[6,(-130881592),33203856,188073654,752736200,30000000000,399090124,620366554,9532626,11689740,20186730,8182896,298822325,77545895,540287936,23601906,107358264]⟩,⟨[fr172,fr20,fr41,fr1,fr4,fr26,fr7,fr27,fr28,fr97,fr115,fr122,fr123,fr36,fr126,fr85,fr189],[6,(-16608698),33203856,188073654,29889361785,110638215,11689740,20186730,8182896,298822325,77545895,540287936,(-9532626),23601906,107358264,620366554,752736200]⟩,⟨[fr172,fr20,fr41,fr1,fr37,fr4,fr26,fr7,fr27,fr28,fr97,fr122,fr123,fr36,fr126,fr119,fr194],[2,(-212325286),11067952,62691218,457701120,9963120595,36879405,3896580,6728910,2727632,228850600,76701452,(-3177542),7867302,35786088,(-310183782),155091790]⟩]
private theorem frk5:FQ.allOk 16 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr44,fr20,fr41,fr1,fr21,fr37,fr3,fr4,fr5,fr56,fr6,fr7,fr28,fr57,fr55,fr11,fr32,fr53],[20,(-81632050),380387052,488974288,1168832776,1060245100,1492401652,100000000000,2661236408,1168834756,126555520,275300780,34912040,1293696932,242513481,70505780,109535640,1168834756]⟩,⟨[fr44,fr20,fr1,fr21,fr37,fr3,fr4,fr5,fr42,fr6,fr7,fr57,fr62,fr69,fr70,fr71,fr67,fr72],[6,(-421517913),292200375,615808757,318073530,302212407,30000000000,299445047,553025405,37966656,82590234,855642982,28624613,21151734,10473612,260583343,32860692,292208689]⟩,⟨[fr44,fr20,fr1,fr21,fr37,fr3,fr4,fr42,fr6,fr7,fr57,fr62,fr63,fr70,fr76,fr74,fr75,fr72],[12,(-93889434),584400750,632727420,636147060,604424814,60000000000,507160716,75933312,165180468,513505776,57249226,598890094,20947224,264025107,42303468,65721384,284972331]⟩,⟨[fr44,fr20,fr1,fr21,fr37,fr3,fr4,fr42,fr6,fr7,fr57,fr62,fr63,fr69,fr70,fr80,fr78,fr72],[12,(-158471247),584400750,632727420,636147060,604424814,60000000000,507160716,75933312,165180468,513505776,57249226,598890094,42303468,20947224,221721639,65721384,284972331]⟩,⟨[fr44,fr20,fr1,fr21,fr37,fr17,fr3,fr4,fr42,fr6,fr7,fr62,fr63,fr69,fr70,fr92,fr93,fr72],[12,(-89139900),584400750,452169678,545868189,90278871,604424814,60000000000,507160716,75933312,165180468,57249226,689168965,42303468,20947224,152390292,65721384,194693460]⟩,⟨[fr44,fr20,fr94,fr21,fr3,fr4,fr42,fr6,fr7,fr57,fr95,fr96,fr97,fr98,fr32,fr99,fr11,fr35],[4,(-76878348),98367272,251831608,70544420,20000000000,169053572,25311104,55060156,215303524,(-212049020),1606232,27548972,212049020,21907128,40559251,14101156,6982408]⟩,⟨[fr44,fr20,fr94,fr21,fr3,fr4,fr42,fr6,fr7,fr27,fr57,fr95,fr96,fr97,fr98,fr32,fr100,fr12],[4,(-29200349),98367272,251831608,70544420,20000000000,169053572,25311104,55060156,14101156,215303524,(-212049020),1606232,27548972,212049020,21907128,40559251,6982408]⟩,⟨[fr44,fr20,fr94,fr21,fr3,fr4,fr42,fr6,fr7,fr28,fr57,fr81,fr95,fr96,fr98,fr32,fr55,fr11],[20,(-81632050),684679164,1369353928,325173128,100000000000,845267860,126555520,275300780,34912040,1296909396,110195888,(-1170440988),8031160,1170440988,109535640,244119713,70505780]⟩,⟨[fr44,fr20,fr41,fr94,fr21,fr3,fr4,fr42,fr6,fr7,fr27,fr28,fr57,fr81,fr95,fr98,fr30,fr101],[20,(-97219709),24093480,679860468,1383810016,323566896,100000000000,845267860,126555520,275300780,70505780,34912040,1293696932,108589656,(-1168834756),1168834756,109535640,242513481]⟩,⟨[fr44,fr20,fr94,fr21,fr3,fr4,fr5,fr42,fr6,fr7,fr57,fr81,fr95,fr98,fr36,fr102,fr11,fr35],[20,(-69659688),679860468,1359716536,323566896,100000000000,24093480,869361340,126555520,275300780,1293696932,108589656,(-1168834756),1168834756,109535640,242513481,70505780,34912040]⟩,⟨[fr44,fr20,fr21,fr50,fr37,fr3,fr4,fr26,fr6,fr7,fr27,fr57,fr95,fr98,fr24,fr103,fr12,fr104],[12,(-548601881),782911796,1027605004,1272295572,911900780,59746419642,253580358,75933312,165180468,42303468,1705751244,(-1166067396),138462392,65721384,222969179,20947224,774610904]⟩,⟨[fr44,fr20,fr3,fr4,fr26,fr6,fr7,fr27,fr57,fr81,fr95,fr97,fr98,fr24,fr103,fr12,fr85,fr105],[8,233700675,265398412,39830946428,169053572,50622208,110120312,28202312,109562932,179406636,(-263575982),880,263575982,43814256,63012259,13964816,1027601924,339928694]⟩,⟨[fr44,fr20,fr1,fr21,fr37,fr4,fr26,fr51,fr7,fr27,fr28,fr95,fr97,fr117,fr79,fr32,fr118,fr85],[12,(-25336145),1188825564,667207572,143526592,59746419642,253580358,75933312,165180468,42303468,20947224,1477861404,507160716,492620468,1535691172,65721384,(-302212407),2288514048]⟩,⟨[fr44,fr20,fr1,fr21,fr37,fr4,fr26,fr51,fr7,fr27,fr28,fr95,fr97,fr79,fr32,fr118,fr119,fr120],[12,(-25336145),1188825564,174587104,636147060,59746419642,253580358,75933312,165180468,42303468,20947224,492620468,1492401652,1535691172,65721384,(-302212407),(-1159829228),492620468]⟩,⟨[fr44,fr20,fr41,fr94,fr21,fr3,fr4,fr42,fr7,fr27,fr28,fr95,fr97,fr98,fr122,fr123,fr36,fr124],[2,(-23061390),2409348,48982857,127522036,35071431,10000000000,84526786,27530078,7050578,3491204,(-106024510),13573707,106024510,(-120307314),(-12655552),10953564,20179236]⟩,⟨[fr44,fr20,fr41,fr94,fr21,fr3,fr4,fr42,fr7,fr28,fr95,fr97,fr98,fr122,fr123,fr36,fr125,fr11],[2,(-9932732),2409348,48982857,127522036,35071431,10000000000,84526786,27530078,3491204,(-106024510),13573707,106024510,(-120307314),(-12655552),10953564,20179236,7050578]⟩,⟨[fr44,fr20,fr1,fr21,fr37,fr4,fr26,fr7,fr27,fr28,fr95,fr97,fr117,fr122,fr123,fr36,fr126,fr85],[12,(-37313449),1188825564,667207572,143526592,59746419642,253580358,165180468,42303468,20947224,1477861404,507160716,492620468,1535691172,(-75933312),65721384,302212407,2288514048]⟩,⟨[fr44,fr20,fr41,fr1,fr37,fr4,fr26,fr7,fr27,fr28,fr95,fr97,fr122,fr123,fr36,fr126,fr120,fr127],[40,(-42274653),239078090,3962751880,2120490200,199154732140,845267860,550601560,141011560,69824080,985240144,4153637070,3805314408,(-253111040),219071280,761064159,985240144,492621062]⟩,⟨[fr44,fr20,fr41,fr94,fr21,fr3,fr4,fr42,fr7,fr27,fr28,fr95,fr97,fr98,fr128,fr129,fr36,fr130],[6,(-28913208),7228044,146948571,382566108,105214293,30000000000,253580358,82590234,21151734,10473612,(-318073530),40721121,318073530,(-348266390),12655552,32860692,60537708]⟩,⟨[fr44,fr20,fr21,fr37,fr4,fr56,fr7,fr95,fr97,fr117,fr98,fr128,fr129,fr36,fr131,fr11,fr35,fr132],[6,(-825709716),418130572,339571496,30000000000,84526786,82590234,(-99282943),200174830,94150078,297206391,(-287285528),12655552,32860692,(-2503008),21151734,10473612,412854435]⟩,⟨[fr44,fr20,fr1,fr3,fr4,fr26,fr51,fr7,fr81,fr95,fr117,fr98,fr36,fr131,fr11,fr35,fr85,fr133],[14,1229792980,160184260,424399616,69704156249,295843751,88588864,192710546,354009218,(-160908631),80093670,401189641,76674948,60213487,49354046,24438428,2158725652,614897477]⟩,⟨[fr44,fr20,fr1,fr37,fr4,fr26,fr51,fr7,fr95,fr97,fr36,fr131,fr11,fr35,fr119,fr120,fr127,fr134],[6,(-1046960684),594412782,841553449,29873209821,126790179,37966656,82590234,(-137612559),658907274,32860692,(-72570146),21151734,10473612,(-143446854),(-137612559),157072115,523479919]⟩,⟨[fr44,fr20,fr1,fr21,fr37,fr3,fr4,fr26,fr51,fr7,fr27,fr28,fr95,fr97,fr117,fr128,fr36,fr136],[28,(-176162275),2011088300,793979652,1352012736,762838016,139408312498,591687502,177177728,385421092,98708092,48876856,396991212,1946213020,132330404,1549044692,153349896,323743275]⟩,⟨[fr44,fr20,fr1,fr21,fr37,fr3,fr4,fr42,fr7,fr27,fr28,fr57,fr95,fr97,fr117,fr98,fr137,fr36],[14,(-102978848),273530814,481516612,291123946,296892222,70000000000,591687502,192710546,49354046,24438428,204190,(-279937372),480309663,42777563,408270061,88588864,76674948]⟩,⟨[fr143,fr20,fr41,fr1,fr139,fr3,fr4,fr140,fr144,fr6,fr9,fr33,fr11,fr12,fr23,fr24,fr145],[48,(-1075556352),1000538158,12190205940,116888258,8632423452,228947493792,912,2685436991,2991325056,13381780176,3378437728,289234752,1247118624,1075556352,831412416,8211690095]⟩,⟨[fr143,fr20,fr41,fr1,fr146,fr25,fr4,fr147,fr144,fr6,fr7,fr27,fr28,fr9,fr29,fr30,fr145],[4,(-14),93118868,1735219116,1555625500,2216549916,19078957816,38,19,249277088,89629696,24102896,103926552,3331698340,(-439809118),69284368,460521111]⟩,⟨[fr143,fr20,fr1,fr2,fr25,fr3,fr4,fr147,fr6,fr27,fr28,fr9,fr148,fr149,fr29,fr23,fr24,fr145],[4,(-198886991),1538027470,197191684,1044353874,197191646,19078957816,38,249277088,24102896,103926552,2159502298,290310552,290310552,(-341213295),89629696,69284368,460521092]⟩,⟨[fr143,fr20,fr1,fr2,fr25,fr3,fr4,fr147,fr6,fr7,fr27,fr28,fr9,fr148,fr149,fr31,fr32,fr145],[4,(-34764382),1538027470,197191684,1044353874,197191646,19078957816,38,249277088,89629696,24102896,103926552,2159502298,290310552,290310552,341213295,69284368,460521092]⟩,⟨[fr143,fr20,fr41,fr1,fr37,fr3,fr4,fr140,fr6,fr7,fr27,fr15,fr33,fr34,fr35,fr36,fr145],[12,(-379551849),2275876784,1873959008,1348924864,3331698340,57236873448,228,747831264,268889088,72308688,1996520180,3331698340,1179346401,311779656,207853104,1381563276]⟩,⟨[fr143,fr20,fr41,fr1,fr37,fr3,fr4,fr140,fr6,fr27,fr28,fr15,fr33,fr34,fr23,fr24,fr145],[12,(-752367489),2275876784,1873959008,1348924864,3331698340,57236873448,228,747831264,72308688,311779656,1996520180,3331698340,1179346401,268889088,207853104,1381563276]⟩,⟨[fr143,fr20,fr1,fr45,fr37,fr4,fr150,fr6,fr7,fr27,fr28,fr15,fr33,fr38,fr39,fr145,fr40],[2,(-1300222526),867609558,1665849132,604133646,9539478908,38,124638544,44814848,12051448,51963276,2553885590,2600445062,812026815,34642184,230260546,2600445024]⟩,⟨[fr143,fr20,fr41,fr1,fr3,fr4,fr6,fr7,fr27,fr28,fr8,fr9,fr39,fr145,fr43,fr85,fr151],[2,256265086,600696970,313472060,554137498,9539478908,124638544,44814848,12051448,51963276,19,3436676,34642184,230260546,554137517,330462208,22522006]⟩]
private theorem frk6:FQ.allOk 17 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr143,fr20,fr41,fr1,fr3,fr4,fr26,fr6,fr7,fr27,fr28,fr38,fr39,fr145,fr43,fr85,fr14],[2,278787092,604133646,313472060,554137498,9539478889,19,124638544,44814848,12051448,51963276,22522006,34642184,230260546,557574212,337335598,3436676]⟩,⟨[fr143,fr20,fr41,fr1,fr37,fr3,fr4,fr26,fr6,fr7,fr27,fr28,fr38,fr39,fr145,fr43,fr16],[8,777812770,1741863388,916552642,674671196,2553885590,38157915556,76,498554176,179259392,48205792,207853104,258755823,138568736,921042184,1555625652,998260090]⟩,⟨[fr143,fr20,fr41,fr1,fr3,fr4,fr42,fr152,fr6,fr7,fr27,fr28,fr18,fr38,fr39,fr145,fr43,fr153],[2,194453202,604133646,478703164,388906394,9539478908,38,84333890,124638544,44814848,12051448,51963276,499129988,64688951,34642184,145926656,557574212,84333890]⟩,⟨[fr169,fr20,fr41,fr1,fr4,fr5,fr140,fr144,fr6,fr7,fr27,fr28,fr8,fr9,fr29,fr30,fr145],[2,(-8),11067851,62691218,10000000000,73758629,21,40,3177542,3896580,6728910,2727632,73758709,228850600,(-35786088),7867302,40]⟩,⟨[fr172,fr20,fr41,fr94,fr50,fr37,fr3,fr4,fr5,fr42,fr51,fr7,fr27,fr28,fr59,fr47,fr39,fr53],[1,(-10899305),17704222,12307781,19175363,106482103,41012897,5000000000,91116344,127995749,1588771,1948290,3364455,1363816,2640493,42182069,3933651,19175363]⟩,⟨[fr172,fr20,fr41,fr94,fr21,fr50,fr37,fr3,fr4,fr42,fr51,fr7,fr27,fr28,fr47,fr54,fr32,fr53],[6,(-44434417),631799452,79127672,525574120,115052178,649454590,267201326,30000000000,221276430,9532626,11689740,20186730,8182896,258373400,26242399,23601906,115052178]⟩,⟨[fr172,fr20,fr41,fr94,fr21,fr37,fr3,fr4,fr5,fr56,fr6,fr7,fr28,fr57,fr55,fr11,fr32,fr53],[2,(-12792916),73758968,43600784,90025204,302609330,106292002,10000000000,196317408,90025406,3177542,3896580,2727632,100171818,17359913,6728910,7867302,90025406]⟩,⟨[fr172,fr20,fr94,fr21,fr37,fr3,fr4,fr5,fr42,fr6,fr7,fr57,fr62,fr69,fr70,fr71,fr67,fr72],[6,(-332963043),26642874,228849520,907827990,214716528,30000000000,450127504,671403934,9532626,11689740,660617078,14134072,20186730,8182896,196693889,23601906,225063515]⟩,⟨[fr172,fr20,fr41,fr94,fr21,fr37,fr3,fr4,fr42,fr6,fr7,fr57,fr62,fr70,fr76,fr74,fr75,fr72],[6,(-274465414),450127504,26642874,678977024,907827990,214716528,30000000000,221276430,9532626,11689740,660617078,14134072,8182896,216880619,20186730,23601906,225063515]⟩,⟨[fr172,fr20,fr41,fr94,fr21,fr37,fr3,fr4,fr42,fr6,fr7,fr57,fr62,fr69,fr70,fr80,fr78,fr72],[6,(-175594325),450127504,26642874,678977024,907827990,214716528,30000000000,221276430,9532626,11689740,660617078,14134072,20186730,8182896,196693889,23601906,225063515]⟩,⟨[fr172,fr20,fr41,fr94,fr37,fr3,fr4,fr5,fr42,fr51,fr7,fr62,fr63,fr69,fr70,fr92,fr93,fr72],[3,(-25544916),35065317,13321437,453913995,107358264,15000000000,40508358,151146573,4766313,5844870,7067036,149490077,10093365,4091448,36094698,11800953,37786719]⟩,⟨[fr172,fr20,fr94,fr21,fr37,fr3,fr4,fr42,fr6,fr7,fr57,fr95,fr96,fr98,fr32,fr99,fr11,fr35],[30,(-753605926),2004393324,1594375736,3188758702,243999098,150000000000,1106382150,47663130,58448700,1502577586,(-1350381248),790,1350381248,118009530,260398853,100933650,40914480]⟩,⟨[fr172,fr20,fr94,fr21,fr37,fr3,fr4,fr42,fr6,fr7,fr27,fr57,fr95,fr96,fr98,fr32,fr100,fr12],[30,(-433187903),2004393324,1594375736,3188758702,243999098,150000000000,1106382150,47663130,58448700,100933650,1502577586,(-1350381248),790,1350381248,118009530,260398853,40914480]⟩,⟨[fr172,fr20,fr94,fr21,fr37,fr3,fr4,fr42,fr6,fr7,fr28,fr57,fr95,fr96,fr98,fr32,fr55,fr11],[30,(-191893740),2004393324,1594375736,3188758702,243999098,150000000000,1106382150,47663130,58448700,40914480,1502577586,(-1350381248),790,1350381248,118009530,260398853,100933650]⟩,⟨[fr172,fr20,fr41,fr94,fr21,fr37,fr3,fr4,fr42,fr6,fr7,fr27,fr28,fr57,fr95,fr98,fr30,fr101],[2,(-12305999),158,133626190,106291800,212583924,16266596,10000000000,73758810,3177542,3896580,6728910,2727632,100171818,(-90025406),90025406,7867302,17359913]⟩,⟨[fr172,fr20,fr94,fr21,fr37,fr3,fr4,fr5,fr42,fr6,fr7,fr57,fr95,fr98,fr36,fr102,fr11,fr35],[2,(-12269930),133626190,106291642,212583924,16266596,10000000000,158,73758968,3177542,3896580,100171818,(-90025406),90025406,7867302,17359913,6728910,2727632]⟩,⟨[fr172,fr20,fr94,fr37,fr3,fr4,fr26,fr51,fr7,fr27,fr95,fr98,fr79,fr24,fr103,fr12,fr85,fr105],[12,332160689,376590572,1062920260,310182860,59778723570,221276430,19065252,23379480,40373460,(-221277510),221277510,17653692,47203812,51013657,16365792,1505470228,531458210]⟩,⟨[fr172,fr20,fr41,fr1,fr37,fr3,fr4,fr26,fr51,fr7,fr28,fr97,fr117,fr98,fr79,fr24,fr116,fr11],[48,(-313522058),1196180982,574036674,7262622304,930550134,239114894280,885105720,76261008,93517920,65463168,2700760362,404,1212,1840833232,188815248,(-393590439),161493840]⟩,⟨[fr172,fr20,fr1,fr37,fr4,fr26,fr56,fr51,fr7,fr27,fr28,fr95,fr97,fr117,fr79,fr32,fr118,fr85],[6,(-23523328),188073654,719532344,29939167569,60832431,33203856,9532626,11689740,20186730,8182896,531683082,154868718,188295646,540287936,23601906,(-107358264),1162977126]⟩,⟨[fr172,fr20,fr41,fr1,fr37,fr4,fr26,fr51,fr7,fr27,fr28,fr95,fr97,fr79,fr32,fr118,fr119,fr120],[6,(-23523328),188295646,188073654,907827990,29889361785,110638215,9532626,11689740,20186730,8182896,155091790,531460010,540287936,23601906,(-107358264),(-310184186),155091790]⟩,⟨[fr172,fr20,fr41,fr94,fr21,fr37,fr3,fr4,fr42,fr7,fr27,fr28,fr95,fr98,fr122,fr123,fr36,fr124],[2,(-22540725),158,133626190,106291800,212583924,16266596,10000000000,73758810,3896580,6728910,2727632,(-90025406),90025406,(-103349360),(-3177542),7867302,17359913]⟩,⟨[fr172,fr20,fr94,fr21,fr37,fr3,fr4,fr26,fr7,fr28,fr95,fr98,fr122,fr123,fr36,fr125,fr11,fr186],[10,(-317704998),815648886,752735114,1136678588,7574012,49815602975,184397025,19482900,13638160,(-560765482),560765482,(-738023704),(-15887710),39336510,105239307,33644550,184397420]⟩,⟨[fr172,fr20,fr94,fr21,fr37,fr3,fr4,fr5,fr42,fr7,fr28,fr95,fr98,fr123,fr36,fr125,fr11,fr187],[6,325993594,194179850,8826846,534402412,152149148,30000000000,516747274,738023704,11689740,8182896,(-115052178),115052178,(-9532626),23601906,26242399,20186730,258373400]⟩,⟨[fr172,fr20,fr1,fr21,fr50,fr37,fr4,fr26,fr7,fr27,fr28,fr97,fr115,fr117,fr123,fr36,fr126,fr188],[34,(-6217379230),1065750706,1859714086,2047869270,8340899138,169373050115,626949885,66241860,114391470,46369744,2107250605,356641919,682623090,(-54018214),133744134,608363496,4592447456]⟩,⟨[fr172,fr20,fr41,fr1,fr4,fr26,fr7,fr27,fr28,fr95,fr117,fr122,fr123,fr36,fr126,fr85,fr190,fr191],[2,336916026,102608144,62691218,9963120595,36879405,3896580,6728910,2727632,228850600,45770136,351322108,(-3177542),7867302,35786088,605218618,256839194,91540192]⟩,⟨[fr172,fr20,fr1,fr37,fr4,fr26,fr7,fr27,fr28,fr95,fr117,fr122,fr123,fr36,fr126,fr85,fr173,fr192],[6,(-16608698),188073654,642097985,29889361785,110638215,11689740,20186730,8182896,686551800,265730005,540287936,(-9532626),23601906,107358264,1815655854,77434359,110638215]⟩,⟨[fr172,fr20,fr41,fr1,fr37,fr4,fr42,fr7,fr27,fr28,fr95,fr97,fr122,fr123,fr36,fr126,fr120,fr195],[1,85808653,53526800,31345609,84872088,5000000000,36879405,1948290,3364455,1363816,47992824,66432476,134336374,(-1588771),3933651,17893044,47992824,66432577]⟩,⟨[fr172,fr20,fr41,fr94,fr21,fr37,fr3,fr4,fr42,fr7,fr27,fr28,fr95,fr98,fr128,fr129,fr36,fr130],[6,(-55659195),474,400878570,318875400,637751772,48799788,30000000000,221276430,11689740,20186730,8182896,(-270076218),270076218,(-306870538),3177542,23601906,52079739]⟩,⟨[fr172,fr20,fr41,fr94,fr37,fr3,fr4,fr42,fr51,fr7,fr95,fr97,fr98,fr128,fr36,fr131,fr11,fr35],[4,(-21299388),316,81241730,531459648,59106142,20000000000,147517620,6355084,7793160,(-73759012),132864750,73759012,5884880,15734604,(-5139599),13457820,5455264]⟩,⟨[fr172,fr20,fr41,fr37,fr3,fr4,fr26,fr42,fr51,fr7,fr27,fr28,fr95,fr97,fr98,fr128,fr36,fr136],[7,(-43635979),162484013,1011296114,123746181,34918758270,81241730,95672375,11121397,13638030,23551185,9546712,(-47836541),334065475,47836541,172782000,27535557,39459947]⟩,⟨[fr172,fr20,fr94,fr21,fr37,fr3,fr4,fr42,fr7,fr27,fr28,fr95,fr96,fr97,fr98,fr196,fr137,fr36],[9,(-68101699),236759603,61674556,1164946693,125279500,45000000000,331914645,17534610,30280095,12274344,(-196795292),237,260398853,196795292,34135111,14298939,35402859]⟩]
private theorem frk7:FQ.allOk 17 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr44,fr20,fr1,fr21,fr45,fr3,fr4,fr5,fr42,fr46,fr6,fr7,fr27,fr28,fr47,fr39,fr48,fr49],[4,(-52540280),225179536,179407076,148387084,171095652,20000000000,628611572,797665144,11851473,25311104,55060156,14101156,6982408,212049020,21907128,11851473,104397258]⟩,⟨[fr44,fr20,fr1,fr21,fr50,fr3,fr4,fr5,fr42,fr46,fr51,fr7,fr27,fr28,fr47,fr52,fr39,fr48,fr53],[4,(-27229176),145136606,87665370,91741706,251138582,20000000000,400181558,569235130,12329861,25311104,55060156,14101156,6982408,212049020,2924694,21907128,12329861,91741706]⟩,⟨[fr44,fr20,fr41,fr1,fr21,fr3,fr4,fr42,fr46,fr6,fr7,fr27,fr28,fr47,fr54,fr32,fr48,fr49],[12,(-128996227),1292286380,527151524,1830507608,661674040,60000000000,507160716,109747961,75933312,165180468,42303468,20947224,636147060,28624613,65721384,109747961,313191774]⟩,⟨[fr44,fr20,fr41,fr1,fr21,fr50,fr3,fr4,fr42,fr46,fr6,fr7,fr27,fr28,fr47,fr54,fr32,fr48,fr53],[12,(-76797598),1187889122,422754266,1412918576,313191774,766071298,60000000000,507160716,5350703,75933312,165180468,42303468,20947224,636147060,80823242,65721384,5350703,313191774]⟩,⟨[fr44,fr20,fr41,fr1,fr21,fr3,fr4,fr42,fr46,fr6,fr7,fr28,fr47,fr55,fr11,fr32,fr48,fr49],[12,(-142675082),1292286380,527151524,1830507608,661674040,60000000000,507160716,109747961,75933312,165180468,20947224,636147060,28624613,42303468,65721384,109747961,313191774]⟩,⟨[fr44,fr20,fr1,fr21,fr50,fr37,fr3,fr4,fr42,fr6,fr7,fr57,fr62,fr63,fr64,fr65,fr66,fr67,fr68],[8,(-58124567),389600500,421818280,379963108,424098040,402949876,40000000000,338107144,50622208,110120312,342337184,164820520,145951324,28202312,13964816,52823649,43814256,94990777]⟩,⟨[fr44,fr20,fr1,fr21,fr50,fr37,fr3,fr4,fr42,fr6,fr7,fr57,fr62,fr63,fr65,fr73,fr74,fr75,fr68],[8,(-252574510),389600500,421818280,379963108,424098040,402949876,40000000000,338107144,50622208,110120312,342337184,164820520,145951324,13964816,81025961,28202312,43814256,94990777]⟩,⟨[fr44,fr20,fr1,fr21,fr50,fr37,fr17,fr3,fr4,fr42,fr51,fr7,fr62,fr63,fr64,fr77,fr78,fr79,fr68],[12,(-85016256),584400750,231996630,169213872,435781665,200365395,604424814,60000000000,507160716,75933312,165180468,113653850,686446241,42303468,20947224,65721384,212022492,42303468]⟩,⟨[fr44,fr20,fr1,fr21,fr50,fr37,fr3,fr4,fr42,fr6,fr7,fr27,fr28,fr57,fr62,fr63,fr90,fr91,fr68],[6,(-104758956),292200375,301639180,270247801,318073530,302212407,30000000000,253580358,37966656,82590234,21151734,10473612,212579298,116253125,131550288,32860692,7362265,65721384]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr3,fr4,fr5,fr42,fr6,fr7,fr27,fr28,fr47,fr52,fr39,fr48,fr49],[3,(-38216479),593802286,468489752,312398183,832924585,14309218362,499129988,499130045,186957816,67222272,18077172,77944914,523963135,34642178,51963276,345390819,308961507]⟩,⟨[fr154,fr20,fr41,fr1,fr50,fr3,fr4,fr5,fr42,fr155,fr51,fr7,fr27,fr28,fr47,fr52,fr39,fr48,fr53],[6,(-327313692),2243366136,793324438,68390857,1809504236,28618436724,423639712,423639826,362574341,373915632,134444544,36154344,155889828,1672722636,141111889,103926552,328207297,430965198]⟩,⟨[fr154,fr20,fr41,fr1,fr21,fr37,fr3,fr4,fr42,fr6,fr7,fr27,fr28,fr57,fr54,fr32,fr48,fr49],[3,(-475574160),568969139,468489752,499129988,836361318,832924585,14309218362,57,186957816,67222272,18077172,77944914,1047926270,86605454,51963276,345390819,832924642]⟩,⟨[fr154,fr20,fr41,fr1,fr21,fr50,fr3,fr4,fr42,fr155,fr51,fr7,fr27,fr28,fr47,fr54,fr32,fr48,fr53],[6,(-82275251),2667005848,793324438,423639712,68390857,1809504236,28618436724,114,362574341,373915632,134444544,36154344,155889828,1672722636,245038441,103926552,328207297,430965198]⟩,⟨[fr154,fr20,fr41,fr1,fr21,fr37,fr3,fr4,fr42,fr6,fr7,fr28,fr57,fr59,fr11,fr32,fr48,fr49],[1,(-77944990),420604257,213900220,397324540,105576198,46693651,4769739454,19,62319272,22407424,25981638,233834818,173210908,6025724,17321092,115130273,219904578]⟩,⟨[fr154,fr20,fr41,fr1,fr21,fr50,fr3,fr4,fr42,fr155,fr6,fr7,fr28,fr47,fr55,fr11,fr32,fr48,fr53],[6,(-184987514),2604686576,731005166,174362624,99550493,1871823508,28618436724,114,518372521,373915632,134444544,155889828,1672722636,276198077,36154344,103926552,172409117,617923014]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr3,fr4,fr5,fr42,fr6,fr7,fr27,fr28,fr57,fr59,fr32,fr48,fr49],[1,(-71919266),23279717,213900220,105576198,46693651,4769739454,397324540,397324559,62319272,22407424,6025724,25981638,233834818,173210908,17321092,115130273,219904578]⟩,⟨[fr154,fr20,fr41,fr1,fr4,fr5,fr42,fr155,fr6,fr7,fr27,fr28,fr81,fr58,fr59,fr47,fr32,fr48,fr53],[1,(-57989026),563487013,213900220,4769739454,236302509,236302528,102987169,62319272,22407424,6025724,25981638,161022031,56293518,219904559,219904578,17321092,12143104,102987169]⟩,⟨[fr154,fr20,fr1,fr17,fr3,fr4,fr5,fr140,fr51,fr7,fr62,fr83,fr84,fr78,fr79,fr48,fr85,fr14],[1,(-24),213900220,33884473,219904559,4769739454,244902614,244902633,62319272,22407424,57164190,6025724,25981638,17321092,143655066,115130273,168667799,1718338]⟩,⟨[fr154,fr20,fr1,fr37,fr17,fr3,fr4,fr5,fr140,fr51,fr7,fr62,fr83,fr84,fr78,fr79,fr48,fr16],[4,(-96),855600880,337335598,304205691,879618236,19078957816,473607059,473607135,249277088,89629696,397324559,24102896,103926552,69284368,574620264,460521092,499130045]⟩,⟨[fr154,fr20,fr1,fr37,fr17,fr3,fr4,fr140,fr51,fr7,fr62,fr63,fr83,fr84,fr78,fr79,fr48,fr163],[6,(-144),1283401320,506003397,1166719125,1319427354,28618436724,114,373915632,134444544,346421816,499130045,36154344,155889828,103926552,861930396,690781638,1459105656]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr3,fr4,fr140,fr51,fr7,fr62,fr63,fr83,fr84,fr78,fr79,fr48,fr164],[6,(-144),1459105656,1283401320,1672722522,1319427354,28618436724,114,373915632,134444544,346421816,499130045,36154344,155889828,103926552,861930396,690781638,1166719125]⟩,⟨[fr154,fr20,fr41,fr37,fr3,fr4,fr140,fr155,fr6,fr7,fr57,fr95,fr97,fr117,fr98,fr32,fr99,fr11,fr35],[96,(-5142875248),28610672580,8082907868,15323313540,457894987584,1824,11052506208,5982650112,2151112704,17614061488,(-7654439244),2162340918,5519679862,13160972622,1662824832,3686724249,578469504,2494237248]⟩,⟨[fr154,fr20,fr41,fr37,fr3,fr4,fr42,fr155,fr6,fr7,fr27,fr57,fr95,fr97,fr117,fr98,fr32,fr100,fr12],[8,(-280993227),2384222772,673575700,1276942700,38157915632,152,921042184,498554176,179259392,48205792,1467838432,(-637869804),180195086,459973382,1096747766,138568736,307226997,207853104]⟩,⟨[fr154,fr20,fr41,fr94,fr37,fr139,fr3,fr4,fr26,fr155,fr6,fr7,fr28,fr57,fr95,fr98,fr32,fr55,fr11],[88,(-5371034374),19862708252,5164017484,9287168782,2399449930,12846644944,419737071116,836,10131464024,5484095936,1971853312,2286384144,32629379396,(-25377560570),15246096546,1524256096,6770020079,530263712]⟩,⟨[fr154,fr20,fr41,fr94,fr37,fr139,fr3,fr4,fr26,fr155,fr6,fr7,fr27,fr28,fr57,fr95,fr98,fr30,fr101],[88,(-2643518871),19862708252,5164017484,9287168782,2399449930,12846644944,419737071116,836,10131464024,5484095936,1971853312,530263712,2286384144,32629379396,(-25377560570),15246096546,1524256096,6770020079]⟩,⟨[fr154,fr20,fr41,fr94,fr146,fr37,fr3,fr4,fr26,fr155,fr6,fr7,fr57,fr95,fr98,fr36,fr102,fr11,fr35],[2,(-48499152),385985644,270056302,479889986,178352246,379221928,9539478889,19,230260546,124638544,44814848,807016348,(-609482512),379221966,34642184,159317388,12051448,51963276]⟩,⟨[fr154,fr20,fr94,fr146,fr37,fr3,fr4,fr26,fr155,fr6,fr7,fr27,fr57,fr95,fr98,fr24,fr103,fr12,fr104],[6,(-670608757),1582140194,2211641246,921042382,751680140,28618436667,57,690781638,373915632,134444544,36154344,3579005976,(-2407426002),1716644364,103926552,574448575,155889828,964964110]⟩,⟨[fr154,fr20,fr41,fr94,fr146,fr3,fr4,fr26,fr6,fr7,fr27,fr57,fr95,fr98,fr24,fr103,fr12,fr166,fr167],[2,(-89217485),198,604133448,583706586,97053082,9539478889,19,124638544,44814848,12051448,962741248,(-687344962),687344962,34642184,172294463,51963276,129770750,230260546]⟩,⟨[fr154,fr20,fr41,fr1,fr146,fr37,fr3,fr4,fr26,fr155,fr6,fr7,fr27,fr57,fr95,fr24,fr103,fr12,fr168],[2,1622040,656041946,109165664,479889986,557574212,758443894,9539478889,19,609482512,124638544,44814848,12051448,807016348,(-609482512),34642184,159317388,51963276,379221966]⟩,⟨[fr154,fr20,fr41,fr94,fr3,fr4,fr26,fr155,fr6,fr7,fr27,fr57,fr95,fr98,fr24,fr103,fr12,fr120,fr127],[4,3244080,1135101775,656872103,161794371,19078957778,38,460521092,249277088,89629696,24102896,1614032696,(-1218965024),1115148424,69284368,318634776,103926552,356704492,239944993]⟩,⟨[fr154,fr20,fr41,fr1,fr3,fr4,fr42,fr155,fr6,fr7,fr27,fr95,fr97,fr117,fr98,fr24,fr103,fr12,fr114],[4,754455691,1712379040,550439412,1158739004,19078957816,76,460521092,249277088,89629696,24102896,(-288763144),105183422,61592766,13020350,69284368,146070559,103926552,1040535308]⟩,⟨[fr154,fr20,fr41,fr1,fr4,fr26,fr155,fr51,fr7,fr28,fr81,fr95,fr97,fr117,fr79,fr24,fr116,fr11,fr85],[6,(-298),1053847096,2602828674,28618436667,57,690781638,373915632,134444544,155889828,223387042,4997547396,114,1896109678,3272586476,103926552,(-659713677),36154344,7438269272]⟩]
private theorem frk8:FQ.allOk 18 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr154,fr20,fr41,fr1,fr37,fr4,fr26,fr155,fr51,fr7,fr28,fr95,fr97,fr79,fr24,fr116,fr11,fr119,fr120],[6,(-298),2726569732,2602828674,1672722636,28618436667,57,690781638,373915632,134444544,155889828,1205328040,3792219470,3272586476,103926552,(-659713677),36154344,(-7507221110),1896109678]⟩,⟨[fr154,fr20,fr41,fr1,fr4,fr26,fr155,fr51,fr7,fr27,fr28,fr81,fr95,fr97,fr117,fr79,fr32,fr118,fr85],[6,(-319),1053847096,2602828674,28618436667,57,690781638,373915632,134444544,36154344,155889828,223387042,4997547396,114,1896109678,3272586476,103926552,(-659713677),7438269272]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr4,fr26,fr155,fr51,fr7,fr27,fr28,fr95,fr97,fr79,fr32,fr118,fr119,fr120],[6,(-319),2726569732,2602828674,1672722636,28618436667,57,690781638,373915632,134444544,36154344,155889828,1205328040,3792219470,3272586476,103926552,(-659713677),(-7507221110),1896109678]⟩,⟨[fr154,fr20,fr41,fr1,fr3,fr4,fr5,fr42,fr155,fr51,fr7,fr27,fr28,fr97,fr115,fr117,fr79,fr32,fr121],[24,(-1745307816),3992001342,9741153570,670161126,114473746896,13745639072,13745639528,2763126552,1495662528,537778176,144617376,623559312,3555085762,2884924180,921042184,11303249568,415706208,2303774145]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr3,fr4,fr42,fr155,fr7,fr27,fr28,fr97,fr117,fr98,fr122,fr123,fr36,fr124],[4,(-80456843),1192111386,318934902,443099484,638471350,19078957816,76,460521092,89629696,24102896,103926552,249564994,283142508,388906432,(-557949768),(-249277088),69284368,73879773]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr3,fr4,fr26,fr155,fr7,fr28,fr97,fr117,fr98,fr122,fr123,fr36,fr125,fr11],[48,(-368159554),14305336746,3827219166,5317194112,7661656314,228947493336,456,5526253104,1075556352,1247118624,2994780270,3397710020,4666876956,(-6695396912),(-2991325056),831412416,886557219,289234752]⟩,⟨[fr154,fr20,fr41,fr1,fr3,fr4,fr26,fr155,fr7,fr27,fr28,fr97,fr115,fr117,fr122,fr123,fr36,fr126,fr85],[24,(-511868043),3992001342,9741153570,670161126,114473746668,228,2763126552,537778176,144617376,623559312,3555085762,2884924180,921042184,11303249568,(-1495662528),415706208,2303774145,13745639528]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr4,fr26,fr155,fr7,fr27,fr28,fr95,fr97,fr98,fr123,fr36,fr126,fr120,fr127],[8,64861685,5913084986,3020941512,2005548488,38157915556,76,921042184,179259392,48205792,207853104,(-574620264),2329137230,224748360,(-498554176),138568736,61471617,571170280,1411544878]⟩,⟨[fr154,fr20,fr41,fr37,fr3,fr4,fr42,fr155,fr7,fr27,fr28,fr95,fr97,fr117,fr98,fr128,fr129,fr36,fr130],[24,(-153507663),7152668316,2020727100,3830828100,114473746896,456,2763126552,537778176,144617376,623559312,(-1913609412),540585258,1379920146,3290243298,(-5400623648),498554176,415706208,921680991]⟩,⟨[fr154,fr20,fr41,fr1,fr3,fr4,fr26,fr155,fr51,fr7,fr95,fr117,fr98,fr128,fr36,fr131,fr11,fr35,fr85],[2,(-280),388513577,532528805,111693559,9539478889,19,230260546,124638544,44814848,995687702,445880615,111693597,495163076,34642184,(-108210981),12051448,51963276,1660336966]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr4,fr26,fr155,fr7,fr97,fr117,fr98,fr128,fr129,fr36,fr11,fr35,fr120,fr127],[12,(-1680),5792727234,1701062370,1039239351,57236873334,114,1381563276,268889088,2078530896,553908432,1752297489,(-242495848),249277088,207853104,72308688,311779656,1472135469,886557219]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr3,fr4,fr26,fr155,fr51,fr7,fr27,fr28,fr97,fr115,fr117,fr128,fr36,fr136],[96,(-987788445),26277235014,28655384634,13745639528,12989874150,457894986672,912,11052506208,5982650112,2151112704,578469504,2494237248,17656752930,4666876956,3684168736,17721719216,1662824832,4060481757]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr3,fr4,fr42,fr155,fr51,fr7,fr27,fr28,fr97,fr115,fr117,fr98,fr137,fr36],[5,(-249774670),1453199346,731127606,603127537,761149301,23848697270,95,575651365,106690970,112037120,30128620,129908190,496655675,73879773,304674953,338373494,204905390,86605460]⟩,⟨[fr172,fr20,fr41,fr94,fr21,fr50,fr37,fr3,fr4,fr42,fr6,fr7,fr57,fr62,fr64,fr65,fr66,fr67,fr68],[4,(-86937253),180051128,17761916,212583600,180050812,605218660,143144352,20000000000,147517620,6355084,7793160,200343636,69439652,13457820,5455264,26099619,15734604,45012703]⟩,⟨[fr172,fr20,fr41,fr94,fr21,fr50,fr37,fr3,fr4,fr42,fr6,fr7,fr57,fr62,fr65,fr73,fr74,fr75,fr68],[4,(-152968474),180051128,17761916,212583600,180050812,605218660,143144352,20000000000,147517620,6355084,7793160,200343636,69439652,5455264,39557439,13457820,15734604,45012703]⟩,⟨[fr172,fr20,fr41,fr94,fr50,fr37,fr3,fr4,fr42,fr140,fr51,fr7,fr62,fr63,fr64,fr77,fr78,fr79,fr68],[3,(-25732230),60301429,13321437,40373460,443950129,107358264,15000000000,100674349,9963866,4766313,5844870,20524856,147810549,10093365,4091448,11800953,34305258,10093365]⟩,⟨[fr172,fr20,fr41,fr94,fr50,fr37,fr3,fr4,fr5,fr42,fr6,fr7,fr27,fr28,fr57,fr62,fr63,fr90,fr68],[3,(-27118590),16231131,13321437,94407624,453913995,107358264,15000000000,78176730,188814945,4766313,5844870,10093365,4091448,68996757,38536244,67717475,11800953,23601906]⟩,⟨[fr172,fr20,fr1,fr4,fr26,fr193,fr7,fr27,fr28,fr95,fr117,fr122,fr123,fr36,fr126,fr85,fr190,fr167,fr163],[2,336916026,62691218,9963120595,36879405,91540192,3896580,6728910,2727632,228850600,45770136,351322108,(-3177542),7867302,35786088,605218618,256839194,91540192,102608144]⟩,⟨[fr172,fr20,fr1,fr21,fr37,fr4,fr26,fr155,fr7,fr27,fr28,fr95,fr117,fr122,fr123,fr36,fr126,fr85,fr168],[6,(-16608698),188073654,77434359,642097985,29889361785,110638215,110638215,11689740,20186730,8182896,686551800,265730005,540287936,(-9532626),23601906,107358264,1738221495,110638215]⟩]
private theorem frk9:FQ.allOk 18 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr154,fr20,fr41,fr1,fr50,fr37,fr139,fr3,fr4,fr140,fr155,fr6,fr7,fr57,fr62,fr156,fr157,fr158,fr67,fr159],[16,(-3254832569),2088488204,4294930712,2772017388,4460593392,436263596,2645945752,76315831264,304,1842084368,997108352,358518784,5932614104,2461825428,96411584,415706208,641407647,277137472,1153525439]⟩,⟨[fr154,fr20,fr1,fr37,fr3,fr4,fr5,fr42,fr6,fr7,fr57,fr62,fr63,fr156,fr157,fr158,fr67,fr48,fr160],[6,(-381216591),1283401320,1672722636,1319427354,28618436724,584772948,584773062,373915632,134444544,1682365512,346421816,206743514,36154344,155889828,537508713,103926552,690781638,729552885]⟩,⟨[fr154,fr20,fr41,fr1,fr50,fr17,fr3,fr4,fr140,fr155,fr6,fr7,fr57,fr62,fr156,fr157,fr74,fr75,fr48,fr159],[16,(-85727665),5240290808,3422403520,323588894,4460593392,3518472944,76315831264,304,1672931286,997108352,358518784,697450952,1589298236,83423837,415706208,12987747,277137472,169153082,499130045]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr3,fr4,fr140,fr6,fr7,fr57,fr62,fr63,fr157,fr161,fr74,fr75,fr48,fr160],[12,(-214216674),584773062,2566802640,3345445044,2638854708,57236873448,228,747831264,268889088,2195184444,692843632,998260090,311779656,854939469,72308688,207853104,1381563276,1166719125]⟩,⟨[fr154,fr20,fr41,fr1,fr17,fr3,fr4,fr140,fr155,fr51,fr7,fr62,fr63,fr156,fr157,fr77,fr78,fr79,fr48,fr159],[24,(-993664185),7860436212,5133605280,6690890088,5277709416,114473746896,456,2024013588,1495662528,537778176,2060358460,647177788,144617376,361386021,262173291,415706208,(-600305592),739112964,506003397]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr3,fr4,fr140,fr6,fr7,fr57,fr62,fr63,fr156,fr157,fr162,fr78,fr48,fr160],[12,(-398542725),584773062,2566802640,3345445044,2638854708,57236873448,228,747831264,268889088,2195184444,692843632,998260090,72308688,311779656,782630781,207853104,1381563276,1166719125]⟩,⟨[fr154,fr20,fr41,fr1,fr45,fr50,fr37,fr3,fr4,fr5,fr140,fr155,fr6,fr7,fr27,fr57,fr62,fr35,fr165,fr159],[8,(-36108704),444993607,1766346659,110289798,187507704,51426514,1704091573,38157915632,2178870182,2178870334,921042184,498554176,179259392,48205792,569305072,849794017,207853104,138568736,277137472]⟩,⟨[fr154,fr20,fr41,fr1,fr37,fr3,fr4,fr5,fr140,fr6,fr7,fr62,fr63,fr156,fr157,fr92,fr165,fr48,fr160],[6,(-171699048),292386531,1283401320,1305797949,1319427354,28618436724,366924573,366924687,373915632,134444544,346421816,499130045,36154344,155889828,363743076,103926552,690781638,399897276]⟩]
private theorem frk10:FQ.allOk 19 frc10=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem siteP32x0x60:Rules53 .p 32 ⟨208886676,109817879,-415363707,100737469,106944434,-97864184,-64681041,0,6327776,44851929,0,5000000000,-52198629,13765039,3525289,1745602,5476782⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hv.2
  have F:=h.q.hr
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.so
  have M:=h.q.hX
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·rcases step53 e 0 with s0|s0
   ·rcases step53 w (0) with s1|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk3 0 ζ J F K A un B N ezr erz t l x y s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk3 1 ζ J F K A B N ez ezr erz t l x y s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk3 2 ζ J re K A B N ez ezr erz kz l x y s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 0 ζ lev J D F K A cm ez ezr erz kz l x qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 1 ζ lev J D F h.q.he.1 A ut B N I M ezr erz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 2 ζ lev J D F re K A B I M ezr erz kz qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 3 ζ lev J D F h.q.he.1 K A B N I M ezr erz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 4 ζ lev J K A B N I ez ezr erz kz kwz t x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 2 ζ lev J D F re K A B I M ezr erz kz qz y
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 5 ζ lev J h.q.he.2 K A ut B N I M ez kwz t y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 6 ζ lev h.q.hi J A ut uv B N I M ez kz t y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.oddLimit
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.hi
  have M:=h.bi
  have N:=h.cz
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 0 ζ lev M B h.q.hK Q A un uv yn I N J F her y D s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 1 ζ lev M B h.q.ha Q A un uv yn cm N J F her t y D s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 2 ζ lev K M B Q A uv yn I N J F her j y D s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 3 ζ lev K M B h.q.ha Q A uv yn I N J F her j y D s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 4 ζ lev K M B Q A uv yn I N F her t l y D s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 0 ζ lev K M B h.q.he.2 Q A un av I N F hg t l y s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 0 ζ lev K M B A uv cm N J F hw ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 5 ζ lev I B N D J A uv F K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 1 ζ lev I B D J A un uv F K hg hs lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 6 ζ lev I B N D J A uv F K hg hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 2 ζ lev I B D J A uv F K hg hs rv xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 7 ζ lev I B N D re J A uv cm K hs rv lmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 3 ζ lev I B D J A uv F K hg hs rv lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 1 ζ lev I re J A ut cm K ie hk rv l x y g s0
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 D s07 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 2 ζ lev I B J A un uv cm K hs rv l x y g s1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 8 ζ lev I B N D J A uv F K h.q.hL h.q.hX hg hs rv y h.limit s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 4 ζ lev I B D re J A uv F K hs rv lmu xmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hX
  have K:=h.q.hi
  have M:=h.so
  have N:=h.q.hc
  have Q:=h.bi
  have R:=h.b0
  have S:=h.vCases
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 5 ζ lev R B M A uv N I hg high.eq hw high.w2 la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 6 ζ lev R B M A uv N I F hg high.eq hw high.w2 la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 7 ζ lev R B M A uv N I J hg ie high.eq hw la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 8 ζ lev K R B M A uv N I F J hg ie high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 9 ζ lev R B M A un uv N I hg ie high.eq la y t l x
   ·rcases splitGap53 U (by decide) (11) with s0|s0
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (10) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 10 ζ lev B h.q.ha D M A ut N I F hg high.eq la y t x s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 11 ζ lev M A ut N I F hg ie high.eq high.w2 la y t x s1 s2
     ·have s16:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk1 0 lev D hg high.eq t s0 s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 3 ζ lev K Q B M A uv cm I F ie g y t x s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 4 ζ lev Q B D M A ut cm I J high.w2 high.w5 g y t l
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 12 ζ lev Q B D A ut cm I F J high.eq high.w2 lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 13 ζ lev Q B D A ut cm I F J high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 5 ζ lev Q B D M A uv cm I F J high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 14 ζ lev K R B M A uv I F J high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 15 ζ lev K R B M A uv I J high.eq high.w2 la g cg y s0 s02
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 16 ζ lev Q B D A ut I F J high.eq high.w2 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=K;omega
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 17 ζ lev K Q D A ut I F J high.eq high.w2 g cg y s0 s11 s13
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 18 ζ lev K R B M A uv I F J high.eq high.w2 la g cg y s0
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 U (by decide) (31) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 19 ζ lev B D A av I high.eq high.w2 lm la g cg y s0 s02 s03 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 20 ζ lev Q M A ut cm I ie high.eq lm la y s0 s02 s03 s1 s2
    ·have s16:1≤e:=by have:=K;omega
     rcases splitGap53 U (by decide) (32) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 21 ζ lev Q D A ut cm I high.eq high.w2 y s0 s02 s03 s1 s11 s13 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 6 ζ lev K Q M A un uv cm I ie high.w2 g y s02 s03 s2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 22 ζ lev Q B D M A ut cm I F J high.eq high.w2 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 23 ζ lev Q B D M A uv I F J hg high.eq high.w2 lm la cg y
theorem siteP32x1x60:Rules53 .p 32 ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hi
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.q.he.2
  have N:=h.so
  have Q:=h.cz
  have R:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 7 ζ I K h.q.hs N A ue yn D Q erz kwz l x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 24 ζ lev I K h.q.hs N A ue yn D erz kwz l x qz y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 25 ζ lev I K h.q.hv.1 R A ur yn D Q F J erz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 26 ζ lev K h.q.hr R N A ur D F J erz az ar t qz y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 27 ζ lev K h.q.hr R N A ur D Q F J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 28 ζ lev I K M N A ue D Q F ez kwz t x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 29 ζ lev I K M N A ue D F J ez kwz t qz y B
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 30 ζ lev K h.q.hK M A uk D Q F J ez kwz t y B s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 31 ζ lev I K N A D Q F J ezr erz y B s0 s1 s2
     ·rcases step53 w (0) with s3|s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 0 ζ lev I K N A ut D Q F J t y B s0 s1 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 1 ζ lev I K M N A ut D Q F J t y B s0 s3
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 2 ζ lev I K N A uv ya D Q F J kz t y B s0 s11
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.q.he.2
  have M:=h.q.hv.2
  have N:=h.bi
  have Q:=h.cz
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 9 ζ lev D N K R A un uv I Q J F her t y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 10 ζ lev D N h.q.ha R A un uv ya cm Q J F her t y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 11 ζ lev D N M K R A uv I Q J F hg j y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 12 ζ lev D N M h.q.ha R A uv ya cm Q J F her j y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 13 ζ lev D N M K R A uv I Q F hg ef l y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 14 ζ lev D N M h.q.ha R A uv ya I Q F her t l y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 15 ζ lev D N K R A un uv I Q J F hg ef y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 16 ζ lev D N A un uv ya I Q J F ie hw ef her y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 0 ζ lev F I h.q.ha D h.q.hs J A ue ya N K hg hs lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 1 ζ lev I D J A un uv N K hg hs rv lmu xmu t y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 2 ζ lev F I h.q.ha re J A ue ya N K hg hs lmu xmu l y B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 3 ζ lev F I D J A ue N K hg hs rv xmu t l y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 4 ζ lev F I re J A ue ya cm K hs rv lmu xmu x y g B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 5 ζ lev F I D J A ue N K hg hs rv lmu xmu t y B s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 i 0 with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 17 ζ lev I re J A un ue cm K hs l x y g B s0 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 18 ζ lev I D re J A un ue cm K hs l x y g B s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 19 ζ lev I D re J A ue cm K hs rv l x y g B s1
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 20 ζ lev F I D J A ue cm K hs rv l x y g B s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 6 ζ lev F I h.q.hK h.q.ha D J A un ue ya N K h.q.hL hg hs hX y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 7 ζ lev F I D J A un ue N K hs rv lmu xmu g y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.cz
  have J:=h.q.hX
  have K:=h.so
  have M:=h.q.hc
  have N:=h.bi
  have Q:=h.vCases
  have R:=h.q.hv.1
  have S:=h.oddLimit
  have U:=h.b0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 21 ζ lev B D K A ue ya M I hg high.eq high.w2 lm la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 22 ζ lev B D K A uv ya M I F hg high.eq high.w2 lm la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 23 ζ lev B U D h.q.hs K A ut ya M I J hg high.eq la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 24 ζ lev B U D h.q.hs K A ut ya M I F J hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 25 ζ lev B U R D K A ut ya M I hg high.eq la y t l x
   ·rcases splitGap53 h.q.hp (by decide) (11) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 26 ζ lev U R D K A ut ya M I F hg high.eq la y t x s2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 27 ζ lev B U R K A ut M I F hg high.eq la y t x s0 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 28 ζ lev B N R D K A ut ya M I F hg high.eq y t x s3
     ·have s16:1≤e:=by have:=B;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 29 ζ lev B U K A ut ya M I F hg high.eq la y t x s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 30 ζ lev B N K A uv ya M I F high.eq high.w2 lm la y t x s0
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 31 ζ lev B N A ut ya cm I J ie high.eq high.w2 lm g y t l s0
    ·have s06:1≤e:=by have:=B;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 0 ζ lev B N D A ut ya cm I J high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 1 ζ lev B N A ut ya cm I F J ie high.eq high.w2 lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=B;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 2 ζ lev B N D A ut ya cm I F J high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 3 ζ lev B N K A un uv ya cm I F J high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 4 ζ lev B N D K A uv ya I F J high.w2 lm la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 5 ζ lev B N D K A ut ya I J high.w2 lm la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 6 ζ lev B N K A ut ya I F J high.w2 high.w5 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=B;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 7 ζ lev B N D A ut ya I F J high.eq high.w2 la cg y s0 s11 s13
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 8 ζ lev B D K A uv ya I F J high.eq high.w2 lm la g cg y s0
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 9 ζ lev B N K A ut ya cm I high.eq lm la g y s0 s02 s03 s1
    ·have s16:1≤e:=by have:=B;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 10 ζ lev B N D A ut ya I high.w2 lm la g cg y s02 s03 s11 s13
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 11 ζ lev B N D K A ut ya cm I F J high.w2 high.w5 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 12 ζ lev B N D K A uv ya cm I F J high.w2 high.w5 lm la cg y
theorem siteP32x2x60:Rules53 .p 32 ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.he.2
  have K:=h.bi
  have M:=h.cz
  have N:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk3 3 ζ B K A un ue D M ezr erz kwz t l x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 7 ζ lev B K A D ez ezr erz kz kwz t l x qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 3 ζ lev B K A un ue yn D M F I ezr erz t y h.oddLimit
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 8 ζ lev B K A cm F I ez ezr erz kz kwz t qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 9 ζ lev B K A un D M F I ez ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 10 ζ lev B K J A uv D M F ez kz kwz t x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 11 ζ lev B N A ue D F I ez ezr erz kwz t qz y
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 12 ζ lev J N A ut D M F I ez kz kwz t y s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 13 ζ lev B K J A uv D M F I ez kz y s0 s2
     ·rcases step53 w (0) with s3|s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 14 ζ lev B J N A ut D M F I y s0 s1 s2 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 15 ζ lev B h.b0 J N A ut D M F I y s0 s1 s3
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 16 ζ lev B K A uv D M F I ez kz t y s0 s16
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hv.2
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.so
  have N:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 8 ζ lev D h.bi h.q.hK B M A un uv cm K J F her y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 4 ζ lev D N h.q.ha B M A un uv cm K J F ef her y s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 9 ζ lev D N I B M A uv cm K J F ef her y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 5 ζ lev D N I h.q.ha B M A uv cm K J F her j y s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 9 ζ lev D N I B M A uv cm K J F ef her y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 6 ζ lev D N I B M A un av h.q.hc K F hg t l y s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 10 ζ lev D h.bi I B A uv cm K J F hw ef gr t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hv.2
  have I:=h.so
  have J:=h.cz
  have K:=h.b0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 13 ζ lev D K F Q B I A uv N J hg hs lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 7 ζ lev K F B I A un uv N J hg hs lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 14 ζ lev D K F Q B I A uv N J hg hs xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 8 ζ lev D K F B I A uv N J hg hs xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 15 ζ lev D K Q B I A uv ue cm J hs rv lmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 9 ζ lev D K F B I A uv N J hg hs lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 i 0 with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 11 ζ lev h.bi re I A un ue cm J hk l x y g s0 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 12 ζ lev K B re I A ut cm J hs l x y g s1 s2
     ·rcases step53 w (1) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 13 ζ lev K B re I A ut cm J l x y g s0 s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 14 ζ lev K B re I A ut cm J hs l x y g s0 s2
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 B s07 s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 15 ζ lev D h.bi F I A uv cm J hk l x y g s1 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 16 ζ lev h.bi F B I A ut cm J hs l x y g s03 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 16 ζ lev D K Q B I A un uv N J h.q.hL h.q.hX hg hs rv y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 10 ζ lev D K B I A un uv cm J hs rv lmu xmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.cz
  have K:=h.q.hi
  have M:=h.so
  have N:=h.b0
  have Q:=h.bi
  have R:=h.q.hc
  have S:=h.q.hp
  have U:=h.vCases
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 11 ζ lev N D B M A uv R J hg high.eq hw la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 12 ζ lev N D B M A uv R J F hg high.eq hw la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 13 ζ lev N D B M A uv R J I hg high.eq hw la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 14 ζ lev K N D B M A uv R J F I hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 15 ζ lev N D B M A un uv R J hg high.eq la y t l x
   ·rcases splitGap53 S (by decide) (11) with s0|s0
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 S (by decide) (10) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 0 lev N h.q.hv.1 D h.q.ha B M hg high.eq t s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 16 ζ lev N B M A ut cm J F high.eq la g y t x s1 s2
     ·have s16:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk1 0 lev B hg high.eq t s0 s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 17 ζ lev K N D B M A uv cm J F g y t x s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 17 ζ lev K Q B M A ut cm J I high.w2 lm la g y t l
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 18 ζ lev Q B A ut av cm J F I high.eq high.w2 lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 19 ζ lev K Q B A ut cm J F I high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 18 ζ lev K Q B A un uv cm J F I high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 20 ζ lev K N D B M A uv J F I high.eq la g cg y s0
   ·rcases splitGap53 S (by decide) (22) with s1|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 21 ζ lev N D B M A ut J I high.eq la g cg y s0 s02 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 22 ζ lev N D B M A un uv J I high.eq la cg y s0 s02 s1
   ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 S (by decide) (20) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 23 ζ lev Q D h.q.ha B A ut J F I high.w2 high.w5 lm cg y s0 s2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 19 ζ lev K Q A ut J F I high.w2 high.w5 g cg y s0 s1 s4
       ·rcases step53 i 0 with s5|s5
        ·rcases step53 a (0) with s6|s6
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 24 ζ lev K Q A ut J F I high.eq lm g cg y s0 s1 s2 s6
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 25 ζ lev Q B A ut J F I high.eq lm g cg y s0 s1 s5 s6
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 17 ζ lev Q A ut ay J F I high.eq lm g cg y s0 s1 s2 s3 s5
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 18 ζ lev Q D B A ut ya J F I high.eq lm g cg y s0 s1 s3
    ·have s16:1≤e:=by have:=K;omega
     rcases splitGap53 S (by decide) (21) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 20 ζ lev K Q B A ut J F I high.w2 g cg y s0 s1 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 26 ζ lev K Q B A uv J F I high.eq high.w2 g cg y s0 s11 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 27 ζ lev K N D B M A uv J F I high.eq la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 28 ζ lev K N B M A uv cm J high.eq high.w2 la g y s0 s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 29 ζ lev K B M A ut uv cm J F I high.eq high.w2 la g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 30 ζ lev N D B M A uv J F I high.eq hw high.w2 la g cg y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 36000000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
theorem caseP32x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .p 32 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have rpay71ScoreCaseP32x60x824:=prices ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseP32x60x824⟩
  norm_num[Line53.total,Line53.offset] at rpay71ScoreCaseP32x60x824
  have rpay71ScoreCaseP32x60x828p2r0:=prices ⟨11603378527,801690764,-10210967464,2589478744,2516006888,-5105485232,-1718838845,0,318592034,6996732661,0,20000000200,-1225842646,316709592,85007750,19747575,137761520⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71ScoreCaseP32x60x828p2r0⟩
  norm_num[Line53.total,Line53.offset] at rpay71ScoreCaseP32x60x828p2r0
  have mn:=band.mn
  norm_num at mn
  have p0:=prices ⟨208886676,109817879,-415363707,100737469,106944434,-97864184,-64681041,0,6327776,44851929,0,5000000000,-52198629,13765039,3525289,1745602,5476782⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x0x60⟩
  norm_num[Line53.total,Line53.offset] at p0
  have p1:=prices ⟨1520269646,1086464867,-1276942795,439809118,623376032,-278787106,-393115467,-115130273,62319272,0,0,5000000000,-205974338,22407424,6025724,25981638,17321092⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨151304885,119959276,-302609309,71572176,79732529,-151304665,-42853124,0,1588771,0,0,5000000000,-39939497,1948290,3364455,1363816,3933651⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteP32x2x60⟩
  norm_num[Line53.total,Line53.offset] at p2
  have c0:=prices ⟨100000360,350,-93793538,40168130,37411939,-18425859,-25410020,0,2699190,50,0,150000500,-18088661,0,1234611,165093,2142625⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableP32_0_63⟩
  norm_num[Line53.total,Line53.offset] at c0
  have c1:=prices ⟨313513874,156757107,-245700146,59354617,63496056,-28343495,-34990237,0,3129308,50,0,150000500,-34793326,0,2985078,853988,3381850⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stableP32_1_63⟩
  norm_num[Line53.total,Line53.offset] at c1
  have fresh:=prices ⟨35266273,2633261,-30632811,7771427,7545578,-3762993,-4777243,0,434234,50,0,5000000000,-3836951,20,298273,25436,427934⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stP32rangex65⟩
  norm_num[Line53.total,Line53.offset] at fresh
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have P32variationi0b268:=prices ⟨55502320,95342122,-143797368,34764203,37135081,-71898684,-20737866,0,2292444,64318174,0,5000000000,-20320583,20,1728489,518347,1975273⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP32variationi0b2x68⟩
    norm_num[Line53.total,Line53.offset] at P32variationi0b268
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p11,b.p14,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.short41b,p0,p2,c0]
    · rcases band.layer32 rfl with next69|next69|next69
      · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
        ·linarith only[gate.short63,b.n0,b.n1,b.p8,b.p9,b.p11,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,mn,u70a,rpay71ScoreCaseP32x60x828p2r0]
        · linarith only[gate.wr72,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,next69,u70c]
        · linarith only[u70a,next69]
        · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short41b,band.cc,band.xx,fee,fresh,P32variationi0b268,u70a,u70b]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,gate.short41b,band.cc,band.xx,fee,p2,next69]
      · linarith only[gate.wr72,b.n0,b.n1,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,P32variationi0b268,next69]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c0]
    ·linarith only[gate.wr72,b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x824,p2,c1]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1,fresh]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c0]
    ·rcases band.layer32 rfl with step710|step710|step710
     ·linarith only[gate.short41b,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,p0,c0,step710]
     ·linarith only[gate.short41b,b.n0,b.n3,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,band.zn,fee,p2,step710]
     ·linarith only[gate.short41b,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,p0,c0,step710]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1]
    · linarith only[b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r2,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,p2,c0]
    · rcases band.layer32 rfl with short|tall|step
      · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
        ·linarith only[gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,mn,u70a,rpay71ScoreCaseP32x60x828p2r0]
        ·linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,short,u70c]
        · linarith only[u70a,short]
        · linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,short,u70b]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cc,band.xx,fee,gate.short41b,p2,tall]
      · linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cc,band.xx,fee,p2,P32variationi0b268,step]
    · left
      linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1]
  · rw[max_eq_right cut] at fee
    have P32variationi0b268:=prices ⟨55502320,95342122,-143797368,34764203,37135081,-71898684,-20737866,0,2292444,64318174,0,5000000000,-20320583,20,1728489,518347,1975273⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP32variationi0b2x68⟩
    norm_num[Line53.total,Line53.offset] at P32variationi0b268
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,c0,P32variationi0b268]
    · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
      · linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,cut,u70a]
      · linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,cut,u70b,u70c]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,p2,cut,u70a]
      · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,gate.short41b,band.cc,band.xx,fee,mn,fresh,cut,P32variationi0b268,u70a,u70b]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,c0]
    ·linarith only[gate.wr72,b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x824,mn,p2,c1,cut]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,c1,fresh,P32variationi0b268]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,c1]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,c0]
    ·rcases band.layer32 rfl with step710|step710|step710
     ·linarith only[gate.short41b,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,p0,c0,cut,step710]
     ·linarith only[gate.short41b,b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,p2,cut,band.mn,step710]
     ·linarith only[gate.short41b,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,p0,c0,cut,step710]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,c1]
    · linarith only[b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,p2,c0]
    · rcases band.layer32 rfl with short|tall|step
      · rcases rangeJoin32x70 band with u70a|⟨u70a,u70b,u70c⟩|u70a|⟨u70a,u70b⟩
        ·linarith only[gate.short63,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,fee,mn,cut,u70a,rpay71ScoreCaseP32x60x828p2r0]
        ·linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,cut,short,u70c]
        · linarith only[u70a,short]
        · linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,rpay71ScoreCaseP32x60x828p2r0,mn,cut,short,u70b]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall]
      · linarith only[gate.wr72,b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,band.cc,band.xx,fee,mn,p2,cut,P32variationi0b268,step]
    · left
      linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,c1]
