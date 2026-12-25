import ProximityPrize.SubmissionBinaryLower.PriceCaseP32y60
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.PointA6463

set_option linter.all false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1520269646 (.sub (.v 0) (.v 1))) (.mul 1086464867 (.v 1))) (.mul (-1276942795) (.v 2))) (.mul 439809118 (.v 3))) (.mul 623376032 (.sub (.v 4) (.v 5)))) (.mul (-278787106) (.v 6))) (.mul (-393115467) (.sub (.v 7) (.v 5)))) (.mul (-115130273) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 62319272 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 22407424 (.v 10))) (.mul 6025724 (.v 11))) (.mul 25981638 (.v 12))) (.mul 17321092 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr16:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1520269646 (.sub (.v 0) (.v 1))) (.mul 1086464867 (.v 1))) (.mul (-1276942795) (.v 2))) (.mul 439809118 (.v 3))) (.mul 623376032 (.sub (.v 4) (.v 5)))) (.mul (-278787106) (.v 6))) (.mul (-393115467) (.sub (.v 7) (.v 5)))) (.mul (-115130273) (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 62319272 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 22407424 (.v 10))) (.mul 6025724 (.v 11))) (.mul 25981638 (.v 12))) (.mul 17321092 (.v 13))) (.k 0)
private noncomputable def fr17:FQ.R:=.eq (.v 14) (.k 32)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr19:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def fr20:FQ.R:=.le (.mul 0 (.v 14)) (.v 13)
private noncomputable def fr21:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr24:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr25:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def fr26:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def fr27:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr28:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fr29:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr30:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr31:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr32:FQ.R:=.le (.mul 2 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr33:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fr34:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr36:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fr37:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fr38:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def fr39:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr40:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 14))
private noncomputable def fr42:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr43:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def fr44:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr45:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr46:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr47:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 14) (-3))
private noncomputable def fr48:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr49:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr51:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr52:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr53:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr54:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr55:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1520269646 (.sub (.v 0) (.v 1))) (.mul 1086464867 (.v 1))) (.mul (-1276942795) (.v 2))) (.mul 439809118 (.v 3))) (.mul 623376032 (.sub (.v 4) (.v 5)))) (.mul (-278787106) (.v 6))) (.mul (-393115467) (.sub (.v 7) (.v 5)))) (.mul (-115130273) (.sub (.add (.sub (.v 16) (.v 17)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 62319272 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-205974338) (.v 15))) (.mul 22407424 (.v 10))) (.mul 6025724 (.v 11))) (.mul 25981638 (.v 12))) (.mul 17321092 (.v 13))) (.k 0)
private noncomputable def fr56:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr57:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fr58:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr59:FQ.R:=.le (.sub (.v 16) (.v 17)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr60:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr61:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr62:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr63:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 8)
private noncomputable def fr64:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr65:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr66:FQ.R:=.le (.v 14) (.v 15)
private noncomputable def fr67:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr68:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr69:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr70:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr71:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr72:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr73:FQ.R:=.le (.sub (.v 18) (.v 14)) (.v 11)
private noncomputable def fr74:FQ.R:=.le (.sub (.v 18) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr75:FQ.R:=.le (.v 18) (.v 14)
private noncomputable def fr76:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def fr77:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr78:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr79:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr80:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr81:FQ.R:=.le (.mul 2 (.v 14)) (.v 11)
private noncomputable def fr82:FQ.R:=.le (.mul 1 (.v 14)) (.v 13)
private noncomputable def fr83:FQ.R:=.le (.v 18) (.mul 2 (.v 14))
private noncomputable def fr84:FQ.R:=.le (.v 14) (.v 12)
private noncomputable def fr85:FQ.R:=.le (.mul 6 (.v 14)) (.v 13)
private noncomputable def fr86:FQ.R:=.eq (.v 15) (.v 14)
private noncomputable def fr87:FQ.R:=.le (.v 18) (.mul 3 (.v 14))
private noncomputable def fr88:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr89:FQ.R:=.le (.mul 3 (.v 14)) (.v 12)
private noncomputable def fr90:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr91:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr92:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 18))) (.v 13)
private noncomputable def fr93:FQ.R:=.le (.mul 2 (.v 14)) (.v 15)
private noncomputable def fr94:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 16)) (.v 4))
private noncomputable def fr95:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr96:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr97:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr98:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 14))
private noncomputable def fr99:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 14))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr101:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 14))
private noncomputable def fr102:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 14))
private noncomputable def fr103:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 14))
private noncomputable def fr104:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr105:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr106:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr107:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr108:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr109:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr110:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr111:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr112:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr113:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 14))
private noncomputable def fr114:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr115:FQ.R:=.le (.mul 8 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr116:FQ.R:=.eq (.v 15) (.mul 2 (.v 14))
private noncomputable def fr117:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr118:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 14))
private noncomputable def fr119:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 14))
private noncomputable def fr120:FQ.R:=.le (.mul 11 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr121:FQ.R:=.eq (.v 15) (.mul 3 (.v 14))
private noncomputable def fr122:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr123:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 14))
private noncomputable def fr124:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 14))
private noncomputable def fr125:FQ.R:=.le (.mul 17 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr126:FQ.R:=.le (.mul 4 (.v 14)) (.v 8)
private noncomputable def fr127:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 (.sub (.v 0) (.v 1))) (.mul 119959276 (.v 1))) (.mul (-302609309) (.v 2))) (.mul 71572176 (.v 3))) (.mul 79732529 (.sub (.v 4) (.v 5)))) (.mul (-151304665) (.v 6))) (.mul (-42853124) (.sub (.v 7) (.v 5)))) (.mul 1588771 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 1948290 (.v 10))) (.mul 3364455 (.v 11))) (.mul 1363816 (.v 12))) (.mul 3933651 (.v 13))) (.k 0)
private noncomputable def fr128:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr129:FQ.R:=.le (.sub (.k 0) (.v 14)) (.v 8)
private noncomputable def fr130:FQ.R:=.le (.mulr (.v 14) (-2)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr131:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr132:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 151304885 (.sub (.v 0) (.v 1))) (.mul 119959276 (.v 1))) (.mul (-302609309) (.v 2))) (.mul 71572176 (.v 3))) (.mul 79732529 (.sub (.v 4) (.v 5)))) (.mul (-151304665) (.v 6))) (.mul (-42853124) (.sub (.v 7) (.v 5)))) (.mul 1588771 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-39939497) (.v 15))) (.mul 1948290 (.v 10))) (.mul 3364455 (.v 11))) (.mul 1363816 (.v 12))) (.mul 3933651 (.v 13))) (.k 0)
private noncomputable def fr133:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr134:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr135:FQ.R:=.le (.mul 3 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr136:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 11)
private noncomputable def fr137:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr138:FQ.R:=.le (.v 17) (.v 14)
private noncomputable def fr139:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr140:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 11)
private noncomputable def fr141:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr142:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def fr143:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr144:FQ.R:=.le (.v 17) (.mul 2 (.v 14))
private noncomputable def fr145:FQ.R:=.le (.v 16) (.mul 2 (.v 14))
private noncomputable def fr146:FQ.R:=.le (.v 16) (.mul 3 (.v 14))
private noncomputable def fr147:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr148:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr149:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr150:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr151:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr152:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr153:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr154:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr155:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr156:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr157:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr158:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 17))) (.v 13)
private noncomputable def fr159:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr160:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr161:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr162:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr163:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr164:FQ.R:=.le (.v 7) (.v 8)
private noncomputable def fr165:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 4))
private noncomputable def fr166:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.v 7))
private noncomputable def fr167:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr168:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr169:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def fr170:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr171:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def fr172:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 1))
private noncomputable def fr173:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def fr174:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def fr175:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr176:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr177:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr179:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr180:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr181:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr182:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr183:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr184:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr185:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr186:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr187:FQ.R:=.le (.mul 4 (.v 14)) (.v 15)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr151,fr152,fr153],[1,1,1]⟩,⟨[fr155,fr156,fr157],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr169,fr170,fr171,fr172,fr173,fr174,fr175,fr176],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem frk1:FQ.allOk 7 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr161,fr100,fr22,fr65,fr5,fr162,fr163,fr164,fr165,fr166,fr167],[(-7),2,14,6,6,10,2,12,(-6),1,10]⟩]
private theorem frk2:FQ.allOk 10 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr127,fr1,fr2,fr5,fr56,fr6,fr8,fr9,fr44,fr10,fr11,fr128,fr12,fr13,fr14],[2,11067851,62691218,10000000000,73758629,21,3177542,3896580,73758709,228850600,80,(-143144272),6728910,2727632,7867302]⟩]
private theorem frk3:FQ.allOk 14 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr127,fr17,fr1,fr2,fr5,fr8,fr35,fr44,fr10,fr53,fr11,fr128,fr12,fr13,fr19,fr20],[2,(-3896580),47947155,62691218,10000000000,3177542,73758608,36879405,191971317,36879283,36879405,(-69385664),6728910,2727632,3896580,7867302]⟩,⟨[fr127,fr17,fr1,fr2,fr5,fr129,fr25,fr26,fr35,fr44,fr10,fr53,fr11,fr27,fr19,fr20],[2,(-5881280),47947155,62691218,10000000000,3177542,6728910,2727632,73758608,36879405,191971317,36879283,36879405,(-17346416),3896580,7867302]⟩,⟨[fr127,fr17,fr1,fr2,fr5,fr56,fr8,fr9,fr25,fr26,fr35,fr44,fr10,fr11,fr32,fr33],[4,(-24368258),22135744,125382436,20000000000,147517132,6355084,7793160,13457820,5455264,84,147517376,457701200,244,71572115,15734604]⟩,⟨[fr127,fr17,fr1,fr2,fr34,fr5,fr51,fr8,fr9,fr25,fr35,fr53,fr11,fr36,fr37,fr38],[4,(-29350237),22135500,125382436,457701444,20000000000,147517620,6355084,7793160,13457820,147517216,457701200,147517620,79732529,5455264,15734604]⟩,⟨[fr127,fr17,fr1,fr4,fr5,fr6,fr8,fr25,fr26,fr35,fr44,fr10,fr11,fr36,fr19,fr20],[12,(-60081529),1091601416,376147308,60000000000,103247740,19065252,40373460,16365792,1298094004,169652560,244661676,545799868,109807093,23379480,47203812]⟩,⟨[fr127,fr17,fr34,fr4,fr5,fr48,fr8,fr9,fr25,fr26,fr35,fr53,fr11,fr41,fr42,fr43],[4,(-219428874),479836944,125382436,19926241190,73758810,6355084,7793160,13457820,5455264,545799708,81553892,693318048,169102423,15734604,420417992]⟩,⟨[fr127,fr17,fr1,fr2,fr34,fr5,fr51,fr8,fr9,fr25,fr26,fr35,fr53,fr42,fr45,fr47],[1,9355103,42413280,31345609,77545956,5000000000,36879405,1588771,1948290,3364455,1363816,36879304,114425300,3933651,36879405,6779630]⟩,⟨[fr127,fr17,fr1,fr34,fr4,fr5,fr48,fr8,fr9,fr25,fr26,fr42,fr45,fr46,fr130,fr49],[2,84003548,114536116,125382356,62691218,9963120595,36879405,3177542,3896580,6728910,2727632,7867302,177226974,354453746,12307781,40776946]⟩,⟨[fr127,fr17,fr1,fr100,fr34,fr4,fr5,fr48,fr8,fr9,fr25,fr26,fr42,fr45,fr46,fr50],[2,59387986,40689430,24615562,174613480,87306780,9963120595,36879405,3177542,3896580,6728910,2727632,7867302,127995850,255991498,33069740]⟩,⟨[fr127,fr17,fr1,fr2,fr5,fr51,fr8,fr9,fr25,fr26,fr35,fr53,fr41,fr42,fr45,fr131],[1,16134733,42413280,31345609,5000000000,36879405,1588771,1948290,3364455,1363816,36879304,114425300,6779630,3933651,36879405,77545956]⟩]
private theorem frk4:FQ.allOk 15 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[48,1000538158,12190205940,116888258,8632423452,228947493792,912,2685436991,2991325056,1075556352,13381780176,3378437728,289234752,1247118624,831412416,8211690095]⟩,⟨[fr132,fr17,fr1,fr2,fr39,fr34,fr4,fr5,fr56,fr51,fr63,fr9,fr25,fr26,fr57,fr42,fr60],[1,(-13539798),13477133,4227089,33069740,106482103,27118520,5000000000,157255824,194135229,1588771,1948290,3364455,1363816,44822562,3933651,19175363]⟩,⟨[fr132,fr17,fr1,fr100,fr65,fr34,fr4,fr5,fr51,fr63,fr9,fr25,fr26,fr68,fr57,fr33,fr60],[1,(-22207366),140289774,4440479,122585552,90747499,28719052,5000000000,36879405,1588771,1948290,3364455,1363816,7067036,53490130,3933651,19175363]⟩,⟨[fr132,fr17,fr1,fr2,fr65,fr34,fr5,fr51,fr63,fr9,fr25,fr26,fr71,fr68,fr134,fr135,fr33],[2,(-40378773),750779866,59748576,519689240,299666688,10000000000,73758810,3177542,3896580,6728910,2727632,217080032,2942642,76701452,34314767,7867302]⟩,⟨[fr132,fr17,fr2,fr80,fr4,fr5,fr56,fr6,fr63,fr9,fr147,fr88,fr89,fr85,fr86,fr46,fr49],[1,(-1211677),31345589,31345429,20,5000000000,83079831,119959236,1588771,1948290,(-71572136),3364455,1363816,3933651,38350726,302609229,114425240]⟩,⟨[fr132,fr17,fr100,fr34,fr80,fr4,fr5,fr48,fr63,fr9,fr72,fr88,fr89,fr85,fr86,fr148,fr50],[4,(-4846708),17761916,605218458,202,143144352,19926241190,73758810,6355084,7793160,159464957,13457820,5455264,15734604,153402904,302608387,450126727]⟩,⟨[fr132,fr17,fr100,fr34,fr80,fr4,fr5,fr48,fr63,fr9,fr88,fr89,fr85,fr86,fr46,fr90,fr149],[2,(-2423354),8880958,143144272,159465058,71572176,9963120595,36879405,3177542,3896580,6728910,2727632,7867302,76701452,318929914,87893242,14134072]⟩,⟨[fr132,fr17,fr100,fr34,fr80,fr4,fr5,fr48,fr63,fr9,fr72,fr88,fr89,fr85,fr86,fr46,fr150],[6,(-7270062),26642874,605219300,302608690,214716528,29889361785,110638215,9532626,11689740,87893242,20186730,8182896,23601906,230104356,605216774,221277510]⟩,⟨[fr132,fr17,fr1,fr2,fr65,fr4,fr5,fr51,fr63,fr9,fr147,fr88,fr89,fr85,fr86,fr154,fr49],[1,(-1211677),385689060,31345589,265729824,20,5000000000,36879405,1588771,1948290,(-71572136),3364455,1363816,3933651,38350726,151304665,114425240]⟩,⟨[fr132,fr17,fr2,fr65,fr34,fr4,fr5,fr48,fr63,fr9,fr72,fr88,fr89,fr85,fr86,fr109,fr50],[12,(-14540124),89137841,569693144,1815655980,287009467,59778723570,221276430,19065252,23379480,478395174,40373460,16365792,47203812,460208712,142423589,1350381090]⟩,⟨[fr132,fr17,fr1,fr100,fr65,fr34,fr4,fr5,fr51,fr63,fr9,fr25,fr86,fr20,fr103,fr13,fr110],[3,147579446,450127267,20388473,339488512,228850480,114425300,15000000000,110638215,4766313,5844870,10093365,115052178,11800953,3533518,4091448,225063515]⟩,⟨[fr132,fr17,fr1,fr2,fr34,fr5,fr56,fr51,fr63,fr9,fr25,fr26,fr95,fr114,fr86,fr33,fr115],[6,(-130881592),33203856,188073654,752736200,30000000000,399090124,620366554,9532626,11689740,20186730,8182896,298822325,77545895,540287936,23601906,107358264]⟩,⟨[fr132,fr17,fr1,fr2,fr5,fr48,fr9,fr25,fr26,fr95,fr114,fr116,fr117,fr38,fr120,fr46,fr180],[6,(-16608698),33203856,188073654,29889361785,110638215,11689740,20186730,8182896,298822325,77545895,540287936,(-9532626),23601906,107358264,620366554,752736200]⟩,⟨[fr132,fr17,fr1,fr2,fr34,fr5,fr48,fr9,fr25,fr26,fr95,fr116,fr117,fr38,fr120,fr112,fr185],[2,(-212325286),11067952,62691218,457701120,9963120595,36879405,3896580,6728910,2727632,228850600,76701452,(-3177542),7867302,35786088,(-310183782),155091790]⟩]
private theorem frk5:FQ.allOk 16 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr16,fr17,fr1,fr2,fr3,fr4,fr5,fr6,fr18,fr8,fr10,fr11,fr12,fr13,fr19,fr20,fr21],[48,(-1075556352),1000538158,12190205940,116888258,8632423452,228947493792,912,2685436991,2991325056,13381780176,3378437728,289234752,1247118624,1075556352,831412416,8211690095]⟩,⟨[fr16,fr17,fr1,fr2,fr22,fr23,fr5,fr24,fr18,fr8,fr9,fr25,fr26,fr10,fr27,fr28,fr21],[4,(-14),93118868,1735219116,1555625500,2216549916,19078957816,38,19,249277088,89629696,24102896,103926552,3331698340,(-439809118),69284368,460521111]⟩,⟨[fr16,fr17,fr2,fr29,fr23,fr4,fr5,fr24,fr8,fr25,fr26,fr10,fr30,fr31,fr27,fr19,fr20,fr21],[4,(-198886991),1538027470,197191684,1044353874,197191646,19078957816,38,249277088,24102896,103926552,2159502298,290310552,290310552,(-341213295),89629696,69284368,460521092]⟩,⟨[fr16,fr17,fr2,fr29,fr23,fr4,fr5,fr24,fr8,fr9,fr25,fr26,fr10,fr30,fr31,fr32,fr33,fr21],[4,(-34764382),1538027470,197191684,1044353874,197191646,19078957816,38,249277088,89629696,24102896,103926552,2159502298,290310552,290310552,341213295,69284368,460521092]⟩,⟨[fr16,fr17,fr1,fr2,fr34,fr4,fr5,fr6,fr8,fr9,fr25,fr35,fr11,fr36,fr37,fr38,fr21],[12,(-379551849),2275876784,1873959008,1348924864,3331698340,57236873448,228,747831264,268889088,72308688,1996520180,3331698340,1179346401,311779656,207853104,1381563276]⟩,⟨[fr16,fr17,fr1,fr2,fr34,fr4,fr5,fr6,fr8,fr25,fr26,fr35,fr11,fr36,fr19,fr20,fr21],[12,(-752367489),2275876784,1873959008,1348924864,3331698340,57236873448,228,747831264,72308688,311779656,1996520180,3331698340,1179346401,268889088,207853104,1381563276]⟩,⟨[fr16,fr17,fr2,fr39,fr34,fr5,fr40,fr8,fr9,fr25,fr26,fr35,fr11,fr41,fr42,fr21,fr43],[2,(-1300222526),867609558,1665849132,604133646,9539478908,38,124638544,44814848,12051448,51963276,2553885590,2600445062,812026815,34642184,230260546,2600445024]⟩,⟨[fr16,fr17,fr1,fr2,fr4,fr5,fr8,fr9,fr25,fr26,fr44,fr10,fr42,fr21,fr45,fr46,fr47],[2,256265086,600696970,313472060,554137498,9539478908,124638544,44814848,12051448,51963276,19,3436676,34642184,230260546,554137517,330462208,22522006]⟩,⟨[fr16,fr17,fr1,fr2,fr4,fr5,fr48,fr8,fr9,fr25,fr26,fr41,fr42,fr21,fr45,fr46,fr49],[2,278787092,604133646,313472060,554137498,9539478889,19,124638544,44814848,12051448,51963276,22522006,34642184,230260546,557574212,337335598,3436676]⟩,⟨[fr16,fr17,fr1,fr2,fr34,fr4,fr5,fr48,fr8,fr9,fr25,fr26,fr41,fr42,fr21,fr45,fr50],[8,777812770,1741863388,916552642,674671196,2553885590,38157915556,76,498554176,179259392,48205792,207853104,258755823,138568736,921042184,1555625652,998260090]⟩,⟨[fr16,fr17,fr1,fr2,fr4,fr5,fr51,fr52,fr8,fr9,fr25,fr26,fr53,fr41,fr42,fr21,fr45,fr54],[2,194453202,604133646,478703164,388906394,9539478908,38,84333890,124638544,44814848,12051448,51963276,499129988,64688951,34642184,145926656,557574212,84333890]⟩,⟨[fr127,fr17,fr1,fr2,fr5,fr56,fr6,fr18,fr8,fr9,fr25,fr26,fr44,fr10,fr27,fr28,fr21],[2,(-8),11067851,62691218,10000000000,73758629,21,40,3177542,3896580,6728910,2727632,73758709,228850600,(-35786088),7867302,40]⟩,⟨[fr132,fr17,fr1,fr100,fr61,fr34,fr4,fr5,fr56,fr51,fr63,fr9,fr25,fr26,fr68,fr57,fr42,fr64],[1,(-10899305),17704222,12307781,19175363,106482103,41012897,5000000000,91116344,127995749,1588771,1948290,3364455,1363816,2640493,42182069,3933651,19175363]⟩,⟨[fr132,fr17,fr1,fr100,fr65,fr61,fr34,fr4,fr5,fr51,fr63,fr9,fr25,fr26,fr57,fr67,fr33,fr64],[6,(-44434417),631799452,79127672,525574120,115052178,649454590,267201326,30000000000,221276430,9532626,11689740,20186730,8182896,258373400,26242399,23601906,115052178]⟩,⟨[fr132,fr17,fr1,fr100,fr65,fr34,fr4,fr5,fr56,fr133,fr8,fr9,fr26,fr66,fr69,fr12,fr33,fr64],[2,(-12792916),73758968,43600784,90025204,302609330,106292002,10000000000,196317408,90025406,3177542,3896580,2727632,100171818,17359913,6728910,7867302,90025406]⟩,⟨[fr132,fr17,fr100,fr65,fr34,fr4,fr5,fr56,fr51,fr8,fr9,fr66,fr72,fr140,fr141,fr142,fr76,fr143],[6,(-332963043),26642874,228849520,907827990,214716528,30000000000,450127504,671403934,9532626,11689740,660617078,14134072,20186730,8182896,196693889,23601906,225063515]⟩,⟨[fr132,fr17,fr1,fr100,fr65,fr34,fr4,fr5,fr51,fr8,fr9,fr66,fr72,fr141,fr145,fr81,fr82,fr143],[6,(-274465414),450127504,26642874,678977024,907827990,214716528,30000000000,221276430,9532626,11689740,660617078,14134072,8182896,216880619,20186730,23601906,225063515]⟩,⟨[fr132,fr17,fr1,fr100,fr65,fr34,fr4,fr5,fr51,fr8,fr9,fr66,fr72,fr140,fr141,fr146,fr85,fr143],[6,(-175594325),450127504,26642874,678977024,907827990,214716528,30000000000,221276430,9532626,11689740,660617078,14134072,20186730,8182896,196693889,23601906,225063515]⟩,⟨[fr132,fr17,fr1,fr100,fr34,fr4,fr5,fr56,fr51,fr63,fr9,fr72,fr78,fr140,fr141,fr93,fr159,fr143],[3,(-25544916),35065317,13321437,453913995,107358264,15000000000,40508358,151146573,4766313,5844870,7067036,149490077,10093365,4091448,36094698,11800953,37786719]⟩,⟨[fr132,fr17,fr100,fr65,fr34,fr4,fr5,fr51,fr8,fr9,fr66,fr94,fr160,fr97,fr33,fr98,fr12,fr37],[30,(-753605926),2004393324,1594375736,3188758702,243999098,150000000000,1106382150,47663130,58448700,1502577586,(-1350381248),790,1350381248,118009530,260398853,100933650,40914480]⟩,⟨[fr132,fr17,fr100,fr65,fr34,fr4,fr5,fr51,fr8,fr9,fr25,fr66,fr94,fr160,fr97,fr33,fr99,fr13],[30,(-433187903),2004393324,1594375736,3188758702,243999098,150000000000,1106382150,47663130,58448700,100933650,1502577586,(-1350381248),790,1350381248,118009530,260398853,40914480]⟩,⟨[fr132,fr17,fr100,fr65,fr34,fr4,fr5,fr51,fr8,fr9,fr26,fr66,fr94,fr160,fr97,fr33,fr69,fr12],[30,(-191893740),2004393324,1594375736,3188758702,243999098,150000000000,1106382150,47663130,58448700,40914480,1502577586,(-1350381248),790,1350381248,118009530,260398853,100933650]⟩,⟨[fr132,fr17,fr1,fr100,fr65,fr34,fr4,fr5,fr51,fr8,fr9,fr25,fr26,fr66,fr94,fr97,fr28,fr101],[2,(-12305999),158,133626190,106291800,212583924,16266596,10000000000,73758810,3177542,3896580,6728910,2727632,100171818,(-90025406),90025406,7867302,17359913]⟩,⟨[fr132,fr17,fr100,fr65,fr34,fr4,fr5,fr56,fr51,fr8,fr9,fr66,fr94,fr97,fr38,fr102,fr12,fr37],[2,(-12269930),133626190,106291642,212583924,16266596,10000000000,158,73758968,3177542,3896580,100171818,(-90025406),90025406,7867302,17359913,6728910,2727632]⟩,⟨[fr132,fr17,fr100,fr34,fr4,fr5,fr48,fr63,fr9,fr25,fr94,fr97,fr86,fr20,fr103,fr13,fr46,fr168],[12,332160689,376590572,1062920260,310182860,59778723570,221276430,19065252,23379480,40373460,(-221277510),221277510,17653692,47203812,51013657,16365792,1505470228,531458210]⟩,⟨[fr132,fr17,fr1,fr2,fr34,fr4,fr5,fr48,fr63,fr9,fr26,fr95,fr96,fr97,fr86,fr20,fr111,fr12],[48,(-313522058),1196180982,574036674,7262622304,930550134,239114894280,885105720,76261008,93517920,65463168,2700760362,404,1212,1840833232,188815248,(-393590439),161493840]⟩,⟨[fr132,fr17,fr2,fr34,fr5,fr48,fr133,fr63,fr9,fr25,fr26,fr94,fr95,fr96,fr86,fr33,fr113,fr46],[6,(-23523328),188073654,719532344,29939167569,60832431,33203856,9532626,11689740,20186730,8182896,531683082,154868718,188295646,540287936,23601906,(-107358264),1162977126]⟩,⟨[fr132,fr17,fr1,fr2,fr34,fr5,fr48,fr63,fr9,fr25,fr26,fr94,fr95,fr86,fr33,fr113,fr112,fr108],[6,(-23523328),188295646,188073654,907827990,29889361785,110638215,9532626,11689740,20186730,8182896,155091790,531460010,540287936,23601906,(-107358264),(-310184186),155091790]⟩,⟨[fr132,fr17,fr1,fr100,fr65,fr34,fr4,fr5,fr51,fr9,fr25,fr26,fr94,fr97,fr116,fr117,fr38,fr118],[2,(-22540725),158,133626190,106291800,212583924,16266596,10000000000,73758810,3896580,6728910,2727632,(-90025406),90025406,(-103349360),(-3177542),7867302,17359913]⟩,⟨[fr132,fr17,fr100,fr65,fr34,fr4,fr5,fr48,fr9,fr26,fr94,fr97,fr116,fr117,fr38,fr119,fr12,fr177],[10,(-317704998),815648886,752735114,1136678588,7574012,49815602975,184397025,19482900,13638160,(-560765482),560765482,(-738023704),(-15887710),39336510,105239307,33644550,184397420]⟩,⟨[fr132,fr17,fr100,fr65,fr34,fr4,fr5,fr56,fr51,fr9,fr26,fr94,fr97,fr117,fr38,fr119,fr12,fr178],[6,325993594,194179850,8826846,534402412,152149148,30000000000,516747274,738023704,11689740,8182896,(-115052178),115052178,(-9532626),23601906,26242399,20186730,258373400]⟩,⟨[fr132,fr17,fr2,fr65,fr61,fr34,fr5,fr48,fr9,fr25,fr26,fr95,fr114,fr96,fr117,fr38,fr120,fr179],[34,(-6217379230),1065750706,1859714086,2047869270,8340899138,169373050115,626949885,66241860,114391470,46369744,2107250605,356641919,682623090,(-54018214),133744134,608363496,4592447456]⟩]
private theorem frk6:FQ.allOk 17 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr132,fr17,fr1,fr2,fr5,fr48,fr9,fr25,fr26,fr94,fr96,fr116,fr117,fr38,fr120,fr46,fr181,fr182],[2,336916026,102608144,62691218,9963120595,36879405,3896580,6728910,2727632,228850600,45770136,351322108,(-3177542),7867302,35786088,605218618,256839194,91540192]⟩,⟨[fr132,fr17,fr2,fr34,fr5,fr48,fr9,fr25,fr26,fr94,fr96,fr116,fr117,fr38,fr120,fr46,fr148,fr183],[6,(-16608698),188073654,642097985,29889361785,110638215,11689740,20186730,8182896,686551800,265730005,540287936,(-9532626),23601906,107358264,1815655854,77434359,110638215]⟩,⟨[fr132,fr17,fr1,fr2,fr34,fr5,fr51,fr9,fr25,fr26,fr94,fr95,fr116,fr117,fr38,fr120,fr108,fr186],[1,85808653,53526800,31345609,84872088,5000000000,36879405,1948290,3364455,1363816,47992824,66432476,134336374,(-1588771),3933651,17893044,47992824,66432577]⟩,⟨[fr132,fr17,fr1,fr100,fr65,fr34,fr4,fr5,fr51,fr9,fr25,fr26,fr94,fr97,fr121,fr122,fr38,fr123],[6,(-55659195),474,400878570,318875400,637751772,48799788,30000000000,221276430,11689740,20186730,8182896,(-270076218),270076218,(-306870538),3177542,23601906,52079739]⟩,⟨[fr132,fr17,fr1,fr100,fr34,fr4,fr5,fr51,fr63,fr9,fr94,fr95,fr97,fr121,fr38,fr124,fr12,fr37],[4,(-21299388),316,81241730,531459648,59106142,20000000000,147517620,6355084,7793160,(-73759012),132864750,73759012,5884880,15734604,(-5139599),13457820,5455264]⟩,⟨[fr132,fr17,fr1,fr34,fr4,fr5,fr48,fr51,fr63,fr9,fr25,fr26,fr94,fr95,fr97,fr121,fr38,fr125],[7,(-43635979),162484013,1011296114,123746181,34918758270,81241730,95672375,11121397,13638030,23551185,9546712,(-47836541),334065475,47836541,172782000,27535557,39459947]⟩,⟨[fr132,fr17,fr100,fr65,fr34,fr4,fr5,fr51,fr9,fr25,fr26,fr94,fr160,fr95,fr97,fr187,fr126,fr38],[9,(-68101699),236759603,61674556,1164946693,125279500,45000000000,331914645,17534610,30280095,12274344,(-196795292),237,260398853,196795292,34135111,14298939,35402859]⟩]
private theorem frk7:FQ.allOk 17 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr55,fr17,fr1,fr2,fr34,fr4,fr5,fr56,fr51,fr8,fr9,fr25,fr26,fr57,fr58,fr42,fr59,fr60],[3,(-38216479),593802286,468489752,312398183,832924585,14309218362,499129988,499130045,186957816,67222272,18077172,77944914,523963135,34642178,51963276,345390819,308961507]⟩,⟨[fr55,fr17,fr1,fr2,fr61,fr4,fr5,fr56,fr51,fr62,fr63,fr9,fr25,fr26,fr57,fr58,fr42,fr59,fr64],[6,(-327313692),2243366136,793324438,68390857,1809504236,28618436724,423639712,423639826,362574341,373915632,134444544,36154344,155889828,1672722636,141111889,103926552,328207297,430965198]⟩,⟨[fr55,fr17,fr1,fr2,fr65,fr34,fr4,fr5,fr51,fr8,fr9,fr25,fr26,fr66,fr67,fr33,fr59,fr60],[3,(-475574160),568969139,468489752,499129988,836361318,832924585,14309218362,57,186957816,67222272,18077172,77944914,1047926270,86605454,51963276,345390819,832924642]⟩,⟨[fr55,fr17,fr1,fr2,fr65,fr61,fr4,fr5,fr51,fr62,fr63,fr9,fr25,fr26,fr57,fr67,fr33,fr59,fr64],[6,(-82275251),2667005848,793324438,423639712,68390857,1809504236,28618436724,114,362574341,373915632,134444544,36154344,155889828,1672722636,245038441,103926552,328207297,430965198]⟩,⟨[fr55,fr17,fr1,fr2,fr65,fr34,fr4,fr5,fr51,fr8,fr9,fr26,fr66,fr68,fr12,fr33,fr59,fr60],[1,(-77944990),420604257,213900220,397324540,105576198,46693651,4769739454,19,62319272,22407424,25981638,233834818,173210908,6025724,17321092,115130273,219904578]⟩,⟨[fr55,fr17,fr1,fr2,fr65,fr61,fr4,fr5,fr51,fr62,fr8,fr9,fr26,fr57,fr69,fr12,fr33,fr59,fr64],[6,(-184987514),2604686576,731005166,174362624,99550493,1871823508,28618436724,114,518372521,373915632,134444544,155889828,1672722636,276198077,36154344,103926552,172409117,617923014]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr4,fr5,fr56,fr51,fr8,fr9,fr25,fr26,fr66,fr68,fr33,fr59,fr60],[1,(-71919266),23279717,213900220,105576198,46693651,4769739454,397324540,397324559,62319272,22407424,6025724,25981638,233834818,173210908,17321092,115130273,219904578]⟩,⟨[fr55,fr17,fr1,fr2,fr5,fr56,fr51,fr62,fr8,fr9,fr25,fr26,fr70,fr71,fr68,fr57,fr33,fr59,fr64],[1,(-57989026),563487013,213900220,4769739454,236302509,236302528,102987169,62319272,22407424,6025724,25981638,161022031,56293518,219904559,219904578,17321092,12143104,102987169]⟩,⟨[fr55,fr17,fr2,fr80,fr4,fr5,fr56,fr6,fr63,fr9,fr72,fr88,fr89,fr85,fr86,fr59,fr46,fr49],[1,(-24),213900220,33884473,219904559,4769739454,244902614,244902633,62319272,22407424,57164190,6025724,25981638,17321092,143655066,115130273,168667799,1718338]⟩,⟨[fr55,fr17,fr2,fr34,fr80,fr4,fr5,fr56,fr6,fr63,fr9,fr72,fr88,fr89,fr85,fr86,fr59,fr50],[4,(-96),855600880,337335598,304205691,879618236,19078957816,473607059,473607135,249277088,89629696,397324559,24102896,103926552,69284368,574620264,460521092,499130045]⟩,⟨[fr55,fr17,fr2,fr34,fr80,fr4,fr5,fr6,fr63,fr9,fr72,fr78,fr88,fr89,fr85,fr86,fr59,fr90],[6,(-144),1283401320,506003397,1166719125,1319427354,28618436724,114,373915632,134444544,346421816,499130045,36154344,155889828,103926552,861930396,690781638,1459105656]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr4,fr5,fr6,fr63,fr9,fr72,fr78,fr88,fr89,fr85,fr86,fr59,fr91],[6,(-144),1459105656,1283401320,1672722522,1319427354,28618436724,114,373915632,134444544,346421816,499130045,36154344,155889828,103926552,861930396,690781638,1166719125]⟩,⟨[fr55,fr17,fr1,fr34,fr4,fr5,fr6,fr62,fr8,fr9,fr66,fr94,fr95,fr96,fr97,fr33,fr98,fr12,fr37],[96,(-5142875248),28610672580,8082907868,15323313540,457894987584,1824,11052506208,5982650112,2151112704,17614061488,(-7654439244),2162340918,5519679862,13160972622,1662824832,3686724249,578469504,2494237248]⟩,⟨[fr55,fr17,fr1,fr34,fr4,fr5,fr51,fr62,fr8,fr9,fr25,fr66,fr94,fr95,fr96,fr97,fr33,fr99,fr13],[8,(-280993227),2384222772,673575700,1276942700,38157915632,152,921042184,498554176,179259392,48205792,1467838432,(-637869804),180195086,459973382,1096747766,138568736,307226997,207853104]⟩,⟨[fr55,fr17,fr1,fr100,fr34,fr3,fr4,fr5,fr48,fr62,fr8,fr9,fr26,fr66,fr94,fr97,fr33,fr69,fr12],[88,(-5371034374),19862708252,5164017484,9287168782,2399449930,12846644944,419737071116,836,10131464024,5484095936,1971853312,2286384144,32629379396,(-25377560570),15246096546,1524256096,6770020079,530263712]⟩,⟨[fr55,fr17,fr1,fr100,fr34,fr3,fr4,fr5,fr48,fr62,fr8,fr9,fr25,fr26,fr66,fr94,fr97,fr28,fr101],[88,(-2643518871),19862708252,5164017484,9287168782,2399449930,12846644944,419737071116,836,10131464024,5484095936,1971853312,530263712,2286384144,32629379396,(-25377560570),15246096546,1524256096,6770020079]⟩,⟨[fr55,fr17,fr1,fr100,fr22,fr34,fr4,fr5,fr48,fr62,fr8,fr9,fr66,fr94,fr97,fr38,fr102,fr12,fr37],[2,(-48499152),385985644,270056302,479889986,178352246,379221928,9539478889,19,230260546,124638544,44814848,807016348,(-609482512),379221966,34642184,159317388,12051448,51963276]⟩,⟨[fr55,fr17,fr100,fr22,fr34,fr4,fr5,fr48,fr62,fr8,fr9,fr25,fr66,fr94,fr97,fr20,fr103,fr13,fr104],[6,(-670608757),1582140194,2211641246,921042382,751680140,28618436667,57,690781638,373915632,134444544,36154344,3579005976,(-2407426002),1716644364,103926552,574448575,155889828,964964110]⟩,⟨[fr55,fr17,fr1,fr100,fr22,fr4,fr5,fr48,fr8,fr9,fr25,fr66,fr94,fr97,fr20,fr103,fr13,fr105,fr106],[2,(-89217485),198,604133448,583706586,97053082,9539478889,19,124638544,44814848,12051448,962741248,(-687344962),687344962,34642184,172294463,51963276,129770750,230260546]⟩,⟨[fr55,fr17,fr1,fr2,fr22,fr34,fr4,fr5,fr48,fr62,fr8,fr9,fr25,fr66,fr94,fr20,fr103,fr13,fr107],[2,1622040,656041946,109165664,479889986,557574212,758443894,9539478889,19,609482512,124638544,44814848,12051448,807016348,(-609482512),34642184,159317388,51963276,379221966]⟩,⟨[fr55,fr17,fr1,fr100,fr4,fr5,fr48,fr62,fr8,fr9,fr25,fr66,fr94,fr97,fr20,fr103,fr13,fr108,fr109],[4,3244080,1135101775,656872103,161794371,19078957778,38,460521092,249277088,89629696,24102896,1614032696,(-1218965024),1115148424,69284368,318634776,103926552,356704492,239944993]⟩,⟨[fr55,fr17,fr1,fr2,fr4,fr5,fr51,fr62,fr8,fr9,fr25,fr94,fr95,fr96,fr97,fr20,fr103,fr13,fr110],[4,754455691,1712379040,550439412,1158739004,19078957816,76,460521092,249277088,89629696,24102896,(-288763144),105183422,61592766,13020350,69284368,146070559,103926552,1040535308]⟩,⟨[fr55,fr17,fr1,fr2,fr5,fr48,fr62,fr63,fr9,fr26,fr70,fr94,fr95,fr96,fr86,fr20,fr111,fr12,fr46],[6,(-298),1053847096,2602828674,28618436667,57,690781638,373915632,134444544,155889828,223387042,4997547396,114,1896109678,3272586476,103926552,(-659713677),36154344,7438269272]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr5,fr48,fr62,fr63,fr9,fr26,fr94,fr95,fr86,fr20,fr111,fr12,fr112,fr108],[6,(-298),2726569732,2602828674,1672722636,28618436667,57,690781638,373915632,134444544,155889828,1205328040,3792219470,3272586476,103926552,(-659713677),36154344,(-7507221110),1896109678]⟩,⟨[fr55,fr17,fr1,fr2,fr5,fr48,fr62,fr63,fr9,fr25,fr26,fr70,fr94,fr95,fr96,fr86,fr33,fr113,fr46],[6,(-319),1053847096,2602828674,28618436667,57,690781638,373915632,134444544,36154344,155889828,223387042,4997547396,114,1896109678,3272586476,103926552,(-659713677),7438269272]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr5,fr48,fr62,fr63,fr9,fr25,fr26,fr94,fr95,fr86,fr33,fr113,fr112,fr108],[6,(-319),2726569732,2602828674,1672722636,28618436667,57,690781638,373915632,134444544,36154344,155889828,1205328040,3792219470,3272586476,103926552,(-659713677),(-7507221110),1896109678]⟩,⟨[fr55,fr17,fr1,fr2,fr4,fr5,fr56,fr51,fr62,fr63,fr9,fr25,fr26,fr95,fr114,fr96,fr86,fr33,fr115],[24,(-1745307816),3992001342,9741153570,670161126,114473746896,13745639072,13745639528,2763126552,1495662528,537778176,144617376,623559312,3555085762,2884924180,921042184,11303249568,415706208,2303774145]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr4,fr5,fr51,fr62,fr9,fr25,fr26,fr95,fr96,fr97,fr116,fr117,fr38,fr118],[4,(-80456843),1192111386,318934902,443099484,638471350,19078957816,76,460521092,89629696,24102896,103926552,249564994,283142508,388906432,(-557949768),(-249277088),69284368,73879773]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr4,fr5,fr48,fr62,fr9,fr26,fr95,fr96,fr97,fr116,fr117,fr38,fr119,fr12],[48,(-368159554),14305336746,3827219166,5317194112,7661656314,228947493336,456,5526253104,1075556352,1247118624,2994780270,3397710020,4666876956,(-6695396912),(-2991325056),831412416,886557219,289234752]⟩,⟨[fr55,fr17,fr1,fr2,fr4,fr5,fr48,fr62,fr9,fr25,fr26,fr95,fr114,fr96,fr116,fr117,fr38,fr120,fr46],[24,(-511868043),3992001342,9741153570,670161126,114473746668,228,2763126552,537778176,144617376,623559312,3555085762,2884924180,921042184,11303249568,(-1495662528),415706208,2303774145,13745639528]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr5,fr48,fr62,fr9,fr25,fr26,fr94,fr95,fr97,fr117,fr38,fr120,fr108,fr109],[8,64861685,5913084986,3020941512,2005548488,38157915556,76,921042184,179259392,48205792,207853104,(-574620264),2329137230,224748360,(-498554176),138568736,61471617,571170280,1411544878]⟩,⟨[fr55,fr17,fr1,fr34,fr4,fr5,fr51,fr62,fr9,fr25,fr26,fr94,fr95,fr96,fr97,fr121,fr122,fr38,fr123],[24,(-153507663),7152668316,2020727100,3830828100,114473746896,456,2763126552,537778176,144617376,623559312,(-1913609412),540585258,1379920146,3290243298,(-5400623648),498554176,415706208,921680991]⟩]
private theorem frk8:FQ.allOk 18 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr55,fr17,fr1,fr2,fr4,fr5,fr48,fr62,fr63,fr9,fr94,fr96,fr97,fr121,fr38,fr124,fr12,fr37,fr46],[2,(-280),388513577,532528805,111693559,9539478889,19,230260546,124638544,44814848,995687702,445880615,111693597,495163076,34642184,(-108210981),12051448,51963276,1660336966]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr5,fr48,fr62,fr9,fr95,fr96,fr97,fr121,fr122,fr38,fr12,fr37,fr108,fr109],[12,(-1680),5792727234,1701062370,1039239351,57236873334,114,1381563276,268889088,2078530896,553908432,1752297489,(-242495848),249277088,207853104,72308688,311779656,1472135469,886557219]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr4,fr5,fr48,fr62,fr63,fr9,fr25,fr26,fr95,fr114,fr96,fr121,fr38,fr125],[96,(-987788445),26277235014,28655384634,13745639528,12989874150,457894986672,912,11052506208,5982650112,2151112704,578469504,2494237248,17656752930,4666876956,3684168736,17721719216,1662824832,4060481757]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr4,fr5,fr51,fr62,fr63,fr9,fr25,fr26,fr95,fr114,fr96,fr97,fr126,fr38],[5,(-249774670),1453199346,731127606,603127537,761149301,23848697270,95,575651365,106690970,112037120,30128620,129908190,496655675,73879773,304674953,338373494,204905390,86605460]⟩,⟨[fr132,fr17,fr1,fr100,fr65,fr61,fr34,fr4,fr5,fr51,fr8,fr9,fr66,fr72,fr136,fr137,fr138,fr76,fr139],[4,(-86937253),180051128,17761916,212583600,180050812,605218660,143144352,20000000000,147517620,6355084,7793160,200343636,69439652,13457820,5455264,26099619,15734604,45012703]⟩,⟨[fr132,fr17,fr1,fr100,fr65,fr61,fr34,fr4,fr5,fr51,fr8,fr9,fr66,fr72,fr137,fr144,fr81,fr82,fr139],[4,(-152968474),180051128,17761916,212583600,180050812,605218660,143144352,20000000000,147517620,6355084,7793160,200343636,69439652,5455264,39557439,13457820,15734604,45012703]⟩,⟨[fr132,fr17,fr1,fr100,fr61,fr34,fr4,fr5,fr51,fr6,fr63,fr9,fr72,fr78,fr136,fr84,fr85,fr86,fr139],[3,(-25732230),60301429,13321437,40373460,443950129,107358264,15000000000,100674349,9963866,4766313,5844870,20524856,147810549,10093365,4091448,11800953,34305258,10093365]⟩,⟨[fr132,fr17,fr1,fr100,fr61,fr34,fr4,fr5,fr56,fr51,fr8,fr9,fr25,fr26,fr66,fr72,fr78,fr158,fr139],[3,(-27118590),16231131,13321437,94407624,453913995,107358264,15000000000,78176730,188814945,4766313,5844870,10093365,4091448,68996757,38536244,67717475,11800953,23601906]⟩,⟨[fr132,fr17,fr2,fr5,fr48,fr184,fr9,fr25,fr26,fr94,fr96,fr116,fr117,fr38,fr120,fr46,fr181,fr106,fr90],[2,336916026,62691218,9963120595,36879405,91540192,3896580,6728910,2727632,228850600,45770136,351322108,(-3177542),7867302,35786088,605218618,256839194,91540192,102608144]⟩,⟨[fr132,fr17,fr2,fr65,fr34,fr5,fr48,fr62,fr9,fr25,fr26,fr94,fr96,fr116,fr117,fr38,fr120,fr46,fr107],[6,(-16608698),188073654,77434359,642097985,29889361785,110638215,110638215,11689740,20186730,8182896,686551800,265730005,540287936,(-9532626),23601906,107358264,1738221495,110638215]⟩]
private theorem frk9:FQ.allOk 18 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr55,fr17,fr1,fr2,fr61,fr34,fr3,fr4,fr5,fr6,fr62,fr8,fr9,fr66,fr72,fr73,fr74,fr75,fr76,fr77],[16,(-3254832569),2088488204,4294930712,2772017388,4460593392,436263596,2645945752,76315831264,304,1842084368,997108352,358518784,5932614104,2461825428,96411584,415706208,641407647,277137472,1153525439]⟩,⟨[fr55,fr17,fr2,fr34,fr4,fr5,fr56,fr51,fr8,fr9,fr66,fr72,fr78,fr73,fr74,fr75,fr76,fr59,fr79],[6,(-381216591),1283401320,1672722636,1319427354,28618436724,584772948,584773062,373915632,134444544,1682365512,346421816,206743514,36154344,155889828,537508713,103926552,690781638,729552885]⟩,⟨[fr55,fr17,fr1,fr2,fr61,fr80,fr4,fr5,fr6,fr62,fr8,fr9,fr66,fr72,fr73,fr74,fr81,fr82,fr59,fr77],[16,(-85727665),5240290808,3422403520,323588894,4460593392,3518472944,76315831264,304,1672931286,997108352,358518784,697450952,1589298236,83423837,415706208,12987747,277137472,169153082,499130045]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr4,fr5,fr6,fr8,fr9,fr66,fr72,fr78,fr74,fr83,fr81,fr82,fr59,fr79],[12,(-214216674),584773062,2566802640,3345445044,2638854708,57236873448,228,747831264,268889088,2195184444,692843632,998260090,311779656,854939469,72308688,207853104,1381563276,1166719125]⟩,⟨[fr55,fr17,fr1,fr2,fr80,fr4,fr5,fr6,fr62,fr63,fr9,fr72,fr78,fr73,fr74,fr84,fr85,fr86,fr59,fr77],[24,(-993664185),7860436212,5133605280,6690890088,5277709416,114473746896,456,2024013588,1495662528,537778176,2060358460,647177788,144617376,361386021,262173291,415706208,(-600305592),739112964,506003397]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr4,fr5,fr6,fr8,fr9,fr66,fr72,fr78,fr73,fr74,fr87,fr85,fr59,fr79],[12,(-398542725),584773062,2566802640,3345445044,2638854708,57236873448,228,747831264,268889088,2195184444,692843632,998260090,72308688,311779656,782630781,207853104,1381563276,1166719125]⟩,⟨[fr55,fr17,fr1,fr2,fr39,fr61,fr34,fr4,fr5,fr56,fr6,fr62,fr8,fr9,fr25,fr66,fr72,fr37,fr92,fr77],[8,(-36108704),444993607,1766346659,110289798,187507704,51426514,1704091573,38157915632,2178870182,2178870334,921042184,498554176,179259392,48205792,569305072,849794017,207853104,138568736,277137472]⟩,⟨[fr55,fr17,fr1,fr2,fr34,fr4,fr5,fr56,fr6,fr8,fr9,fr72,fr78,fr73,fr74,fr93,fr92,fr59,fr79],[6,(-171699048),292386531,1283401320,1305797949,1319427354,28618436724,366924573,366924687,373915632,134444544,346421816,499130045,36154344,155889828,363743076,103926552,690781638,399897276]⟩]
private theorem frk10:FQ.allOk 19 frc10=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 0 ζ I K h.q.hs N A ue yn D Q erz kwz l x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 0 ζ lev I K h.q.hs N A ue yn D erz kwz l x qz y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 1 ζ lev I K h.q.hv.1 R A ur yn D Q F J erz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 2 ζ lev K h.q.hr R N A ur D F J erz az ar t qz y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 3 ζ lev K h.q.hr R N A ur D Q F J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 4 ζ lev I K M N A ue D Q F ez kwz t x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 5 ζ lev I K M N A ue D F J ez kwz t qz y B
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 6 ζ lev K h.q.hK M A uk D Q F J ez kwz t y B s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 7 ζ lev I K N A D Q F J ezr erz y B s0 s1 s2
     ·rcases step53 w (0) with s3|s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 8 ζ lev I K N A ut D Q F J t y B s0 s1 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 9 ζ lev I K M N A ut D Q F J t y B s0 s3
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 10 ζ lev I K N A uv ya D Q F J kz t y B s0 s11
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 0 ζ lev D N K R A un uv I Q J F her t y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 1 ζ lev D N h.q.ha R A un uv ya cm Q J F her t y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 2 ζ lev D N M K R A uv I Q J F hg j y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 3 ζ lev D N M h.q.ha R A uv ya cm Q J F her j y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 4 ζ lev D N M K R A uv I Q F hg ef l y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 5 ζ lev D N M h.q.ha R A uv ya I Q F her t l y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 6 ζ lev D N K R A un uv I Q J F hg ef y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 7 ζ lev D N A un uv ya I Q J F ie hw ef her y B s0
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
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 8 ζ lev I re J A un ue cm K hs l x y g B s0 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 9 ζ lev I D re J A un ue cm K hs l x y g B s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 10 ζ lev I D re J A ue cm K hs rv l x y g B s1
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 11 ζ lev F I D J A ue cm K hs rv l x y g B s07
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 12 ζ lev B D K A ue ya M I hg high.eq high.w2 lm la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 13 ζ lev B D K A uv ya M I F hg high.eq high.w2 lm la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 14 ζ lev B U D h.q.hs K A ut ya M I J hg high.eq la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 15 ζ lev B U D h.q.hs K A ut ya M I F J hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 16 ζ lev B U R D K A ut ya M I hg high.eq la y t l x
   ·rcases splitGap53 h.q.hp (by decide) (11) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 17 ζ lev U R D K A ut ya M I F hg high.eq la y t x s2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 18 ζ lev B U R K A ut M I F hg high.eq la y t x s0 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 19 ζ lev B N R D K A ut ya M I F hg high.eq y t x s3
     ·have s16:1≤e:=by have:=B;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 20 ζ lev B U K A ut ya M I F hg high.eq la y t x s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 21 ζ lev B N K A uv ya M I F high.eq high.w2 lm la y t x s0
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 22 ζ lev B N A ut ya cm I J ie high.eq high.w2 lm g y t l s0
    ·have s06:1≤e:=by have:=B;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 23 ζ lev B N D A ut ya cm I J high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 24 ζ lev B N A ut ya cm I F J ie high.eq high.w2 lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=B;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 25 ζ lev B N D A ut ya cm I F J high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 26 ζ lev B N K A un uv ya cm I F J high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 27 ζ lev B N D K A uv ya I F J high.w2 lm la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 28 ζ lev B N D K A ut ya I J high.w2 lm la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 29 ζ lev B N K A ut ya I F J high.w2 high.w5 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=B;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 30 ζ lev B N D A ut ya I F J high.eq high.w2 la cg y s0 s11 s13
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 31 ζ lev B D K A uv ya I F J high.eq high.w2 lm la g cg y s0
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 0 ζ lev B N K A ut ya cm I high.eq lm la g y s0 s02 s03 s1
    ·have s16:1≤e:=by have:=B;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 1 ζ lev B N D A ut ya I high.w2 lm la g cg y s02 s03 s11 s13
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 2 ζ lev B N D K A ut ya cm I F J high.w2 high.w5 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 3 ζ lev B N D K A uv ya cm I F J high.w2 high.w5 lm la cg y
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk3 0 ζ B K A un ue D M ezr erz kwz t l x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 0 ζ lev B K A D ez ezr erz kz kwz t l x qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 11 ζ lev B K A un ue yn D M F I ezr erz t y h.oddLimit
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 1 ζ lev B K A cm F I ez ezr erz kz kwz t qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 2 ζ lev B K A un D M F I ez ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 3 ζ lev B K J A uv D M F ez kz kwz t x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 4 ζ lev B N A ue D F I ez ezr erz kwz t qz y
  ·rcases splitGap53 h.q.hp (by decide) (7) with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 5 ζ lev J N A ut D M F I ez kz kwz t y s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-3) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 6 ζ lev B K J A uv D M F I ez kz y s0 s2
     ·rcases step53 w (0) with s3|s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 7 ζ lev B J N A ut D M F I y s0 s1 s2 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 8 ζ lev B h.b0 J N A ut D M F I y s0 s1 s3
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 9 ζ lev B K A uv D M F I ez kz t y s0 s16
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 1 ζ lev D h.bi h.q.hK B M A un uv cm K J F her y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 12 ζ lev D N h.q.ha B M A un uv cm K J F ef her y s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 2 ζ lev D N I B M A uv cm K J F ef her y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 13 ζ lev D N I h.q.ha B M A uv cm K J F her j y s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 2 ζ lev D N I B M A uv cm K J F ef her y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 14 ζ lev D N I B M A un av h.q.hc K F hg t l y s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 3 ζ lev D h.bi I B A uv cm K J F hw ef gr t y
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 4 ζ lev D K F Q B I A uv N J hg hs lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 15 ζ lev K F B I A un uv N J hg hs lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 5 ζ lev D K F Q B I A uv N J hg hs xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 16 ζ lev D K F B I A uv N J hg hs xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 6 ζ lev D K Q B I A uv ue cm J hs rv lmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 17 ζ lev D K F B I A uv N J hg hs lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 i 0 with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 4 ζ lev h.bi re I A un ue cm J hk l x y g s0 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 5 ζ lev K B re I A ut cm J hs l x y g s1 s2
     ·rcases step53 w (1) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 6 ζ lev K B re I A ut cm J l x y g s0 s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 7 ζ lev K B re I A ut cm J hs l x y g s0 s2
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 B s07 s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 8 ζ lev D h.bi F I A uv cm J hk l x y g s1 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 9 ζ lev h.bi F B I A ut cm J hs l x y g s03 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 7 ζ lev D K Q B I A un uv N J h.q.hL h.q.hX hg hs rv y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 18 ζ lev D K B I A un uv cm J hs rv lmu xmu g y s0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 19 ζ lev N D B M A uv R J hg high.eq hw la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 20 ζ lev N D B M A uv R J F hg high.eq hw la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 21 ζ lev N D B M A uv R J I hg high.eq hw la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 22 ζ lev K N D B M A uv R J F I hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 23 ζ lev N D B M A un uv R J hg high.eq la y t l x
   ·rcases splitGap53 S (by decide) (11) with s0|s0
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 S (by decide) (10) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk2 0 lev N h.q.hv.1 D h.q.ha B M hg high.eq t s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 24 ζ lev N B M A ut cm J F high.eq la g y t x s1 s2
     ·have s16:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk1 0 lev B hg high.eq t s0 s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 10 ζ lev K N D B M A uv cm J F g y t x s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 25 ζ lev K Q B M A ut cm J I high.w2 lm la g y t l
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 26 ζ lev Q B A ut av cm J F I high.eq high.w2 lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 27 ζ lev K Q B A ut cm J F I high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 11 ζ lev K Q B A un uv cm J F I high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 28 ζ lev K N D B M A uv J F I high.eq la g cg y s0
   ·rcases splitGap53 S (by decide) (22) with s1|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 29 ζ lev N D B M A ut J I high.eq la g cg y s0 s02 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 30 ζ lev N D B M A un uv J I high.eq la cg y s0 s02 s1
   ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 S (by decide) (20) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 31 ζ lev Q D h.q.ha B A ut J F I high.w2 high.w5 lm cg y s0 s2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
      ·rcases step53 e 0 with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 12 ζ lev K Q A ut J F I high.w2 high.w5 g cg y s0 s1 s4
       ·rcases step53 i 0 with s5|s5
        ·rcases step53 a (0) with s6|s6
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 0 ζ lev K Q A ut J F I high.eq lm g cg y s0 s1 s2 s6
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 1 ζ lev Q B A ut J F I high.eq lm g cg y s0 s1 s5 s6
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 8 ζ lev Q A ut ay J F I high.eq lm g cg y s0 s1 s2 s3 s5
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 9 ζ lev Q D B A ut ya J F I high.eq lm g cg y s0 s1 s3
    ·have s16:1≤e:=by have:=K;omega
     rcases splitGap53 S (by decide) (21) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 13 ζ lev K Q B A ut J F I high.w2 g cg y s0 s1 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 2 ζ lev K Q B A uv J F I high.eq high.w2 g cg y s0 s11 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 3 ζ lev K N D B M A uv J F I high.eq la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 4 ζ lev K N B M A uv cm J high.eq high.w2 la g y s0 s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 5 ζ lev K B M A ut uv cm J F I high.eq high.w2 la g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 6 ζ lev N D B M A uv J F I high.eq hw high.w2 la g cg y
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
  have coin228:=prices ⟨55502320,95342122,-143797368,34764203,37135081,-71898684,-20737866,0,2292444,64318174,0,5000000000,-20320583,20,1728489,518347,1975273⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP32variationi0b2x68⟩
  have coin260:=prices ⟨14072809312,9990687148,-23887214711,5840446282,6378281561,-3434276745,-3599992132,0,364867523,213579947,0,463051179,-3330401495,2120,261139767,112097999,324925093⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rP32y60p2⟩
  norm_num[Line53.total,Line53.offset] at coin228 coin260
  have mn:=band.mn
  norm_num at mn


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
    · linarith only[b.n3,b.p8,b.p9,b.p11,b.p14,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.short41b,fee,c0,coin228,p2]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,gate.short63,p2,c1]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c0]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.short63,fee,coin260,fresh,p2]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1,fresh]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1]
    · linarith only[b.n0,b.n3,b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c0]
    · linarith only[b.p9,b.p10,b.p11,b.p14,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.short41b,fee,coin260,c0,fresh,p2]
    · linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1]
    · linarith only[b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r2,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,gate.cross15,p2,c0]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cap,band.cc,band.xx,fee,gate.short63,fresh,P32variationi0b268,short]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cc,band.xx,fee,gate.short41b,p2,tall]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,b.p17,band.cc,band.xx,fee,gate.short41b,p2,P32variationi0b268,step]
    · left
      linarith only[b.n0,b.n1,b.p9,b.p11,b.p13,b.p14,b.p16,b.p17,b.r0,b.r3,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,c1]
  · rw[max_eq_right cut] at fee
    have P32variationi0b268:=prices ⟨55502320,95342122,-143797368,34764203,37135081,-71898684,-20737866,0,2292444,64318174,0,5000000000,-20320583,20,1728489,518347,1975273⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceP32variationi0b2x68⟩
    norm_num[Line53.total,Line53.offset] at P32variationi0b268
    constructor
    · linarith only[b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,c0,P32variationi0b268]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short63,p2,c1,fresh,P32variationi0b268]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,c0]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cap,band.cc,band.xx,gate.short41b,fee,mn,cut,coin260,fresh,P32variationi0b268]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,c1,fresh,P32variationi0b268]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,c1]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,c0]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,band.cap,band.cc,band.xx,gate.short41b,fee,mn,cut,coin260,c0,fresh]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,c1]
    · linarith only[b.hz,b.n0,b.n3,b.p11,b.p13,b.p16,b.p17,b.r1,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,gate.cross15,p2,c0]
    · rcases band.layer32 rfl with short|tall|step
      · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short63,fresh,P32variationi0b268,short]
      · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cc,band.xx,fee,cut,gate.short41b,p2,tall]
      · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p14,b.p15,mn,band.cc,band.xx,fee,cut,gate.short63,fresh,P32variationi0b268,step]
    · left
      linarith only[b.n0,b.n1,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,c1]
