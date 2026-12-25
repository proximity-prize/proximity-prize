import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option linter.all false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 380730093 (.sub (.v 0) (.v 1))) (.mul 109819379 (.v 1))) (.mul (-415363107) (.v 2))) (.mul 91827719 (.v 3))) (.mul 115854784 (.sub (.v 4) (.v 5)))) (.mul (-147998317) (.v 6))) (.mul (-38161470) (.sub (.v 7) (.v 5)))) (.mul 34896208 (.v 8))) (.mul 5000002400 (.v 9))) (.mul 320 (.v 10))) (.mul 5118518 (.v 11))) (.mul 1947018 (.v 12))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr3:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def fr15:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr18:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def fr19:FQ.R:=.le (.v 13) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr20:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr22:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr23:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr24:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr26:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def fr27:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr28:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 380730093 (.sub (.v 0) (.v 1))) (.mul 109819379 (.v 1))) (.mul (-415363107) (.v 2))) (.mul 91827719 (.v 3))) (.mul 115854784 (.sub (.v 4) (.v 5)))) (.mul (-147998317) (.v 6))) (.mul (-38161470) (.sub (.v 7) (.v 5)))) (.mul 34896208 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-78643705) (.v 15))) (.mul 320 (.v 10))) (.mul 5118518 (.v 11))) (.mul 1947018 (.v 12))) (.k 0)
private noncomputable def fr29:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr30:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.v 13) (.v 15)
private noncomputable def fr32:FQ.R:=.le (.add (.v 13) (.v 6)) (.v 4)
private noncomputable def fr33:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 13))) (.v 12)
private noncomputable def fr34:FQ.R:=.le (.add (.v 14) (.mul 2 (.v 15))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr35:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 380730093 (.sub (.v 0) (.v 1))) (.mul 109819379 (.v 1))) (.mul (-415363107) (.v 2))) (.mul 91827719 (.v 3))) (.mul 115854784 (.sub (.v 4) (.v 5)))) (.mul (-147998317) (.v 6))) (.mul (-38161470) (.sub (.v 7) (.v 5)))) (.mul 34896208 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-78643705) (.v 14))) (.mul 320 (.v 10))) (.mul 5118518 (.v 11))) (.mul 1947018 (.v 12))) (.k 0)
private noncomputable def fr36:FQ.R:=.le (.v 13) (.v 14)
private noncomputable def fr37:FQ.R:=.le (.sub (.add (.mul 2 (.v 14)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr38:FQ.R:=.le (.sub (.v 14) (.v 13)) (.v 8)
private noncomputable def fr39:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr40:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr41:FQ.R:=.le (.mul (-15) (.v 13)) (.v 12)
private noncomputable def fr42:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr43:FQ.R:=.le (.mul 3 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr44:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr45:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 11)
private noncomputable def fr46:FQ.R:=.le (.v 16) (.v 13)
private noncomputable def fr47:FQ.R:=.le (.mul (-10) (.v 13)) (.v 12)
private noncomputable def fr48:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr49:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr50:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 11)
private noncomputable def fr51:FQ.R:=.le (.v 15) (.v 13)
private noncomputable def fr52:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr53:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr54:FQ.R:=.le (.v 16) (.mul 2 (.v 13))
private noncomputable def fr55:FQ.R:=.le (.mul 2 (.v 13)) (.v 11)
private noncomputable def fr56:FQ.R:=.le (.mul (-2) (.v 13)) (.v 12)
private noncomputable def fr57:FQ.R:=.le (.v 15) (.mul 2 (.v 13))
private noncomputable def fr58:FQ.R:=.le (.v 16) (.mul 3 (.v 13))
private noncomputable def fr59:FQ.R:=.le (.mul 6 (.v 13)) (.v 12)
private noncomputable def fr60:FQ.R:=.le (.v 15) (.mul 3 (.v 13))
private noncomputable def fr61:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr62:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def fr63:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr64:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 7)
private noncomputable def fr65:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr66:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 15))
private noncomputable def fr67:FQ.R:=.eq (.v 14) (.v 13)
private noncomputable def fr68:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr69:FQ.R:=.le (.v 7) (.k 20)
private noncomputable def fr70:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 7)
private noncomputable def fr71:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr72:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr73:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr74:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr75:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fr76:FQ.R:=.le (.mul 30 (.v 13)) (.v 12)
private noncomputable def fr77:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr78:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr79:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr80:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr81:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr82:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr83:FQ.R:=.le (.mul 2 (.v 13)) (.v 15)
private noncomputable def fr84:FQ.R:=.le (.add (.mul (-6) (.v 13)) (.mul 5 (.v 16))) (.v 12)
private noncomputable def fr85:FQ.R:=.le (.mul 2 (.v 13)) (.v 14)
private noncomputable def fr86:FQ.R:=.le (.add (.mul (-6) (.v 13)) (.mul 5 (.v 15))) (.v 12)
private noncomputable def fr87:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 14)) (.v 13))
private noncomputable def fr88:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr89:FQ.R:=.le (.mul 2 (.v 0)) (.v 1)
private noncomputable def fr90:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def fr91:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr92:FQ.R:=.le (.mul 4 (.v 14)) (.v 15)
private noncomputable def fr93:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr94:FQ.R:=.eq (.v 14) (.mul 3 (.v 13))
private noncomputable def fr95:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr96:FQ.R:=.le (.mul 4 (.v 13)) (.v 8)
private noncomputable def fr97:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr98:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr99:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr100:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr101:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 13))
private noncomputable def fr102:FQ.R:=.le (.mul (-3) (.v 13)) (.v 12)
private noncomputable def fr103:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 13))
private noncomputable def fr104:FQ.R:=.le (.mul 0 (.v 13)) (.v 12)
private noncomputable def fr105:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr106:FQ.R:=.le (.mul (-13) (.v 13)) (.v 12)
private noncomputable def fr107:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 13))
private noncomputable def fr108:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr109:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr110:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 13))
private noncomputable def fr111:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr113:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr114:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr115:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr116:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 8)
private noncomputable def fr117:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr118:FQ.R:=.eq (.v 15) (.v 13)
private noncomputable def fr119:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr120:FQ.R:=.le (.mul (-12) (.v 13)) (.v 12)
private noncomputable def fr121:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 13))
private noncomputable def fr122:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr123:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr124:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr126:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fr127:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr128:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr129:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def fr130:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 380730093 (.sub (.v 0) (.v 1))) (.mul 109819379 (.v 1))) (.mul (-415363107) (.v 2))) (.mul 91827719 (.v 3))) (.mul 115854784 (.sub (.v 4) (.v 5)))) (.mul (-147998317) (.v 6))) (.mul (-38161470) (.sub (.v 7) (.v 5)))) (.mul 34896208 (.v 8))) (.mul 5000002400 (.v 9))) (.mul (-78643705) (.v 16))) (.mul 320 (.v 10))) (.mul 5118518 (.v 11))) (.mul 1947018 (.v 12))) (.k 0)
private noncomputable def fr131:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr132:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 8)
private noncomputable def fr133:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 14)) (.v 4))
private noncomputable def fr134:FQ.R:=.eq (.v 16) (.v 13)
private noncomputable def fr135:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr136:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr137:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fr138:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr139:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 14) (.v 15))
private noncomputable def fr140:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr141:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr142:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr143:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 2))
private noncomputable def fr144:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr145:FQ.R:=.eq (.v 7) (.v 5)
private noncomputable def fr146:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr147:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr148:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr149:FQ.R:=.le (.mul (-9) (.v 13)) (.v 12)
private noncomputable def fr150:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 13))
private noncomputable def fr151:FQ.R:=.le (.mul 8 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr152:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr153:FQ.R:=.le (.mul (-6) (.v 13)) (.v 12)
private noncomputable def fr154:FQ.R:=.eq (.v 15) (.mul 3 (.v 13))
private noncomputable def fr155:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 251506889 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 91490545 (.v 3))) (.mul 116191358 (.sub (.v 4) (.v 5)))) (.mul (-188305586) (.v 6))) (.mul (-57079708) (.sub (.v 7) (.v 5)))) (.mul 3264103 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 5566440 (.v 11))) (.mul 4250860 (.v 12))) (.k 0)
private noncomputable def fr156:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def fr157:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr158:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def fr159:FQ.R:=.le (.mul (-4) (.v 13)) (.v 12)
private noncomputable def fr160:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr161:FQ.R:=.le (.mul (-8) (.v 13)) (.v 12)
private noncomputable def fr162:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr163:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 251506889 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 91490545 (.v 3))) (.mul 116191358 (.sub (.v 4) (.v 5)))) (.mul (-188305586) (.v 6))) (.mul (-57079708) (.sub (.v 7) (.v 5)))) (.mul 3264103 (.v 8))) (.mul 113197927 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-59936693) (.v 14))) (.mul 20 (.v 10))) (.mul 5566440 (.v 11))) (.mul 4250860 (.v 12))) (.k 0)
private noncomputable def fr164:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr165:FQ.R:=.le (.add (.mul (-12) (.v 13)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fr166:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr167:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 251506889 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 91490545 (.v 3))) (.mul 116191358 (.sub (.v 4) (.v 5)))) (.mul (-188305586) (.v 6))) (.mul (-57079708) (.sub (.v 7) (.v 5)))) (.mul 3264103 (.v 8))) (.mul 113197927 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-59936693) (.v 15))) (.mul 20 (.v 10))) (.mul 5566440 (.v 11))) (.mul 4250860 (.v 12))) (.k 0)
private noncomputable def fr168:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr169:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 251506889 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 91490545 (.v 3))) (.mul 116191358 (.sub (.v 4) (.v 5)))) (.mul (-188305586) (.v 6))) (.mul (-57079708) (.sub (.v 7) (.v 5)))) (.mul 3264103 (.v 8))) (.mul 113197927 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-59936693) (.v 16))) (.mul 20 (.v 10))) (.mul 5566440 (.v 11))) (.mul 4250860 (.v 12))) (.k 0)
private noncomputable def fr170:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr171:FQ.R:=.lt (.v 3) (.mul (-9) (.v 4))
private noncomputable def fr172:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.v 4))
private noncomputable def fr173:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))) (.mul 15 (.v 4))) (.v 3)
private noncomputable def fr174:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr175:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 13))) (.v 12)
private noncomputable def fr176:FQ.R:=.le (.mul 7 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr177:FQ.R:=.le (.mul (-5) (.v 13)) (.v 12)
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.v 13)) (.v 12)
private noncomputable def fr179:FQ.R:=.le (.mul 9 (.v 13)) (.v 12)
private noncomputable def fr180:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 16))) (.v 12)
private noncomputable def fr181:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 15))) (.v 12)
private noncomputable def fr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 13))
private noncomputable def fr183:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr184:FQ.R:=.eq (.v 15) (.mul 2 (.v 13))
private noncomputable def fr185:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 13))
private noncomputable def fr186:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 13))
private noncomputable def fr187:FQ.R:=.le (.mul 11 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr188:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr189:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 13))
private noncomputable def fr190:FQ.R:=.le (.mul 17 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr191:FQ.R:=.le (.mul 4 (.v 13)) (.v 15)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr71,fr72,fr73],[1,1,1]⟩,⟨[fr79,fr80,fr81],[1,1,1]⟩,⟨[fr88,fr89,fr90],[(-1),1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr171,fr172,fr173],[1,(-3),1]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr140,fr141,fr142,fr143,fr144,fr145,fr146,fr147,fr148],[(-2),1,3,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem frk2:FQ.allOk 8 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[2,501481808,1899,40339620,10000004800,236062070,69792416,640,195724349,100270386,38689132,(-64287066),10237036,3894036]⟩,⟨[fr155,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr12,fr13,fr124],[2,205873272,99,77504748,10000000000,273232598,6528206,40,195727949,36654668,27971594,11132880,8501720,144228456]⟩,⟨[fr155,fr1,fr2,fr4,fr5,fr6,fr7,fr24,fr8,fr9,fr11,fr12,fr13,fr127],[2,283378020,38752473,10000000000,40718354,6528206,40,77504748,79470827,297140506,(-182981090),11132880,8501720,116257382]⟩]
private theorem frk3:FQ.allOk 13 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr14,fr1,fr15,fr16,fr17,fr4,fr5,fr6,fr7,fr18,fr8,fr9,fr19,fr20],[4,(-1260999),1083642856,80679240,40343418,198393326,20000009600,230086420,139584832,1280,20474072,270429838,519956756,21735071,7788072]⟩,⟨[fr0,fr14,fr21,fr1,fr4,fr22,fr23,fr6,fr7,fr18,fr24,fr10,fr25,fr26,fr27],[1,(-2427980),50135193,270910714,4964848949,35153451,7386412,34896208,320,5118518,147998317,129989189,77693314,7546498,1947018]⟩,⟨[fr155,fr156,fr1,fr15,fr16,fr4,fr5,fr6,fr7,fr18,fr8,fr9,fr25,fr42,fr161],[1,6171872,141689010,38752535,19376156,5000000000,20359016,3264103,20,5566440,39735333,148570253,161,(-22872596),4250860]⟩,⟨[fr155,fr156,fr1,fr15,fr16,fr4,fr5,fr6,fr7,fr18,fr8,fr9,fr25,fr43,fr120],[1,12041028,141689010,38752535,19376156,5000000000,20359016,3264103,20,5566440,39735333,148570253,161,22872596,4250860]⟩,⟨[fr155,fr156,fr1,fr30,fr3,fr4,fr6,fr7,fr18,fr24,fr8,fr10,fr25,fr26,fr162],[4,13359453,548362744,361766248,18393296,20000000000,13056412,80,22265760,273232796,118223300,539101124,136616596,35625213,17003440]⟩]
private theorem frk4:FQ.allOk 14 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr18,fr36,fr32,fr33,fr37],[6,(-320844459),1365485906,133551637,434362795,259978378,30000014400,852553609,1318713493,209377248,1920,30711108,73160080,453627107,11682108,272511155]⟩,⟨[fr35,fr14,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr18,fr39,fr32,fr40,fr41],[12,(-96666608),277919036,2730971812,848673244,519956756,60000028800,1972210492,2904530260,418754496,3840,61422216,524969964,927306560,15504779,23364216]⟩,⟨[fr35,fr14,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr18,fr39,fr32,fr42,fr41],[12,(-127676166),277919036,2730971812,848673244,519956756,60000028800,1972210492,2904530260,418754496,3840,61422216,524969964,927306560,(-15504779),23364216]⟩,⟨[fr35,fr14,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr38,fr7,fr18,fr39,fr32,fr43,fr41],[12,(-143180945),2250129528,2730971812,1972210492,848673244,519956756,60000028800,932319768,418754496,3840,61422216,524969964,927306560,15504779,23364216]⟩,⟨[fr35,fr14,fr21,fr1,fr15,fr3,fr4,fr23,fr38,fr7,fr49,fr55,fr59,fr67,fr68,fr69],[1,56724561,268436614,241068621,218301421,29842093,5000002400,77693314,34896208,320,(-32143533),5118518,1947018,43747497,147998317,40462910]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr38,fr7,fr44,fr55,fr59,fr67,fr68,fr70],[14,794143854,3149955963,780152850,1138033522,642794033,70000033600,1087706396,488546912,4480,344012030,71659252,27258252,612464958,933942916,1140569543]⟩,⟨[fr35,fr14,fr1,fr2,fr3,fr4,fr22,fr74,fr38,fr7,fr49,fr75,fr76,fr67,fr61,fr77],[2,(-481814),482137242,195726248,59684186,9972446679,27558121,100270386,69792416,640,(-64287066),10237036,3894036,87494994,591989470,80925820]⟩,⟨[fr35,fr14,fr1,fr30,fr2,fr3,fr4,fr22,fr38,fr7,fr49,fr75,fr76,fr67,fr61,fr78],[2,(-481814),432002049,100270386,195726248,109819379,9922311486,77693314,69792416,640,35983320,10237036,3894036,87494994,391448698,69479759]⟩,⟨[fr35,fr14,fr21,fr1,fr3,fr4,fr5,fr23,fr38,fr7,fr49,fr75,fr76,fr67,fr82,fr77],[1,(-240907),50135193,241068621,29842093,5000002400,218301421,295994735,34896208,320,(-32143533),5118518,1947018,43747497,147998317,40462910]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr38,fr7,fr44,fr75,fr76,fr67,fr82,fr78],[14,(-3372698),3149955963,780152850,1138033522,642794033,70000033600,1087706396,488546912,4480,344012030,71659252,27258252,612464958,933942916,1140569543]⟩,⟨[fr35,fr14,fr1,fr15,fr4,fr22,fr38,fr7,fr99,fr123,fr67,fr120,fr121,fr12,fr61,fr124],[12,(-10436890),3250928568,242037720,59533868916,466159884,418754496,3840,1036911518,104591750,943336964,23364216,(-275483157),61422216,594673492,1566796304]⟩,⟨[fr35,fr14,fr1,fr15,fr4,fr22,fr38,fr7,fr99,fr123,fr67,fr120,fr121,fr12,fr61,fr112],[4,257653754,1083642856,80679240,19844622972,155386628,139584832,1280,19221276,100147096,575578372,7788072,(-91827719),20474072,1503888084,391699076]⟩,⟨[fr163,fr156,fr1,fr15,fr164,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr18,fr36,fr165,fr166],[1,13848623,135619622,97864024,130362089,75107659,6069388,5000000000,234110481,293222131,3264103,20,5566440,70425383,4250860,65181038]⟩,⟨[fr163,fr156,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr18,fr39,fr158,fr120,fr85],[12,506340237,129252524,1105987108,901291908,594281012,60000000000,1897900636,2607240436,39169236,240,66797280,1303620812,22668871,51010320,623549732]⟩,⟨[fr163,fr156,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr174,fr39,fr32,fr149,fr12],[2,13324979,13985797,191887475,31177782,68821674,10000000000,346541934,464765234,6528206,40,22668871,113345180,96368665,8501720,11132880]⟩,⟨[fr163,fr156,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr18,fr39,fr32,fr43,fr175],[12,143514683,129252524,1105987108,277742176,594281012,60000000000,1897900636,2607240436,39169236,240,66797280,680071080,623549732,130362089,51010320]⟩,⟨[fr163,fr156,fr1,fr30,fr3,fr4,fr5,fr23,fr74,fr38,fr7,fr18,fr174,fr39,fr32,fr159],[2,30714902,191887475,31177782,68821674,10000000000,360527731,464765234,13985797,6528206,40,11132880,22668871,113345180,82382868,8501720]⟩,⟨[fr163,fr156,fr21,fr1,fr15,fr3,fr4,fr23,fr38,fr7,fr18,fr174,fr39,fr32,fr176,fr120],[4,31318333,814588808,414952732,817794996,12932220,20000000000,236446600,13056412,80,22265760,138871088,226690360,161559548,15588891,17003440]⟩,⟨[fr163,fr156,fr21,fr1,fr30,fr3,fr4,fr22,fr74,fr38,fr7,fr44,fr53,fr75,fr179,fr67],[12,7041684,83914188,1151324850,901291314,548943270,59645330397,354669603,594,39169236,240,45337742,1303620218,66797280,51010320,680071080]⟩,⟨[fr163,fr156,fr1,fr15,fr30,fr4,fr22,fr38,fr7,fr18,fr99,fr123,fr67,fr161,fr150,fr61],[12,11512465,1700268120,465028488,543457496,59645330100,354669900,39169236,240,66797280,888257006,178917206,1395739904,51010320,(-274471635),966307972]⟩,⟨[fr163,fr156,fr1,fr15,fr30,fr4,fr5,fr23,fr38,fr7,fr18,fr99,fr123,fr67,fr120,fr151],[12,81942820,1700268120,465028488,543457496,60000000000,256968172,966307972,39169236,240,66797280,888257006,178917206,1395739904,51010320,274471635]⟩]
private theorem frk5:FQ.allOk 15 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr18,fr31,fr32,fr33,fr34],[1,(-26222961),209413574,13174901,54502231,117812325,61497140,5000002400,78506332,156199646,34896208,320,5118518,30360757,30185992,1947018,54502231]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr36,fr49,fr50,fr51,fr47,fr52],[6,(-500524083),1365485906,587178744,887989902,259978378,30000014400,398926502,865086386,209377248,1920,980414294,(-31009558),30711108,332358023,11682108,363069131]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr36,fr49,fr57,fr55,fr56,fr52],[6,(-292334032),1365485906,587178744,887989902,259978378,30000014400,398926502,865086386,209377248,1920,980414294,(-31009558),363069131,30711108,11682108,363069131]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr4,fr22,fr6,fr7,fr36,fr49,fr50,fr60,fr59,fr52,fr61,fr62],[2,(-94233381),541821428,195726248,295996634,9922311486,77693314,69792416,640,673442602,(-183655438),10237036,197445467,3894036,207682503,634999966,259978378]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr63,fr3,fr4,fr22,fr6,fr7,fr49,fr50,fr60,fr59,fr52,fr64],[4,148254539,768278575,399995304,591993268,8542808,315364281,19844622972,155386628,139584832,1280,297588918,20474072,58169633,7788072,78643705,477392935]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr4,fr22,fr6,fr7,fr36,fr49,fr50,fr60,fr59,fr52,fr65,fr66],[3,(-617600046),812732142,1246089321,1656473278,14883467229,116539971,104688624,960,2915163801,(-15504779),15355554,772418175,5841054,787773729,129989189,1212478327]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr49,fr50,fr85,fr86,fr52,fr87],[6,(-151769699),1365485906,587178744,887989902,259978378,30000014400,398926502,865086386,209377248,1920,(-31009558),30711108,94001610,11682108,363069131,273947483]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr74,fr7,fr49,fr53,fr85,fr86,fr91,fr92,fr93],[3,(-58955286),682742953,12323181,362192011,129989189,15000007200,151277002,81802940,960,(-15504779),281266191,47000805,5841054,15355554,29205270,(-104688624)]⟩,⟨[fr35,fr14,fr1,fr30,fr2,fr3,fr4,fr22,fr74,fr7,fr49,fr86,fr91,fr92,fr94,fr95,fr61],[6,(-2534934),1365485906,161851640,587178744,259978378,29836414217,163600183,138959518,1920,(-31009558),11682108,30711108,58410540,(-24209194),69792416,1452265130]⟩,⟨[fr35,fr14,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr49,fr86,fr91,fr92,fr94,fr95,fr82],[3,(-1267467),562532382,682742953,493052623,80925820,129989189,15000007200,233079942,960,(-15504779),5841054,15355554,29205270,(-12104597),34896208,363069131]⟩,⟨[fr35,fr14,fr1,fr30,fr2,fr3,fr4,fr23,fr74,fr38,fr7,fr49,fr53,fr86,fr91,fr92,fr96],[3,(-95269077),682742953,362192011,12323181,129989189,15000007200,163600183,69479759,57687819,960,(-15504779),281266191,5841054,15355554,29205270,47000805]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr4,fr23,fr6,fr7,fr31,fr97,fr98,fr99,fr100,fr47,fr101,fr12],[4,(-79725276),611462040,107586148,355902860,20000009600,310773256,139584832,1280,157605996,(-236090408),26906908,74682848,236090408,7788072,26217485,20474072]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr31,fr97,fr99,fr100,fr102,fr103],[4,(-22204875),692182764,76835396,398185144,3843844,20000009600,310773256,139584832,1280,20474072,73041428,(-193808124),120808976,193808124,7788072,6998265]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr97,fr99,fr100,fr104,fr12,fr105],[2,(-8527654),360087912,38417698,206090837,1921922,10000004800,155386628,69792416,640,8527654,(-82907532),67402753,89905797,3894036,10237036,6998265]⟩,⟨[fr28,fr14,fr21,fr1,fr15,fr29,fr30,fr4,fr23,fr6,fr7,fr18,fr31,fr97,fr100,fr106,fr107],[20,(-74469541),845662832,2716840744,1350648788,101589756,1609279572,100000048000,1553866280,697924160,6400,102370360,1331678948,(-1452276524),1350686768,38940360,216204789]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr97,fr99,fr108,fr100,fr56,fr12],[2,(-10070602),360087912,38417698,203758082,1921922,10000004800,155386628,69792416,640,17858674,(-82907532),67402753,2332755,89905797,3894036,10237036]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr4,fr109,fr6,fr7,fr18,fr31,fr97,fr100,fr102,fr110,fr61,fr111],[6,(-228031046),690142522,276405488,732603274,30000014400,155386628,209377248,1920,30711108,774232788,(-623047509),467660881,11682108,96088862,189743002,312274253]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr22,fr6,fr7,fr18,fr97,fr100,fr102,fr110,fr61,fr112],[6,223604747,1050911086,18327892,319139050,102690968,29766934458,233079942,209377248,1920,30711108,(-235931115),235931115,11682108,31569463,1119362418,332919737]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr4,fr22,fr6,fr7,fr18,fr31,fr97,fr100,fr102,fr110,fr113,fr114],[12,(-858713327),1150198624,782897396,1925379388,59533868916,466159884,418754496,3840,61422216,2238724836,(-1591224648),1050364972,23364216,249699329,1199764556,(-540859676)]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr97,fr100,fr102,fr110,fr115,fr61],[6,223604747,1050911086,18327892,319139050,102690968,30000014400,466159884,209377248,1920,30711108,(-235931115),235931115,11682108,31569463,332919737,653202534]⟩,⟨[fr28,fr14,fr21,fr1,fr15,fr4,fr23,fr116,fr7,fr18,fr117,fr97,fr118,fr102,fr110,fr115,fr114],[4,939188025,1789956688,1083642856,591985672,20000009600,310773256,139584832,1280,20474072,758693500,519956756,1214903500,7788072,(-91827719),1350686768,519956756]⟩,⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr4,fr22,fr116,fr7,fr119,fr108,fr118,fr120,fr121,fr12,fr122],[20,(-9173334046),5418214280,8307262140,7903865940,13019339692,99223114860,776933140,697924160,6400,519956756,2634621980,(-7583710956),38940360,(-459138595),102370360,13733908844]⟩,⟨[fr28,fr14,fr21,fr1,fr4,fr22,fr116,fr7,fr97,fr118,fr120,fr121,fr12,fr61,fr125,fr126,fr127],[4,896978882,439277516,1083642856,19844622972,155386628,139584832,1280,519956756,1214903500,7788072,(-91827719),20474072,1661452428,1350686768,519956756,758693500]⟩,⟨[fr28,fr14,fr1,fr30,fr4,fr22,fr116,fr7,fr97,fr108,fr118,fr120,fr121,fr12,fr61,fr128,fr129],[12,(-10436890),3250928568,1100636420,59533868916,466159884,418754496,3840,1559870268,675343384,943336964,23364216,(-275483157),61422216,4984357284,708197604,466159884]⟩,⟨[fr28,fr14,fr21,fr1,fr4,fr5,fr23,fr116,fr7,fr97,fr99,fr118,fr120,fr121,fr12,fr114,fr112],[12,1173549646,559139048,3250928568,60000028800,1017263516,1949583284,418754496,3840,801176768,758693500,2127323500,23364216,(-275483157),61422216,801176768,1775979804]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr116,fr7,fr18,fr97,fr99,fr108,fr118,fr149,fr150],[4,(-94993623),1079799012,76835396,527390560,3843844,20000009600,310773256,139584832,1280,20474072,193808124,314617100,64602708,304195404,7788072,(-89905797)]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr4,fr23,fr116,fr7,fr18,fr99,fr119,fr108,fr100,fr118,fr41,fr151],[24,(-184484128),5488918308,484075440,2795946332,120000057600,1864639536,837508992,7680,122844432,1398530484,40360362,168823138,506469414,536088824,46728432,297731607]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr18,fr31,fr97,fr99,fr108,fr100,fr152,fr153],[2,(-54049838),360087912,38417698,203758082,1921922,10000004800,155386628,640,10237036,87651090,(-82907532),67402753,2332755,89905797,(-69792416),3894036]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr97,fr99,fr108,fr100,fr154,fr153],[2,(-19974770),360087912,38417698,203758082,1921922,10000004800,155386628,69792416,640,10237036,(-82907532),67402753,2332755,89905797,(-17858674),3894036]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr18,fr31,fr97,fr99,fr108,fr100,fr96,fr153],[2,(-263427086),360087912,38417698,203758082,1921922,10000004800,155386628,640,10237036,17858674,(-82907532),67402753,2332755,89905797,69792416,3894036]⟩,⟨[fr155,fr156,fr1,fr15,fr16,fr4,fr5,fr157,fr6,fr7,fr18,fr8,fr9,fr158,fr159,fr160],[4,1211025,566756040,155010140,77504624,20000000000,81436064,322,13056412,80,22265760,158941332,594281012,(-91490545),17003440,322]⟩,⟨[fr167,fr156,fr1,fr15,fr164,fr29,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr18,fr31,fr165,fr168],[1,13848623,70438584,32682986,13,65181038,75107659,71250426,5000000000,38567367,97679017,3264103,20,5566440,70425383,4250860,65181038]⟩]
private theorem frk6:FQ.allOk 16 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr167,fr156,fr21,fr1,fr15,fr30,fr3,fr4,fr5,fr109,fr6,fr7,fr18,fr31,fr158,fr120,fr168],[20,21920977,649959164,1408771576,1303618832,1502153180,1425008624,100000000000,2728629436,1303620812,65282060,400,111328800,1408507764,255051587,85017200,1303620812]⟩,⟨[fr163,fr156,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr36,fr44,fr50,fr51,fr177,fr52],[6,490569651,575662425,609853015,450645954,274471635,30000000000,339097303,693767203,19584618,120,944000654,22668871,33398640,292506563,25505160,325905203]⟩,⟨[fr163,fr156,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr36,fr44,fr53,fr57,fr55,fr178,fr52],[12,141801090,1151324850,541511424,901291908,548943270,60000000000,709339800,39169236,240,531612096,45337742,678194606,312713103,66797280,51010320,312713103]⟩,⟨[fr163,fr156,fr1,fr15,fr30,fr3,fr4,fr23,fr38,fr7,fr44,fr53,fr50,fr60,fr179,fr67,fr52],[12,186160227,1151324850,541511424,901291908,548943270,60000000000,709339800,39169236,240,45337742,678194606,66797280,245915823,51010320,(-570781332),312713103]⟩,⟨[fr163,fr156,fr1,fr15,fr30,fr2,fr3,fr4,fr23,fr6,fr7,fr44,fr53,fr50,fr85,fr181,fr52],[12,100317048,1151324850,355741698,808407045,92884863,548943270,60000000000,709339800,39169236,240,45337742,771079469,66797280,160072644,51010320,219828240]⟩,⟨[fr167,fr156,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr97,fr98,fr99,fr100,fr120,fr101,fr12],[84,1784990300,3684958804,756773660,797337448,420000000000,4965378600,274184652,1680,6069857180,(-5552269696),1227096836,210446352,5552269696,357072240,1253502127,467580960]⟩,⟨[fr167,fr156,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr31,fr97,fr98,fr99,fr100,fr120,fr103],[84,63907213,3684958804,756773660,797337448,420000000000,4965378600,274184652,1680,467580960,6069857180,(-5552269696),1227096836,210446352,5552269696,357072240,1253502127]⟩,⟨[fr167,fr156,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr97,fr98,fr99,fr100,fr149,fr42,fr12],[84,349202766,3684958804,756773660,797337448,420000000000,4965378600,274184652,1680,6069857180,(-5552269696),1227096836,210446352,5552269696,357072240,1253502127,467580960]⟩,⟨[fr167,fr156,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr31,fr97,fr100,fr153,fr107],[20,21921003,771346976,105150764,1425006644,198532368,121387812,100000000000,1182233000,65282060,400,111328800,1408507764,(-1303620812),1303620812,85017200,255051587]⟩,⟨[fr167,fr156,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr31,fr97,fr100,fr102,fr182,fr12],[20,133249816,105150764,653659668,198532368,121387812,100000000000,771346976,1953579976,65282060,400,1408507764,(-1303620812),1303620812,85017200,255051587,111328800]⟩,⟨[fr167,fr156,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr31,fr97,fr100,fr104,fr110],[20,21921029,771346976,105150764,1425006644,198532368,121387812,100000000000,1182233000,65282060,400,111328800,1408507764,(-1303620812),1303620812,85017200,255051587]⟩,⟨[fr167,fr156,fr1,fr15,fr30,fr4,fr22,fr116,fr7,fr97,fr99,fr108,fr118,fr159,fr121,fr12,fr61],[12,7879390,1700268120,465028488,543457496,59645330100,354669900,39169236,240,1073503236,709339800,357834412,1395739904,51010320,(-274471635),66797280,1681976796]⟩,⟨[fr167,fr156,fr1,fr15,fr30,fr4,fr22,fr116,fr7,fr97,fr99,fr118,fr159,fr121,fr12,fr183,fr114],[12,7879390,1700268120,107194076,901291908,59645330100,354669900,39169236,240,357834412,1425008624,1395739904,51010320,(-274471635),66797280,(-822864088),357834412]⟩,⟨[fr167,fr156,fr1,fr15,fr30,fr4,fr22,fr116,fr7,fr18,fr97,fr99,fr119,fr118,fr161,fr150,fr114],[60,57562325,8501340600,1358834468,3683595452,298226650500,1773349500,195846180,1200,333986400,966307972,5890746988,411432044,6978699520,255051600,(-1372358175),966307972]⟩,⟨[fr167,fr156,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr7,fr18,fr97,fr100,fr184,fr152,fr102,fr185],[20,285734965,105150764,653659668,198532368,121387812,100000000000,771346976,1953579976,400,111328800,(-1303620812),1303620812,(-1473789824),(-65282060),85017200,255051587]⟩,⟨[fr167,fr156,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr97,fr99,fr100,fr184,fr152,fr102,fr186,fr12],[28,44547654,1227096836,760854140,895022896,324212332,140000000000,1655126200,560,(-1207991556),771346976,1207991556,(-829150592),(-91394884),119024080,125668129,155860320]⟩,⟨[fr167,fr156,fr1,fr15,fr30,fr4,fr22,fr7,fr18,fr97,fr99,fr108,fr184,fr152,fr102,fr187,fr61],[12,7879937,1700268120,465028488,543457496,59645330100,354669900,240,66797280,1073503236,709339800,357834412,1395739904,(-39169236),51010320,274471635,1681976796]⟩,⟨[fr167,fr156,fr1,fr15,fr30,fr4,fr22,fr7,fr18,fr97,fr99,fr184,fr152,fr102,fr187,fr183,fr114],[12,7879937,1700268120,107194076,901291908,59645330100,354669900,240,66797280,357834412,1425008624,1395739904,(-39169236),51010320,274471635,(-822864088),357834412]⟩,⟨[fr167,fr156,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr18,fr97,fr100,fr154,fr188,fr102,fr189],[60,491799621,2314040928,315452292,4275019932,595597104,364163436,300000000000,3546699000,1200,333986400,(-3910862436),3910862436,(-4356087412),65282060,255051600,765154761]⟩,⟨[fr167,fr156,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr97,fr99,fr108,fr100,fr154,fr188,fr102,fr12],[42,42441882,2594654028,1141281210,1593870602,486318498,210000000000,2482689300,840,(-1057978560),1534024851,125668129,1434982947,(-192683414),45697442,178536120,233790480]⟩,⟨[fr167,fr156,fr1,fr15,fr30,fr3,fr4,fr23,fr116,fr7,fr18,fr97,fr99,fr108,fr154,fr102,fr190],[28,350761917,3643079948,760854140,1700350600,324212332,140000000000,1655126200,91394884,560,155860320,1207991556,1979338532,402663852,2392160224,119024080,478327649]⟩,⟨[fr167,fr156,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr18,fr97,fr99,fr108,fr100,fr191,fr96,fr102],[42,184124584,2594654028,1141281210,1593870602,486318498,210000000000,2482689300,840,233790480,(-1057978560),1534024851,125668129,1434982947,101288530,137092326,178536120]⟩]
private theorem frk7:FQ.allOk 16 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr31,fr44,fr45,fr46,fr47,fr48],[20,(-579206217),4499937090,937395534,1452276524,2959966340,918277190,100000048000,413253254,1967119534,697924160,6400,1331678948,432409578,102370360,260698771,38940360,363069131]⟩,⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr44,fr53,fr54,fr55,fr56,fr48],[24,(-135024966),5399924508,628970736,1246827924,3551959608,1101932628,120000057600,1864639536,837508992,7680,606206928,353590192,826506508,311706981,122844432,46728432,311706981]⟩,⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr44,fr53,fr45,fr58,fr59,fr48],[24,(-197145441),5399924508,628970736,1246827924,3551959608,1101932628,120000057600,1864639536,837508992,7680,606206928,353590192,826506508,122844432,188862549,46728432,311706981]⟩,⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr3,fr4,fr23,fr6,fr7,fr44,fr53,fr12,fr45,fr83,fr84,fr48],[24,(-853978443),5399924508,628970736,1246827924,3551959608,1101932628,120000057600,1864639536,837508992,7680,353590192,826506508,44779611,78064821,606206928,46728432,311706981]⟩,⟨[fr130,fr14,fr1,fr4,fr22,fr131,fr132,fr7,fr117,fr133,fr134,fr120,fr121,fr12,fr61,fr125,fr135,fr136],[4,896978882,1083642856,19844622972,155386628,519956756,139584832,1280,758693500,519956756,1214903500,7788072,(-91827719),20474072,902758928,1350686768,519956756,1197971016]⟩,⟨[fr130,fr14,fr1,fr15,fr30,fr4,fr22,fr137,fr132,fr7,fr133,fr138,fr120,fr121,fr12,fr61,fr139,fr111],[4,(-317924618),1083642856,471900109,759935875,19844622972,155386628,391220869,139584832,1280,519956756,303725875,7788072,(-91827719),20474072,1189552319,391220869,471668482]⟩,⟨[fr169,fr156,fr1,fr15,fr3,fr4,fr5,fr23,fr157,fr132,fr7,fr18,fr32,fr158,fr120,fr160,fr170],[12,160532681,1105987108,273076380,594281012,60000000000,1624824256,2334164056,31146682,39169236,240,66797280,901291908,22668871,51010320,31146682,340035540]⟩,⟨[fr167,fr156,fr1,fr15,fr29,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr44,fr53,fr45,fr46,fr177,fr48],[24,240407889,2302649700,1083022848,1250852412,1802583816,1097886540,120000000000,1418679600,78338472,480,1063224192,507626288,522487604,133594560,179118543,102020640,312713103]⟩,⟨[fr167,fr156,fr1,fr15,fr29,fr30,fr2,fr3,fr4,fr23,fr6,fr7,fr44,fr53,fr54,fr55,fr178,fr48],[8,37203414,767549900,183803584,239746772,512259256,88602016,365962180,40000000000,472893200,26112824,160,110140752,380900572,59936693,44531520,34006880,59936693]⟩,⟨[fr167,fr156,fr1,fr15,fr29,fr30,fr2,fr3,fr4,fr23,fr116,fr7,fr44,fr53,fr45,fr179,fr118,fr48],[12,207433524,1151324850,183274338,267189120,722173365,179118543,548943270,60000000000,709339800,39169236,240,134400782,679187069,66797280,51010320,145692840,66797280]⟩,⟨[fr167,fr156,fr1,fr15,fr29,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr31,fr44,fr53,fr180,fr105,fr48],[6,142589562,575662425,266321590,308278981,450645954,274471635,30000000000,354669900,19584618,120,33398640,252503682,124689511,137273084,25505160,2217061,76515480]⟩]
private theorem frk8:FQ.allOk 17 frc8=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
section
theorem siteF64x0x60:Rules53 .f 64 ⟨380730093,109819379,-415363107,91827719,115854784,-147998317,-38161470,0,34896208,0,0,5000002400,-78643705,320,5118518,0,1947018⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk3 0 ζ h.bi re h.so A un h.q.hc h.cz ezr erz kz t l y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 0 ζ lev h.bi h.q.hv.2 h.q.hr h.q.he.1 A un h.q.hc h.cz h.q.hL ezr erz t y
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 1 ζ lev h.q.hi h.bi A ut uv h.q.hc h.cz h.q.hL ez kz kwz low y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 0 ζ lev I F h.q.ha B J A un uv h.q.hc K D hg her y x
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 0 ζ lev I F B J A un uv h.q.hc K D hg her y x
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 1 ζ lev h.q.hi I B J A un uv cm K D gr her t y
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 2 ζ lev h.q.hi I B J A un uv cm K D gr her a1 y
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 3 ζ lev h.q.hi I F B J A uv cm K D gr her a1 y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hi
  have N:=h.q.hc
  have Q:=h.vCases
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=K;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 0 ζ lev F D R B I A un uv N J hg hs lmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 1 ζ lev F D B I A un uv N J hg hk lmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 1 ζ lev F D R B I A uv N J hg hs rv t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 2 ζ lev F D B I A un uv N J hg hk t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 2 ζ lev F D R B I A uv N J hg hs rv lmu t y s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 w (21) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 3 ζ lev F D B A ut N J hg hk lmu t y s0 s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 4 ζ lev F D B h.q.hs I A ut N J hk lmu t y s0 s2
     ·have s16:1≤e:=by have:=K;omega
      have s17:=hv s1
      rcases splitGap53 h.q.hp (by decide) (15) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 5 ζ lev F D B A ut N J hg hk lmu t y s0 s13 s2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·rcases step53 w (20) with s4|s4
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 4 ζ lev K F D I A uv cm J hk l y g s2 s4
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 5 ζ lev F D B I A uv cm J hs l y g s2 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ya s11 s3
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 6 ζ lev F re I A ut ue cm J hk l y g s0 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 7 ζ lev F B re I A ut cm J hk l y g s0 s1
    ·have s06:1≤e:=by have:=K;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 B s07 s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 8 ζ lev K F I A un uv cm J hk l y g s1 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 9 ζ lev F D B I A uv cm J hs l y g s1 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 3 ζ lev F D R B I A uv N J hs rv hL lmu g y s0
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 6 ζ lev F D B I A un uv cm J hk lmu g y s0 s1
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 lev g s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 7 ζ lev F D B I A uv ue J hk rv g y s1 s11 s21
     ·rcases Q with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 8 ζ lev F B re I A ut ue J hk y s1 s11 s2 s21 s3
      ·have s36:1≤e:=by have:=K;omega
       have s37:=hv s3
       rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 B s37 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 9 ζ lev K F D B I A uv J hk y s1 s11 s2 s21 s4
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 10 ζ lev F B re I A uv ue cm J hk rv y s1 s11 s21
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.bi
  have I:=h.cz
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.so
  have N:=h.q.hi
  have Q:=h.q.hp
  have R:=h.vCases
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 11 ζ lev F B D A uv J I hg high.eq hw high.w2 la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 12 ζ lev F B D M A uv J I K hg high.eq high.w2 la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 13 ζ lev F B D M A uv J I hg high.eq high.w2 la y l h.limit
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 14 ζ lev N F B h.q.ha D A uv J I K hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 15 ζ lev F B D M A uv J I hg high.eq high.w2 lm la y l
   ·rcases splitGap53 Q (by decide) (22) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 Q (by decide) (21) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 16 ζ lev F B D A av J I K hg high.eq la y t s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 17 ζ lev F B D M A ut J I K high.eq la y t s1 s2
     ·have s16:1≤e:=by have:=N;omega
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 18 ζ lev F B D A ut J I K hg high.eq la y t s0 s11
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 19 ζ lev F B D M A uv J I K high.eq la y t s0 s1
     ·have s16:1≤e:=by have:=N;omega
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 20 ζ lev N F B A uv cm I K ie high.eq g y t s0 s11
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 Q (by decide) (20) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 21 ζ lev F B h.q.ha D A ut cm I high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 i 0 with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 10 ζ lev F B A ut cm I high.w2 high.w5 g y t l s0 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 22 ζ lev N F A ut cm I high.eq g y t l s0 s1 s4 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 23 ζ lev F D A ut cm I high.eq lm g y t l s0 s3 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 4 ζ lev F A ut ay cm I ie high.eq g y t l s0 s1 s2 s3
      ·rcases splitGap53 Q (by decide) (21) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 5 ζ lev F B D A ut ya cm I high.eq lm y t l s0 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 11 ζ lev F B A ut cm I high.w2 high.w5 g y t l s0 s3
    ·have s06:1≤e:=by have:=N;omega
     rcases splitGap53 Q (by decide) (21) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk2 0 lev B D high.eq high.w2 g s0 s01 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 24 ζ lev N F A un uv cm I high.eq high.w2 g y t l s01 s1
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 25 ζ lev F B D M A uv cm I K high.eq high.w2 lm g y7 eq7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 26 ζ lev F B D A uv cm I K high.w2 high.w5 lm la g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 27 ζ lev F B D M A uv I K hg high.eq high.w2 lm la cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 28 ζ lev F B D M A uv J I K high.eq high.w2 lm la g y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 29 ζ lev F B D M A uv I K hg high.eq high.w2 lm la cg y
end
section
theorem siteG128x0x60 {P:ℤ} (hp:128≤P):Rules53 .g P ⟨251506889,109817879,-415363707,91490545,116191358,-188305586,-57079708,0,3264103,113197927,0,5000000000,-59936693,20,5566440,0,4250860⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hv.2
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·rcases step53 e 0 with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk3 1 ζ I re h.so A un B J ezr erz kz l y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk3 2 ζ I re A un B J ez ezr erz t l y s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 30 ζ lev I D h.q.hr A un yn B J F ezr erz t y h.oddLimit
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 2 ζ lev I D h.q.hr A un B J F ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 3 ζ lev I D h.q.hr A un B J F ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 4 ζ lev I h.q.he.2 h.so A B J F ez ezr kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have M:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 12 ζ lev I F h.q.hK B J A un uv h.q.hc K D hg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 31 ζ lev I F h.q.hK h.q.ha B J A un uv h.q.hc K D hg y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 6 ζ lev I F J A un uv yn cm K D her t y h.oddLimit s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 0 ζ lev M I F B J A un av h.q.hc K D hg t y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 13 ζ lev M I B J A un uv cm K D gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 14 ζ lev M I B J A un uv cm K ef gr her y2 l
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 15 ζ lev M I B J A un uv cm K D gr her z3 y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 16 ζ lev I B J A un uv ue cm K D ef gr her y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 17 ζ lev M I F J A uv cm K D ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  have K:=h.cz
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 7 ζ lev I D N B J A uv F K hg hs rv lmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 1 ζ lev I D B J A un uv F K hg hs lmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 8 ζ lev I D N B re J A uv F K hs rv t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 2 ζ lev I D B J A uv F K hg hs rv t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 9 ζ lev I D N B re J A uv cm K hs rv lmu y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 3 ζ lev I D B J A uv cm K hs rv lmu t y g s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 18 ζ lev h.q.hi I B J A ut ue cm K hs rv l y g
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 10 ζ lev I D N B J A uv F K h.q.hL hg hs rv y h.limit s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 4 ζ lev I D B re J A uv F K hs rv lmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.so
  have M:=h.q.hc
  have N:=h.q.hi
  have Q:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 5 ζ lev B D K A uv M J hg high.eq hw high.w2 la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 6 ζ lev B D K A uv M J F hg high.eq hw high.w2 la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 7 ζ lev B D K A uv M J hg high.eq hw high.w2 la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 8 ζ lev N I B D K A uv M J F hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 9 ζ lev I B D K A un uv M J hg high.eq la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 10 ζ lev N I B D K A uv M J F hg high.eq la y t
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 11 ζ lev I B D A ut cm J high.eq high.w2 lm g y t l s0
    ·have s06:1≤e:=by have:=N;omega
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 12 ζ lev I B D A ut cm J high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 19 ζ lev I B D A ut cm J F high.w2 high.w5 g y7 eq7 s0
     ·have s06:1≤e:=by have:=N;omega
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 13 ζ lev I B D A ut cm J F high.eq high.w2 high.w5 g y7 eq7 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 20 ζ lev I B D A un uv cm J F high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 14 ζ lev I B D K A un uv J F high.eq la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 15 ζ lev I B D K A uv J high.eq high.w2 la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 16 ζ lev I B D A ut J F high.eq high.w2 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=N;omega
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 17 ζ lev I B D A ut J F high.eq high.w2 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 18 ζ lev N I B D K A uv J F high.eq la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 19 ζ lev I B D K A uv J high.eq high.w2 lm la g cg y s02
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 20 ζ lev I B D K A uv cm J F high.eq high.w2 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 21 ζ lev I B D K A uv J F high.eq high.w2 lm la g cg y
