import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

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
private noncomputable def fr155:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1271269658 (.sub (.v 0) (.v 1))) (.mul 1015172944 (.v 1))) (.mul (-1211290587) (.v 2))) (.mul 302142515 (.v 3))) (.mul 706380473 (.sub (.v 4) (.v 5)))) (.mul (-605645304) (.v 6))) (.mul (-292000284) (.sub (.v 7) (.v 5)))) (.mul (-119596666) (.sub (.add (.sub (.v 13) (.v 14)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 100051681 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 35337996 (.v 10))) (.mul 25509784 (.v 11))) (.mul 5558427 (.v 12))) (.k 0)
private noncomputable def fr156:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr157:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1271269658 (.sub (.v 0) (.v 1))) (.mul 1015172944 (.v 1))) (.mul (-1211290587) (.v 2))) (.mul 302142515 (.v 3))) (.mul 706380473 (.sub (.v 4) (.v 5)))) (.mul (-605645304) (.v 6))) (.mul (-292000284) (.sub (.v 7) (.v 5)))) (.mul (-119596666) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 100051681 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 35337996 (.v 10))) (.mul 25509784 (.v 11))) (.mul 5558427 (.v 12))) (.k 0)
private noncomputable def fr158:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr159:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr160:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr161:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1271269658 (.sub (.v 0) (.v 1))) (.mul 1015172944 (.v 1))) (.mul (-1211290587) (.v 2))) (.mul 302142515 (.v 3))) (.mul 706380473 (.sub (.v 4) (.v 5)))) (.mul (-605645304) (.v 6))) (.mul (-292000284) (.sub (.v 7) (.v 5)))) (.mul (-119596666) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 100051681 (.v 8))) (.mul 267091658 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-268791915) (.v 16))) (.mul 35337996 (.v 10))) (.mul 25509784 (.v 11))) (.mul 5558427 (.v 12))) (.k 0)
private noncomputable def fr162:FQ.R:=.le (.add (.v 14) (.mul 2 (.v 16))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr163:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr164:FQ.R:=.le (.sub (.add (.mul 2 (.v 16)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr165:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr166:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def fr167:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr168:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr169:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr170:FQ.R:=.le (.v 13) (.v 16)
private noncomputable def fr171:FQ.R:=.le (.sub (.v 17) (.v 13)) (.v 11)
private noncomputable def fr172:FQ.R:=.le (.v 17) (.v 13)
private noncomputable def fr173:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr174:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr175:FQ.R:=.le (.v 17) (.mul 2 (.v 13))
private noncomputable def fr176:FQ.R:=.le (.v 17) (.mul 3 (.v 13))
private noncomputable def fr177:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr178:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr179:FQ.R:=.le (.mul 2 (.v 13)) (.v 16)
private noncomputable def fr180:FQ.R:=.le (.add (.mul (-6) (.v 13)) (.mul 5 (.v 17))) (.v 12)
private noncomputable def fr181:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.v 13))
private noncomputable def fr182:FQ.R:=.le (.mul 4 (.v 16)) (.v 11)
private noncomputable def fr183:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr184:FQ.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def fr185:FQ.R:=.eq (.v 16) (.mul 3 (.v 13))
private noncomputable def fr186:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr188:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 13))
private noncomputable def fr189:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fr190:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr191:FQ.R:=.le (.v 4) (.v 6)
private noncomputable def fr192:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 1))
private noncomputable def fr193:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def fr194:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr195:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr196:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr197:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr198:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr199:FQ.R:=.eq (.v 16) (.mul 2 (.v 13))
private noncomputable def fr200:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 251506889 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 91490545 (.v 3))) (.mul 116191358 (.sub (.v 4) (.v 5)))) (.mul (-188305586) (.v 6))) (.mul (-57079708) (.sub (.v 7) (.v 5)))) (.mul 3264103 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 5566440 (.v 11))) (.mul 4250860 (.v 12))) (.k 0)
private noncomputable def fr201:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def fr202:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def fr203:FQ.R:=.le (.mul (-4) (.v 13)) (.v 12)
private noncomputable def fr204:FQ.R:=.le (.mul (-8) (.v 13)) (.v 12)
private noncomputable def fr205:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr206:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 251506889 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 91490545 (.v 3))) (.mul 116191358 (.sub (.v 4) (.v 5)))) (.mul (-188305586) (.v 6))) (.mul (-57079708) (.sub (.v 7) (.v 5)))) (.mul 3264103 (.v 8))) (.mul 113197927 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-59936693) (.v 14))) (.mul 20 (.v 10))) (.mul 5566440 (.v 11))) (.mul 4250860 (.v 12))) (.k 0)
private noncomputable def fr207:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr208:FQ.R:=.le (.add (.mul (-12) (.v 13)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fr209:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr210:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 251506889 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 91490545 (.v 3))) (.mul 116191358 (.sub (.v 4) (.v 5)))) (.mul (-188305586) (.v 6))) (.mul (-57079708) (.sub (.v 7) (.v 5)))) (.mul 3264103 (.v 8))) (.mul 113197927 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-59936693) (.v 15))) (.mul 20 (.v 10))) (.mul 5566440 (.v 11))) (.mul 4250860 (.v 12))) (.k 0)
private noncomputable def fr211:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr212:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 251506889 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 91490545 (.v 3))) (.mul 116191358 (.sub (.v 4) (.v 5)))) (.mul (-188305586) (.v 6))) (.mul (-57079708) (.sub (.v 7) (.v 5)))) (.mul 3264103 (.v 8))) (.mul 113197927 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-59936693) (.v 16))) (.mul 20 (.v 10))) (.mul 5566440 (.v 11))) (.mul 4250860 (.v 12))) (.k 0)
private noncomputable def fr213:FQ.R:=.lt (.v 3) (.mul (-9) (.v 4))
private noncomputable def fr214:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.v 4))
private noncomputable def fr215:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))) (.mul 15 (.v 4))) (.v 3)
private noncomputable def fr216:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 13))) (.v 12)
private noncomputable def fr217:FQ.R:=.le (.mul 7 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr218:FQ.R:=.le (.mul (-5) (.v 13)) (.v 12)
private noncomputable def fr219:FQ.R:=.le (.mul 2 (.v 13)) (.v 12)
private noncomputable def fr220:FQ.R:=.le (.mul 9 (.v 13)) (.v 12)
private noncomputable def fr221:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 16))) (.v 12)
private noncomputable def fr222:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 15))) (.v 12)
private noncomputable def fr223:FQ.R:=.eq (.v 15) (.mul 2 (.v 13))
private noncomputable def fr224:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 13))
private noncomputable def fr225:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 13))
private noncomputable def fr226:FQ.R:=.le (.mul 11 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr227:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr228:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 13))
private noncomputable def fr229:FQ.R:=.le (.mul 17 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr230:FQ.R:=.le (.mul 4 (.v 13)) (.v 15)
private noncomputable def fr231:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 196263349 (.sub (.v 0) (.v 1))) (.mul 158633468 (.v 1))) (.mul (-217422020) (.v 2))) (.mul 64174731 (.v 3))) (.mul 95256771 (.sub (.v 4) (.v 5)))) (.mul (-124383815) (.v 6))) (.mul (-48171377) (.sub (.v 7) (.v 5)))) (.mul (-17523824) (.sub (.add (.sub (.v 13) (.v 14)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 5972812 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 4482362 (.v 11))) (.mul 1854358 (.v 15))) (.mul 1963151 (.v 12))) (.k 0)
private noncomputable def fr232:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr233:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr234:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 196263349 (.sub (.v 0) (.v 1))) (.mul 158633468 (.v 1))) (.mul (-217422020) (.v 2))) (.mul 64174731 (.v 3))) (.mul 95256771 (.sub (.v 4) (.v 5)))) (.mul (-124383815) (.v 6))) (.mul (-48171377) (.sub (.v 7) (.v 5)))) (.mul (-17523824) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 5972812 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 4482362 (.v 11))) (.mul 1854358 (.v 16))) (.mul 1963151 (.v 12))) (.k 0)
private noncomputable def fr235:FQ.R:=.le (.mul (-2) (.v 13)) (.v 16)
private noncomputable def fr236:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr237:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr238:FQ.R:=.le (.sub (.k 0) (.v 13)) (.v 8)
private noncomputable def fr239:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 196263349 (.sub (.v 0) (.v 1))) (.mul 158633468 (.v 1))) (.mul (-217422020) (.v 2))) (.mul 64174731 (.v 3))) (.mul 95256771 (.sub (.v 4) (.v 5)))) (.mul (-124383815) (.v 6))) (.mul (-48171377) (.sub (.v 7) (.v 5)))) (.mul (-17523824) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 5972812 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-40575716) (.v 16))) (.mul 20 (.v 10))) (.mul 4482362 (.v 11))) (.mul 1854358 (.v 17))) (.mul 1963151 (.v 12))) (.k 0)
private noncomputable def fr240:FQ.R:=.le (.mul (-2) (.v 13)) (.v 17)
private noncomputable def fr241:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr242:FQ.R:=.le (.mul 5 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr243:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 196263349 (.sub (.v 0) (.v 1))) (.mul 158633468 (.v 1))) (.mul (-217422020) (.v 2))) (.mul 64174731 (.v 3))) (.mul 95256771 (.sub (.v 4) (.v 5)))) (.mul (-124383815) (.v 6))) (.mul (-48171377) (.sub (.v 7) (.v 5)))) (.mul (-17523824) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 5972812 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-40575716) (.v 16))) (.mul 20 (.v 10))) (.mul 4482362 (.v 11))) (.mul 1854358 (.v 18))) (.mul 1963151 (.v 12))) (.k 0)
private noncomputable def fr244:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 13))) (.v 18)
private noncomputable def fr245:FQ.R:=.le (.neg (.v 13)) (.v 18)
private noncomputable def fr246:FQ.R:=.le (.mul 3 (.v 13)) (.v 17)
private noncomputable def fr247:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 17))) (.v 12)
private noncomputable def fr248:FQ.R:=.le (.neg (.v 13)) (.v 17)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr71,fr72,fr73],[1,1,1]⟩,⟨[fr79,fr80,fr81],[1,1,1]⟩,⟨[fr88,fr89,fr90],[(-1),1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr213,fr214,fr215],[1,(-3),1]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr189,fr190,fr191,fr192,fr193,fr194,fr195,fr196],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem frk2:FQ.allOk 7 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr140,fr141,fr142,fr143,fr144,fr145,fr146,fr147,fr148],[(-2),1,3,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem frk3:FQ.allOk 8 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[2,501481808,1899,40339620,10000004800,236062070,69792416,640,195724349,100270386,38689132,(-64287066),10237036,3894036]⟩,⟨[fr200,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr12,fr13,fr124],[2,205873272,99,77504748,10000000000,273232598,6528206,40,195727949,36654668,27971594,11132880,8501720,144228456]⟩,⟨[fr200,fr1,fr2,fr4,fr5,fr6,fr7,fr24,fr8,fr9,fr11,fr12,fr13,fr127],[2,283378020,38752473,10000000000,40718354,6528206,40,77504748,79470827,297140506,(-182981090),11132880,8501720,116257382]⟩]
private theorem frk4:FQ.allOk 13 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr14,fr1,fr15,fr16,fr17,fr4,fr5,fr6,fr7,fr18,fr8,fr9,fr19,fr20],[4,(-1260999),1083642856,80679240,40343418,198393326,20000009600,230086420,139584832,1280,20474072,270429838,519956756,21735071,7788072]⟩,⟨[fr0,fr14,fr21,fr1,fr4,fr22,fr23,fr6,fr7,fr18,fr24,fr10,fr25,fr26,fr27],[1,(-2427980),50135193,270910714,4964848949,35153451,7386412,34896208,320,5118518,147998317,129989189,77693314,7546498,1947018]⟩,⟨[fr200,fr201,fr1,fr15,fr16,fr4,fr5,fr6,fr7,fr18,fr8,fr9,fr25,fr42,fr204],[1,6171872,141689010,38752535,19376156,5000000000,20359016,3264103,20,5566440,39735333,148570253,161,(-22872596),4250860]⟩,⟨[fr200,fr201,fr1,fr15,fr16,fr4,fr5,fr6,fr7,fr18,fr8,fr9,fr25,fr43,fr120],[1,12041028,141689010,38752535,19376156,5000000000,20359016,3264103,20,5566440,39735333,148570253,161,22872596,4250860]⟩,⟨[fr200,fr201,fr1,fr30,fr3,fr4,fr6,fr7,fr18,fr24,fr8,fr10,fr25,fr26,fr205],[4,13359453,548362744,361766248,18393296,20000000000,13056412,80,22265760,273232796,118223300,539101124,136616596,35625213,17003440]⟩]
private theorem frk5:FQ.allOk 14 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr18,fr36,fr32,fr33,fr37],[6,(-320844459),1365485906,133551637,434362795,259978378,30000014400,852553609,1318713493,209377248,1920,30711108,73160080,453627107,11682108,272511155]⟩,⟨[fr35,fr14,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr18,fr39,fr32,fr40,fr41],[12,(-96666608),277919036,2730971812,848673244,519956756,60000028800,1972210492,2904530260,418754496,3840,61422216,524969964,927306560,15504779,23364216]⟩,⟨[fr35,fr14,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr18,fr39,fr32,fr42,fr41],[12,(-127676166),277919036,2730971812,848673244,519956756,60000028800,1972210492,2904530260,418754496,3840,61422216,524969964,927306560,(-15504779),23364216]⟩,⟨[fr35,fr14,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr38,fr7,fr18,fr39,fr32,fr43,fr41],[12,(-143180945),2250129528,2730971812,1972210492,848673244,519956756,60000028800,932319768,418754496,3840,61422216,524969964,927306560,15504779,23364216]⟩,⟨[fr35,fr14,fr21,fr1,fr15,fr3,fr4,fr23,fr38,fr7,fr49,fr55,fr59,fr67,fr68,fr69],[1,56724561,268436614,241068621,218301421,29842093,5000002400,77693314,34896208,320,(-32143533),5118518,1947018,43747497,147998317,40462910]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr38,fr7,fr44,fr55,fr59,fr67,fr68,fr70],[14,794143854,3149955963,780152850,1138033522,642794033,70000033600,1087706396,488546912,4480,344012030,71659252,27258252,612464958,933942916,1140569543]⟩,⟨[fr35,fr14,fr1,fr2,fr3,fr4,fr22,fr74,fr38,fr7,fr49,fr75,fr76,fr67,fr61,fr77],[2,(-481814),482137242,195726248,59684186,9972446679,27558121,100270386,69792416,640,(-64287066),10237036,3894036,87494994,591989470,80925820]⟩,⟨[fr35,fr14,fr1,fr30,fr2,fr3,fr4,fr22,fr38,fr7,fr49,fr75,fr76,fr67,fr61,fr78],[2,(-481814),432002049,100270386,195726248,109819379,9922311486,77693314,69792416,640,35983320,10237036,3894036,87494994,391448698,69479759]⟩,⟨[fr35,fr14,fr21,fr1,fr3,fr4,fr5,fr23,fr38,fr7,fr49,fr75,fr76,fr67,fr82,fr77],[1,(-240907),50135193,241068621,29842093,5000002400,218301421,295994735,34896208,320,(-32143533),5118518,1947018,43747497,147998317,40462910]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr38,fr7,fr44,fr75,fr76,fr67,fr82,fr78],[14,(-3372698),3149955963,780152850,1138033522,642794033,70000033600,1087706396,488546912,4480,344012030,71659252,27258252,612464958,933942916,1140569543]⟩,⟨[fr35,fr14,fr1,fr15,fr4,fr22,fr38,fr7,fr99,fr123,fr67,fr120,fr121,fr12,fr61,fr124],[12,(-10436890),3250928568,242037720,59533868916,466159884,418754496,3840,1036911518,104591750,943336964,23364216,(-275483157),61422216,594673492,1566796304]⟩,⟨[fr35,fr14,fr1,fr15,fr4,fr22,fr38,fr7,fr99,fr123,fr67,fr120,fr121,fr12,fr61,fr112],[4,257653754,1083642856,80679240,19844622972,155386628,139584832,1280,19221276,100147096,575578372,7788072,(-91827719),20474072,1503888084,391699076]⟩,⟨[fr155,fr21,fr1,fr3,fr4,fr74,fr6,fr7,fr8,fr9,fr25,fr11,fr12,fr13,fr156],[8,449583319,1744409997,304363715,38086453344,608727514,800413448,282703968,396383671,3840051247,700747386,(-1107665304),204078272,44467416,956773328]⟩,⟨[fr206,fr201,fr1,fr15,fr207,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr18,fr36,fr208,fr209],[1,13848623,135619622,97864024,130362089,75107659,6069388,5000000000,234110481,293222131,3264103,20,5566440,70425383,4250860,65181038]⟩,⟨[fr206,fr201,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr18,fr39,fr202,fr120,fr85],[12,506340237,129252524,1105987108,901291908,594281012,60000000000,1897900636,2607240436,39169236,240,66797280,1303620812,22668871,51010320,623549732]⟩,⟨[fr206,fr201,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr165,fr39,fr32,fr149,fr12],[2,13324979,13985797,191887475,31177782,68821674,10000000000,346541934,464765234,6528206,40,22668871,113345180,96368665,8501720,11132880]⟩,⟨[fr206,fr201,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr18,fr39,fr32,fr43,fr216],[12,143514683,129252524,1105987108,277742176,594281012,60000000000,1897900636,2607240436,39169236,240,66797280,680071080,623549732,130362089,51010320]⟩,⟨[fr206,fr201,fr1,fr30,fr3,fr4,fr5,fr23,fr74,fr38,fr7,fr18,fr165,fr39,fr32,fr203],[2,30714902,191887475,31177782,68821674,10000000000,360527731,464765234,13985797,6528206,40,11132880,22668871,113345180,82382868,8501720]⟩,⟨[fr206,fr201,fr21,fr1,fr15,fr3,fr4,fr23,fr38,fr7,fr18,fr165,fr39,fr32,fr217,fr120],[4,31318333,814588808,414952732,817794996,12932220,20000000000,236446600,13056412,80,22265760,138871088,226690360,161559548,15588891,17003440]⟩,⟨[fr206,fr201,fr21,fr1,fr30,fr3,fr4,fr22,fr74,fr38,fr7,fr44,fr53,fr75,fr220,fr67],[12,7041684,83914188,1151324850,901291314,548943270,59645330397,354669603,594,39169236,240,45337742,1303620218,66797280,51010320,680071080]⟩,⟨[fr206,fr201,fr1,fr15,fr30,fr4,fr22,fr38,fr7,fr18,fr99,fr123,fr67,fr204,fr150,fr61],[12,11512465,1700268120,465028488,543457496,59645330100,354669900,39169236,240,66797280,888257006,178917206,1395739904,51010320,(-274471635),966307972]⟩,⟨[fr206,fr201,fr1,fr15,fr30,fr4,fr5,fr23,fr38,fr7,fr18,fr99,fr123,fr67,fr120,fr151],[12,81942820,1700268120,465028488,543457496,60000000000,256968172,966307972,39169236,240,66797280,888257006,178917206,1395739904,51010320,274471635]⟩]
private theorem frk6:FQ.allOk 15 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr18,fr31,fr32,fr33,fr34],[1,(-26222961),209413574,13174901,54502231,117812325,61497140,5000002400,78506332,156199646,34896208,320,5118518,30360757,30185992,1947018,54502231]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr36,fr49,fr50,fr51,fr47,fr52],[6,(-500524083),1365485906,587178744,887989902,259978378,30000014400,398926502,865086386,209377248,1920,980414294,(-31009558),30711108,332358023,11682108,363069131]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr36,fr49,fr57,fr55,fr56,fr52],[6,(-292334032),1365485906,587178744,887989902,259978378,30000014400,398926502,865086386,209377248,1920,980414294,(-31009558),363069131,30711108,11682108,363069131]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr4,fr22,fr6,fr7,fr36,fr49,fr50,fr60,fr59,fr52,fr61,fr62],[2,(-94233381),541821428,195726248,295996634,9922311486,77693314,69792416,640,673442602,(-183655438),10237036,197445467,3894036,207682503,634999966,259978378]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr63,fr3,fr4,fr22,fr6,fr7,fr49,fr50,fr60,fr59,fr52,fr64],[4,148254539,768278575,399995304,591993268,8542808,315364281,19844622972,155386628,139584832,1280,297588918,20474072,58169633,7788072,78643705,477392935]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr4,fr22,fr6,fr7,fr36,fr49,fr50,fr60,fr59,fr52,fr65,fr66],[3,(-617600046),812732142,1246089321,1656473278,14883467229,116539971,104688624,960,2915163801,(-15504779),15355554,772418175,5841054,787773729,129989189,1212478327]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr38,fr7,fr49,fr50,fr85,fr86,fr52,fr87],[6,(-151769699),1365485906,587178744,887989902,259978378,30000014400,398926502,865086386,209377248,1920,(-31009558),30711108,94001610,11682108,363069131,273947483]⟩,⟨[fr35,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr74,fr7,fr49,fr53,fr85,fr86,fr91,fr92,fr93],[3,(-58955286),682742953,12323181,362192011,129989189,15000007200,151277002,81802940,960,(-15504779),281266191,47000805,5841054,15355554,29205270,(-104688624)]⟩,⟨[fr35,fr14,fr1,fr30,fr2,fr3,fr4,fr22,fr74,fr7,fr49,fr86,fr91,fr92,fr94,fr95,fr61],[6,(-2534934),1365485906,161851640,587178744,259978378,29836414217,163600183,138959518,1920,(-31009558),11682108,30711108,58410540,(-24209194),69792416,1452265130]⟩,⟨[fr35,fr14,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr49,fr86,fr91,fr92,fr94,fr95,fr82],[3,(-1267467),562532382,682742953,493052623,80925820,129989189,15000007200,233079942,960,(-15504779),5841054,15355554,29205270,(-12104597),34896208,363069131]⟩,⟨[fr35,fr14,fr1,fr30,fr2,fr3,fr4,fr23,fr74,fr38,fr7,fr49,fr53,fr86,fr91,fr92,fr96],[3,(-95269077),682742953,362192011,12323181,129989189,15000007200,163600183,69479759,57687819,960,(-15504779),281266191,5841054,15355554,29205270,47000805]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr4,fr23,fr6,fr7,fr31,fr97,fr98,fr99,fr100,fr47,fr101,fr12],[4,(-79725276),611462040,107586148,355902860,20000009600,310773256,139584832,1280,157605996,(-236090408),26906908,74682848,236090408,7788072,26217485,20474072]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr31,fr97,fr99,fr100,fr102,fr103],[4,(-22204875),692182764,76835396,398185144,3843844,20000009600,310773256,139584832,1280,20474072,73041428,(-193808124),120808976,193808124,7788072,6998265]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr97,fr99,fr100,fr104,fr12,fr105],[2,(-8527654),360087912,38417698,206090837,1921922,10000004800,155386628,69792416,640,8527654,(-82907532),67402753,89905797,3894036,10237036,6998265]⟩,⟨[fr28,fr14,fr21,fr1,fr15,fr29,fr30,fr4,fr23,fr6,fr7,fr18,fr31,fr97,fr100,fr106,fr107],[20,(-74469541),845662832,2716840744,1350648788,101589756,1609279572,100000048000,1553866280,697924160,6400,102370360,1331678948,(-1452276524),1350686768,38940360,216204789]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr97,fr99,fr108,fr100,fr56,fr12],[2,(-10070602),360087912,38417698,203758082,1921922,10000004800,155386628,69792416,640,17858674,(-82907532),67402753,2332755,89905797,3894036,10237036]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr4,fr109,fr6,fr7,fr18,fr31,fr97,fr100,fr102,fr110,fr61,fr111],[6,(-228031046),690142522,276405488,732603274,30000014400,155386628,209377248,1920,30711108,774232788,(-623047509),467660881,11682108,96088862,189743002,312274253]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr22,fr6,fr7,fr18,fr97,fr100,fr102,fr110,fr61,fr112],[6,223604747,1050911086,18327892,319139050,102690968,29766934458,233079942,209377248,1920,30711108,(-235931115),235931115,11682108,31569463,1119362418,332919737]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr4,fr22,fr6,fr7,fr18,fr31,fr97,fr100,fr102,fr110,fr113,fr114],[12,(-858713327),1150198624,782897396,1925379388,59533868916,466159884,418754496,3840,61422216,2238724836,(-1591224648),1050364972,23364216,249699329,1199764556,(-540859676)]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr97,fr100,fr102,fr110,fr115,fr61],[6,223604747,1050911086,18327892,319139050,102690968,30000014400,466159884,209377248,1920,30711108,(-235931115),235931115,11682108,31569463,332919737,653202534]⟩,⟨[fr28,fr14,fr21,fr1,fr15,fr4,fr23,fr116,fr7,fr18,fr117,fr97,fr118,fr102,fr110,fr115,fr114],[4,939188025,1789956688,1083642856,591985672,20000009600,310773256,139584832,1280,20474072,758693500,519956756,1214903500,7788072,(-91827719),1350686768,519956756]⟩,⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr4,fr22,fr116,fr7,fr119,fr108,fr118,fr120,fr121,fr12,fr122],[20,(-9173334046),5418214280,8307262140,7903865940,13019339692,99223114860,776933140,697924160,6400,519956756,2634621980,(-7583710956),38940360,(-459138595),102370360,13733908844]⟩,⟨[fr28,fr14,fr21,fr1,fr4,fr22,fr116,fr7,fr97,fr118,fr120,fr121,fr12,fr61,fr125,fr126,fr127],[4,896978882,439277516,1083642856,19844622972,155386628,139584832,1280,519956756,1214903500,7788072,(-91827719),20474072,1661452428,1350686768,519956756,758693500]⟩,⟨[fr28,fr14,fr1,fr30,fr4,fr22,fr116,fr7,fr97,fr108,fr118,fr120,fr121,fr12,fr61,fr128,fr129],[12,(-10436890),3250928568,1100636420,59533868916,466159884,418754496,3840,1559870268,675343384,943336964,23364216,(-275483157),61422216,4984357284,708197604,466159884]⟩,⟨[fr28,fr14,fr21,fr1,fr4,fr5,fr23,fr116,fr7,fr97,fr99,fr118,fr120,fr121,fr12,fr114,fr112],[12,1173549646,559139048,3250928568,60000028800,1017263516,1949583284,418754496,3840,801176768,758693500,2127323500,23364216,(-275483157),61422216,801176768,1775979804]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr116,fr7,fr18,fr97,fr99,fr108,fr118,fr149,fr150],[4,(-94993623),1079799012,76835396,527390560,3843844,20000009600,310773256,139584832,1280,20474072,193808124,314617100,64602708,304195404,7788072,(-89905797)]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr4,fr23,fr116,fr7,fr18,fr99,fr119,fr108,fr100,fr118,fr41,fr151],[24,(-184484128),5488918308,484075440,2795946332,120000057600,1864639536,837508992,7680,122844432,1398530484,40360362,168823138,506469414,536088824,46728432,297731607]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr18,fr31,fr97,fr99,fr108,fr100,fr152,fr153],[2,(-54049838),360087912,38417698,203758082,1921922,10000004800,155386628,640,10237036,87651090,(-82907532),67402753,2332755,89905797,(-69792416),3894036]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr97,fr99,fr108,fr100,fr154,fr153],[2,(-19974770),360087912,38417698,203758082,1921922,10000004800,155386628,69792416,640,10237036,(-82907532),67402753,2332755,89905797,(-17858674),3894036]⟩,⟨[fr28,fr14,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr18,fr31,fr97,fr99,fr108,fr100,fr96,fr153],[2,(-263427086),360087912,38417698,203758082,1921922,10000004800,155386628,640,10237036,17858674,(-82907532),67402753,2332755,89905797,69792416,3894036]⟩,⟨[fr157,fr14,fr21,fr1,fr4,fr158,fr74,fr159,fr6,fr7,fr18,fr8,fr9,fr19,fr20,fr160],[8,(-14),145219604,2048773712,38086453344,608727430,84,350373693,800413448,282703968,204078272,92019956,4753142392,204078286,44467416,1307147021]⟩,⟨[fr157,fr14,fr21,fr1,fr30,fr3,fr4,fr6,fr7,fr18,fr24,fr8,fr25,fr26,fr27,fr160],[24,(-197902731),8115761180,1393178744,6579325060,4753142392,114259360032,2401240344,848111904,612234816,5853919952,2102242284,6855384676,810137547,133402248,2870319984]⟩]
private theorem frk7:FQ.allOk 16 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr200,fr201,fr1,fr15,fr16,fr4,fr5,fr159,fr6,fr7,fr18,fr8,fr9,fr202,fr203,fr160],[4,1211025,566756040,155010140,77504624,20000000000,81436064,322,13056412,80,22265760,158941332,594281012,(-91490545),17003440,322]⟩,⟨[fr210,fr201,fr1,fr15,fr207,fr29,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr18,fr31,fr208,fr211],[1,13848623,70438584,32682986,13,65181038,75107659,71250426,5000000000,38567367,97679017,3264103,20,5566440,70425383,4250860,65181038]⟩,⟨[fr210,fr201,fr21,fr1,fr15,fr30,fr3,fr4,fr5,fr109,fr6,fr7,fr18,fr31,fr202,fr120,fr211],[20,21920977,649959164,1408771576,1303618832,1502153180,1425008624,100000000000,2728629436,1303620812,65282060,400,111328800,1408507764,255051587,85017200,1303620812]⟩,⟨[fr206,fr201,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr36,fr44,fr50,fr51,fr218,fr52],[6,490569651,575662425,609853015,450645954,274471635,30000000000,339097303,693767203,19584618,120,944000654,22668871,33398640,292506563,25505160,325905203]⟩,⟨[fr206,fr201,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr36,fr44,fr53,fr57,fr55,fr219,fr52],[12,141801090,1151324850,541511424,901291908,548943270,60000000000,709339800,39169236,240,531612096,45337742,678194606,312713103,66797280,51010320,312713103]⟩,⟨[fr206,fr201,fr1,fr15,fr30,fr3,fr4,fr23,fr38,fr7,fr44,fr53,fr50,fr60,fr220,fr67,fr52],[12,186160227,1151324850,541511424,901291908,548943270,60000000000,709339800,39169236,240,45337742,678194606,66797280,245915823,51010320,(-570781332),312713103]⟩,⟨[fr206,fr201,fr1,fr15,fr30,fr2,fr3,fr4,fr23,fr6,fr7,fr44,fr53,fr50,fr85,fr222,fr52],[12,100317048,1151324850,355741698,808407045,92884863,548943270,60000000000,709339800,39169236,240,45337742,771079469,66797280,160072644,51010320,219828240]⟩,⟨[fr210,fr201,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr97,fr98,fr99,fr100,fr120,fr101,fr12],[84,1784990300,3684958804,756773660,797337448,420000000000,4965378600,274184652,1680,6069857180,(-5552269696),1227096836,210446352,5552269696,357072240,1253502127,467580960]⟩,⟨[fr210,fr201,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr31,fr97,fr98,fr99,fr100,fr120,fr103],[84,63907213,3684958804,756773660,797337448,420000000000,4965378600,274184652,1680,467580960,6069857180,(-5552269696),1227096836,210446352,5552269696,357072240,1253502127]⟩,⟨[fr210,fr201,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr97,fr98,fr99,fr100,fr149,fr42,fr12],[84,349202766,3684958804,756773660,797337448,420000000000,4965378600,274184652,1680,6069857180,(-5552269696),1227096836,210446352,5552269696,357072240,1253502127,467580960]⟩,⟨[fr210,fr201,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr31,fr97,fr100,fr153,fr107],[20,21921003,771346976,105150764,1425006644,198532368,121387812,100000000000,1182233000,65282060,400,111328800,1408507764,(-1303620812),1303620812,85017200,255051587]⟩,⟨[fr210,fr201,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr31,fr97,fr100,fr102,fr188,fr12],[20,133249816,105150764,653659668,198532368,121387812,100000000000,771346976,1953579976,65282060,400,1408507764,(-1303620812),1303620812,85017200,255051587,111328800]⟩,⟨[fr210,fr201,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr31,fr97,fr100,fr104,fr110],[20,21921029,771346976,105150764,1425006644,198532368,121387812,100000000000,1182233000,65282060,400,111328800,1408507764,(-1303620812),1303620812,85017200,255051587]⟩,⟨[fr210,fr201,fr1,fr15,fr30,fr4,fr22,fr116,fr7,fr97,fr99,fr108,fr118,fr203,fr121,fr12,fr61],[12,7879390,1700268120,465028488,543457496,59645330100,354669900,39169236,240,1073503236,709339800,357834412,1395739904,51010320,(-274471635),66797280,1681976796]⟩,⟨[fr210,fr201,fr1,fr15,fr30,fr4,fr22,fr116,fr7,fr97,fr99,fr118,fr203,fr121,fr12,fr198,fr114],[12,7879390,1700268120,107194076,901291908,59645330100,354669900,39169236,240,357834412,1425008624,1395739904,51010320,(-274471635),66797280,(-822864088),357834412]⟩,⟨[fr210,fr201,fr1,fr15,fr30,fr4,fr22,fr116,fr7,fr18,fr97,fr99,fr119,fr118,fr204,fr150,fr114],[60,57562325,8501340600,1358834468,3683595452,298226650500,1773349500,195846180,1200,333986400,966307972,5890746988,411432044,6978699520,255051600,(-1372358175),966307972]⟩,⟨[fr210,fr201,fr1,fr15,fr30,fr3,fr4,fr5,fr23,fr7,fr18,fr97,fr100,fr223,fr152,fr102,fr224],[20,285734965,105150764,653659668,198532368,121387812,100000000000,771346976,1953579976,400,111328800,(-1303620812),1303620812,(-1473789824),(-65282060),85017200,255051587]⟩,⟨[fr210,fr201,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr97,fr99,fr100,fr223,fr152,fr102,fr225,fr12],[28,44547654,1227096836,760854140,895022896,324212332,140000000000,1655126200,560,(-1207991556),771346976,1207991556,(-829150592),(-91394884),119024080,125668129,155860320]⟩,⟨[fr210,fr201,fr1,fr15,fr30,fr4,fr22,fr7,fr18,fr97,fr99,fr108,fr223,fr152,fr102,fr226,fr61],[12,7879937,1700268120,465028488,543457496,59645330100,354669900,240,66797280,1073503236,709339800,357834412,1395739904,(-39169236),51010320,274471635,1681976796]⟩,⟨[fr210,fr201,fr1,fr15,fr30,fr4,fr22,fr7,fr18,fr97,fr99,fr223,fr152,fr102,fr226,fr198,fr114],[12,7879937,1700268120,107194076,901291908,59645330100,354669900,240,66797280,357834412,1425008624,1395739904,(-39169236),51010320,274471635,(-822864088),357834412]⟩,⟨[fr210,fr201,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr18,fr97,fr100,fr154,fr227,fr102,fr228],[60,491799621,2314040928,315452292,4275019932,595597104,364163436,300000000000,3546699000,1200,333986400,(-3910862436),3910862436,(-4356087412),65282060,255051600,765154761]⟩,⟨[fr210,fr201,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr97,fr99,fr108,fr100,fr154,fr227,fr102,fr12],[42,42441882,2594654028,1141281210,1593870602,486318498,210000000000,2482689300,840,(-1057978560),1534024851,125668129,1434982947,(-192683414),45697442,178536120,233790480]⟩,⟨[fr210,fr201,fr1,fr15,fr30,fr3,fr4,fr23,fr116,fr7,fr18,fr97,fr99,fr108,fr154,fr102,fr229],[28,350761917,3643079948,760854140,1700350600,324212332,140000000000,1655126200,91394884,560,155860320,1207991556,1979338532,402663852,2392160224,119024080,478327649]⟩,⟨[fr210,fr201,fr1,fr15,fr30,fr3,fr4,fr23,fr7,fr18,fr97,fr99,fr108,fr100,fr230,fr96,fr102],[42,184124584,2594654028,1141281210,1593870602,486318498,210000000000,2482689300,840,233790480,(-1057978560),1534024851,125668129,1434982947,101288530,137092326,178536120]⟩,⟨[fr231,fr1,fr177,fr2,fr4,fr22,fr232,fr74,fr6,fr7,fr9,fr11,fr12,fr233,fr13,fr156],[2,75259762,14540236,1596068,9929106709,797995,78,22479424,11945624,40,224692138,(-128349384),8964724,3708716,3926302,35047648]⟩]
private theorem frk8:FQ.allOk 16 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr31,fr44,fr45,fr46,fr47,fr48],[20,(-579206217),4499937090,937395534,1452276524,2959966340,918277190,100000048000,413253254,1967119534,697924160,6400,1331678948,432409578,102370360,260698771,38940360,363069131]⟩,⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr44,fr53,fr54,fr55,fr56,fr48],[24,(-135024966),5399924508,628970736,1246827924,3551959608,1101932628,120000057600,1864639536,837508992,7680,606206928,353590192,826506508,311706981,122844432,46728432,311706981]⟩,⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr44,fr53,fr45,fr58,fr59,fr48],[24,(-197145441),5399924508,628970736,1246827924,3551959608,1101932628,120000057600,1864639536,837508992,7680,606206928,353590192,826506508,122844432,188862549,46728432,311706981]⟩,⟨[fr28,fr14,fr1,fr15,fr29,fr30,fr3,fr4,fr23,fr6,fr7,fr44,fr53,fr12,fr45,fr83,fr84,fr48],[24,(-853978443),5399924508,628970736,1246827924,3551959608,1101932628,120000057600,1864639536,837508992,7680,353590192,826506508,44779611,78064821,606206928,46728432,311706981]⟩,⟨[fr130,fr14,fr1,fr4,fr22,fr131,fr132,fr7,fr117,fr133,fr134,fr120,fr121,fr12,fr61,fr125,fr135,fr136],[4,896978882,1083642856,19844622972,155386628,519956756,139584832,1280,758693500,519956756,1214903500,7788072,(-91827719),20474072,902758928,1350686768,519956756,1197971016]⟩,⟨[fr130,fr14,fr1,fr15,fr30,fr4,fr22,fr137,fr132,fr7,fr133,fr138,fr120,fr121,fr12,fr61,fr139,fr111],[4,(-317924618),1083642856,471900109,759935875,19844622972,155386628,391220869,139584832,1280,519956756,303725875,7788072,(-91827719),20474072,1189552319,391220869,471668482]⟩,⟨[fr161,fr14,fr21,fr1,fr29,fr3,fr4,fr5,fr23,fr137,fr6,fr132,fr7,fr18,fr32,fr33,fr162,fr160],[10,(-1416172664),4355744642,279254936,324022157,2281712204,47608066680,1234188484,2986057054,579686465,120014904,880501906,353379960,255097840,3385536460,55584270,903708622,616280195]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr132,fr7,fr18,fr163,fr32,fr33,fr164,fr160],[6,(-425192427),1827452165,348294686,352502229,1188285598,28564840008,1463479988,2514601130,600310086,212027976,153058704,108732782,1678819647,33350562,451854311,717579996]⟩,⟨[fr161,fr14,fr21,fr1,fr3,fr4,fr5,fr23,fr132,fr7,fr18,fr165,fr32,fr166,fr41,fr160,fr167],[2,(-88031944),541339285,165787535,197337974,9521613336,686583888,1036957602,200103362,70675992,51019568,149067919,528039373,22131689,11116854,239193332,168740234]⟩,⟨[fr161,fr14,fr21,fr1,fr15,fr29,fr3,fr4,fr23,fr137,fr132,fr7,fr18,fr32,fr166,fr41,fr160,fr168],[4,(-368263675),2243974244,119702968,525679368,125608366,904683888,19043226672,700747428,211872102,400206724,141351984,102039136,1354214584,150199429,22233708,266514562,337480468]⟩,⟨[fr161,fr14,fr21,fr1,fr3,fr4,fr5,fr23,fr132,fr7,fr18,fr165,fr32,fr42,fr41,fr160,fr167],[2,(-65900255),541339285,165787535,197337974,9521613336,686583888,1036957602,200103362,70675992,51019568,149067919,528039373,22131689,11116854,239193332,168740234]⟩,⟨[fr161,fr14,fr21,fr1,fr15,fr29,fr3,fr4,fr23,fr137,fr132,fr7,fr32,fr42,fr12,fr41,fr160,fr168],[4,(-320103382),2243974244,119702968,525679368,125608366,904683888,19043226672,700747428,211872102,400206724,141351984,1354214584,150199429,102039136,22233708,266514562,337480468]⟩,⟨[fr161,fr14,fr21,fr1,fr15,fr30,fr4,fr23,fr132,fr7,fr18,fr169,fr163,fr32,fr43,fr41,fr160],[4,(-96462557),7248333368,1024386856,4144414920,1328428092,19043226672,700747428,400206724,141351984,102039136,2376571196,674960936,25786492,302142515,22233708,478386664]⟩,⟨[fr161,fr14,fr21,fr1,fr2,fr3,fr4,fr74,fr132,fr7,fr44,fr53,fr75,fr76,fr134,fr160,fr61],[6,(-186),946327281,630152739,980200734,906427545,28564840008,1051121142,600310086,212027976,281858053,208084864,153058704,33350562,1012441404,717579996,2098431402]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr3,fr4,fr74,fr137,fr132,fr7,fr44,fr53,fr75,fr76,fr134,fr114,fr178],[6,(-186),2381487273,630152739,980200734,906427545,28564840008,1051121142,717579996,600310086,212027976,281858053,1257300565,153058704,33350562,1012441404,717579996,1366145025]⟩,⟨[fr161,fr14,fr21,fr187,fr30,fr3,fr4,fr23,fr137,fr6,fr7,fr170,fr133,fr138,fr100,fr47,fr101,fr12],[4,(-986071580),493269614,880142453,280764922,167678151,19043226672,700747428,478386664,400206724,141351984,1208408660,(-731739994),205024083,868425579,22233708,215909350,102039136]⟩,⟨[fr161,fr14,fr21,fr187,fr30,fr3,fr4,fr23,fr137,fr6,fr7,fr18,fr170,fr99,fr138,fr100,fr102,fr103],[24,(-186244339),7350057648,890414754,3148069520,1006068906,114259360032,4204484568,2870319984,2401240344,848111904,612234816,1396532008,2195219982,1961884492,3015333492,133402248,197846109]⟩,⟨[fr161,fr14,fr21,fr30,fr3,fr4,fr23,fr74,fr137,fr6,fr7,fr170,fr99,fr138,fr100,fr104,fr42,fr12],[84,(-386487626),27506031276,11018243320,5747278056,399907760112,11154036972,3561659016,10046119944,8404341204,2968391664,1326203012,9018892068,5976180968,7882422960,466907868,469857693,2142821856]⟩,⟨[fr161,fr14,fr21,fr187,fr30,fr3,fr4,fr23,fr137,fr6,fr7,fr18,fr170,fr133,fr138,fr100,fr106,fr107],[4,(-169603270),493269614,880142453,280764922,167678151,19043226672,700747428,478386664,400206724,141351984,102039136,1208408660,(-731739994),205024083,868425579,22233708,215909350]⟩,⟨[fr161,fr14,fr21,fr187,fr30,fr3,fr4,fr23,fr137,fr6,fr7,fr170,fr99,fr138,fr100,fr56,fr188,fr12],[24,(-338343076),7350057648,890414754,3148069520,1006068906,114259360032,4204484568,2870319984,2401240344,848111904,1396532008,2195219982,1961884492,3015333492,133402248,197846109,612234816]⟩,⟨[fr161,fr14,fr187,fr177,fr30,fr3,fr4,fr22,fr137,fr6,fr7,fr18,fr170,fr133,fr100,fr102,fr110,fr111],[6,(-218025325),2121019418,672292970,667782190,312418544,28039279437,525560571,717579996,600310086,212027976,153058704,3167589660,(-2390170575),1672590579,33350562,539290789,309050893]⟩,⟨[fr161,fr14,fr21,fr187,fr177,fr4,fr22,fr137,fr6,fr7,fr18,fr170,fr133,fr100,fr102,fr110,fr112,fr135],[8,123890487,57260136,3007674852,422572432,37385705916,700747428,303306172,800413448,282703968,204078272,3512725588,(-2831530454),2528224282,44467416,659827111,180204886,653467156]⟩,⟨[fr161,fr14,fr21,fr187,fr30,fr3,fr4,fr22,fr137,fr6,fr7,fr18,fr170,fr133,fr102,fr110,fr112,fr139],[8,493641365,2902413742,373807462,2000008742,2422581174,37385705916,700747428,2514601130,800413448,282703968,204078272,2878866940,(-2514601130),44467416,607005557,708420426,1557827802]⟩,⟨[fr161,fr14,fr21,fr3,fr4,fr22,fr23,fr137,fr6,fr7,fr18,fr117,fr133,fr99,fr100,fr102,fr110,fr115],[2,535500955,1172832926,452996262,9515456567,6156769,338060176,239193332,200103362,70675992,51019568,116969706,(-268791915),9292978,29598583,11116854,90226165,764478415]⟩,⟨[fr161,fr14,fr1,fr29,fr30,fr4,fr109,fr137,fr132,fr7,fr99,fr197,fr138,fr134,fr120,fr121,fr12,fr122],[60,(-26061540874),15365802840,14582271600,43833760388,285648400080,3503737140,7175799960,6003100860,2120279760,17293424520,3671028684,8420602900,(-8873882824),333505620,(-4532137725),1530587040,39283201896]⟩,⟨[fr161,fr14,fr1,fr29,fr4,fr22,fr137,fr132,fr7,fr99,fr197,fr138,fr134,fr120,fr121,fr12,fr124,fr111],[60,(-26762288302),15365802840,18086008740,280392794370,5255605710,7175799960,6003100860,2120279760,18169358805,3495841827,8420602900,(-9574630252),333505620,(-4532137725),1530587040,45235255244,40334323038]⟩,⟨[fr161,fr14,fr21,fr1,fr4,fr22,fr132,fr7,fr99,fr197,fr134,fr120,fr121,fr12,fr61,fr135,fr112],[4,565749578,1684120580,1024386856,18692852958,350373714,400206724,141351984,1080780556,259158128,1711593448,22233708,(-302142515),102039136,522040124,478386664,835898328]⟩,⟨[fr161,fr14,fr21,fr1,fr4,fr22,fr132,fr7,fr133,fr134,fr120,fr121,fr12,fr61,fr125,fr135,fr126,fr127],[4,4282259458,4060691776,1024386856,18692852958,350373714,400206724,141351984,2376571196,5428103328,22233708,(-302142515),102039136,4845162348,6410663148,478386664,2376571196,5056448564]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr4,fr22,fr132,fr7,fr133,fr138,fr134,fr120,fr121,fr12,fr61,fr135,fr129],[4,8484026,855360202,1024386856,285770726,18692852958,350373714,400206724,141351984,2376571196,1068443858,1154327896,22233708,(-302142515),102039136,4845162348,478386664,828760378]⟩,⟨[fr161,fr14,fr1,fr30,fr4,fr22,fr132,fr7,fr99,fr197,fr134,fr120,fr121,fr12,fr125,fr135,fr136],[20,2306707766,5121934280,1044080248,93464264790,1751868570,2001033620,706759920,6056452935,1165280609,8035927116,111168540,(-1510712575),510195680,3396431454,2391933320,8420602900]⟩,⟨[fr161,fr14,fr1,fr30,fr4,fr22,fr137,fr132,fr7,fr197,fr138,fr134,fr120,fr121,fr12,fr61,fr139,fr111],[60,(-12226801258),15365802840,16164281156,280392794370,5255605710,25261808700,6003100860,2120279760,7129713588,8420602900,4960856792,333505620,(-4532137725),1530587040,72677435220,18086008740,18531092472]⟩,⟨[fr161,fr14,fr21,fr1,fr4,fr22,fr137,fr132,fr7,fr117,fr197,fr138,fr134,fr120,fr121,fr12,fr61,fr112],[60,11887877062,32065075484,15365802840,280392794370,5255605710,7175799960,6003100860,2120279760,13979066744,7129713588,2391933320,29075535112,333505620,(-4532137725),1530587040,58698368476,17640925008]⟩]
private theorem frk9:FQ.allOk 17 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr161,fr14,fr21,fr1,fr30,fr4,fr22,fr137,fr132,fr7,fr133,fr99,fr134,fr120,fr121,fr12,fr198,fr114],[4,8484026,1923804060,1024386856,1354214584,18692852958,350373714,478386664,400206724,141351984,239683480,2136887716,1154327896,22233708,(-302142515),102039136,(-3702388516),718070144]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr3,fr4,fr23,fr137,fr132,fr7,fr18,fr99,fr197,fr138,fr134,fr149,fr150],[48,(-2679453169),14973278058,11788171206,8306361368,504471066,228518720064,8408969136,5740639968,4802480688,1696223808,1224469632,11928773694,3015333492,1913546656,12506678576,266804496,(-3373474647)]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr3,fr4,fr23,fr137,fr132,fr7,fr18,fr99,fr197,fr138,fr134,fr41,fr151],[48,(-4452100840),14973278058,11788171206,8306361368,504471066,228518720064,8408969136,5740639968,4802480688,1696223808,1224469632,11928773694,3015333492,1913546656,12506678576,266804496,3373474647]⟩,⟨[fr161,fr14,fr21,fr30,fr3,fr4,fr23,fr74,fr137,fr7,fr18,fr99,fr197,fr138,fr100,fr199,fr183,fr153],[78,(-12047956444),26212540032,10544464402,3591572478,371342920104,12773731038,890843808,9328539948,2756363688,1989763152,8643175602,469857693,5840175185,8191985607,(-8319531716),(-7804031118),433557306]⟩,⟨[fr161,fr14,fr21,fr30,fr3,fr4,fr23,fr74,fr137,fr7,fr18,fr99,fr197,fr138,fr100,fr185,fr186,fr153],[78,(-12563457042),26212540032,10544464402,3591572478,371342920104,12773731038,890843808,9328539948,2756363688,1989763152,8643175602,469857693,5840175185,8191985607,(-5718188010),2601343706,433557306]⟩,⟨[fr161,fr14,fr21,fr30,fr3,fr4,fr23,fr74,fr137,fr7,fr18,fr99,fr197,fr138,fr100,fr96,fr153,fr160],[52,(-17750011656),17217276389,7115559701,2394381652,247561946736,8515820692,593895872,5961276333,1837575792,1326508768,5762117068,313238462,3807533357,5461323738,5202687412,289038204,257750299]⟩,⟨[fr212,fr201,fr1,fr15,fr3,fr4,fr5,fr23,fr159,fr132,fr7,fr18,fr32,fr202,fr120,fr160,fr167],[12,160532681,1105987108,273076380,594281012,60000000000,1624824256,2334164056,31146682,39169236,240,66797280,901291908,22668871,51010320,31146682,340035540]⟩,⟨[fr210,fr201,fr1,fr15,fr29,fr30,fr3,fr4,fr23,fr6,fr7,fr31,fr44,fr53,fr45,fr46,fr218,fr48],[24,240407889,2302649700,1083022848,1250852412,1802583816,1097886540,120000000000,1418679600,78338472,480,1063224192,507626288,522487604,133594560,179118543,102020640,312713103]⟩,⟨[fr210,fr201,fr1,fr15,fr29,fr30,fr2,fr3,fr4,fr23,fr6,fr7,fr44,fr53,fr54,fr55,fr219,fr48],[8,37203414,767549900,183803584,239746772,512259256,88602016,365962180,40000000000,472893200,26112824,160,110140752,380900572,59936693,44531520,34006880,59936693]⟩,⟨[fr210,fr201,fr1,fr15,fr29,fr30,fr2,fr3,fr4,fr23,fr116,fr7,fr44,fr53,fr45,fr220,fr118,fr48],[12,207433524,1151324850,183274338,267189120,722173365,179118543,548943270,60000000000,709339800,39169236,240,134400782,679187069,66797280,51010320,145692840,66797280]⟩,⟨[fr210,fr201,fr1,fr15,fr29,fr30,fr3,fr4,fr23,fr6,fr7,fr18,fr31,fr44,fr53,fr221,fr105,fr48],[6,142589562,575662425,266321590,308278981,450645954,274471635,30000000000,354669900,19584618,120,33398640,252503682,124689511,137273084,25505160,2217061,76515480]⟩,⟨[fr234,fr201,fr1,fr177,fr2,fr4,fr22,fr74,fr6,fr7,fr18,fr235,fr9,fr236,fr237,fr202,fr203,fr160],[4,3,150519524,29080472,3192214,19858213301,1596107,44958770,23891248,80,17929448,7417432,449384276,78,78,(-64174731),7852604,70095296]⟩,⟨[fr234,fr201,fr1,fr207,fr30,fr2,fr3,fr4,fr74,fr6,fr7,fr18,fr235,fr9,fr42,fr204,fr160],[4,23898054,147327388,11348256,17732372,3192136,3192136,19859809408,48150984,23891248,80,17929448,7417432,428459768,(-59741599),7852604,70095296]⟩,⟨[fr234,fr201,fr1,fr30,fr3,fr4,fr74,fr238,fr7,fr18,fr235,fr24,fr9,fr25,fr43,fr120,fr160],[2,2665175,67191532,22608544,8068230,9929904704,24075492,11945624,40,8964724,3708716,1596068,200487526,8068230,26036193,3926302,35047648]⟩,⟨[fr234,fr201,fr1,fr30,fr3,fr4,fr22,fr6,fr7,fr18,fr235,fr24,fr10,fr25,fr26,fr205,fr160],[4,3886999,134383064,494343124,16136460,19835733916,24075492,23891248,80,17929448,7417432,3192136,400975052,64287444,36651311,7852604,70095296]⟩]
private theorem frk10:FQ.allOk 17 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr161,fr14,fr21,fr1,fr29,fr30,fr3,fr4,fr74,fr137,fr6,fr7,fr170,fr44,fr53,fr171,fr172,fr47,fr173],[8,(-592662245),1353789664,840203652,864753372,1306934312,1208570060,38086453344,1401494856,956773328,800413448,282703968,1492718080,982986304,462049620,204078272,251303403,44467416,455381675]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr3,fr4,fr23,fr6,fr7,fr170,fr44,fr53,fr171,fr172,fr47,fr160,fr174],[6,(-315243009),489781677,630152739,2031321876,906427545,28564840008,1051121142,600310086,212027976,1402582002,281858053,731739994,153058704,600774669,33350562,717579996,753833373]⟩,⟨[fr161,fr14,fr21,fr1,fr29,fr30,fr3,fr4,fr74,fr137,fr6,fr7,fr170,fr44,fr53,fr175,fr55,fr56,fr173],[8,(-901176442),1353789664,840203652,864753372,1306934312,1208570060,38086453344,1401494856,956773328,800413448,282703968,1492718080,982986304,462049620,455381675,204078272,44467416,455381675]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr3,fr4,fr23,fr6,fr7,fr170,fr44,fr53,fr175,fr55,fr56,fr160,fr174],[6,(-134331540),489781677,630152739,2031321876,906427545,28564840008,1051121142,600310086,212027976,1402582002,281858053,731739994,753833373,153058704,33350562,717579996,753833373]⟩,⟨[fr161,fr14,fr21,fr1,fr29,fr30,fr3,fr4,fr74,fr137,fr6,fr7,fr170,fr44,fr53,fr171,fr176,fr59,fr173],[8,(-801534095),1353789664,840203652,864753372,1306934312,1208570060,38086453344,1401494856,956773328,800413448,282703968,1492718080,982986304,462049620,204078272,251303403,44467416,455381675]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr4,fr22,fr6,fr7,fr170,fr49,fr171,fr176,fr59,fr160,fr174,fr61,fr62],[2,(-400486086),13299912,512193428,677107292,9346426479,175186857,200103362,70675992,2539734794,(-604285030),51019568,718310088,11116854,239193332,769329656,2422581174,1188285598]⟩,⟨[fr161,fr14,fr177,fr30,fr3,fr4,fr22,fr137,fr132,fr7,fr49,fr44,fr171,fr176,fr59,fr105,fr160,fr174,fr64],[2,284473453,317256982,677107292,512193428,9346426479,175186857,159466199,200103362,70675992,420101826,172766111,51019568,33350549,11116854,159466199,79727133,84370117,866593019]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr3,fr4,fr23,fr137,fr6,fr7,fr170,fr44,fr53,fr171,fr176,fr59,fr174,fr114],[6,(-364882659),489781677,630152739,2031321876,906427545,28564840008,1051121142,717579996,600310086,212027976,4272901986,281858053,731739994,153058704,1318354665,33350562,1471413369,717579996]⟩,⟨[fr161,fr14,fr21,fr1,fr29,fr30,fr3,fr4,fr5,fr74,fr137,fr6,fr7,fr44,fr53,fr171,fr179,fr180,fr173],[2,(-512773056),338447416,210050913,187222020,297767255,302142515,9521613336,28966323,379340037,239193332,200103362,70675992,236091135,134823287,51019568,315246874,11116854,106603838]⟩,⟨[fr161,fr14,fr1,fr30,fr3,fr4,fr5,fr23,fr132,fr7,fr44,fr53,fr171,fr179,fr180,fr160,fr174,fr181],[12,(-518099679),1260305478,4062643752,1812855090,57129680016,1959126708,4061368992,1200620172,424055952,563716106,483916634,306117408,533609304,66701124,1435159992,1997448423,1357825395]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr3,fr4,fr23,fr74,fr7,fr44,fr53,fr179,fr180,fr160,fr174,fr182,fr183],[6,(-333505932),881168719,630152739,1248547792,906427545,28564840008,268347058,782774084,212027976,281858053,1123127036,266804652,33350562,717579996,166752810,153058704,(-600310086)]⟩,⟨[fr161,fr14,fr1,fr2,fr3,fr4,fr5,fr74,fr7,fr44,fr180,fr160,fr174,fr182,fr184,fr185,fr186,fr61],[6,(-498),630152739,241958317,906427545,28564840008,738242417,1789363559,212027976,281858053,33350562,717579996,104042432,153058704,62710378,(-66701290),200103362,2514601130]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr3,fr4,fr74,fr137,fr7,fr44,fr53,fr180,fr182,fr184,fr185,fr186,fr114,fr178],[6,(-498),2381487273,630152739,980200734,906427545,28564840008,1051121142,717579996,212027976,281858053,1257300565,33350562,153058704,166752810,(-66701290),200103362,717579996,1366145025]⟩,⟨[fr161,fr14,fr21,fr1,fr30,fr3,fr4,fr23,fr74,fr132,fr7,fr44,fr53,fr180,fr160,fr174,fr182,fr96],[6,(-533609802),881168719,630152739,1248547792,906427545,28564840008,268347058,782774084,333505434,212027976,281858053,1123127036,33350562,717579996,166752810,153058704,266804652]⟩,⟨[fr239,fr201,fr1,fr15,fr207,fr30,fr3,fr4,fr232,fr6,fr7,fr18,fr240,fr170,fr208,fr160,fr167,fr61],[1,978016,13016316,798034,26467667,124383815,24613565,4964952352,12037746,5972812,20,4482362,1854358,32726906,1963151,17523824,36651311,118169726]⟩,⟨[fr239,fr201,fr21,fr1,fr15,fr207,fr30,fr3,fr4,fr23,fr137,fr132,fr7,fr18,fr240,fr32,fr208,fr167,fr114],[1,16675805,160529487,13016316,106930014,38505413,69986308,24613565,4964952352,12037746,17523824,5972812,20,4482362,1854358,54397507,1963151,17301452,17523824]⟩,⟨[fr239,fr201,fr21,fr187,fr29,fr30,fr3,fr4,fr5,fr23,fr137,fr6,fr132,fr7,fr18,fr240,fr32,fr208,fr168],[2,37254119,129329069,12472781,3457765,143875125,87732543,9929904704,59838376,83913868,35047648,7805018,4140606,40,8964724,3708716,104892505,3926302,38505413]⟩,⟨[fr239,fr201,fr1,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr18,fr170,fr32,fr202,fr120,fr241,fr160,fr167],[12,322539657,2174140,1483029372,449384432,59579428224,667073560,811526512,71673744,240,53788344,681613360,9576408,32168023,23557812,22252296,210285888,584260976]⟩,⟨[fr239,fr201,fr21,fr1,fr15,fr30,fr4,fr23,fr137,fr132,fr7,fr18,fr165,fr32,fr202,fr120,fr241,fr160,fr168],[4,41097551,546759072,20871964,302946856,190089156,19859809408,48150984,69205808,23891248,80,17929448,129647560,177798544,649049,7852604,7417432,889488,69205808]⟩,⟨[fr239,fr201,fr1,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr18,fr240,fr165,fr32,fr120,fr179,fr160,fr167],[2,122412044,11085031,215003539,32006708,9929904704,154069624,178145116,11945624,40,8964724,3708716,32168023,1596068,3926302,92156878,35047648,86654155]⟩,⟨[fr239,fr201,fr21,fr1,fr15,fr30,fr4,fr23,fr137,fr132,fr7,fr18,fr240,fr165,fr32,fr202,fr120,fr160,fr168],[4,26262687,546759072,20871964,302946856,190089156,19859809408,48150984,69205808,23891248,80,17929448,7417432,129647560,177798544,649049,7852604,889488,69205808]⟩,⟨[fr239,fr201,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr240,fr165,fr32,fr149,fr12,fr160,fr167],[2,4920357,46078439,11085031,168925100,32006708,9929904704,154069624,178145116,11945624,40,3708716,32168023,47674507,3926302,8964724,35047648,40575716]⟩,⟨[fr239,fr201,fr21,fr1,fr15,fr30,fr4,fr23,fr137,fr132,fr7,fr18,fr240,fr165,fr32,fr42,fr149,fr160,fr168],[4,49171450,546759072,20871964,302946856,190089156,19859809408,48150984,69205808,23891248,80,17929448,7417432,129647560,177798544,649049,7852604,889488,69205808]⟩,⟨[fr239,fr201,fr1,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr18,fr240,fr170,fr32,fr43,fr216,fr160,fr167],[12,355045891,2174140,1483029372,449384432,59579428224,667073560,811526512,71673744,240,53788344,22252296,681613360,9576408,38505413,23557812,210285888,584260976]⟩,⟨[fr239,fr201,fr21,fr187,fr15,fr30,fr3,fr4,fr23,fr137,fr132,fr7,fr18,fr240,fr32,fr43,fr216,fr160,fr168],[12,151416859,1184302868,67031668,390250328,829562588,518590240,59579428224,144452952,207617424,71673744,240,53788344,22252296,663043192,3902509,23557812,2668464,207617424]⟩,⟨[fr239,fr201,fr21,fr1,fr30,fr4,fr5,fr23,fr132,fr7,fr18,fr240,fr169,fr165,fr163,fr242,fr203,fr160],[4,7156099,223561384,60258892,407274628,19859809408,460494568,508645552,23891248,80,17929448,7417432,88341904,90260632,138411616,19044415,7852604,70095296]⟩,⟨[fr239,fr201,fr21,fr1,fr30,fr4,fr5,fr23,fr6,fr7,fr18,fr240,fr165,fr32,fr217,fr120,fr160,fr167],[4,8361839,76153524,38173416,305843492,19859809408,372152664,420303648,23891248,80,17929448,7417432,112346108,79345660,8001677,7852604,70095296,81151432]⟩,⟨[fr239,fr201,fr21,fr1,fr30,fr4,fr5,fr23,fr137,fr132,fr7,fr18,fr240,fr165,fr163,fr32,fr120,fr160,fr168],[2,7614427,118660863,11085031,101535068,9929904704,154069624,178145116,32006708,11945624,40,8964724,3708716,64174731,5192392,83057831,3926302,3040940,32006708]⟩,⟨[fr239,fr201,fr1,fr30,fr2,fr3,fr4,fr5,fr74,fr132,fr7,fr44,fr75,fr246,fr220,fr134,fr160,fr61],[6,3510990,33255093,449384198,36956227,192524193,29789714112,187735989,259962465,35836872,120,32168023,26894172,11126148,11778906,207617424,105142944,405763256]⟩,⟨[fr239,fr201,fr21,fr1,fr30,fr3,fr4,fr74,fr137,fr132,fr7,fr44,fr53,fr75,fr246,fr220,fr134,fr114,fr178],[6,3510990,398021877,33255093,674076414,192524193,29789714112,72226476,105142944,35836872,120,32168023,202881628,26894172,11126148,11778906,207617424,105142944,232096476]⟩,⟨[fr239,fr201,fr21,fr187,fr30,fr3,fr4,fr23,fr137,fr6,fr7,fr170,fr133,fr138,fr100,fr120,fr101,fr12,fr248],[12,329133848,36115230,544897137,1082208358,235849935,59579428224,144452952,210285888,71673744,240,634079888,(-500305170),30094535,380302887,23557812,115552218,53788344,22252296]⟩,⟨[fr239,fr201,fr21,fr187,fr30,fr3,fr4,fr23,fr137,fr6,fr7,fr18,fr170,fr133,fr138,fr100,fr120,fr103,fr241],[12,182045582,36115230,544897137,1082208358,235849935,59579428224,144452952,210285888,71673744,240,53788344,634079888,(-500305170),30094535,380302887,23557812,115552218,22252296]⟩]
private theorem frk11:FQ.allOk 18 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr239,fr201,fr21,fr187,fr30,fr3,fr4,fr23,fr137,fr6,fr7,fr240,fr170,fr133,fr138,fr100,fr149,fr42,fr12],[12,146450552,36115230,544897137,1082208358,235849935,59579428224,144452952,210285888,71673744,240,22252296,634079888,(-500305170),30094535,380302887,23557812,115552218,53788344]⟩,⟨[fr239,fr201,fr21,fr187,fr30,fr3,fr4,fr23,fr137,fr6,fr7,fr18,fr240,fr170,fr133,fr138,fr100,fr153,fr107],[12,47783426,36115230,544897137,1082208358,235849935,59579428224,144452952,210285888,71673744,240,53788344,22252296,634079888,(-500305170),30094535,380302887,23557812,115552218]⟩,⟨[fr239,fr201,fr21,fr187,fr30,fr3,fr4,fr23,fr137,fr6,fr7,fr170,fr133,fr138,fr100,fr102,fr188,fr12,fr248],[12,78945284,36115230,544897137,1082208358,235849935,59579428224,144452952,210285888,71673744,240,634079888,(-500305170),30094535,380302887,23557812,115552218,53788344,22252296]⟩,⟨[fr239,fr201,fr21,fr187,fr30,fr3,fr4,fr22,fr137,fr6,fr7,fr18,fr170,fr133,fr138,fr100,fr104,fr110,fr241],[12,8549327,1992,599066994,1094246104,253906554,59507201748,72226476,210285888,71673744,240,53788344,730381856,(-608644884),170,398359506,23557812,133608837,22252296]⟩,⟨[fr239,fr201,fr21,fr1,fr29,fr30,fr4,fr109,fr137,fr132,fr7,fr240,fr133,fr138,fr134,fr203,fr121,fr12,fr61],[12,7415014,272935956,451558572,24075492,949050560,59579428224,48150984,210285888,71673744,240,22252296,1348153296,543555220,937320560,23557812,(-192524193),53788344,2560913256]⟩,⟨[fr239,fr201,fr21,fr1,fr30,fr4,fr22,fr137,fr132,fr7,fr240,fr133,fr99,fr134,fr203,fr121,fr12,fr198,fr114],[12,7415014,816491176,451558572,1492605780,59507201748,72226476,210285888,71673744,240,22252296,261042856,1087110440,937320560,23557812,(-192524193),53788344,(-1739377520),471328744]⟩,⟨[fr239,fr201,fr21,fr1,fr15,fr30,fr4,fr23,fr137,fr132,fr7,fr18,fr240,fr99,fr197,fr138,fr134,fr204,fr150],[12,51919615,1429495016,451558572,1084332584,1021277036,59579428224,144452952,210285888,71673744,240,53788344,22252296,345069676,200616724,70095296,937320560,23557812,(-192524193)]⟩,⟨[fr239,fr201,fr21,fr1,fr30,fr4,fr5,fr23,fr137,fr132,fr7,fr18,fr240,fr99,fr197,fr138,fr134,fr120,fr151],[12,150212560,345162432,451558572,1021277036,59579428224,1084332584,1228785536,210285888,71673744,240,53788344,22252296,345069676,200616724,70095296,937320560,23557812,192524193]⟩,⟨[fr239,fr201,fr21,fr187,fr30,fr3,fr4,fr22,fr137,fr7,fr18,fr240,fr133,fr99,fr138,fr100,fr199,fr183,fr102],[6,4991950,267218670,32315823,636195610,126953277,29753600874,36113238,105142944,120,26894172,11126148,(-37104768),133608837,44536364,65570916,(-44737568),(-35836872),11778906]⟩,⟨[fr239,fr201,fr21,fr187,fr30,fr3,fr4,fr23,fr137,fr7,fr18,fr240,fr133,fr99,fr138,fr100,fr185,fr186,fr102],[12,27785292,498324102,82688265,1236277982,235849935,59579428224,144452952,210285888,240,53788344,22252296,(-38096298),231104436,107129347,149198451,(-65583888),23891248,23557812]⟩,⟨[fr239,fr201,fr21,fr187,fr30,fr3,fr4,fr23,fr137,fr7,fr18,fr240,fr133,fr99,fr138,fr100,fr96,fr102,fr160],[4,39242868,161657686,27562755,413576110,78616645,19859809408,48150984,65644948,80,17929448,7417432,(-12698766),77034812,34226333,49732817,23891248,7852604,4450348]⟩]
private theorem frk12:FQ.allOk 18 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr243,fr201,fr21,fr1,fr29,fr30,fr3,fr4,fr74,fr137,fr6,fr7,fr170,fr44,fr53,fr171,fr244,fr172,fr218,fr173],[6,92693859,165925401,33255093,126953532,674076414,192524193,29789714112,72226476,105142944,35836872,120,220738656,109533515,48150644,26894172,11126148,20003799,11778906,58024119]⟩,⟨[fr243,fr201,fr1,fr30,fr3,fr4,fr5,fr23,fr6,fr7,fr170,fr44,fr53,fr171,fr244,fr172,fr218,fr160,fr174],[12,152937447,66510186,1492605780,385048386,59579428224,519248652,663701604,71673744,240,552941268,64336046,73912454,53788344,22252296,183921825,23557812,210285888,259962465]⟩,⟨[fr243,fr201,fr21,fr1,fr29,fr30,fr2,fr3,fr4,fr74,fr137,fr6,fr7,fr44,fr53,fr244,fr175,fr55,fr219,fr173],[2,5494194,92098243,11085031,5528068,187902362,36789776,64174731,9929904704,24075492,35047648,11945624,40,24247913,40576732,3708716,6435213,8964724,3926302,10143929]⟩,⟨[fr243,fr201,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr170,fr44,fr244,fr175,fr55,fr219,fr160,fr174],[6,130810552,296580553,33255093,333536780,746302890,192524193,29789714112,72226476,35836872,120,350383088,32168023,11126148,137333198,26894172,11778906,105142944,148459346]⟩,⟨[fr243,fr201,fr21,fr1,fr30,fr2,fr3,fr4,fr74,fr137,fr132,fr7,fr18,fr44,fr53,fr245,fr171,fr220,fr134,fr173],[6,34821426,292878933,33255093,547122882,126953532,192524193,29789714112,72226476,105142944,35836872,120,608436,67215671,132786332,11126148,26285736,11778906,(-2668464),26285736]⟩,⟨[fr243,fr201,fr21,fr1,fr15,fr30,fr3,fr4,fr23,fr6,fr7,fr170,fr44,fr171,fr244,fr176,fr220,fr160,fr174],[6,75929696,296580553,33255093,333536780,746302890,192524193,29789714112,72226476,35836872,120,350383088,32168023,26894172,11126148,110439026,11778906,105142944,148459346]⟩,⟨[fr243,fr201,fr21,fr1,fr29,fr30,fr3,fr4,fr5,fr74,fr137,fr6,fr7,fr44,fr53,fr12,fr245,fr179,fr247,fr173],[6,32016030,165925401,33255093,36203928,583326810,192524193,29789714112,90749604,162976080,105142944,35836872,120,79283647,108650380,26894172,11126148,39239448,11778906,35336718]⟩,⟨[fr243,fr201,fr21,fr1,fr30,fr3,fr4,fr5,fr23,fr132,fr7,fr44,fr53,fr171,fr244,fr179,fr247,fr160,fr174],[6,51301398,113248389,33255093,746302890,192524193,29789714112,33127548,105354024,35836872,120,32168023,150204616,26894172,11126148,85810728,11778906,105142944,73357038]⟩]
private theorem frk13:FQ.allOk 19 frc13=true:=by decide +kernel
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk4 0 ζ h.bi re h.so A un h.q.hc h.cz ezr erz kz t l y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 0 ζ lev h.bi h.q.hv.2 h.q.hr h.q.he.1 A un h.q.hc h.cz h.q.hL ezr erz t y
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 1 ζ lev h.q.hi h.bi A ut uv h.q.hc h.cz h.q.hL ez kz kwz low y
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 0 ζ lev I F h.q.ha B J A un uv h.q.hc K D hg her y x
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 0 ζ lev I F B J A un uv h.q.hc K D hg her y x
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 1 ζ lev h.q.hi I B J A un uv cm K D gr her t y
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 2 ζ lev h.q.hi I B J A un uv cm K D gr her a1 y
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 3 ζ lev h.q.hi I F B J A uv cm K D gr her a1 y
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 0 ζ lev F D R B I A un uv N J hg hs lmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 1 ζ lev F D B I A un uv N J hg hk lmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 1 ζ lev F D R B I A uv N J hg hs rv t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 2 ζ lev F D B I A un uv N J hg hk t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 2 ζ lev F D R B I A uv N J hg hs rv lmu t y s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 w (21) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 3 ζ lev F D B A ut N J hg hk lmu t y s0 s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 4 ζ lev F D B h.q.hs I A ut N J hk lmu t y s0 s2
     ·have s16:1≤e:=by have:=K;omega
      have s17:=hv s1
      rcases splitGap53 h.q.hp (by decide) (15) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 5 ζ lev F D B A ut N J hg hk lmu t y s0 s13 s2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·rcases step53 w (20) with s4|s4
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 4 ζ lev K F D I A uv cm J hk l y g s2 s4
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 5 ζ lev F D B I A uv cm J hs l y g s2 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ya s11 s3
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 6 ζ lev F re I A ut ue cm J hk l y g s0 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 7 ζ lev F B re I A ut cm J hk l y g s0 s1
    ·have s06:1≤e:=by have:=K;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 B s07 s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 8 ζ lev K F I A un uv cm J hk l y g s1 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 9 ζ lev F D B I A uv cm J hs l y g s1 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 3 ζ lev F D R B I A uv N J hs rv hL lmu g y s0
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 6 ζ lev F D B I A un uv cm J hk lmu g y s0 s1
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 lev g s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 7 ζ lev F D B I A uv ue J hk rv g y s1 s11 s21
     ·rcases Q with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 8 ζ lev F B re I A ut ue J hk y s1 s11 s2 s21 s3
      ·have s36:1≤e:=by have:=K;omega
       have s37:=hv s3
       rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 B s37 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 9 ζ lev K F D B I A uv J hk y s1 s11 s2 s21 s4
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 10 ζ lev F B re I A uv ue cm J hk rv y s1 s11 s21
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 11 ζ lev F B D A uv J I hg high.eq hw high.w2 la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 12 ζ lev F B D M A uv J I K hg high.eq high.w2 la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 13 ζ lev F B D M A uv J I hg high.eq high.w2 la y l h.limit
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 14 ζ lev N F B h.q.ha D A uv J I K hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 15 ζ lev F B D M A uv J I hg high.eq high.w2 lm la y l
   ·rcases splitGap53 Q (by decide) (22) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 Q (by decide) (21) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 16 ζ lev F B D A av J I K hg high.eq la y t s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 17 ζ lev F B D M A ut J I K high.eq la y t s1 s2
     ·have s16:1≤e:=by have:=N;omega
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 18 ζ lev F B D A ut J I K hg high.eq la y t s0 s11
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 19 ζ lev F B D M A uv J I K high.eq la y t s0 s1
     ·have s16:1≤e:=by have:=N;omega
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 20 ζ lev N F B A uv cm I K ie high.eq g y t s0 s11
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 Q (by decide) (20) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 21 ζ lev F B h.q.ha D A ut cm I high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 i 0 with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 10 ζ lev F B A ut cm I high.w2 high.w5 g y t l s0 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 22 ζ lev N F A ut cm I high.eq g y t l s0 s1 s4 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 23 ζ lev F D A ut cm I high.eq lm g y t l s0 s3 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 4 ζ lev F A ut ay cm I ie high.eq g y t l s0 s1 s2 s3
      ·rcases splitGap53 Q (by decide) (21) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 5 ζ lev F B D A ut ya cm I high.eq lm y t l s0 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 11 ζ lev F B A ut cm I high.w2 high.w5 g y t l s0 s3
    ·have s06:1≤e:=by have:=N;omega
     rcases splitGap53 Q (by decide) (21) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 0 lev B D high.eq high.w2 g s0 s01 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 24 ζ lev N F A un uv cm I high.eq high.w2 g y t l s01 s1
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 25 ζ lev F B D M A uv cm I K high.eq high.w2 lm g y7 eq7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 26 ζ lev F B D A uv cm I K high.w2 high.w5 lm la g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 27 ζ lev F B D M A uv I K hg high.eq high.w2 lm la cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 28 ζ lev F B D M A uv J I K high.eq high.w2 lm la g y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 29 ζ lev F B D M A uv I K hg high.eq high.w2 lm la cg y
theorem siteF64x1x60:Rules53 .f 64 ⟨1271269658,1015172944,-1211290587,302142515,706380473,-605645304,-292000284,-119596666,100051681,267091658,0,5000000000,-268791915,35337996,25509784,0,5558427⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 12 ζ h.q.hi h.bi h.so A ue h.q.hc h.cz ezr erz kwz t l y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 30 ζ lev h.q.hi h.bi A ur ue yn h.q.hc h.cz h.q.hL ezr erz t y B
  ·have low:4*(k-r+w)≤ -H:=by have:=h.q.hH;omega
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 31 ζ lev h.q.hi h.bi h.q.he.2 h.so A h.q.hc h.cz h.q.hL ez ezr kwz low y B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change FarP45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩
  ·rcases fx (by have:=h.q.hH;omega) with x|x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 6 ζ lev D I h.q.ha M A un uv ya h.q.hc cm J F her y x B
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 7 ζ lev D I h.q.he.2 M A un uv cm J F gr her y x B
  ·rcases hp with a1|⟨a1,l⟩|a1
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 8 ζ lev D I M A un uv cm J F ef her a1 y B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 9 ζ lev D I K h.q.ha M A uv ya cm J F her a1 y B s0
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 10 ζ lev D I M A un uv cm J F ef her a1 y B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 11 ζ lev D I K h.q.ha M A uv ya cm J her a1 l y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 12 ζ lev D I K h.q.he.2 A uv cm J F hw gr her a1 y B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.so
  have J:=h.cz
  have K:=h.bi
  have N:=h.q.hc
  have Q:=h.vCases
  have R:=h.q.ha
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 0 ζ lev F K R D I A ue ya N J hg hs rv lmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 1 ζ lev F K D I A uv N J hg hs rv lmu t y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 2 ζ lev F K R D I A ue ya N J hg hs rv t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 3 ζ lev F K D I A uv N J hg hs rv t l y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 4 ζ lev F K R D I A ue ya N J hg hs rv lmu t y s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 w (21) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 5 ζ lev F K D A ut N J hg hk lmu t y B s0 s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 6 ζ lev h.q.hv.1 D I A ut ya cm J hk hs lmu t y h.limit B s0 s2
     ·have s16:1≤e:=by have:=F;omega
      have s17:=hv s1
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 7 ζ lev F K D I A uv ya N J hg hs rv lmu t y s0 s11
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 13 ζ lev F K re I A ue cm J hs rv l y g B s0
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 14 ζ lev F K D I A ue ya cm J hs rv l y g s01 s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 8 ζ lev F K R D I A un ue ya N J hs rv lmu g y s0
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 9 ζ lev K D I A un uv cm J hs rv lmu g y B s0 s1
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 lev g s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 10 ζ lev F K D I A uv ue J hs rv g y B s0 s1 s21
     ·rcases Q with s3|⟨s3,s31,s32,s33,s34,s35⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 11 ζ lev K re I A un ue J hs y B s0 s1 s11 s2 s21 s3
      ·have s36:1≤e:=by have:=F;omega
       have s37:=hv s3
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 12 ζ lev F K D I A ue ya J hs rv y s1 s11 s2 s21 s31 s37
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 13 ζ lev F K D I A uv ue cm J hs rv y B s0 s1 s21
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hL
  have J:=h.q.hc
  have K:=h.so
  have M:=h.oddLimit
  have N:=h.bi
  have Q:=h.q.hp
  have R:=h.b0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 15 ζ lev D R B K A uv ya J F hg high.eq lm la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 16 ζ lev D R B K A uv ya J F I hg high.w2 lm la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 17 ζ lev D B K A uv ue ya J F hg high.w2 lm la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 18 ζ lev D R B K A uv ya J F I hg high.eq lm la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 19 ζ lev D R B K A uv ya J F hg high.w2 lm la y t l
   ·rcases splitGap53 Q (by decide) (22) with s0|s0
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 Q (by decide) (21) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 20 ζ lev R h.q.hv.1 B K A ut ya J F I hg high.eq la y t s2
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 21 ζ lev D R h.q.hv.1 A ut ya J F I hg high.eq la y t s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 22 ζ lev D R B K A ut ya J F I hg high.eq y t s2 s3
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 0 lev B hg high.eq t s0 s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 23 ζ lev D K A ut uv ya J F I ie high.eq high.w2 la y t s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 Q (by decide) (20) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 24 ζ lev N h.q.ha B A av ya cm F high.w2 high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 i 0 with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·rcases splitGap53 Q (by decide) (21) with s6|s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 25 ζ lev N h.q.ha A ut ya cm F high.w2 high.w5 lm g y t l s5 s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 26 ζ lev D N A ut cm F high.w2 high.w5 g y t l s0 s2 s6
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 27 ζ lev D N A ut cm F high.eq g y t l s0 s1 s2 s4 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 28 ζ lev D N B A ut cm F high.eq lm g y t l s0 s2 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 29 ζ lev N B A ut cm F high.w2 high.w5 g y t l s1 s2 s3
      ·rcases splitGap53 Q (by decide) (21) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 30 ζ lev N B A ut ya cm F high.w5 lm g y t l s0 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 31 ζ lev D N A ut ya cm F ie high.w5 lm g y t l s0 s3
    ·have s06:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 0 ζ lev D N B A ut ya cm F high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 1 ζ lev D N B K A uv ya cm F I high.w2 high.w5 lm g y7 eq7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 2 ζ lev D N B K A uv ya cm F I high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 3 ζ lev D B K A uv ue ya F I high.w2 high.w5 lm la g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 4 ζ lev D B K A uv ue ya F I high.w2 high.w5 lm la g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 5 ζ lev D B K A uv ue ya F I high.w2 high.w5 lm la cg y M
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk4 1 ζ I re h.so A un B J ezr erz kz l y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk4 2 ζ I re A un B J ez ezr erz t l y s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 0 ζ lev I D h.q.hr A un yn B J F ezr erz t y h.oddLimit
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 2 ζ lev I D h.q.hr A un B J F ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 3 ζ lev I D h.q.hr A un B J F ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk5 4 ζ lev I h.q.he.2 h.so A B J F ez ezr kz kwz t y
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 13 ζ lev I F h.q.hK B J A un uv h.q.hc K D hg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 1 ζ lev I F h.q.hK h.q.ha B J A un uv h.q.hc K D hg y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 6 ζ lev I F J A un uv yn cm K D her t y h.oddLimit s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 2 ζ lev M I F B J A un av h.q.hc K D hg t y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 14 ζ lev M I B J A un uv cm K D gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 15 ζ lev M I B J A un uv cm K ef gr her y2 l
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 16 ζ lev M I B J A un uv cm K D gr her z3 y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 17 ζ lev I B J A un uv ue cm K D ef gr her y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 18 ζ lev M I F J A uv cm K D ef gr her t y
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 7 ζ lev I D N B J A uv F K hg hs rv lmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 3 ζ lev I D B J A un uv F K hg hs lmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 8 ζ lev I D N B re J A uv F K hs rv t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 4 ζ lev I D B J A uv F K hg hs rv t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 9 ζ lev I D N B re J A uv cm K hs rv lmu y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 5 ζ lev I D B J A uv cm K hs rv lmu t y g s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 19 ζ lev h.q.hi I B J A ut ue cm K hs rv l y g
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 10 ζ lev I D N B J A uv F K h.q.hL hg hs rv y h.limit s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 6 ζ lev I D B re J A uv F K hs rv lmu g y s0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 7 ζ lev B D K A uv M J hg high.eq hw high.w2 la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 8 ζ lev B D K A uv M J F hg high.eq hw high.w2 la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 9 ζ lev B D K A uv M J hg high.eq hw high.w2 la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 10 ζ lev N I B D K A uv M J F hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 11 ζ lev I B D K A un uv M J hg high.eq la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 12 ζ lev N I B D K A uv M J F hg high.eq la y t
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 13 ζ lev I B D A ut cm J high.eq high.w2 lm g y t l s0
    ·have s06:1≤e:=by have:=N;omega
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 14 ζ lev I B D A ut cm J high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 20 ζ lev I B D A ut cm J F high.w2 high.w5 g y7 eq7 s0
     ·have s06:1≤e:=by have:=N;omega
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 15 ζ lev I B D A ut cm J F high.eq high.w2 high.w5 g y7 eq7 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 21 ζ lev I B D A un uv cm J F high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 16 ζ lev I B D K A un uv J F high.eq la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 17 ζ lev I B D K A uv J high.eq high.w2 la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 18 ζ lev I B D A ut J F high.eq high.w2 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=N;omega
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 19 ζ lev I B D A ut J F high.eq high.w2 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 20 ζ lev N I B D K A uv J F high.eq la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 21 ζ lev I B D K A uv J high.eq high.w2 lm la g cg y s02
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 22 ζ lev I B D K A uv cm J F high.eq high.w2 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 23 ζ lev I B D K A uv J F high.eq high.w2 lm la g cg y
theorem siteG128x1x60 {P:ℤ} (hp:128≤P):Rules53 .g P ⟨196263349,158633468,-217422020,64174731,95256771,-124383815,-48171377,-17523824,5972812,0,0,5000000000,-40575716,20,4482362,1854358,1963151⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 24 ζ K h.q.hv.1 re A ut uk ue F M erz t l x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 11 ζ lev K h.q.hv.1 re A ut ue F M I J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 12 ζ lev K h.q.hK D re h.so A ue F M I J erz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 13 ζ lev K D h.so A ue cm M I J ez erz kwz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 14 ζ lev K D h.so A ut F M I J ez kz kwz t y B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.q.hv.2
  have M:=h.cz
  have N:=h.bi
  have Q:=h.q.hc
  have R:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 14 ζ lev N K h.q.hK D R A uk Q M I J hg y B s0 s1
    ·have s16:1≤e:=by have:=F;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 15 ζ lev F N K h.q.hK D R A uv ya cm M I J her y s0 s11
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 16 ζ lev F h.b0 h.q.ha D R A un uv ya Q cm M I J her y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 17 ζ lev N D R A un uv Q M I hg her t y x B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 18 ζ lev F N K D A uv ya cm M I ef her t y x B s0
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 19 ζ lev N D R A un uv Q M I J ef her y x B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 20 ζ lev F N K D A uv ya cm M I J ef her t y B s0
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 21 ζ lev F N D R A un uv Q M J ef her y2 l B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 22 ζ lev F N K D A uv ya cm M I J ef her z2 y2 B s0
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 23 ζ lev N D R A un uv Q M I J hg her z3 y B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 24 ζ lev F h.b0 K D R A uv ya cm M I J her z3 y B s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 25 ζ lev F N D A un uv cm M I J hw ef gr t y B
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 26 ζ lev F N D A un uv Q M I J ef her t y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 27 ζ lev F N D A un uv ya cm M I J ef gr her y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.oddLimit
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.so
  have K:=h.q.hc
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 0 ζ lev F I h.q.ha B J A ue ya K N hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 1 ζ lev I B J A un uv K N hg hs rv lmu xmu t y D s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 2 ζ lev F I h.q.ha B re J A ue ya K N hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 3 ζ lev F I h.q.hv.2 B J A uv K N hg hs xmu t l y D s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 4 ζ lev F I B re J A ue ya cm N h.q.hL hs rv hX lmu y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 5 ζ lev F I h.q.hv.2 B J A uv K N hg hs lmu xmu t y D s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 28 ζ lev I B re J A un ue cm N hs l x y g D s0
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 29 ζ lev F I B J A ue ya cm N hs rv l x y g s01 s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 6 ζ lev F I h.q.ha B J A un ue ya K N hs rv hL hX g y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 7 ζ lev F I B J A un uv cm N hs rv lmu xmu g y D s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 30 ζ lev D N B K A uv ya M J hg high.eq lm la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 31 ζ lev D N B K A uv ya M J I hg high.eq lm la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 0 ζ lev D N B K A uv ya M J F hg high.eq lm la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 1 ζ lev D N B K A uv ya M J I F hg high.eq lm la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 2 ζ lev D N B K A uv ya M J hg high.eq lm la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 3 ζ lev D N B K A ut ya M J I hg high.eq lm la y t x
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 4 ζ lev D h.bi h.q.ha B A av ya cm J F high.eq lm g y t l s0
    ·have s06:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 5 ζ lev D h.bi B A ut ya cm J F high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 6 ζ lev D h.bi h.q.hv.2 B A uv ya cm J I F high.w2 high.w5 lm g y7 eq7
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 7 ζ lev D h.bi B A un uv ya cm J I F high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 8 ζ lev D N B K A ut ya J I F high.eq high.w2 lm la g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 9 ζ lev D N B K A uv ya J I F high.eq high.w2 lm la g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 10 ζ lev D N B K A uv ya J I F high.eq high.w2 lm la cg y h.oddLimit
