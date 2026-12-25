import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.LocalP64At512x65
import ProximityPrize.SubmissionBinaryLower.StationaryG64Bound64
import ProximityPrize.SubmissionBinaryLower.Strong53

set_option linter.all false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032020498 (.sub (.v 0) (.v 1))) (.mul 780518103 (.v 1))) (.mul (-943063343) (.v 2))) (.mul 240108907 (.v 3))) (.mul 545087536 (.sub (.v 4) (.v 5)))) (.mul (-271794316) (.v 6))) (.mul (-264720081) (.sub (.v 7) (.v 5)))) (.mul (-137844468) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17637834 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 21392695 (.v 11))) (.mul 407122 (.v 12))) (.mul 9455071 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr3:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr8:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr16:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032020498 (.sub (.v 0) (.v 1))) (.mul 780518103 (.v 1))) (.mul (-943063343) (.v 2))) (.mul 240108907 (.v 3))) (.mul 545087536 (.sub (.v 4) (.v 5)))) (.mul (-271794316) (.v 6))) (.mul (-264720081) (.sub (.v 7) (.v 5)))) (.mul (-137844468) (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17637834 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 21392695 (.v 11))) (.mul 407122 (.v 12))) (.mul 9455071 (.v 13))) (.k 0)
private noncomputable def fr17:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr21:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr22:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def fr23:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def fr24:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr25:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr26:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr27:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def fr28:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr29:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr30:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr31:FQ.R:=.le (.mul (-8) (.v 14)) (.v 13)
private noncomputable def fr32:FQ.R:=.le (.mul 3 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr33:FQ.R:=.le (.mul (-12) (.v 14)) (.v 13)
private noncomputable def fr34:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr36:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fr38:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr39:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1032020498 (.sub (.v 0) (.v 1))) (.mul 780518103 (.v 1))) (.mul (-943063343) (.v 2))) (.mul 240108907 (.v 3))) (.mul 545087536 (.sub (.v 4) (.v 5)))) (.mul (-271794316) (.v 6))) (.mul (-264720081) (.sub (.v 7) (.v 5)))) (.mul (-137844468) (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 17637834 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-171887762) (.v 17))) (.mul 20 (.v 10))) (.mul 21392695 (.v 11))) (.mul 407122 (.v 12))) (.mul 9455071 (.v 13))) (.k 0)
private noncomputable def fr40:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr41:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr42:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr43:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr44:FQ.R:=.le (.add (.mul (-12) (.v 14)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr45:FQ.R:=.le (.sub (.mul 2 (.v 17)) (.v 0)) (.v 4)
private noncomputable def fr46:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 14) (-9))
private noncomputable def fr47:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr48:FQ.R:=.le (.v 14) (.v 17)
private noncomputable def fr49:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr51:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr52:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 8)
private noncomputable def fr53:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fr54:FQ.R:=.le (.mulr (.v 14) (-8)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr55:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr56:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr57:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr58:FQ.R:=.le (.mul 2 (.v 14)) (.v 17)
private noncomputable def fr59:FQ.R:=.lt (.v 3) (.mul (-9) (.v 4))
private noncomputable def fr60:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.v 4))
private noncomputable def fr61:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))) (.mul 15 (.v 4))) (.v 3)
private noncomputable def fr62:FQ.R:=.le (.mul (-9) (.v 14)) (.v 13)
private noncomputable def fr63:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 14))) (.v 13)
private noncomputable def fr64:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr65:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr66:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr67:FQ.R:=.le (.mul 7 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr68:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr69:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr70:FQ.R:=.le (.sub (.v 18) (.v 14)) (.v 11)
private noncomputable def fr71:FQ.R:=.le (.sub (.v 18) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr72:FQ.R:=.le (.v 18) (.v 14)
private noncomputable def fr73:FQ.R:=.le (.mul (-5) (.v 14)) (.v 13)
private noncomputable def fr74:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr75:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr76:FQ.R:=.le (.v 18) (.mul 2 (.v 14))
private noncomputable def fr77:FQ.R:=.le (.mul 2 (.v 14)) (.v 13)
private noncomputable def fr78:FQ.R:=.le (.mul 2 (.v 14)) (.v 11)
private noncomputable def fr79:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fr80:FQ.R:=.le (.mul 9 (.v 14)) (.v 13)
private noncomputable def fr81:FQ.R:=.eq (.v 17) (.v 14)
private noncomputable def fr82:FQ.R:=.le (.v 18) (.mul 3 (.v 14))
private noncomputable def fr83:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr84:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr85:FQ.R:=.le (.mul 3 (.v 14)) (.v 12)
private noncomputable def fr86:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr87:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr88:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr89:FQ.R:=.le (.mul 3 (.v 4)) (.sub (.add (.mul 2 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 1)))
private noncomputable def fr90:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr91:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr92:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 0))
private noncomputable def fr93:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr94:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr95:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr96:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr97:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr98:FQ.R:=.le (.add (.mul (-3) (.v 14)) (.mul 3 (.v 18))) (.v 13)
private noncomputable def fr99:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 15)) (.v 4))
private noncomputable def fr100:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr101:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr102:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr103:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 14))
private noncomputable def fr104:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 14))
private noncomputable def fr105:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fr106:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 14))
private noncomputable def fr107:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fr108:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 14))
private noncomputable def fr109:FQ.R:=.le (.mul 0 (.v 14)) (.v 13)
private noncomputable def fr110:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 14))
private noncomputable def fr111:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr113:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fr114:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr115:FQ.R:=.le (.v 4) (.v 6)
private noncomputable def fr116:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 1))
private noncomputable def fr117:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def fr118:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr119:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr120:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr121:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr122:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 17)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr123:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr124:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr125:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr126:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr127:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr128:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr129:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr130:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr131:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr132:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 15)
private noncomputable def fr133:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr134:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr135:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 14))
private noncomputable def fr136:FQ.R:=.le (.mul 8 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr137:FQ.R:=.eq (.v 17) (.mul 2 (.v 14))
private noncomputable def fr138:FQ.R:=.eq (.v 8) (.v 17)
private noncomputable def fr139:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 14))
private noncomputable def fr140:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 14))
private noncomputable def fr141:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr142:FQ.R:=.le (.mul 11 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr143:FQ.R:=.eq (.v 17) (.mul 3 (.v 14))
private noncomputable def fr144:FQ.R:=.le (.mul 2 (.v 17)) (.mul 3 (.v 8))
private noncomputable def fr145:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 14))
private noncomputable def fr146:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 14))
private noncomputable def fr147:FQ.R:=.le (.mul 17 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr148:FQ.R:=.le (.mul 4 (.v 14)) (.v 8)
private noncomputable def fr149:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 (.sub (.v 0) (.v 1))) (.mul 195836407 (.v 1))) (.mul (-445689955) (.v 2))) (.mul 94608616 (.v 3))) (.mul 128457651 (.sub (.v 4) (.v 5)))) (.mul (-223066227) (.v 6))) (.mul (-62026632) (.sub (.v 7) (.v 5)))) (.mul 3773191 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 5932836 (.v 11))) (.mul 234907 (.v 12))) (.mul 4312376 (.v 13))) (.k 0)
private noncomputable def fr150:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr151:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 (.sub (.v 0) (.v 1))) (.mul 195836407 (.v 1))) (.mul (-445689955) (.v 2))) (.mul 94608616 (.v 3))) (.mul 128457651 (.sub (.v 4) (.v 5)))) (.mul (-223066227) (.v 6))) (.mul (-62026632) (.sub (.v 7) (.v 5)))) (.mul 3773191 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-62549610) (.v 15))) (.mul 20 (.v 10))) (.mul 5932836 (.v 11))) (.mul 234907 (.v 12))) (.mul 4312376 (.v 13))) (.k 0)
private noncomputable def fr152:FQ.R:=.le (.v 14) (.v 15)
private noncomputable def fr153:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr154:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 (.sub (.v 0) (.v 1))) (.mul 195836407 (.v 1))) (.mul (-445689955) (.v 2))) (.mul 94608616 (.v 3))) (.mul 128457651 (.sub (.v 4) (.v 5)))) (.mul (-223066227) (.v 6))) (.mul (-62026632) (.sub (.v 7) (.v 5)))) (.mul 3773191 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-62549610) (.v 16))) (.mul 20 (.v 10))) (.mul 5932836 (.v 11))) (.mul 234907 (.v 12))) (.mul 4312376 (.v 13))) (.k 0)
private noncomputable def fr155:FQ.R:=.le (.v 14) (.v 16)
private noncomputable def fr156:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr157:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 8)
private noncomputable def fr158:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr159:FQ.R:=.le (.mul 2 (.v 14)) (.v 15)
private noncomputable def fr160:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 11)
private noncomputable def fr161:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr162:FQ.R:=.le (.v 17) (.v 14)
private noncomputable def fr163:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr164:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 11)
private noncomputable def fr165:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr166:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def fr167:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr168:FQ.R:=.le (.v 17) (.mul 2 (.v 14))
private noncomputable def fr169:FQ.R:=.le (.v 16) (.mul 2 (.v 14))
private noncomputable def fr170:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 8)
private noncomputable def fr171:FQ.R:=.le (.v 14) (.v 12)
private noncomputable def fr172:FQ.R:=.eq (.v 16) (.v 14)
private noncomputable def fr173:FQ.R:=.le (.v 16) (.mul 3 (.v 14))
private noncomputable def fr174:FQ.R:=.eq (.v 15) (.v 14)
private noncomputable def fr175:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr176:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr177:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr178:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr179:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr180:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr181:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr182:FQ.R:=.le (.add (.mul (-3) (.v 14)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def fr183:FQ.R:=.le (.add (.mul (-3) (.v 14)) (.mul 3 (.v 16))) (.v 13)
private noncomputable def fr184:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr185:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr186:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr187:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr188:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr189:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr190:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 313270656 (.sub (.v 0) (.v 1))) (.mul 195836407 (.v 1))) (.mul (-445689955) (.v 2))) (.mul 94608616 (.v 3))) (.mul 128457651 (.sub (.v 4) (.v 5)))) (.mul (-223066227) (.v 6))) (.mul (-62026632) (.sub (.v 7) (.v 5)))) (.mul 3773191 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-62549610) (.v 17))) (.mul 20 (.v 10))) (.mul 5932836 (.v 11))) (.mul 234907 (.v 12))) (.mul 4312376 (.v 13))) (.k 0)
private noncomputable def fr191:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr192:FQ.R:=.eq (.v 16) (.mul 2 (.v 14))
private noncomputable def fr193:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr194:FQ.R:=.eq (.v 16) (.mul 3 (.v 14))
private noncomputable def fr195:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr196:FQ.R:=.le (.mul 4 (.v 14)) (.v 16)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr175,fr176,fr177],[1,1,1]⟩,⟨[fr179,fr180,fr181],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr59,fr60,fr61],[1,(-3),1]⟩,⟨[fr87,fr88,fr89,fr90,fr91,fr92],[4,2,1,3,3,2]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr113,fr114,fr115,fr116,fr117,fr118,fr119,fr120],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem frk2:FQ.allOk 7 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr149,fr50,fr1,fr4,fr42,fr35,fr5,fr6,fr7,fr8,fr10,fr11,fr12,fr13,fr14],[2,77959739,234868498,10000000000,132419379,442499,7546382,40,132419459,313270496,80,(-189217152),11865672,469814,8624752]⟩]
private theorem frk3:FQ.allOk 14 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr149,fr17,fr50,fr1,fr4,fr42,fr5,fr6,fr22,fr23,fr36,fr7,fr8,fr10,fr30,fr31],[4,(-24725522),156804476,469736996,20000000000,262183764,15092764,80,23731344,939628,1769996,263953920,626540992,1770156,(-94166077),17249504]⟩,⟨[fr149,fr17,fr50,fr1,fr4,fr42,fr5,fr6,fr22,fr23,fr36,fr7,fr8,fr10,fr32,fr33],[4,(-49893583),156804476,469736996,20000000000,262183764,15092764,80,23731344,939628,1769996,263953920,626540992,1770156,94166077,17249504]⟩,⟨[fr149,fr17,fr50,fr1,fr34,fr4,fr5,fr6,fr22,fr23,fr36,fr7,fr9,fr10,fr37,fr38],[8,(-35766059),575792716,939473992,990898220,40000000000,30185528,160,47462688,1879256,527907520,265724076,1253081984,265724076,86987259,34499008]⟩]
private theorem frk4:FQ.allOk 15 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[2,431731638,4678161,71273152,9448622128,35275668,40,4678519,534231952,261606568,71273510,(-4791432),42785390,814244,18910142,275688936]⟩,⟨[fr151,fr17,fr1,fr40,fr41,fr34,fr3,fr4,fr42,fr43,fr5,fr6,fr22,fr23,fr152,fr44,fr153],[1,(-32717506),107156129,27229860,125800888,223066227,10278120,5000000000,310916596,377347615,3773191,20,5932836,234907,90868668,4312376,76709139]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr3,fr4,fr42,fr43,fr157,fr6,fr22,fr56,fr53,fr33,fr13,fr153],[2,(-45785157),114234515,140259882,247993571,65163968,10000000000,380083408,512945446,7546382,40,11865672,29444648,168694235,8624752,469814,58776419]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr3,fr4,fr42,fr43,fr157,fr6,fr22,fr23,fr158,fr26,fr33,fr159],[3,(-166063875),274238725,195667499,669198681,156635248,15000000000,511235816,710528873,11319573,60,17798508,704721,355928305,7361162,12937128,179599048]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr3,fr4,fr42,fr43,fr157,fr6,fr23,fr56,fr158,fr53,fr62,fr12],[1,(-11904519),86505467,70129941,153384995,32581984,5000000000,190041704,256472723,3773191,20,234907,14722324,58776419,54958908,4312376,5932836]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr3,fr4,fr42,fr43,fr157,fr6,fr22,fr23,fr158,fr53,fr32,fr63],[3,(-49365271),274238725,195667499,489599633,156635248,15000000000,511235816,710528873,11319573,60,17798508,704721,176329257,179599048,31450222,12937128]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr3,fr4,fr42,fr43,fr157,fr6,fr22,fr23,fr56,fr158,fr53,fr27],[1,(-27533563),86505467,70129941,153384995,32581984,5000000000,190041704,256472723,3773191,20,5932836,234907,14722324,58776419,54958908,4312376]⟩,⟨[fr151,fr17,fr50,fr1,fr40,fr34,fr4,fr43,fr157,fr6,fr22,fr23,fr56,fr158,fr53,fr67,fr33],[1,(-13398295),300983659,78275437,222623688,137094003,5000000000,66431019,3773191,20,5932836,234907,39158812,58776419,46813412,4072748,4312376]⟩,⟨[fr151,fr17,fr1,fr2,fr3,fr4,fr42,fr35,fr157,fr6,fr83,fr84,fr85,fr80,fr174,fr49,fr86],[1,(-697839),117434229,27229860,20,5000000000,129405348,195836367,3773191,20,(-94608576),5932836,234907,4312376,58776419,445689875,156635188]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr3,fr4,fr35,fr157,fr6,fr68,fr84,fr85,fr80,fr174,fr49,fr94],[3,(-2093517),60223344,210389823,313270376,141912924,15000000000,199293057,11319573,60,14722324,17798508,704721,12937128,176329257,710528873,156635248]⟩,⟨[fr151,fr17,fr1,fr34,fr2,fr3,fr4,fr21,fr157,fr6,fr68,fr84,fr85,fr80,fr174,fr49,fr95],[6,(-4187034),420779646,626540752,711856610,283825848,29800706943,199293057,22639146,120,29444648,35597016,1409442,25874256,352658514,1421057746,519032802]⟩,⟨[fr151,fr17,fr50,fr1,fr40,fr3,fr4,fr43,fr157,fr6,fr83,fr84,fr85,fr80,fr174,fr94,fr86],[1,(-697839),575095223,117434229,379258856,20,5000000000,66431019,3773191,20,(-94608576),5932836,234907,4312376,58776419,223066227,156635188]⟩,⟨[fr151,fr17,fr1,fr40,fr34,fr3,fr4,fr21,fr157,fr6,fr68,fr84,fr85,fr80,fr174,fr178,fr93],[12,(-8374068),1025361821,729899168,2676794724,383849167,59601413886,398586114,45278292,240,770745906,71194032,2818884,51748512,705317028,183802529,2135569830]⟩,⟨[fr151,fr17,fr50,fr1,fr4,fr43,fr157,fr6,fr23,fr100,fr189,fr174,fr27,fr123,fr12,fr49,fr125],[6,(-9047060),235206954,704605494,30000000000,398586114,22639146,120,1409442,488790343,90204229,713475430,25874256,(-141912924),35597016,320392244,1157988904]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr4,fr21,fr157,fr6,fr23,fr189,fr174,fr27,fr123,fr12,fr49,fr131],[10,636642024,392011590,1174342490,626540592,49667844905,332155095,37731910,200,2349070,313270496,1840846174,43123760,(-236521540),59328360,4456899550,977580686]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr4,fr21,fr157,fr6,fr23,fr100,fr174,fr27,fr123,fr12,fr134,fr130],[2,(-123287992),78402318,234868498,626540912,9933568981,66431019,7546382,40,469814,313270496,117552838,8624752,(-47304308),11865672,(-361702074),180408458]⟩,⟨[fr151,fr17,fr50,fr1,fr4,fr43,fr157,fr6,fr22,fr23,fr100,fr189,fr174,fr31,fr135,fr49,fr125],[6,(-11865944),235206954,704605494,30000000000,398586114,22639146,120,35597016,1409442,488790343,90204229,713475430,25874256,(-141912924),320392244,1157988904]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr4,fr21,fr157,fr6,fr22,fr23,fr100,fr174,fr31,fr135,fr134,fr130],[2,(-124227620),78402318,234868498,626540912,9933568981,66431019,7546382,40,11865672,469814,313270496,117552838,8624752,(-47304308),(-361702074),180408458]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr4,fr42,fr43,fr157,fr6,fr22,fr23,fr100,fr189,fr174,fr33,fr136],[6,(-50281844),235206954,704605494,1157988904,30000000000,320392244,718978358,22639146,120,35597016,1409442,488790343,90204229,713475430,25874256,141912924]⟩]
private theorem frk5:FQ.allOk 16 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr16,fr17,fr1,fr18,fr19,fr20,fr4,fr21,fr5,fr6,fr22,fr23,fr8,fr24,fr25,fr26,fr27,fr28],[4,(-15),1006009580,266375668,18714076,932137256,18887887218,9357038,70551336,80,85570780,1628488,2019314520,716,716,(-240108907),37820284,551377872]⟩,⟨[fr16,fr17,fr1,fr19,fr20,fr3,fr4,fr29,fr5,fr6,fr22,fr23,fr8,fr24,fr25,fr30,fr31,fr28],[2,(-19096908),477687805,29995504,348840741,25316985,9448622128,4678519,35275668,40,42785390,814244,892429373,20638824,20638824,(-107395961),18910142,275688936]⟩,⟨[fr16,fr17,fr1,fr19,fr20,fr3,fr4,fr29,fr5,fr6,fr22,fr23,fr8,fr24,fr25,fr32,fr33,fr28],[2,(-50852301),477687805,29995504,348840741,25316985,9448622128,4678519,35275668,40,42785390,814244,892429373,20638824,20638824,107395961,18910142,275688936]⟩,⟨[fr16,fr17,fr1,fr34,fr3,fr4,fr35,fr5,fr6,fr22,fr23,fr36,fr9,fr10,fr37,fr38,fr28],[4,(-62431473),863463634,1049749828,142545946,18897244256,18714076,70551336,80,85570780,1628488,18713360,1591678114,142545946,151259229,37820284,551377872]⟩,⟨[fr149,fr50,fr1,fr4,fr42,fr35,fr150,fr5,fr6,fr22,fr23,fr7,fr8,fr26,fr27,fr28],[2,77959739,234868498,10000000000,132419379,442499,40,7546382,40,11865672,469814,132419459,313270496,(-47304308),8624752,40]⟩,⟨[fr154,fr17,fr50,fr1,fr97,fr34,fr3,fr4,fr42,fr43,fr5,fr6,fr22,fr23,fr155,fr53,fr44,fr156],[1,(-18908811),49479279,44255685,62900444,209257532,73178564,5000000000,86544680,152975699,3773191,20,5932836,234907,63251278,13808695,4312376,62900444]⟩,⟨[fr154,fr17,fr50,fr1,fr40,fr97,fr34,fr3,fr4,fr43,fr5,fr6,fr22,fr155,fr26,fr33,fr13,fr156],[2,(-15644733),238907050,82987892,150995448,142371322,446132454,151880606,10000000000,132862038,7546382,40,11865672,159643424,28635995,8624752,469814,142371322]⟩,⟨[fr151,fr17,fr1,fr34,fr3,fr4,fr42,fr43,fr5,fr6,fr152,fr68,fr69,fr164,fr165,fr166,fr73,fr167],[6,(-272470821),420779646,1338397362,283825848,30000000000,636824016,1035410130,22639146,120,662767944,29444648,192823808,35597016,1409442,222509943,25874256,259516401]⟩,⟨[fr151,fr17,fr50,fr1,fr40,fr34,fr3,fr4,fr43,fr5,fr6,fr152,fr68,fr165,fr169,fr78,fr77,fr167],[6,(-459501494),829647824,420779646,1022471632,1338397362,283825848,30000000000,398586114,22639146,120,1048415560,29444648,1409442,354518863,35597016,25874256,355928305]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr3,fr4,fr43,fr5,fr6,fr152,fr68,fr69,fr164,fr165,fr173,fr80,fr167],[6,(-30484515),318412008,420779646,1338397362,283825848,30000000000,398586114,22639146,120,25943928,29444648,511235816,35597016,1409442,63303939,25874256,100310397]⟩,⟨[fr151,fr17,fr50,fr1,fr34,fr3,fr4,fr42,fr43,fr157,fr6,fr68,fr69,fr79,fr164,fr159,fr183,fr167],[3,(-31586436),146296617,210389823,669198681,141912924,15000000000,25818774,225111831,11319573,60,14722324,242708521,704721,17798508,50110311,12937128,56609892]⟩,⟨[fr154,fr17,fr87,fr34,fr3,fr4,fr43,fr5,fr6,fr155,fr184,fr185,fr100,fr102,fr33,fr103,fr12,fr79],[12,(-146181308),281668958,1916505896,170302290,60000000000,797172228,45278292,240,769982336,(-760288828),359047240,207185690,760288828,51748512,181469711,71194032,2818884]⟩,⟨[fr154,fr17,fr87,fr40,fr34,fr3,fr4,fr43,fr5,fr6,fr22,fr155,fr184,fr185,fr102,fr33,fr104,fr13],[6,(-82838923),285864462,165748552,875378672,64432576,30000000000,398586114,22639146,120,35597016,550739720,(-463018690),179523620,463018690,25874256,121812709,1409442]⟩,⟨[fr154,fr17,fr87,fr40,fr34,fr3,fr4,fr43,fr5,fr6,fr23,fr155,fr184,fr185,fr102,fr62,fr30,fr12],[6,(-71427114),285864462,165748552,875378672,64432576,30000000000,398586114,22639146,120,1409442,550739720,(-463018690),179523620,463018690,25874256,121812709,35597016]⟩,⟨[fr154,fr17,fr50,fr87,fr40,fr34,fr3,fr4,fr43,fr5,fr6,fr22,fr23,fr155,fr184,fr102,fr105,fr106],[2,(-9181627),179523620,59383430,150995448,303761132,9509284,10000000000,132862038,7546382,40,11865672,469814,159643424,(-142371322),142371322,8624752,28635995]⟩,⟨[fr154,fr17,fr50,fr87,fr34,fr3,fr4,fr42,fr43,fr5,fr6,fr155,fr184,fr102,fr107,fr108,fr12,fr79],[2,(-18755374),28528172,59383430,303761132,9509284,10000000000,150995448,283857486,7546382,40,159643424,(-142371322),142371322,8624752,28635995,11865672,469814]⟩,⟨[fr154,fr17,fr50,fr87,fr34,fr4,fr21,fr5,fr6,fr22,fr155,fr184,fr102,fr109,fr110,fr13,fr186,fr49],[2,(-21239024),320,78401998,313270416,9933568981,66431019,7546382,40,11865672,188171276,(-156635248),156635248,8624752,31013316,469814,23773210,264838918]⟩,⟨[fr154,fr17,fr50,fr1,fr34,fr3,fr4,fr43,fr5,fr6,fr22,fr184,fr102,fr109,fr110,fr13,fr121,fr49],[6,265582661,423378230,141136558,751639972,188171276,30000000000,398586114,22639146,120,35597016,(-187648830),187648830,25874256,45997129,1409442,399108560,772273192]⟩,⟨[fr154,fr17,fr50,fr1,fr4,fr42,fr43,fr170,fr6,fr22,fr184,fr102,fr172,fr109,fr110,fr13,fr121,fr55],[1,126436295,117518763,39116605,5000000000,222623648,289054667,3773191,20,5932836,39158782,39158822,137093983,4312376,(-4072743),234907,183907405,78317604]⟩,⟨[fr154,fr17,fr50,fr1,fr34,fr4,fr141,fr170,fr6,fr23,fr100,fr187,fr188,fr172,fr27,fr123,fr12,fr124],[6,(-303419708),102344916,704605494,1613872162,30000000000,132862038,22639146,120,1409442,635319423,60898413,44287346,419102782,25874256,(-141912924),35597016,441558972]⟩,⟨[fr154,fr17,fr50,fr1,fr4,fr21,fr170,fr6,fr23,fr184,fr172,fr27,fr123,fr12,fr49,fr126,fr127,fr128],[2,503253000,391672814,234868498,9933568981,66431019,7546382,40,469814,313270496,744093830,8624752,(-47304308),11865672,891379910,759403030,313270576,313270496]⟩,⟨[fr154,fr17,fr1,fr34,fr4,fr21,fr170,fr6,fr23,fr184,fr188,fr27,fr123,fr12,fr49,fr91,fr129,fr130],[4,(-481681660),469736996,1233693423,19867137962,132862038,15092764,80,939628,626540992,372046915,17249504,(-94608616),23731344,1782759820,332795117,489599753,713475430]⟩,⟨[fr154,fr17,fr50,fr1,fr4,fr42,fr43,fr170,fr6,fr23,fr184,fr100,fr172,fr27,fr123,fr12,fr55,fr131],[3,441608924,430873933,352302747,15000000000,511235656,710528713,11319573,60,704721,313270456,156635288,802870169,12937128,(-70956462),17798508,313270456,669198681]⟩,⟨[fr154,fr17,fr50,fr1,fr34,fr4,fr141,fr170,fr6,fr22,fr23,fr100,fr187,fr188,fr172,fr31,fr135,fr124],[6,(-306238592),102344916,704605494,1613872162,30000000000,132862038,22639146,120,35597016,1409442,635319423,60898413,44287346,419102782,25874256,(-141912924),441558972]⟩,⟨[fr154,fr17,fr50,fr1,fr4,fr21,fr170,fr6,fr22,fr23,fr184,fr172,fr31,fr135,fr49,fr126,fr128,fr127],[2,502313372,391672814,234868498,9933568981,66431019,7546382,40,11865672,469814,313270496,744093830,8624752,(-47304308),891379910,759403030,313270496,313270576]⟩,⟨[fr154,fr17,fr50,fr1,fr34,fr4,fr21,fr170,fr6,fr22,fr23,fr184,fr188,fr172,fr31,fr135,fr49,fr129],[6,(-11865944),35913897,704605494,958695847,29800706943,199293057,22639146,120,35597016,1409442,939811488,379701515,713475430,25874256,(-141912924),2674139730,199293057]⟩,⟨[fr154,fr17,fr50,fr1,fr40,fr4,fr43,fr170,fr6,fr22,fr23,fr184,fr100,fr172,fr31,fr135,fr55,fr131],[3,440199482,942109589,352302747,511235656,15000000000,199293057,11319573,60,17798508,704721,313270456,156635288,802870169,12937128,(-70956462),313270456,669198681]⟩,⟨[fr154,fr17,fr50,fr40,fr34,fr3,fr4,fr43,fr6,fr22,fr23,fr184,fr100,fr102,fr192,fr193,fr107,fr139],[7,(-58687066),628332670,290950348,1181930822,62974209,35000000000,465017133,140,41529852,1644349,(-379532767),148458575,379532767,(-347630601),(-26412337),30186632,55688410]⟩,⟨[fr154,fr17,fr50,fr40,fr34,fr3,fr4,fr43,fr6,fr23,fr184,fr100,fr102,fr192,fr193,fr107,fr140,fr12],[7,(-44528508),628332670,290950348,1181930822,62974209,35000000000,465017133,140,1644349,(-379532767),148458575,379532767,(-347630601),(-26412337),30186632,55688410,41529852]⟩,⟨[fr154,fr17,fr1,fr97,fr34,fr4,fr141,fr6,fr22,fr23,fr184,fr187,fr188,fr192,fr193,fr107,fr142,fr49],[3,(-9026318),352302747,51172458,461390975,15000000000,66431019,60,17798508,704721,290336259,35913897,135979912,356737715,(-11319573),12937128,70956462,1270638846]⟩,⟨[fr154,fr17,fr50,fr1,fr34,fr4,fr21,fr6,fr22,fr23,fr184,fr100,fr192,fr193,fr107,fr142,fr134,fr55],[6,(-18052636),415615412,704605494,1338397362,29800706943,199293057,120,35597016,1409442,180408458,759403030,713475430,(-22639146),25874256,141912924,(-363472390),180408458]⟩,⟨[fr154,fr17,fr50,fr40,fr34,fr3,fr4,fr43,fr6,fr22,fr23,fr184,fr100,fr102,fr194,fr195,fr107,fr145],[21,(-137324610),1884998010,872851044,3545792466,188922627,105000000000,1395051399,420,124589556,4933047,(-1138598301),445375725,1138598301,(-1016479466),26412337,90559896,167065230]⟩]
private theorem frk6:FQ.allOk 17 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr154,fr17,fr50,fr1,fr34,fr3,fr4,fr43,fr6,fr184,fr100,fr188,fr102,fr194,fr195,fr107,fr12,fr79],[6,(-28509138),320358099,222104943,1139073962,85151145,30000000000,398586114,120,(-196728612),285062556,648697,198674703,(-35847116),7546382,25874256,35597016,1409442]⟩,⟨[fr154,fr17,fr50,fr1,fr34,fr3,fr4,fr43,fr170,fr6,fr22,fr23,fr184,fr100,fr188,fr194,fr107,fr147],[12,(-181680063),640716198,1238908698,2543047528,170302290,60000000000,797172228,45278292,240,71194032,2818884,401241588,967474518,133747196,972811420,51748512,198674703]⟩,⟨[fr154,fr17,fr50,fr1,fr34,fr3,fr4,fr43,fr6,fr22,fr23,fr184,fr100,fr188,fr102,fr196,fr148,fr107],[6,(-57535324),320358099,222104943,1139073962,85151145,30000000000,398586114,120,35597016,1409442,(-196728612),285062556,648697,198674703,20754352,22639146,25874256]⟩]
private theorem frk7:FQ.allOk 17 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr39,fr17,fr1,fr40,fr41,fr34,fr3,fr4,fr42,fr43,fr5,fr6,fr22,fr23,fr44,fr28,fr45,fr46],[4,(-87273639),680948132,18713360,1044131608,1087177264,325061448,18897244256,2434580144,2453294220,70551336,80,85570780,1628488,37820284,551377872,343775524,69993867]⟩,⟨[fr39,fr17,fr1,fr40,fr41,fr34,fr3,fr4,fr47,fr5,fr6,fr22,fr23,fr48,fr44,fr28,fr45,fr49],[1,(-4319943),100243166,4678340,46372782,271794316,151259229,4724311064,4678519,17637834,20,21392695,407122,139987734,9455071,137844468,155937748,333348087]⟩,⟨[fr39,fr17,fr50,fr1,fr40,fr3,fr4,fr43,fr51,fr52,fr6,fr22,fr23,fr53,fr44,fr28,fr45,fr54,fr55],[12,(-1013453884),6388745792,998712788,3183354080,2019315952,56691732768,56142228,1055786590,211654008,240,256712340,4885464,3261531792,113460852,598347026,925499568,51051301,1055786590]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr3,fr4,fr42,fr43,fr51,fr52,fr6,fr22,fr23,fr56,fr53,fr44,fr28,fr57],[2,(-56315547),507820045,149435031,77463208,250371132,9448622128,462490612,471847650,154249928,35275668,40,42785390,814244,103198627,362926797,18910142,121439008,154249928]⟩,⟨[fr39,fr17,fr1,fr34,fr3,fr4,fr42,fr43,fr5,fr6,fr22,fr48,fr53,fr26,fr33,fr13,fr28,fr45],[12,(-124549317),998712788,3205391712,2019315952,56691732768,3183354080,3239496308,211654008,240,256712340,1975983056,56140080,289331255,113460852,4885464,1654133616,2019318100]⟩,⟨[fr39,fr17,fr50,fr1,fr40,fr3,fr4,fr43,fr51,fr5,fr6,fr22,fr56,fr53,fr26,fr33,fr13,fr28,fr57],[4,(-43065867),2155373104,358695436,1164282720,226165100,18897244256,18714076,343775524,70551336,80,85570780,421149044,666028220,83548165,37820284,1628488,207602348,343775524]⟩,⟨[fr39,fr17,fr1,fr34,fr4,fr42,fr43,fr5,fr6,fr22,fr23,fr56,fr53,fr26,fr33,fr58,fr28,fr45],[4,(-107953329),501180592,563634916,18897244256,1734223344,1752937420,70551336,80,85570780,1628488,504828988,18713360,12305587,37820284,322108360,551377872,504829704]⟩,⟨[fr39,fr17,fr50,fr1,fr40,fr3,fr4,fr43,fr51,fr5,fr6,fr22,fr23,fr56,fr53,fr26,fr33,fr28,fr57],[4,(-39808891),2155373104,358695436,1164282720,226165100,18897244256,18714076,343775524,70551336,80,85570780,1628488,421149044,666028220,83548165,37820284,207602348,343775524]⟩,⟨[fr39,fr17,fr1,fr40,fr34,fr3,fr4,fr42,fr43,fr5,fr6,fr23,fr48,fr30,fr62,fr12,fr28,fr45],[12,(-478682110),998712788,56140080,3261531792,2019315952,56691732768,3127214000,3183356228,211654008,240,4885464,2088263216,289331255,113460852,256712340,1654133616,2075458180]⟩,⟨[fr39,fr17,fr50,fr1,fr40,fr3,fr4,fr43,fr51,fr52,fr6,fr23,fr56,fr53,fr30,fr62,fr12,fr28,fr57],[2,(-42370511),1086505469,188166635,617417028,95444716,9448622128,9357038,154249928,35275668,40,814244,219393439,324195193,37364624,18910142,42785390,121439008,154249928]⟩,⟨[fr39,fr17,fr1,fr34,fr3,fr4,fr42,fr43,fr5,fr6,fr22,fr23,fr48,fr53,fr32,fr63,fr28,fr45],[12,(-216880991),998712788,3205391712,2019315952,56691732768,3183354080,3239496308,211654008,240,256712340,4885464,1975983056,56140080,51051301,113460852,1654133616,2019318100]⟩,⟨[fr39,fr17,fr50,fr1,fr40,fr34,fr3,fr4,fr43,fr51,fr5,fr6,fr22,fr23,fr56,fr53,fr63,fr28,fr57],[2,(-34860789),987948491,149435031,462490612,59825374,232733298,9448622128,9357038,171887762,35275668,40,42785390,814244,120836461,362926797,18910142,103801174,171887762]⟩,⟨[fr39,fr17,fr1,fr40,fr34,fr4,fr42,fr43,fr5,fr6,fr22,fr23,fr48,fr56,fr64,fr27,fr28,fr45],[4,(-45592666),501180592,18713360,582348276,18897244256,1715509984,1734224060,70551336,80,85570780,1628488,359535080,504828988,12305587,37820284,551377872,523543064]⟩,⟨[fr39,fr17,fr50,fr1,fr40,fr4,fr43,fr51,fr5,fr6,fr22,fr23,fr65,fr56,fr53,fr64,fr27,fr28,fr57],[8,(-75425776),4649993858,830473422,2554730540,37794488512,37428152,687551048,141102672,160,171141560,3256976,226165100,1181545738,1218973890,110555055,75640568,415204696,687551048]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr42,fr43,fr52,fr6,fr22,fr23,fr66,fr56,fr67,fr33,fr28,fr45],[4,(-53289619),841459472,716223800,797391484,18897244256,2594396176,2613110252,70551336,80,85570780,1628488,860172832,289785780,95216017,37820284,551377872,308499856]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr42,fr43,fr51,fr5,fr6,fr22,fr23,fr48,fr66,fr56,fr53,fr33,fr57],[2,(-185732711),840709485,262895883,54013780,9448622128,916334020,925691058,275688936,35275668,40,42785390,814244,207602348,324911284,240108907,249465945,18910142,275688936]⟩,⟨[fr39,fr17,fr1,fr2,fr3,fr4,fr42,fr35,fr52,fr6,fr83,fr84,fr85,fr80,fr81,fr28,fr49,fr86],[2,(-46),265291599,9356680,237713191,9448622128,524874914,534231952,35275668,40,(-4791432),42785390,814244,18910142,308499856,275688936,935273922,296518403]⟩,⟨[fr39,fr17,fr1,fr34,fr3,fr4,fr35,fr52,fr6,fr68,fr84,fr85,fr80,fr81,fr28,fr49,fr93,fr94],[6,(-138),788687649,1054541260,720326721,28345866384,28071114,105827004,120,520083482,128356170,2442732,56730426,925499568,827066808,696739246,692256681,548153522]⟩,⟨[fr39,fr17,fr1,fr34,fr2,fr3,fr4,fr35,fr52,fr6,fr68,fr84,fr85,fr80,fr81,fr28,fr49,fr95],[6,(-138),788687649,593036806,1009657976,720326721,28345866384,28071114,105827004,120,289331255,128356170,2442732,56730426,925499568,827066808,1619748154,692256681]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr3,fr4,fr35,fr51,fr52,fr6,fr68,fr69,fr84,fr85,fr80,fr81,fr55,fr96],[6,(-138),2346390297,788687649,1602694782,720326721,28345866384,28071114,827066808,105827004,120,289331255,809874077,128356170,2442732,56730426,925499568,827066808,1853917515]⟩,⟨[fr39,fr17,fr50,fr34,fr3,fr4,fr43,fr51,fr5,fr6,fr48,fr99,fr100,fr101,fr102,fr33,fr103,fr12,fr79],[24,(-1277237440),6067283772,4005438668,2759012244,113383465536,112284456,3308267232,423308016,480,4010068816,(-2309482956),1232774082,879102298,1638522618,226921704,758113989,513424680,9770928]⟩,⟨[fr39,fr17,fr50,fr87,fr34,fr3,fr4,fr43,fr51,fr5,fr6,fr22,fr48,fr99,fr101,fr102,fr33,fr104,fr13],[12,(-1343240105),1800867804,1232774082,1591794640,1379506122,56691732768,56142228,1654133616,211654008,240,256712340,3648733184,(-2387515560),234088802,1435648350,113460852,687250515,4885464]⟩,⟨[fr39,fr17,fr50,fr34,fr3,fr4,fr43,fr51,fr5,fr6,fr23,fr48,fr99,fr100,fr101,fr102,fr62,fr30,fr12],[24,(-432003646),6067283772,4005438668,2759012244,113383465536,112284456,3308267232,423308016,480,9770928,4010068816,(-2309482956),1232774082,879102298,1638522618,226921704,758113989,513424680]⟩,⟨[fr39,fr17,fr50,fr87,fr34,fr3,fr4,fr43,fr51,fr5,fr6,fr22,fr23,fr48,fr99,fr101,fr102,fr105,fr106],[12,(-639733259),1800867804,1232774082,1591794640,1379506122,56691732768,56142228,1654133616,211654008,240,256712340,4885464,3648733184,(-2387515560),234088802,1435648350,113460852,687250515]⟩,⟨[fr39,fr17,fr50,fr34,fr3,fr4,fr43,fr51,fr5,fr6,fr48,fr99,fr100,fr101,fr102,fr107,fr108,fr12,fr79],[24,(-287076820),6067283772,4005438668,2759012244,113383465536,112284456,3308267232,423308016,480,4010068816,(-2309482956),1232774082,879102298,1638522618,226921704,758113989,513424680,9770928]⟩,⟨[fr39,fr17,fr50,fr87,fr18,fr34,fr4,fr21,fr51,fr5,fr6,fr22,fr48,fr99,fr102,fr109,fr110,fr13,fr111],[20,(-4310049),3064,5290155548,1779140036,275784596,94439436090,46785190,223623688,352756680,400,427853900,7329695584,(-5383725412),5160101724,189101420,1379506327,8142440,2533265672]⟩,⟨[fr39,fr17,fr50,fr87,fr18,fr34,fr3,fr4,fr21,fr51,fr5,fr6,fr22,fr48,fr99,fr109,fr110,fr13,fr112],[20,(-4310049),5160104788,130053824,1779140036,5435886320,5160101724,94439436090,46785190,5383725412,352756680,400,427853900,7329695584,(-5383725412),189101420,1379506327,8142440,2626836052]⟩,⟨[fr39,fr17,fr50,fr1,fr40,fr34,fr3,fr4,fr43,fr51,fr5,fr6,fr22,fr48,fr99,fr109,fr110,fr13,fr121],[12,1836199207,5202672180,447334916,977842592,634695740,2570693824,56691732768,56142228,1654133616,211654008,240,256712340,1245614088,(-1654133616),113460852,565020191,4885464,2626836052]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr21,fr51,fr52,fr6,fr23,fr100,fr122,fr101,fr81,fr27,fr123,fr12,fr124],[20,(-2363663454),2756892940,5030047900,5909911708,94439436090,46785190,2756889360,352756680,400,8142440,4715316715,1076252609,918963120,3714156516,189101420,(-1200544535),427853900,3545493726]⟩,⟨[fr39,fr17,fr50,fr1,fr4,fr21,fr51,fr52,fr6,fr23,fr99,fr100,fr101,fr81,fr27,fr123,fr12,fr111,fr125],[8,(-388),2027106443,2012019160,37775774436,18714076,178406477,141102672,160,3256976,2152505218,1886126686,776970565,2431127600,75640568,(-480217814),171141560,924349267,1397383963]⟩,⟨[fr39,fr17,fr50,fr1,fr4,fr21,fr52,fr6,fr23,fr99,fr81,fr27,fr123,fr12,fr49,fr126,fr111,fr127,fr128],[4,3440067622,3122072412,1006009580,18887887218,9357038,70551336,80,1628488,2019315952,4655631616,37820284,(-240108907),85570780,3772253372,5160101724,551377872,4072924460,2019315952]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr21,fr52,fr6,fr23,fr99,fr101,fr81,fr27,fr123,fr12,fr49,fr111,fr129],[4,(-194),542021550,1006009580,227160310,18887887218,9357038,70551336,80,1628488,2019315952,860016954,1215563800,37820284,(-240108907),85570780,3772253372,551377872,560734910]⟩]
private theorem frk8:FQ.allOk 18 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr39,fr17,fr1,fr34,fr4,fr21,fr52,fr6,fr23,fr100,fr122,fr81,fr27,fr123,fr12,fr126,fr111,fr95],[20,1312189026,5030047900,1315096108,94439436090,46785190,352756680,400,8142440,4715316715,1076252609,7390008996,189101420,(-1200544535),427853900,1968284994,2756889360,5513782300]⟩,⟨[fr39,fr17,fr1,fr34,fr4,fr21,fr51,fr52,fr6,fr23,fr122,fr101,fr81,fr27,fr123,fr12,fr49,fr112,fr130],[60,(-6801802006),15090143700,8880679592,283318308270,140355570,16541346900,1058270040,1200,24427320,6057947856,5513782300,11431657904,567304260,(-3601633605),1283561700,56583800580,8270678820,10202698644]⟩,⟨[fr39,fr17,fr50,fr1,fr4,fr21,fr51,fr52,fr6,fr23,fr99,fr101,fr81,fr27,fr123,fr12,fr49,fr131,fr125],[12,37427570,1654135764,3018028740,56663661654,28071114,1654133616,211654008,240,4885464,6057947856,2570693824,3684119552,113460852,(-720326721),256712340,11316760116,56142228,634695740]⟩,⟨[fr39,fr17,fr50,fr1,fr4,fr21,fr51,fr52,fr6,fr23,fr122,fr101,fr81,fr27,fr123,fr12,fr49,fr131,fr127],[20,1408589918,2756892940,5030047900,94439436090,46785190,2756889360,352756680,400,8142440,2019315952,918963120,7486409888,189101420,(-1200544535),427853900,18861266860,2112886332,1634595036]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr43,fr51,fr52,fr6,fr23,fr122,fr101,fr81,fr27,fr123,fr12,fr49,fr132],[20,(-970),1700449774,5030047900,126143574,94486221280,93570380,2756889360,352756680,400,8142440,2019315952,1271110842,6077819000,189101420,(-1200544535),427853900,18767696480,1056443166]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr21,fr51,fr52,fr6,fr23,fr122,fr101,fr81,fr27,fr123,fr12,fr49,fr133],[20,(-970),1700449774,5030047900,126143574,94439436090,46785190,3813332526,352756680,400,8142440,2019315952,1271110842,6077819000,189101420,(-1200544535),427853900,18861266860,1056443166]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr21,fr51,fr52,fr6,fr23,fr99,fr100,fr81,fr27,fr123,fr12,fr134,fr55],[4,(-194),1402038504,1006009580,1087177264,18887887218,9357038,551377872,70551336,80,1628488,299282044,1720033908,1215563800,37820284,(-240108907),85570780,(-3107882260),850659916]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr21,fr51,fr52,fr6,fr22,fr23,fr100,fr122,fr101,fr81,fr31,fr135,fr124],[20,(-2379948409),2756892940,5030047900,5909911708,94439436090,46785190,2756889360,352756680,400,427853900,8142440,4715316715,1076252609,918963120,3714156516,189101420,(-1200544535),3545493726]⟩,⟨[fr39,fr17,fr50,fr1,fr4,fr21,fr51,fr52,fr6,fr22,fr23,fr99,fr101,fr81,fr31,fr135,fr49,fr126,fr111],[4,178471063,678317736,1006009580,18887887218,9357038,424438724,70551336,80,85570780,1628488,2019315952,814584892,1397292048,37820284,(-240108907),3772253372,272592372,126939148]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr21,fr51,fr52,fr6,fr22,fr23,fr99,fr101,fr81,fr31,fr135,fr49,fr112],[4,(-3257185),542021550,1006009580,227160310,18887887218,9357038,560734910,70551336,80,85570780,1628488,2019315952,860016954,1215563800,37820284,(-240108907),3772253372,9357038]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr21,fr51,fr52,fr6,fr22,fr23,fr99,fr100,fr81,fr31,fr135,fr134,fr55],[4,(-3257185),1402038504,1006009580,1087177264,18887887218,9357038,551377872,70551336,80,85570780,1628488,299282044,1720033908,1215563800,37820284,(-240108907),(-3107882260),850659916]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr42,fr43,fr51,fr52,fr6,fr22,fr23,fr100,fr122,fr101,fr81,fr33,fr136],[4,(-92084956),551378588,1006009580,236517348,18897244256,2344948408,2363662484,551377872,70551336,80,85570780,1628488,352147722,333433646,183792624,1215563800,37820284,240108907]⟩,⟨[fr39,fr17,fr50,fr34,fr3,fr4,fr43,fr51,fr6,fr22,fr23,fr99,fr100,fr101,fr102,fr137,fr138,fr107,fr139],[24,(-829996115),6067283772,4005438668,2759012244,113383465536,112284456,3308267232,480,513424680,9770928,(-2309482956),1232774082,879102298,1638522618,(-4433376832),(-423308016),226921704,758113989]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr3,fr4,fr43,fr51,fr6,fr23,fr100,fr101,fr102,fr137,fr138,fr107,fr140,fr12],[4,(-33398830),1011213962,384913826,795877720,459835374,18897244256,18714076,551377872,80,1628488,397919260,210669354,80630190,(-225677704),(-70551336),37820284,30123875,85570780]⟩,⟨[fr39,fr17,fr50,fr1,fr97,fr34,fr4,fr141,fr51,fr6,fr22,fr23,fr99,fr101,fr137,fr138,fr107,fr142,fr49],[12,(-23345307),1626064650,3018028740,9357038,681480930,56691732768,18714076,1654133616,240,256712340,4885464,6057947856,2580050862,3646691400,(-211654008),113460852,720326721,11298046040]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr4,fr21,fr51,fr6,fr22,fr23,fr100,fr122,fr137,fr138,fr107,fr142,fr134,fr55],[4,(-7781769),1102756460,1006009580,787895220,18887887218,9357038,551377872,80,85570780,1628488,1271110842,149641022,1215563800,(-70551336),37820284,240108907,(-1312189996),551377872]⟩,⟨[fr39,fr17,fr50,fr34,fr3,fr4,fr43,fr51,fr6,fr22,fr23,fr99,fr100,fr101,fr102,fr143,fr144,fr107,fr145],[24,(-291380997),6067283772,4005438668,2759012244,113383465536,112284456,3308267232,480,513424680,9770928,(-2309482956),1232774082,879102298,1638522618,(-4292274160),141102672,226921704,758113989]⟩,⟨[fr39,fr17,fr50,fr87,fr34,fr3,fr4,fr21,fr51,fr6,fr99,fr101,fr102,fr143,fr144,fr107,fr146,fr12,fr79],[24,(-56462616),3573664494,2507654835,3192946318,2773047801,113327323308,56142228,3308267232,480,(-4859244462),444785009,2885332257,(-7654528016),141102672,226921704,1388536587,513424680,9770928]⟩,⟨[fr39,fr17,fr50,fr1,fr40,fr34,fr4,fr43,fr51,fr52,fr6,fr22,fr23,fr99,fr100,fr122,fr143,fr107,fr147],[4,(-162320075),2528741748,1006009580,1977363160,236517348,18897244256,18714076,551377872,70551336,80,85570780,1628488,(-551377872),444044034,425329958,1215563800,37820284,240108907]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr3,fr4,fr43,fr51,fr52,fr6,fr22,fr23,fr100,fr122,fr101,fr102,fr148,fr107],[6,(-78367864),1498746618,740039664,1217915680,671678736,28345866384,28071114,827066808,8301448,120,128356170,2442732,687250515,36148650,291904931,48647985,97525556,56730426]⟩,⟨[fr154,fr17,fr50,fr1,fr97,fr34,fr3,fr4,fr42,fr43,fr5,fr6,fr155,fr68,fr160,fr161,fr162,fr73,fr163],[4,(-160914039),61279224,280519764,284742644,892264908,189217232,20000000000,301990896,567714972,15092764,80,319286848,114543980,23731344,939628,46514689,17249504,71185661]⟩,⟨[fr154,fr17,fr50,fr1,fr97,fr34,fr3,fr4,fr43,fr35,fr5,fr6,fr68,fr69,fr161,fr168,fr78,fr77,fr163],[12,(-58236258),645471992,841559292,375297660,2659498772,567651696,60000000000,779876276,17295952,45278292,240,183988516,780921168,2818884,91005531,71194032,51748512,93824415]⟩,⟨[fr154,fr17,fr50,fr1,fr97,fr34,fr3,fr4,fr43,fr35,fr170,fr6,fr68,fr69,fr160,fr171,fr80,fr172,fr163],[3,(-54079599),168911459,210389823,71194032,649787771,141912924,15000000000,179882147,19410910,11319573,60,38453668,217860675,17798508,704721,12937128,33941193,17798508]⟩,⟨[fr154,fr17,fr50,fr1,fr97,fr34,fr3,fr4,fr42,fr43,fr5,fr6,fr22,fr23,fr155,fr68,fr69,fr182,fr163],[3,(-64822908),104270865,210389823,155245536,669198681,141912924,15000000000,109870278,309163335,11319573,60,17798508,704721,122842242,66470836,97185745,12937128,38811384]⟩,⟨[fr190,fr17,fr1,fr4,fr21,fr191,fr52,fr6,fr23,fr99,fr101,fr81,fr27,fr123,fr12,fr49,fr126,fr111,fr95],[10,1263182696,1174342490,49667844905,332155095,626540752,37731910,200,2349070,1566352480,313270576,2467386846,43123760,(-236521540),59328360,4456899550,1917391694,626540752,1018552342]⟩,⟨[fr190,fr17,fr50,fr1,fr34,fr4,fr21,fr51,fr52,fr6,fr23,fr99,fr101,fr81,fr27,fr123,fr12,fr49,fr112],[6,(-9047060),35913897,704605494,958695847,29800706943,199293057,199293057,22639146,120,1409442,939811488,379701515,713475430,25874256,(-141912924),35597016,2674139730,199293057]⟩,⟨[fr190,fr17,fr1,fr40,fr34,fr4,fr21,fr51,fr52,fr6,fr22,fr23,fr122,fr101,fr81,fr31,fr135,fr49,fr112],[30,(-59329720),3523027470,290336259,4323573491,149003534715,996465285,1466371029,113195730,600,177985080,7047210,939811488,488790343,3567377150,129371280,(-709564620),13080362391,1466371029]⟩]
private theorem frk9:FQ.allOk 18 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr39,fr17,fr50,fr1,fr34,fr3,fr4,fr42,fr35,fr51,fr5,fr6,fr48,fr68,fr69,fr70,fr71,fr72,fr73,fr74],[6,(-129945480),492472782,788687649,575844075,720326721,28345866384,1026850707,1054921821,827066808,105827004,120,622807044,565020191,258496205,128356170,2442732,75967800,56730426,206766702]⟩,⟨[fr39,fr17,fr1,fr40,fr34,fr3,fr4,fr42,fr43,fr5,fr6,fr48,fr68,fr70,fr71,fr72,fr73,fr28,fr75],[6,(-239172201),788687649,317401295,1630765896,720326721,28345866384,1274275745,1302346859,105827004,120,1044131608,289331255,128356170,2442732,388065643,56730426,827066808,518864545]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr2,fr3,fr4,fr35,fr51,fr5,fr6,fr48,fr68,fr69,fr70,fr71,fr76,fr77,fr74],[6,(-451090662),1519323489,788687649,575844075,1026850707,720326721,28345866384,28071114,827066808,105827004,120,622807044,565020191,258496205,128356170,2442732,75967800,56730426,206766702]⟩,⟨[fr39,fr17,fr50,fr1,fr40,fr34,fr3,fr4,fr43,fr5,fr6,fr48,fr68,fr71,fr76,fr78,fr77,fr28,fr75],[6,(-376575710),1274275745,788687649,1591677040,1630765896,720326721,28345866384,28071114,105827004,120,1044131608,289331255,2442732,516421813,128356170,56730426,827066808,518864545]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr2,fr3,fr4,fr35,fr51,fr52,fr6,fr68,fr69,fr79,fr70,fr80,fr81,fr28,fr74],[6,(-375297720),1205681361,788687649,889486203,713208579,720326721,28345866384,28071114,513424680,105827004,120,460472815,467590957,2442732,128356170,56730426,(-101349792),313642128,128356170]⟩,⟨[fr39,fr17,fr50,fr1,fr40,fr34,fr3,fr4,fr43,fr5,fr6,fr48,fr68,fr70,fr71,fr82,fr80,fr28,fr75],[6,(-257266879),1274275745,788687649,1591677040,1630765896,720326721,28345866384,28071114,105827004,120,1044131608,289331255,128356170,2442732,388065643,56730426,827066808,518864545]⟩,⟨[fr39,fr17,fr50,fr1,fr97,fr34,fr3,fr4,fr43,fr51,fr5,fr6,fr22,fr23,fr48,fr68,fr69,fr98,fr28,fr74],[6,(-26770740),478437225,788687649,461327841,1630765896,720326721,28345866384,28071114,219437271,105827004,120,128356170,2442732,330203652,516252959,341995112,56730426,607629537,170191278]⟩,⟨[fr39,fr17,fr50,fr1,fr34,fr3,fr4,fr42,fr43,fr52,fr6,fr68,fr69,fr79,fr70,fr58,fr98,fr28,fr75],[6,(-130563264),123232899,788687649,1630765896,720326721,28345866384,710408652,738479766,105827004,120,289331255,440634194,2442732,128356170,268690224,56730426,827066808,298547448]⟩]
private theorem frk10:FQ.allOk 19 frc10=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem siteG64x1x60:Rules53 .g 64 ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 0 ζ K re h.so A D M ezr erz kz kwz t l x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 0 ζ lev K h.q.hv.1 h.q.hr F A ut D M I J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 1 ζ lev K h.q.hr F h.so A ur D M I J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 2 ζ lev K h.q.hr F h.so A ur D M I J erz az ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 3 ζ lev K h.q.he.2 h.so A ue D M I J ez kz kwz t y B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hv.2
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.q.hc
  have M:=h.q.hi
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 0 ζ lev N F h.q.hK D R A un uv K Q I J y B s0 s1
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 1 ζ lev N F h.q.hK D R A uk K Q I J hg y B s0 s2
     ·have s26:1≤e:=by have:=M;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 2 ζ lev M N F R A uv ya cm Q I J her y B s0 s1 s21
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 3 ζ lev M N D R A un uv ya cm Q I J ef her y B s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 4 ζ lev N D R A un uv K Q I hg her t y x B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 5 ζ lev M N F R A uv ya K Q I ef her t y x B s0
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 6 ζ lev N D A un uv K Q I J ef her t y x B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 7 ζ lev M N F R A uv ya K Q I J ef her t y B s0
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 8 ζ lev N F D R A un uv K Q J hg z2 y2 l B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 9 ζ lev M N F R A uv ya cm Q J ef her z2 y2 l B s0
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 10 ζ lev N D R A un uv K Q I J hg her z3 y B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 11 ζ lev M N F D R A uv ya K Q I J ef her y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 12 ζ lev N F D A un uv K Q I J hg ef j y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 13 ζ lev M N F A uv ya K Q I J ie ef her j y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 14 ζ lev M N D A un uv cm Q I J hw ef t y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 15 ζ lev M N D A un uv ya K Q I J hg hw ef her y s0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 0 ζ lev F I D J A un ue ya N K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 1 ζ lev I Q D J A un uv N K hg hs lmu xmu t y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 2 ζ lev F I D re J A ue ya N K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 3 ζ lev F I Q D J A uv N K hg hs xmu t l y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 4 ζ lev F I D re J A ue ya cm K hs rv hX lmu y g B s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 5 ζ lev F I Q D J A uv N K hg hs lmu xmu t y B s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 16 ζ lev I re J A un ue cm K hk l x y g B s0 s1
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 1 h.q.hv.1 D hs s1 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 17 ζ lev I D J A ue cm K hs l x y g B s0 s1 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 18 ζ lev I D re J A ue cm K hs l x y g B s0 s2
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 19 ζ lev F I D J A ue ya cm K hs rv l x y g s01 s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 6 ζ lev F I h.q.ha D J A uv ya N K h.q.hL h.q.hX hg hs rv y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk10 7 ζ lev F I D J A un uv cm K hs rv hX lmu g y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.vCases
  have R:=h.q.hp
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 20 ζ lev D B N A uv ya M I hg high.eq high.w2 lm la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 21 ζ lev D h.b0 B N A uv ya M I J hg high.eq lm la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 22 ζ lev D B N A uv ya M I F hg high.eq high.w2 lm la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 23 ζ lev D h.b0 B N A uv ya M I J F hg high.eq lm la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 24 ζ lev D B N A uv ya M I hg high.eq high.w2 lm la y t l x
   ·rcases splitGap53 R (by decide) (22) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 25 ζ lev D h.b0 h.q.hv.1 B A ut ya M I J hg high.eq la y t x s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 26 ζ lev D h.b0 h.q.hv.1 B N A ut ya M I J hg high.eq y t x s2
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 0 lev B hg high.eq t s0 s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 27 ζ lev D K h.q.hv.2 B N A uv ya M I J hg high.eq y t x s0
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 R (by decide) (20) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 28 ζ lev D K B A ut ya cm I F high.w2 high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 29 ζ lev D K A ut ya cm I F high.eq high.w2 lm g y t l s2 s3
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 30 ζ lev D K A ut cm I F high.eq g y t l s0 s1 s2 s3 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 31 ζ lev D K B A ut cm I F high.eq lm g y t l s0 s2 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 0 ζ lev K B A ut cm I F high.w2 high.w5 g y t l s1 s2 s4
      ·rcases splitGap53 R (by decide) (21) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 1 ζ lev K B A ut ya cm I F high.w5 lm g y t l s0 s2 s3
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s4|s4
        ·rcases step53 a (4) with s5|s5
         ·rcases step53 e 0 with s6|s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 2 ζ lev D K A ut ya cm I F high.eq lm g y t l s0 s3 s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 3 ζ lev D K A ut ya cm I F high.w5 lm g y t l s0 s3 s6
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 4 ζ lev D K B A uv ya cm I F high.w5 lm g y t l s0 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 5 ζ lev D K B A ut ya cm I F high.w5 lm g y t l s0 s4
    ·have s06:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 6 ζ lev D K B A ut ya cm I F high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 R (by decide) (20) with s1|s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 7 ζ lev D K B A ut ya cm I J F high.w2 high.w5 lm g y7 eq7 s1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 8 ζ lev D K A ut ya cm I J F high.eq lm g y7 eq7 s0 s1 s2
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 9 ζ lev D K B A ut ya cm I J F high.eq lm g y7 eq7 s0 s2
     ·have s06:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 10 ζ lev D K B A ut ya cm I J F high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 11 ζ lev D K B A un uv ya cm I J F high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 12 ζ lev D B N A uv ya I J F high.eq high.w2 lm la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 13 ζ lev D K B N A uv ya I F high.w2 lm la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 14 ζ lev D K h.q.ha B A av ya I J F high.eq lm g cg y s0 s1
    ·have s16:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 15 ζ lev D K B A ut ya I J F high.w2 high.w5 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 16 ζ lev D B N A uv ya I J F high.eq high.w2 lm la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 17 ζ lev D h.b0 B N A ut ya I high.eq lm la g cg y s0 s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 18 ζ lev D K h.q.hv.2 B A uv ya cm I J F high.eq high.w2 high.w5 g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 19 ζ lev D K B N A uv ya cm I J F high.w2 high.w5 lm la cg y
theorem siteG64x2x60:Rules53 .g 64 ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk3 0 ζ B J A un ue D K ezr erz kwz t l x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 4 ζ B J A un ue yn D K F I ezr erz t y h.oddLimit
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 0 ζ lev B J A un D K F I ez ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 1 ζ lev B J A un D K F I ez ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 2 ζ lev B J h.q.he.2 A D K F I ez ezr kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 1 ζ lev J N h.q.hK B K A un uv h.q.hc M D I hg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 5 ζ lev F J h.q.ha B K A un uv h.q.hc M D I hg her y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 2 ζ lev F J B K A un uv cm M D ef her y x s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 6 ζ lev F J N h.q.ha B K A uv h.q.hc M D hg t y x s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 3 ζ lev F J B K A un uv cm M D I gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 4 ζ lev F J B K A un uv cm M I ef gr her y2 l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 5 ζ lev F J B K A un uv cm M D I gr her z3 y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 6 ζ lev F J B K A un uv cm M D I ef gr her y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 7 ζ lev F J N B A uv cm M D I ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.hv.2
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 20 ζ lev D F Q B I A un uv K J hg hs lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 7 ζ lev F B I A un uv K J hg hs rv lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 21 ζ lev D F Q B I A uv ue K J hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 8 ζ lev D F N B I A uv K J hg hs xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 22 ζ lev D F Q B I A uv ue cm J hs rv lmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 9 ζ lev D F B I A uv K J hg hs rv lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 8 ζ lev F re I A un ue cm J hk l x y g s0 s1
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 1 h.q.hv.1 B hs s1 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 9 ζ lev D F B I A ue cm J hs l x y g s0 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 10 ζ lev F B re I A ut cm J hs l x y g s0 s2
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 B s07 s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 11 ζ lev D F N I A uv cm J hk l x y g s1 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 12 ζ lev F N B I A ut cm J hs l x y g s03 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 23 ζ lev D F Q B I A un uv K J h.q.hL h.q.hX hg hs rv y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 10 ζ lev D F B I A un uv cm J hs rv hX lmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.hv.2
  have N:=h.so
  have Q:=h.q.hc
  have R:=h.vCases
  have S:=h.q.hp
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 11 ζ lev U B N A uv Q I hg high.eq hw high.w2 la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 12 ζ lev U M B N A uv Q I J hg high.eq hw la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 13 ζ lev U M B N A uv Q I F hg high.eq hw la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 14 ζ lev D U M B N A uv Q I J F hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 15 ζ lev D U B N A un uv Q I hg high.eq la y t l x
   ·rcases splitGap53 S (by decide) (22) with s0|s0
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 16 ζ lev D U B A ut Q I J hg high.eq la y t x s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 0 lev B hg high.eq t s0 s11 s13
    ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 17 ζ lev D K B N A uv Q I J high.eq la y t x s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 18 ζ lev D K A un uv cm I J high.eq la g y t x s0 s11
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 S (by decide) (20) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 19 ζ lev D K B A av cm I F high.w2 high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 13 ζ lev D K A uv cm I F high.w2 high.w5 g y t l s0 s3
       ·rcases step53 i 0 with s4|s4
        ·rcases step53 a (0) with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 20 ζ lev D K A ut cm I F high.eq g y t l s0 s1 s3 s5
         ·rcases splitGap53 S (by decide) (21) with s6|s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 21 ζ lev K B A ut cm I F high.eq lm y t l s0 s4 s5 s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 14 ζ lev D K B A ut cm I F high.w5 g y t l s0 s6
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 24 ζ lev K A ut ay cm I F high.eq lm g y t l s0 s1 s2 s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 25 ζ lev D K B A ut ya cm I F high.eq lm g y t l s0 s2
    ·have s06:1≤e:=by have:=D;omega
     rcases splitGap53 S (by decide) (21) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 15 ζ lev D K B A ut cm I F high.w2 g y t l s0 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 22 ζ lev D K A un uv cm I F high.eq high.w2 g y t l s01 s1
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 S (by decide) (20) with s1|s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 23 ζ lev D K B A av cm I J F high.w2 high.w5 lm g y7 eq7 s1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·rcases step53 a (0) with s3|s3
        ·rcases step53 e 0 with s4|s4
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 16 ζ lev D K A uv cm I J F high.w2 high.w5 g y7 eq7 s0 s4
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 24 ζ lev D K A ut cm I J F high.eq g y7 eq7 s0 s1 s3 s4
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 25 ζ lev D K B A ut cm I J F high.eq lm g y7 eq7 s0 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 26 ζ lev K M B A ut ya cm I J F high.w5 lm g y7 eq7 s0 s2
     ·have s06:1≤e:=by have:=D;omega
      rcases splitGap53 S (by decide) (21) with s1|s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 17 ζ lev D K B A ut cm I J F high.w2 g y7 eq7 s0 s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 26 ζ lev D K M A uv cm I J F high.eq high.w2 g y7 eq7 s01 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 18 ζ lev D K B A un uv cm I J F high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 27 ζ lev D M B N A uv I J F high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 28 ζ lev D M B N A uv I F high.eq high.w2 la g cg y s0 s02
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 29 ζ lev K h.q.ha B A av I J F high.eq high.w5 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 30 ζ lev D K B A ut I J F high.eq high.w2 g cg y s0 s1 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 31 ζ lev D M B N A uv I J F high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 0 ζ lev D K B N A uv I high.eq high.w2 lm la g cg y s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 1 ζ lev D K B N A uv cm I J F high.eq high.w2 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 2 ζ lev D K B N A uv I J F high.eq high.w2 lm la g cg y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 36000000
set_option maxRecDepth 6600
variable {x:ℕ→ℚ} {z back:ℚ}
theorem caseG64x60 (gate:StableGuard63 x z) (b:Plain53 x z) (ri:wall1RowI x) (le:lossE x)
  (w:Witness53 .g 64 0 0 back 0 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)):Fits60 x z:=by
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold lossE at le
  obtain ⟨joint,cr,xr,sr,band,fee,prices⟩:=w
  have coin259:=prices ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact rG64y60p3⟩
  norm_num[Line53.total,Line53.offset] at coin259
  have mark0:=prices ⟨31351801,15676026,-24569925,5207325,7078238,-4487915,-3465380,0,266636,50,0,5000000000,-3502015,20,327461,0,243580⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64high0x64⟩
  norm_num[Line53.total,Line53.offset] at mark0
  have mark1:=prices ⟨35266273,2633261,-30632811,6883357,8433648,-5457365,-4396366,0,270375,50,0,5000000000,-4176762,20,348011,0,309419⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact stG64range0x64⟩
  norm_num[Line53.total,Line53.offset] at mark1
  have mn:=band.mn
  norm_num at mn


  have p1:=prices ⟨1032020498,780518103,-943063343,240108907,545087536,-271794316,-264720081,-137844468,17637834,0,0,5000000000,-171887762,20,21392695,407122,9455071⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x1x60⟩
  norm_num[Line53.total,Line53.offset] at p1
  have p2:=prices ⟨313270656,195836407,-445689955,94608616,128457651,-223066227,-62026632,0,3773191,0,0,5000000000,-62549610,20,5932836,234907,4312376⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact siteG64x2x60⟩
  norm_num[Line53.total,Line53.offset] at p2
  simp only[Fee53] at fee
  rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with cut|cut
  · rw[max_eq_left cut] at fee
    have G64lowi0b068:=prices ⟨10000450,350,-9408920,3667621,4108979,-2694100,-2220490,0,128771,50,0,5000000000,-2114282,20,167500,14751,156964⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG64lowi0b0x68⟩
    norm_num[Line53.total,Line53.offset] at G64lowi0b068
    constructor
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.short41b,mark1,p2,G64lowi0b068]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.short63,gate.cross15,fee,mn,p2,coin259,mark0]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,G64lowi0b068]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.short41b,gate.cross15,fee,mn,p2,coin259,mark1]
    · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,band.cap,band.cc,band.xx,gate.cross3,fee,mn,p1,p2,coin259,mark0]
    · linarith only[b.n0,b.p9,b.p10,b.p11,b.p15,b.p16,b.p17,b.r0,band.cap,band.cc,band.xx,gate.cross3,gate.crossFour68,fee,mn,p1,p2,coin259]
    · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.r0,mn,band.cap,band.cc,band.xx,fee,gate.cross3,p1,p2,G64lowi0b068]
    · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.p16,b.op1,b.r0,band.cap,band.cc,band.xx,gate.short41b,fee,mn,p2,G64lowi0b068,coin259,mark1]
    · linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,band.cap,band.cc,band.xx,gate.crossFour68,fee,mn,p1,p2,mark0]
    · linarith only[b.n0,b.n3,b.p9,b.p11,b.p13,b.p16,b.p17,b.r0,b.r3,mn,band.cap,band.cc,band.xx,fee,gate.short41b,p2,G64lowi0b068]
    · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,band.xx,fee,gate.short63,mark0,p2]
    · left
      linarith only[b.n0,b.n1,b.n3,b.p9,b.p11,b.p13,b.p16,b.r0,b.r3,band.cap,band.cc,band.xx,gate.crossFour68,fee,mn,p1,p2,mark0]
  rw[max_eq_right cut] at fee
  have G64lowi0b068:=prices ⟨10000450,350,-9408920,3667621,4108979,-2694100,-2220490,0,128771,50,0,5000000000,-2114282,20,167500,14751,156964⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact priceG64lowi0b0x68⟩
  norm_num[Line53.total,Line53.offset] at G64lowi0b068
  constructor
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,mark1,p2,G64lowi0b068]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.short63,gate.cross15,fee,mn,cut,p2,coin259,mark0]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.short41b,gate.cross15,fee,mn,cut,p2,coin259,mark1]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.cross3,fee,mn,cut,p1,p2,coin259,mark0]
  · linarith only[b.n0,b.p8,b.p9,b.p10,b.p11,b.p15,band.cap,band.cc,band.xx,gate.cross3,gate.crossFour68,fee,mn,cut,p1,p2,coin259]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068]
  · linarith only[b.p8,b.p9,b.p10,b.p11,b.p15,b.op1,band.cap,band.cc,band.xx,gate.short41b,fee,mn,cut,p2,G64lowi0b068,coin259,mark1]
  · linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068]
  · linarith only[b.n0,b.n3,b.p8,b.p10,b.p11,b.p15,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.short41b,p2,G64lowi0b068]
  · linarith only[b.n0,b.n1,b.p8,b.p9,b.p10,b.p11,b.p15,mn,band.cap,band.cc,band.xx,fee,cut,gate.short63,mark0,p2]
  · left
    linarith only[b.n0,b.n3,b.p8,b.p9,b.p11,b.p17,mn,band.cap,band.cc,band.xx,fee,cut,gate.cross3,p1,p2,G64lowi0b068]
