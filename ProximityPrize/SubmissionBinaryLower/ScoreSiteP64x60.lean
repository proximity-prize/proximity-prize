import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 250123908 (.sub (.v 0) (.v 1))) (.mul 115228183 (.v 1))) (.mul (-420346023) (.v 2))) (.mul 103865173 (.v 3))) (.mul 107965017 (.sub (.v 4) (.v 5)))) (.mul (-211830150) (.v 6))) (.mul (-68976822) (.sub (.v 7) (.v 5)))) (.mul 9436059 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 12338526 (.v 10))) (.mul 1932798 (.v 11))) (.mul 3865596 (.v 12))) (.mul 5284064 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.v 6) (.v 4)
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
private noncomputable def fr14:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr15:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr16:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr17:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr18:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fr19:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr20:FQ.R:=.le (.sub (.k 0) (.v 14)) (.v 8)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr22:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def fr23:FQ.R:=.le (.mul 0 (.v 14)) (.v 13)
private noncomputable def fr24:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr26:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def fr27:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def fr28:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr29:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fr30:FQ.R:=.le (.mul 2 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr31:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fr32:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr33:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr34:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fr35:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fr36:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def fr37:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr38:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr39:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 14))
private noncomputable def fr40:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr41:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 250123908 (.sub (.v 0) (.v 1))) (.mul 115228183 (.v 1))) (.mul (-420346023) (.v 2))) (.mul 103865173 (.v 3))) (.mul 107965017 (.sub (.v 4) (.v 5)))) (.mul (-211830150) (.v 6))) (.mul (-68976822) (.sub (.v 7) (.v 5)))) (.mul 9436059 (.v 8))) (.mul 158556276 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-50642028) (.v 15))) (.mul 12338526 (.v 10))) (.mul 1932798 (.v 11))) (.mul 3865596 (.v 12))) (.mul 5284064 (.v 13))) (.k 0)
private noncomputable def fr42:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fr44:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 8)
private noncomputable def fr45:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fr46:FQ.R:=.le (.sub (.v 16) (.v 17)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr47:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr48:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr49:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr51:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr52:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr53:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr54:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr55:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr56:FQ.R:=.le (.v 14) (.v 15)
private noncomputable def fr57:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr58:FQ.R:=.le (.mul 3 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr59:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr60:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr61:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 11)
private noncomputable def fr62:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr63:FQ.R:=.le (.v 17) (.v 14)
private noncomputable def fr64:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def fr65:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr66:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 11)
private noncomputable def fr67:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr68:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def fr69:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr70:FQ.R:=.le (.v 17) (.mul 2 (.v 14))
private noncomputable def fr71:FQ.R:=.le (.mul 2 (.v 14)) (.v 11)
private noncomputable def fr72:FQ.R:=.le (.mul 1 (.v 14)) (.v 13)
private noncomputable def fr73:FQ.R:=.le (.v 16) (.mul 2 (.v 14))
private noncomputable def fr74:FQ.R:=.le (.mul 6 (.v 14)) (.v 13)
private noncomputable def fr75:FQ.R:=.eq (.v 15) (.v 14)
private noncomputable def fr76:FQ.R:=.le (.v 16) (.mul 3 (.v 14))
private noncomputable def fr77:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr78:FQ.R:=.le (.mul 3 (.v 14)) (.v 12)
private noncomputable def fr79:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr80:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr81:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 17))) (.v 13)
private noncomputable def fr82:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr83:FQ.R:=.le (.mul 2 (.v 14)) (.v 15)
private noncomputable def fr84:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr85:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 16)) (.v 4))
private noncomputable def fr86:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr87:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr88:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr89:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 14))
private noncomputable def fr90:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 14))
private noncomputable def fr91:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 14))
private noncomputable def fr92:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 14))
private noncomputable def fr93:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 14))
private noncomputable def fr94:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr95:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr96:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr97:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 14))
private noncomputable def fr98:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr99:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr100:FQ.R:=.le (.mul 8 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr101:FQ.R:=.eq (.v 15) (.mul 2 (.v 14))
private noncomputable def fr102:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr103:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 14))
private noncomputable def fr104:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 14))
private noncomputable def fr105:FQ.R:=.le (.mul 11 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr106:FQ.R:=.eq (.v 15) (.mul 3 (.v 14))
private noncomputable def fr107:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr108:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 14))
private noncomputable def fr109:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 14))
private noncomputable def fr110:FQ.R:=.le (.mul 17 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr111:FQ.R:=.le (.mul 4 (.v 14)) (.v 8)
private noncomputable def fr112:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 218330517 (.sub (.v 0) (.v 1))) (.mul 174215740 (.v 1))) (.mul (-249520342) (.v 2))) (.mul 70963007 (.v 3))) (.mul 104459708 (.sub (.v 4) (.v 5)))) (.mul (-127306760) (.v 6))) (.mul (-65514790) (.sub (.v 7) (.v 5)))) (.mul (-19472449) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 9446750 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 902953 (.v 11))) (.mul 4204734 (.v 12))) (.mul 2806299 (.v 13))) (.k 0)
private noncomputable def fr113:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr114:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr115:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr116:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr117:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 218330517 (.sub (.v 0) (.v 1))) (.mul 174215740 (.v 1))) (.mul (-249520342) (.v 2))) (.mul 70963007 (.v 3))) (.mul 104459708 (.sub (.v 4) (.v 5)))) (.mul (-127306760) (.v 6))) (.mul (-65514790) (.sub (.v 7) (.v 5)))) (.mul (-19472449) (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 9446750 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 902953 (.v 11))) (.mul 4204734 (.v 12))) (.mul 2806299 (.v 13))) (.k 0)
private noncomputable def fr118:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr120:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr121:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr122:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 218330517 (.sub (.v 0) (.v 1))) (.mul 174215740 (.v 1))) (.mul (-249520342) (.v 2))) (.mul 70963007 (.v 3))) (.mul 104459708 (.sub (.v 4) (.v 5)))) (.mul (-127306760) (.v 6))) (.mul (-65514790) (.sub (.v 7) (.v 5)))) (.mul (-19472449) (.sub (.add (.sub (.v 16) (.v 17)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 9446750 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-32424612) (.v 15))) (.mul 20 (.v 10))) (.mul 902953 (.v 11))) (.mul 4204734 (.v 12))) (.mul 2806299 (.v 13))) (.k 0)
private noncomputable def fr123:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr124:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr125:FQ.R:=.le (.sub (.v 18) (.v 14)) (.v 11)
private noncomputable def fr126:FQ.R:=.le (.sub (.v 18) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr127:FQ.R:=.le (.v 18) (.v 14)
private noncomputable def fr128:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr129:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr130:FQ.R:=.le (.v 18) (.mul 2 (.v 14))
private noncomputable def fr131:FQ.R:=.le (.v 14) (.v 12)
private noncomputable def fr132:FQ.R:=.le (.v 18) (.mul 3 (.v 14))
private noncomputable def fr133:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr134:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 18))) (.v 13)
private noncomputable def fr135:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr136:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 298262753 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 102202596 (.v 3))) (.mul 105479308 (.sub (.v 4) (.v 5)))) (.mul (-135875186) (.v 6))) (.mul (-68636716) (.sub (.v 7) (.v 5)))) (.mul 9991474 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 10511091 (.v 10))) (.mul 1579502 (.v 11))) (.mul 3481622 (.v 12))) (.mul 5351479 (.v 13))) (.k 0)
private noncomputable def fr137:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr138:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr139:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def fr140:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 15))
private noncomputable def fr141:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr142:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr143:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 298262753 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 102202596 (.v 3))) (.mul 105479308 (.sub (.v 4) (.v 5)))) (.mul (-135875186) (.v 6))) (.mul (-68636716) (.sub (.v 7) (.v 5)))) (.mul 9991474 (.v 8))) (.mul 83547741 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-48871723) (.v 15))) (.mul 10511091 (.v 10))) (.mul 1579502 (.v 11))) (.mul 3481622 (.v 12))) (.mul 5351479 (.v 13))) (.k 0)
private noncomputable def fr144:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fr145:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr146:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def fr147:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr148:FQ.R:=.le (.add (.mul 2 (.v 5)) (.v 6)) (.add (.v 3) (.v 1))
private noncomputable def fr149:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 32))
private noncomputable def fr150:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr151:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr152:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr153:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr154:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr155:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr156:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr157:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr158:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr159:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr160:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr161:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr162:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr163:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr164:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr165:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr166:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr167:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr168:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr169:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr170:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr171:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr172:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr173:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr174:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def fr175:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr176:FQ.R:=.eq (.v 6) (.v 5)
private noncomputable def fr177:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr178:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr179:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr180:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 63))
private noncomputable def fr181:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr182:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 64))
private noncomputable def fr183:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr184:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 318909531 (.sub (.v 0) (.v 1))) (.mul 204880126 (.v 1))) (.mul (-321993049) (.v 2))) (.mul 82544294 (.v 3))) (.mul 125419409 (.sub (.v 4) (.v 5)))) (.mul (-153391497) (.v 6))) (.mul (-76910391) (.sub (.v 7) (.v 5)))) (.mul (-24254499) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 10101325 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 1255291 (.v 11))) (.mul 4726359 (.v 12))) (.mul 3293293 (.v 13))) (.k 0)
private noncomputable def fr185:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fr186:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr187:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 318909531 (.sub (.v 0) (.v 1))) (.mul 204880126 (.v 1))) (.mul (-321993049) (.v 2))) (.mul 82544294 (.v 3))) (.mul 125419409 (.sub (.v 4) (.v 5)))) (.mul (-153391497) (.v 6))) (.mul (-76910391) (.sub (.v 7) (.v 5)))) (.mul (-24254499) (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 10101325 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 1255291 (.v 11))) (.mul 4726359 (.v 12))) (.mul 3293293 (.v 13))) (.k 0)
private noncomputable def fr188:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr189:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr190:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 318909531 (.sub (.v 0) (.v 1))) (.mul 204880126 (.v 1))) (.mul (-321993049) (.v 2))) (.mul 82544294 (.v 3))) (.mul 125419409 (.sub (.v 4) (.v 5)))) (.mul (-153391497) (.v 6))) (.mul (-76910391) (.sub (.v 7) (.v 5)))) (.mul (-24254499) (.sub (.add (.sub (.v 16) (.v 17)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 10101325 (.v 8))) (.mul 5000000000 (.v 9))) (.mul (-38959972) (.v 15))) (.mul 20 (.v 10))) (.mul 1255291 (.v 11))) (.mul 4726359 (.v 12))) (.mul 3293293 (.v 13))) (.k 0)
private noncomputable def fr191:FQ.R:=.le (.mul 3 (.v 4)) (.sub (.add (.mul 2 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 1)))
private noncomputable def fr192:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr193:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 0))
private noncomputable def fr194:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr195:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr196:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 1))
private noncomputable def fr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def fr198:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr199:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr200:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr201:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def fr202:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr203:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 2))
private noncomputable def fr204:FQ.R:=.eq (.v 4) (.mul 3 (.v 3))
private noncomputable def fr205:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr206:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 64))
private noncomputable def fr207:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 1))
private noncomputable def fr208:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 16)
private noncomputable def fr209:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 16) (.v 17))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr154,fr155,fr156],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr135,fr173,fr191,fr164,fr192,fr193],[4,2,1,3,3,2]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr144,fr145,fr146,fr147,fr148,fr149,fr150,fr151],[(-10),10,12,1,6,10,(-6),2]⟩,⟨[fr144,fr145,fr146,fr196,fr197,fr198,fr150,fr151],[(-7),10,12,(-6),1,10,(-6),2]⟩,⟨[fr201,fr145,fr202,fr203,fr204,fr164,fr205,fr206],[(-12),5,3,1,(-4),3,3,6]⟩]
private theorem frk2:FQ.allOk 7 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr171,fr172,fr173,fr174,fr175,fr176,fr177,fr178,fr179],[(-2),1,3,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem frk3:FQ.allOk 8 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[2,154563826,3314357,115227624,10000000000,301802924,18872118,24677052,189889657,1118,22724902,3865596,7731192,10568128,230455168]⟩,⟨[fr0,fr1,fr2,fr4,fr15,fr6,fr7,fr16,fr8,fr9,fr10,fr11,fr12,fr13,fr17],[2,269791450,60928169,9978060026,21939974,18872118,24677052,115227624,17048221,345683990,(-207730346),3865596,7731192,10568128,115227704]⟩,⟨[fr136,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr11,fr12,fr13,fr14,fr137],[2,274687152,101,102202596,10000000000,317770714,19982948,21022182,195727949,15230566,3159004,6963244,10702958,60791756,19840270]⟩,⟨[fr136,fr1,fr2,fr3,fr4,fr6,fr7,fr16,fr8,fr9,fr10,fr11,fr12,fr13,fr138],[6,756363733,158885660,374305511,30000000000,59948844,63066546,317770714,110527776,228066966,135395446,9477012,20889732,32108874,325947627]⟩,⟨[fr136,fr1,fr2,fr3,fr4,fr6,fr7,fr16,fr8,fr9,fr10,fr11,fr12,fr13,fr17],[3,541155680,79442830,24178942,15000000000,29974422,31533273,158885357,55263888,439981110,(-258249904),4738506,10444866,16054437,325947627]⟩]
private theorem frk4:FQ.allOk 14 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr18,fr1,fr3,fr4,fr19,fr20,fr16,fr8,fr9,fr21,fr10,fr11,fr12,fr22,fr23],[7,20317269,803788080,140481995,35000000000,18149021,66052413,548829877,127384172,788447980,267866167,(-178226054),13529586,27059172,86369682,36988448]⟩,⟨[fr0,fr18,fr1,fr24,fr25,fr2,fr4,fr15,fr6,fr7,fr26,fr27,fr8,fr9,fr28,fr29],[4,1800445,539582900,230455248,160,121856178,19956120052,43879948,37744236,49354104,7731192,15462384,34096442,691367980,(-103865173),21136256]⟩,⟨[fr0,fr18,fr1,fr3,fr4,fr19,fr6,fr26,fr27,fr16,fr8,fr9,fr21,fr28,fr22,fr23],[14,126556531,1607576160,280963990,70000000000,36298042,132104826,27059172,54118344,1097659754,254768344,1576895960,535732334,(-89113027),172739364,73976896]⟩,⟨[fr0,fr18,fr1,fr24,fr2,fr3,fr4,fr6,fr7,fr26,fr27,fr16,fr8,fr9,fr30,fr31],[12,39010654,1530988804,428086536,321689066,87759896,60000000000,113232708,148062312,23193576,46387152,175519312,233929170,1810824252,267715571,63408768]⟩,⟨[fr0,fr18,fr1,fr32,fr3,fr4,fr6,fr7,fr26,fr16,fr8,fr33,fr21,fr34,fr35,fr36],[8,46009663,913429514,921825144,165736286,40000000000,75488472,98708208,15462384,616863276,155952780,885527102,321689066,176941839,30924768,42272512]⟩,⟨[fr0,fr18,fr1,fr32,fr3,fr4,fr19,fr6,fr26,fr27,fr16,fr9,fr33,fr21,fr22,fr23],[1,2674536,123925738,7263126,10969987,5000000000,38988195,9436059,1932798,3865596,96602007,68976822,70955212,10969987,12338526,5284064]⟩,⟨[fr0,fr18,fr37,fr1,fr32,fr3,fr4,fr38,fr6,fr7,fr26,fr27,fr16,fr21,fr39,fr40],[12,24552078,651597932,927380720,731139784,691367980,60000000000,467858340,113232708,148062312,23193576,46387152,1810822016,1159226320,260486283,63408768]⟩,⟨[fr136,fr139,fr1,fr25,fr2,fr3,fr4,fr6,fr16,fr8,fr9,fr33,fr11,fr12,fr22,fr23],[3,(-31533273),541155680,67697723,11745107,24178942,15000000000,29974422,158885357,55263888,181731206,258249904,4738506,10444866,31533273,16054437]⟩,⟨[fr136,fr139,fr1,fr24,fr25,fr119,fr4,fr15,fr6,fr7,fr26,fr27,fr8,fr9,fr28,fr29],[1,(-953466),188444874,61021433,30510767,41295951,4987910529,12089471,9991474,10511091,1579502,3481622,6331825,170839312,(-25550649),5351479]⟩,⟨[fr136,fr139,fr1,fr24,fr2,fr3,fr4,fr6,fr26,fr27,fr16,fr8,fr9,fr33,fr22,fr23],[3,(-5905035),541155680,67697723,79442830,24178942,15000000000,29974422,4738506,10444866,91187634,55263888,181731206,258249904,31533273,16054437]⟩,⟨[fr136,fr139,fr1,fr24,fr25,fr119,fr3,fr4,fr6,fr7,fr26,fr27,fr8,fr9,fr30,fr31],[3,(-7170092),541155680,158885357,79442830,87619440,24178942,15000000000,29974422,31533273,4738506,10444866,55263888,439981110,64562476,16054437]⟩,⟨[fr136,fr139,fr1,fr32,fr3,fr4,fr6,fr7,fr26,fr16,fr8,fr33,fr21,fr34,fr35,fr36],[1,(-6000421),167144755,38011161,21300119,5000000000,9991474,10511091,1579502,79442729,18421296,106938955,39721415,21764503,3481622,5351479]⟩,⟨[fr136,fr139,fr1,fr32,fr3,fr4,fr15,fr6,fr7,fr26,fr27,fr16,fr21,fr39,fr40,fr140],[6,(-277452254),788990620,228066966,341678624,29889472224,110527776,59948844,63066546,9477012,20889732,1125467746,1101017772,260680987,32108874,538283596]⟩,⟨[fr136,fr139,fr1,fr32,fr3,fr4,fr38,fr6,fr7,fr26,fr27,fr16,fr33,fr40,fr141,fr79],[1,40651620,141214074,38011161,47230800,5000000000,36842592,9991474,10511091,1579502,3481622,13790633,29146912,5351479,84073392,117513458]⟩,⟨[fr136,fr139,fr1,fr4,fr15,fr38,fr6,fr7,fr26,fr27,fr16,fr33,fr39,fr40,fr141,fr142],[1,17036220,188444874,4987910529,12089471,12663650,9991474,10511091,1579502,3481622,61021433,170839312,11807700,5351479,36842592,38011161]⟩]
private theorem frk5:FQ.allOk 15 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr41,fr18,fr37,fr1,fr3,fr4,fr5,fr38,fr44,fr7,fr26,fr27,fr51,fr52,fr45,fr53,fr31],[12,21013025,25470440,927380720,691367980,60000000000,1785353812,2253212152,113232708,148062312,23193576,46387152,25468204,494471628,664754692,34088471,63408768]⟩,⟨[fr41,fr18,fr37,fr1,fr24,fr4,fr38,fr44,fr7,fr26,fr27,fr51,fr57,fr52,fr45,fr58,fr31],[8,26171387,1552900158,733481810,1420691868,40000000000,311905560,75488472,98708208,15462384,30924768,247434796,345683990,329647752,327941798,34888351,42272512]⟩,⟨[fr41,fr18,fr1,fr24,fr2,fr3,fr4,fr19,fr44,fr7,fr59,fr60,fr77,fr78,fr74,fr75,fr79],[6,2342016,497778831,268016523,85714074,311595519,30000000000,233929170,56616354,74031156,34088471,259969916,11596788,23193576,31704384,247235814,351383823]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr3,fr4,fr15,fr44,fr7,fr59,fr60,fr77,fr78,fr74,fr75,fr80],[12,4684032,1013548827,32192376,639286488,605199873,59766070830,233929170,113232708,148062312,68176942,1159226320,23193576,46387152,63408768,494471628,17991165]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr3,fr4,fr38,fr44,fr7,fr27,fr87,fr94,fr75,fr23,fr95,fr11],[52,111589510,6071913268,2053253792,1706994824,942664432,260000000000,2027386140,490675068,641603352,201010992,3501673884,531623312,4269203636,274771328,(-878915033),100505496]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr3,fr4,fr38,fr44,fr7,fr26,fr27,fr87,fr94,fr75,fr31,fr100],[52,120286112,6071913268,2053253792,1706994824,942664432,260000000000,2027386140,490675068,641603352,100505496,201010992,3501673884,531623312,4269203636,274771328,878915033]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr3,fr4,fr38,fr7,fr26,fr27,fr87,fr94,fr101,fr102,fr36,fr105],[52,77587955,6071913268,2053253792,1706994824,942664432,260000000000,2027386140,641603352,100505496,201010992,3501673884,531623312,4269203636,(-490675068),274771328,878915033]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr3,fr4,fr38,fr44,fr7,fr26,fr27,fr87,fr94,fr106,fr36,fr110],[52,591199449,6071913268,2053253792,1706994824,942664432,260000000000,2027386140,490675068,641603352,100505496,201010992,3501673884,531623312,4269203636,274771328,878915033]⟩,⟨[fr112,fr1,fr113,fr2,fr114,fr3,fr4,fr115,fr6,fr7,fr9,fr10,fr11,fr12,fr13,fr116],[5,214539110,24020986,12792002,6757127,6034775,24805275510,100,47233750,100,623741798,(-315716877),4514765,21023670,14031495,97362245]⟩,⟨[fr143,fr139,fr1,fr3,fr4,fr15,fr6,fr44,fr7,fr27,fr51,fr57,fr52,fr45,fr11,fr31,fr79],[1,(-49),137343576,33565880,4981578704,18421296,4351479,5639995,10511091,3481622,9920135,17535418,43231728,44712162,1579502,5351479,201038380]⟩,⟨[fr143,fr139,fr37,fr1,fr24,fr3,fr4,fr38,fr44,fr7,fr27,fr51,fr54,fr11,fr31,fr152,fr75],[3,281366941,439981110,394495310,327821344,170839312,15000000000,110527776,29974422,31533273,10444866,124384753,8767709,4738506,16054437,281367088,116640747]⟩,⟨[fr143,fr139,fr37,fr1,fr24,fr4,fr38,fr44,fr7,fr26,fr27,fr124,fr57,fr52,fr45,fr58,fr31],[2,(-20759841),596122274,322524646,539581822,10000000000,73685184,19982948,21022182,3159004,6963244,124218216,54365102,77760498,50289788,23918747,10702958]⟩,⟨[fr143,fr139,fr1,fr2,fr3,fr4,fr15,fr44,fr7,fr51,fr153,fr60,fr77,fr78,fr74,fr75,fr79],[3,(-75),394495310,169207322,170839312,14944736112,55263888,29974422,31533273,12224987,35070836,112159766,4738506,10444866,16054437,116640747,326189354]⟩,⟨[fr143,fr139,fr1,fr24,fr3,fr4,fr5,fr38,fr44,fr7,fr59,fr60,fr77,fr78,fr74,fr75,fr157],[3,(-75),412030728,29760405,153303894,15000000000,173676186,284203962,29974422,31533273,17535418,124384753,4738506,10444866,16054437,116640747,156982335]⟩,⟨[fr143,fr139,fr37,fr1,fr24,fr3,fr4,fr38,fr44,fr7,fr26,fr51,fr75,fr23,fr93,fr12,fr161],[3,195192220,439981110,394495310,327821344,170839312,15000000000,110527776,29974422,31533273,4738506,124384753,116640747,16054437,8767709,10444866,281367088]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr4,fr5,fr38,fr44,fr7,fr27,fr87,fr94,fr75,fr23,fr95,fr11],[3,(-24413341),565334622,183064299,22985615,15000000000,242394502,352922278,29974422,31533273,10444866,177526136,66998360,384634187,16054437,(-76651947),4738506]⟩,⟨[fr143,fr139,fr1,fr4,fr15,fr44,fr7,fr26,fr27,fr51,fr87,fr94,fr75,fr31,fr97,fr79,fr170],[4,137366396,753779496,19926314816,73685184,39965896,42044364,6318008,13926488,244085732,64993253,123672799,650212192,21405916,(-102202596),1157396084,206049914]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr4,fr5,fr38,fr44,fr7,fr26,fr27,fr87,fr94,fr75,fr31,fr100],[3,(-76652107),565334622,183064299,22985615,15000000000,242394502,352922278,29974422,31533273,4738506,10444866,177526136,66998360,384634187,16054437,76651947]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr3,fr4,fr38,fr7,fr26,fr27,fr87,fr94,fr101,fr102,fr36,fr105],[13,(-29653284),2207388860,550884127,422797001,242394502,65000000000,478953696,136644183,20533526,45261086,850078090,128729892,1020362805,(-129889162),69569227,210961186]⟩,⟨[fr184,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr33,fr11,fr12,fr13,fr116,fr14,fr79],[1,110945848,3083567,3083557,4951491002,10101325,20,10,73826834,76377180,1255291,4726359,3293293,24254499,76481086,9250773]⟩,⟨[fr184,fr1,fr4,fr5,fr185,fr6,fr7,fr8,fr9,fr33,fr11,fr12,fr13,fr116,fr14,fr186,fr133],[2,228058810,9902982004,6167318,3083557,20202650,40,3083679,153820782,165088588,2510582,9452718,6586586,45425441,149878533,3083557,3083475]⟩,⟨[fr184,fr37,fr1,fr3,fr4,fr38,fr6,fr7,fr16,fr9,fr11,fr12,fr13,fr116,fr14,fr138],[1,42,72757258,41272147,4951491002,20,10101325,20,3083619,76910411,1255291,4726359,3293293,24254499,73397467,41272167]⟩,⟨[fr184,fr37,fr1,fr4,fr5,fr6,fr7,fr16,fr8,fr9,fr10,fr11,fr12,fr13,fr116,fr17],[1,82,114029405,4951491002,20,10101325,20,3083639,20,159454685,(-82544294),1255291,4726359,3293293,24254499,9146847]⟩]
private theorem frk6:FQ.allOk 16 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr41,fr18,fr37,fr1,fr24,fr32,fr3,fr4,fr5,fr55,fr6,fr7,fr27,fr56,fr54,fr11,fr31,fr50],[4,3372710,64025072,231845152,218587836,213095496,307737748,20000000000,539583012,231845264,37744236,49354104,15462384,261122416,50003701,7731192,21136256,231845264]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr56,fr59,fr66,fr67,fr68,fr64,fr69],[6,415556460,497778831,613700513,319643244,311595519,30000000000,291710495,525639665,56616354,74031156,855374152,34088471,11596788,23193576,255016216,31704384,289806580]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr3,fr4,fr38,fr6,fr7,fr56,fr59,fr60,fr67,fr73,fr71,fr72,fr69],[12,77896914,995557662,643980036,639286488,623191038,60000000000,467858340,113232708,148062312,543906324,68176942,583420990,46387152,241515513,23193576,63408768,287902665]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr2,fr3,fr4,fr38,fr6,fr7,fr59,fr60,fr66,fr67,fr76,fr74,fr69],[12,17448660,995557662,372026874,503309907,135976581,623191038,60000000000,467858340,113232708,148062312,68176942,719397571,23193576,46387152,82345356,63408768,151926084]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr2,fr3,fr4,fr38,fr6,fr7,fr59,fr60,fr66,fr67,fr83,fr84,fr69],[12,112992024,995557662,460971234,547782087,91504401,623191038,60000000000,467858340,113232708,148062312,68176942,674925391,23193576,46387152,177888720,63408768,196398264]⟩,⟨[fr41,fr18,fr1,fr24,fr3,fr4,fr38,fr6,fr7,fr56,fr85,fr86,fr87,fr88,fr31,fr89,fr11,fr35],[44,894772560,253826340,1969944928,993484648,220000000000,1715480580,415186596,542895144,2459851680,(-2344050456),428421848,364914772,2344050456,232498816,526250649,85043112,170086224]⟩,⟨[fr41,fr18,fr1,fr24,fr3,fr4,fr38,fr6,fr7,fr26,fr56,fr85,fr86,fr87,fr88,fr31,fr90,fr12],[44,453565023,253826340,1969944928,993484648,220000000000,1715480580,415186596,542895144,85043112,2459851680,(-2344050456),428421848,364914772,2344050456,232498816,526250649,170086224]⟩,⟨[fr41,fr18,fr24,fr3,fr4,fr5,fr38,fr6,fr7,fr27,fr56,fr51,fr85,fr87,fr88,fr31,fr54,fr11],[4,3372630,135813044,75892500,20000000000,139917444,295870224,37744236,49354104,15462384,261122288,18749704,(-231845200),80,231845200,21136256,50003677,7731192]⟩,⟨[fr41,fr18,fr37,fr24,fr3,fr4,fr38,fr6,fr7,fr26,fr27,fr56,fr51,fr85,fr87,fr88,fr29,fr91],[4,9046529,139917444,275730488,75892500,20000000000,155952780,37744236,49354104,7731192,15462384,261122288,18749704,(-231845200),80,231845200,21136256,50003677]⟩,⟨[fr41,fr18,fr37,fr24,fr3,fr4,fr38,fr6,fr7,fr56,fr51,fr85,fr87,fr88,fr36,fr92,fr11,fr35],[4,3372684,139917444,275730488,75892500,20000000000,155952780,37744236,49354104,261122288,18749704,(-231845200),80,231845200,21136256,50003677,7731192,15462384]⟩,⟨[fr41,fr18,fr24,fr3,fr4,fr5,fr38,fr6,fr7,fr26,fr56,fr51,fr85,fr87,fr88,fr23,fr93,fr12],[4,3372711,135813044,75892500,20000000000,139917444,295870224,37744236,49354104,7731192,261122288,18749704,(-231845200),80,231845200,21136256,50003677,15462384]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr4,fr15,fr44,fr7,fr26,fr27,fr85,fr87,fr96,fr75,fr31,fr97,fr79],[12,6213409,1618748700,691365744,103871288,59766070830,233929170,113232708,148062312,23193576,46387152,1606245600,467858340,535415200,1565302028,63408768,(-311595519),2481353172]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr4,fr15,fr44,fr7,fr26,fr27,fr85,fr87,fr75,fr31,fr97,fr98,fr99],[12,6213409,1618748700,155950544,639286488,59766070830,233929170,113232708,148062312,23193576,46387152,535415200,1538688740,1565302028,63408768,(-311595519),(-1266553228),535415200]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr3,fr4,fr38,fr7,fr26,fr27,fr85,fr87,fr88,fr101,fr102,fr36,fr103],[28,117606771,979422108,942021792,428421848,671164944,140000000000,1091669460,345478728,54118344,108236688,(-1063246624),699587780,1063246624,(-972726116),(-264209652),147953792,140149573]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr3,fr4,fr38,fr7,fr27,fr85,fr87,fr88,fr101,fr102,fr36,fr104,fr11],[28,31575542,979422108,942021792,428421848,671164944,140000000000,1091669460,345478728,108236688,(-1063246624),699587780,1063246624,(-972726116),(-264209652),147953792,140149573,54118344]⟩,⟨[fr41,fr18,fr37,fr1,fr24,fr3,fr4,fr38,fr7,fr26,fr27,fr85,fr87,fr88,fr106,fr107,fr36,fr108],[2,10420285,53552731,16405991,128490392,40289963,10000000000,77976390,24677052,3865596,7731192,(-106547748),11718605,106547748,(-124392852),6290706,10568128,21486269]⟩,⟨[fr41,fr18,fr24,fr3,fr4,fr15,fr7,fr51,fr85,fr96,fr88,fr106,fr107,fr36,fr109,fr11,fr35,fr79],[36,9554472,1222317076,683032020,179298212490,701787510,444186936,168748136,(-2086605360),560,2086607040,(-2576565368),113232708,190226304,450032973,69580728,139161456,2662835376]⟩,⟨[fr41,fr18,fr1,fr32,fr4,fr15,fr44,fr7,fr85,fr87,fr88,fr106,fr36,fr109,fr11,fr35,fr99,fr80],[20,5308040,2292247410,862643935,99610118050,389881950,188721180,246770520,359890936,1898896570,202833545,1543901252,105681280,(-319650466),38655960,77311920,562724481,196517253]⟩,⟨[fr41,fr18,fr1,fr24,fr32,fr3,fr4,fr38,fr44,fr7,fr26,fr27,fr85,fr87,fr96,fr88,fr111,fr36],[42,443399516,2310030600,1413032688,922931918,1006747416,210000000000,1637504190,58421888,518218092,81177516,162355032,(-753972498),1469830389,140149573,1174421217,337892590,221930688]⟩,⟨[fr117,fr18,fr1,fr113,fr2,fr114,fr3,fr4,fr115,fr6,fr9,fr10,fr11,fr12,fr22,fr23,fr118],[5,100,214539110,24020986,12792002,6757127,6034775,24805275510,100,47233750,623741798,(-315716877),4514765,21023670,100,14031495,97362245]⟩,⟨[fr117,fr18,fr1,fr113,fr25,fr119,fr4,fr15,fr120,fr6,fr7,fr26,fr27,fr9,fr121,fr28,fr29,fr118],[4,37735,176459108,93741008,80,36684148,19844220368,40,4827820,37787000,80,3611812,16818936,545911188,4827820,(-70963007),11225196,73061976]⟩,⟨[fr117,fr18,fr1,fr42,fr32,fr2,fr3,fr4,fr19,fr6,fr26,fr27,fr9,fr28,fr22,fr23,fr118],[2,10394401,85815604,21021302,7507088,2413950,2413950,9922110204,40,18893500,1805906,8409468,244692442,(-29019203),40,5612598,38944898]⟩,⟨[fr117,fr18,fr1,fr42,fr32,fr2,fr3,fr4,fr19,fr6,fr7,fr26,fr27,fr9,fr30,fr31,fr118],[2,5737976,85815604,21021302,7507088,2413950,2413950,9922110204,40,18893500,40,1805906,8409468,244692442,29019203,5612598,38944898]⟩,⟨[fr117,fr18,fr1,fr32,fr3,fr4,fr19,fr6,fr7,fr26,fr16,fr33,fr21,fr34,fr35,fr36,fr118],[2,11316825,63587327,252199530,24642227,9922110204,40,18893500,40,1805906,2413950,199028913,24642227,32757395,8409468,5612598,38944898]⟩,⟨[fr117,fr18,fr1,fr32,fr3,fr4,fr19,fr6,fr26,fr27,fr16,fr33,fr21,fr34,fr22,fr23,fr118],[2,14132593,63587327,252199530,24642227,9922110204,40,18893500,1805906,8409468,2413950,199028913,24642227,32757395,40,5612598,38944898]⟩,⟨[fr117,fr18,fr1,fr32,fr3,fr4,fr6,fr7,fr26,fr27,fr16,fr8,fr33,fr21,fr39,fr40,fr118],[2,1989174,63587317,252199570,24642237,9922110204,18893500,40,1805906,8409468,2413930,20,199028883,24642257,27144802,5612598,38944898]⟩,⟨[fr143,fr139,fr1,fr24,fr48,fr3,fr4,fr5,fr38,fr7,fr27,fr51,fr54,fr11,fr31,fr50,fr152,fr102],[12,616767586,1500220742,95684422,233281494,761117746,60000000000,1293361452,1735472556,126133092,41779464,108736522,73951085,18954024,64217748,233281494,736665862,(-119897688)]⟩,⟨[fr143,fr139,fr37,fr1,fr24,fr48,fr3,fr4,fr38,fr7,fr27,fr51,fr54,fr11,fr31,fr50,fr152,fr107],[36,1870285706,3760186668,4480679278,4187120570,759793326,2303336186,180000000000,1326333312,378399276,125338392,226294826,231844729,56862072,192653244,759793326,2110082846,119897688]⟩,⟨[fr143,fr139,fr37,fr1,fr24,fr48,fr3,fr4,fr38,fr7,fr27,fr51,fr54,fr11,fr31,fr50,fr152,fr111],[4,52386594,391154588,493412598,469676274,97743446,260366898,20000000000,147370368,42044364,13926488,2940594,27980853,6318008,21405916,97743446,212250374,39965896]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr56,fr59,fr66,fr67,fr68,fr64,fr69],[3,(-200772849),412030728,311127493,156982335,153303894,15000000000,141078604,251606380,29974422,31533273,416119007,17535418,4738506,10444866,125500172,16054437,140683544]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr3,fr4,fr38,fr6,fr7,fr56,fr59,fr60,fr67,fr73,fr71,fr72,fr69],[3,(-19204764),412030728,170048889,156982335,153303894,15000000000,110527776,29974422,31533273,133961799,17535418,141078604,10444866,59699376,4738506,16054437,70144242]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr2,fr3,fr4,fr38,fr6,fr7,fr59,fr60,fr66,fr67,fr76,fr74,fr69],[12,(-25148493),1648122912,412271958,493967541,133961799,613215576,60000000000,442111104,119897688,126133092,70141672,698276215,18954024,41779464,85881681,64217748,146615169]⟩]
private theorem frk7:FQ.allOk 17 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr143,fr139,fr1,fr24,fr32,fr2,fr3,fr4,fr38,fr6,fr7,fr59,fr60,fr66,fr67,fr83,fr84,fr69],[3,(-27370518),412030728,124344897,134130339,22851996,153303894,15000000000,110527776,29974422,31533273,17535418,163930600,4738506,10444866,42553815,16054437,47292246]⟩,⟨[fr143,fr139,fr1,fr24,fr3,fr4,fr38,fr6,fr7,fr56,fr85,fr86,fr87,fr88,fr31,fr89,fr11,fr35],[11,(-222119381),669891235,528269505,251798589,55000000000,405268512,109906214,115622001,613614837,(-575601895),108832331,81465206,575601895,58866269,132643103,17374522,38297842]⟩,⟨[fr143,fr139,fr1,fr24,fr3,fr4,fr38,fr6,fr7,fr26,fr56,fr85,fr86,fr87,fr88,fr31,fr90,fr12],[11,(-110399598),669891235,528269505,251798589,55000000000,405268512,109906214,115622001,17374522,613614837,(-575601895),108832331,81465206,575601895,58866269,132643103,38297842]⟩,⟨[fr143,fr139,fr113,fr24,fr3,fr4,fr15,fr6,fr7,fr27,fr56,fr51,fr85,fr86,fr88,fr31,fr54,fr11],[1,(-49),154912726,94111848,38253230,4981578704,18421296,9991474,10511091,3481622,101319921,22768377,(-75095822),94112022,75095822,5351479,31123877,1579502]⟩,⟨[fr143,fr139,fr37,fr1,fr24,fr3,fr4,fr38,fr6,fr7,fr26,fr27,fr56,fr51,fr85,fr88,fr29,fr91],[5,(-10867557),170567674,282336066,358790848,97154128,25000000000,184212960,49957370,52555455,7897510,17408110,318375561,19729863,(-281367088),281367088,26757395,61507363]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr4,fr15,fr55,fr6,fr7,fr56,fr85,fr88,fr36,fr92,fr11,fr35,fr158],[8,(-363824944),115517196,513498764,174533424,39890620582,109379418,25327300,79931792,84088728,1051722612,(-721348198),696020898,42811832,143605257,12636016,27852976,451934762]⟩,⟨[fr143,fr139,fr1,fr3,fr4,fr38,fr6,fr7,fr56,fr51,fr85,fr88,fr36,fr92,fr11,fr35,fr159,fr79],[4,149439972,376447392,153012572,20000000000,147370368,39965896,42044364,28832640,91073160,(-112159766),112159766,21405916,30383573,6318008,13926488,188223174,362321948]⟩,⟨[fr143,fr139,fr37,fr1,fr4,fr5,fr38,fr44,fr7,fr51,fr85,fr75,fr36,fr92,fr11,fr35,fr159,fr99],[1,302532331,436011650,188444874,5000000000,52327344,89169936,9991474,10511091,326193771,170839312,380558873,5351479,(-25550649),1579502,3481622,378521216,170839312]⟩,⟨[fr143,fr139,fr1,fr24,fr3,fr4,fr15,fr6,fr7,fr26,fr56,fr51,fr85,fr88,fr23,fr93,fr12,fr79],[5,(-2941236),282336066,188223174,97154128,24907893520,92106480,49957370,52555455,7897510,318375561,19729863,(-281367088),281367088,26757395,61507363,17408110,354780634]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr4,fr15,fr6,fr7,fr26,fr56,fr85,fr88,fr23,fr93,fr12,fr160,fr99],[6,(-251875927),80306072,391455898,143563718,29889472224,110527776,59948844,63066546,9477012,807787434,(-550508886),525181586,32108874,109286899,20889732,354780634,(-25327300)]⟩,⟨[fr143,fr139,fr1,fr24,fr48,fr32,fr4,fr15,fr44,fr7,fr26,fr27,fr94,fr96,fr75,fr31,fr97,fr162],[15,(-6376741736),2826673110,6230455605,5315134110,7553275837,74723680560,276319440,149872110,157666365,23692530,52224330,512517936,1771711370,(-4453570001),80272185,(-383259735),9565111404]⟩,⟨[fr143,fr139,fr1,fr4,fr15,fr44,fr7,fr26,fr27,fr51,fr85,fr87,fr96,fr75,fr31,fr97,fr79,fr14],[3,(-160),565334622,14944736112,55263888,29974422,31533273,4738506,10444866,183064299,401990160,110527776,133996720,384634187,16054437,(-76651947),620915718,206049914]⟩,⟨[fr143,fr139,fr1,fr4,fr15,fr44,fr7,fr26,fr27,fr85,fr96,fr75,fr31,fr97,fr79,fr163,fr17,fr164],[3,73685024,565334622,14944736112,55263888,29974422,31533273,4738506,10444866,512517936,170839312,458319371,16054437,(-76651947),1246091121,110527776,124384753,183064299]⟩,⟨[fr143,fr139,fr1,fr4,fr15,fr44,fr7,fr26,fr27,fr51,fr85,fr87,fr94,fr75,fr31,fr97,fr99,fr170],[20,686831980,3768897480,99631574080,368425920,199829480,210221820,31590040,69632440,63032576,1157396084,2061060391,39665953,3251060960,107029580,(-511012980),1157396084,1030249570]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr3,fr4,fr38,fr7,fr26,fr27,fr85,fr87,fr88,fr101,fr102,fr36,fr103],[7,(-36335668),634065236,257020717,108832331,170129314,35000000000,257898144,73577637,11056514,24371354,(-257459784),170567674,257459784,(-242757825),(-69940318),37460353,34940006]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr3,fr4,fr38,fr7,fr27,fr85,fr87,fr88,fr101,fr102,fr36,fr104,fr11],[7,(-12452176),634065236,257020717,108832331,170129314,35000000000,257898144,73577637,24371354,(-257459784),170567674,257459784,(-242757825),(-69940318),37460353,34940006,11056514]⟩,⟨[fr143,fr139,fr37,fr1,fr24,fr3,fr4,fr38,fr7,fr26,fr27,fr85,fr87,fr88,fr106,fr107,fr36,fr108],[24,(-138258045),652993986,1520943966,1627492728,490015650,120000000000,884222208,252266184,37908048,83558928,(-1255858680),118379178,1255858680,(-1498659592),79931792,128435496,259721589]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr4,fr55,fr7,fr85,fr87,fr96,fr88,fr106,fr107,fr36,fr11,fr35,fr180],[6,(-841972128),517453668,439813782,329195034,30000000000,73685184,63066546,(-82850523),188063031,99147483,306607788,(-309026536),19982948,32108874,9477012,20889732,420985635]⟩,⟨[fr143,fr139,fr1,fr3,fr4,fr15,fr44,fr7,fr51,fr85,fr96,fr88,fr36,fr109,fr11,fr35,fr79,fr181],[28,2703918968,2910325888,1002289468,139484203712,515796288,279761272,294310548,706310656,(-269129342),137597072,681920558,149841412,126686841,44226056,97485416,4187033036,1351961486]⟩,⟨[fr143,fr139,fr1,fr32,fr4,fr15,fr44,fr7,fr85,fr87,fr36,fr109,fr11,fr35,fr98,fr99,fr80,fr182],[12,(-2040842120),2261338488,1648349542,59778944448,221055552,119897688,126133092,(-233281494),1317814548,64217748,(-145684673),18954024,41779464,(-286893708),(-233281494),321846230,1020420202]⟩,⟨[fr143,fr139,fr1,fr3,fr4,fr5,fr38,fr44,fr7,fr51,fr85,fr87,fr88,fr106,fr36,fr11,fr35,fr183],[3,373485051,403869836,145143002,15000000000,241357888,351885664,29974422,31533273,37921297,(-8160892),60767146,8160892,100318963,16054437,4738506,10444866,186742740]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr3,fr4,fr15,fr44,fr7,fr26,fr27,fr87,fr96,fr88,fr106,fr36,fr110],[7,(-12419369),1002052796,220178125,292899171,206971906,34871050928,128949072,69940318,73577637,11056514,24371354,409825342,18348236,55044708,198768799,37460353,47846236]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr3,fr4,fr38,fr44,fr7,fr26,fr27,fr85,fr87,fr96,fr88,fr111,fr36],[21,(-232186157),2321475780,771062151,466257017,510387942,105000000000,773694432,40587575,220732911,33169542,73114062,(-353099280),721343058,69880012,562739316,169233379,112381059]⟩,⟨[fr187,fr139,fr1,fr2,fr3,fr4,fr6,fr8,fr9,fr21,fr11,fr12,fr22,fr23,fr118,fr14,fr79],[1,(-20),85486788,3083567,28542617,4951491002,10101325,10,73826834,25459060,1255291,4726359,20,3293293,24254499,76481086,60168893]⟩,⟨[fr187,fr139,fr1,fr4,fr5,fr120,fr6,fr8,fr9,fr33,fr11,fr12,fr22,fr23,fr118,fr14,fr188,fr133],[2,(-40),228058810,9902982004,6167318,3083557,20202650,3083679,153820782,165088588,2510582,9452718,40,6586586,45425441,149878533,3083557,3083475]⟩,⟨[fr187,fr139,fr37,fr1,fr3,fr4,fr38,fr6,fr16,fr9,fr11,fr12,fr22,fr23,fr118,fr14,fr138],[1,(-20),42,72757258,41272147,4951491002,20,10101325,3083619,76910411,1255291,4726359,20,3293293,24254499,73397467,41272167]⟩,⟨[fr187,fr139,fr37,fr1,fr4,fr5,fr6,fr16,fr8,fr9,fr10,fr11,fr12,fr22,fr23,fr118,fr17],[1,(-20),82,114029405,4951491002,20,10101325,3083639,20,159454685,(-82544294),1255291,4726359,20,3293293,24254499,9146847]⟩,⟨[fr187,fr139,fr1,fr24,fr119,fr4,fr5,fr38,fr189,fr6,fr7,fr26,fr27,fr9,fr28,fr29,fr118],[2,(-96371),228058810,6167154,12126376,9902982004,164,204,20,20202650,40,2510582,9452718,318909370,(-41272147),6586586,48509018]⟩,⟨[fr187,fr139,fr37,fr1,fr4,fr6,fr26,fr27,fr16,fr8,fr9,fr33,fr21,fr28,fr22,fr23,fr118],[4,(-30565471),368,456117620,19805964008,40405300,5021164,18905436,12334636,40,601231312,36587428,40,(-73397427),80,13173172,97017996]⟩,⟨[fr187,fr139,fr37,fr1,fr4,fr6,fr7,fr26,fr27,fr16,fr8,fr9,fr33,fr21,fr30,fr31,fr118],[4,(-24923786),368,456117620,19805964008,40405300,80,5021164,18905436,12334636,40,601231312,36587428,40,73397427,13173172,97017996]⟩,⟨[fr187,fr139,fr37,fr1,fr32,fr4,fr19,fr6,fr7,fr26,fr16,fr33,fr34,fr35,fr36,fr118],[4,(-26637447),408,456117620,601231192,19805964008,80,40405300,80,5021164,12334716,637818740,76910391,18905436,13173172,97017996]⟩,⟨[fr187,fr139,fr37,fr1,fr32,fr4,fr19,fr6,fr26,fr27,fr16,fr33,fr34,fr22,fr23,fr118],[4,(-34078435),408,456117620,601231192,19805964008,80,40405300,5021164,18905436,12334716,637818740,76910391,80,13173172,97017996]⟩]
private theorem frk8:FQ.allOk 17 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr187,fr139,fr1,fr32,fr3,fr4,fr15,fr6,fr7,fr26,fr27,fr16,fr21,fr39,fr40,fr118,fr140],[12,(-654629582),730534120,1803695040,637818740,59417891904,120,121215900,240,15063492,56716308,1312641628,1913457684,510121393,39519516,291053988,1275638704]⟩,⟨[fr187,fr139,fr37,fr1,fr3,fr4,fr15,fr6,fr7,fr26,fr27,fr16,fr40,fr118,fr141,fr79,fr137],[1,30467767,150307920,66170672,47858733,4951490992,10,10101325,20,1255291,4726359,89654258,3293293,24254499,63737239,40903859,15878486]⟩,⟨[fr187,fr139,fr37,fr1,fr32,fr3,fr4,fr15,fr6,fr7,fr26,fr27,fr16,fr39,fr40,fr118,fr138],[4,(-5603410),248,137208210,601231432,318909410,19805963968,40,40405300,80,5021164,18905436,12334556,63737239,13173172,97017996,318909490]⟩,⟨[fr187,fr139,fr37,fr1,fr3,fr4,fr38,fr120,fr6,fr7,fr26,fr27,fr16,fr9,fr33,fr40,fr141,fr188],[2,60935534,211203003,189997209,38061601,9902982004,40,48508998,20202650,40,2510582,9452718,82290520,89412837,115311730,6586586,135079637,48508998]⟩]
private theorem frk9:FQ.allOk 17 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr41,fr18,fr1,fr24,fr42,fr3,fr4,fr5,fr38,fr43,fr44,fr7,fr26,fr27,fr45,fr40,fr46,fr47],[4,9877764,348220636,173312532,117281188,191362264,20000000000,586669724,742622504,25903805,37744236,49354104,7731192,15462384,213095496,21136256,25903805,82411938]⟩,⟨[fr41,fr18,fr1,fr24,fr48,fr3,fr4,fr5,fr38,fr43,fr44,fr7,fr26,fr27,fr45,fr49,fr40,fr46,fr50],[12,29633292,844968782,272701782,247235814,773779918,60000000000,1208472482,1676330822,53940071,113232708,148062312,23193576,46387152,639286488,11885672,63408768,53940071,247235814]⟩,⟨[fr41,fr18,fr1,fr24,fr3,fr4,fr5,fr38,fr43,fr6,fr7,fr27,fr45,fr54,fr11,fr31,fr46,fr47],[12,97882634,927380720,519937596,691367980,60000000000,1290884420,1758742760,108043832,113232708,148062312,46387152,639286488,34088471,23193576,63408768,108043832,303852168]⟩,⟨[fr41,fr18,fr1,fr24,fr48,fr32,fr3,fr4,fr38,fr6,fr7,fr56,fr59,fr60,fr61,fr62,fr63,fr64,fr65],[24,199865535,1991115324,1287960072,1151610660,1278572976,1246382076,120000000000,935716680,226465416,296124624,1087812648,520224104,399101540,46387152,92774304,148741209,126817536,287902665]⟩,⟨[fr41,fr18,fr1,fr24,fr48,fr32,fr3,fr4,fr38,fr6,fr7,fr56,fr59,fr60,fr62,fr70,fr71,fr72,fr65],[24,731599158,1991115324,1287960072,1151610660,1278572976,1246382076,120000000000,935716680,226465416,296124624,1087812648,520224104,399101540,92774304,195128361,46387152,126817536,287902665]⟩,⟨[fr41,fr18,fr1,fr24,fr48,fr32,fr2,fr3,fr4,fr38,fr44,fr7,fr59,fr60,fr61,fr62,fr74,fr75,fr65],[12,213426216,995557662,346497618,278322912,490545279,148741209,623191038,60000000000,467858340,113232708,148062312,160951246,546613591,23193576,46387152,63408768,(-62174196),69580728]⟩,⟨[fr41,fr18,fr1,fr24,fr48,fr32,fr3,fr4,fr38,fr6,fr7,fr26,fr27,fr56,fr59,fr60,fr81,fr82,fr65],[6,82025268,497778831,299144956,265057603,319643244,311595519,30000000000,233929170,56616354,74031156,11596788,23193576,203417976,118633495,134042978,31704384,11422531,63408768]⟩,⟨[fr122,fr18,fr37,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr26,fr27,fr57,fr45,fr49,fr40,fr46,fr47],[4,7009104,106782064,381083212,159925244,19844220408,292244856,292244936,37787000,80,3611812,16818936,16533864,111609964,6041351,11225196,77889796,64849224]⟩,⟨[fr122,fr18,fr37,fr1,fr32,fr3,fr4,fr5,fr38,fr123,fr44,fr7,fr26,fr27,fr57,fr45,fr40,fr46,fr50],[2,10994313,102752155,6041351,123056430,32819356,9922110204,170287832,170287872,22977862,18893500,40,1805906,8409468,49368847,82188243,5612598,15967036,22977862]⟩,⟨[fr122,fr18,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr26,fr27,fr56,fr57,fr45,fr53,fr31,fr46,fr47],[4,96524621,487865276,159925244,19844220408,292244856,292244936,37787000,80,3611812,16818936,213564128,16533864,4827900,17266547,11225196,77889796,171631288]⟩,⟨[fr122,fr18,fr37,fr1,fr24,fr32,fr4,fr38,fr123,fr6,fr7,fr26,fr27,fr57,fr45,fr53,fr31,fr46,fr50],[8,85414557,1200064766,47538010,774641752,407693508,39688440816,160,129698448,75574000,160,7223624,33637872,305380206,305380366,10764089,22450392,26081144,129698448]⟩,⟨[fr122,fr18,fr1,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr27,fr56,fr57,fr45,fr11,fr31,fr46,fr47],[2,24168396,17266547,192132997,10896434,9922110204,215188616,215188656,18893500,40,8409468,72248970,60066573,2413950,1805906,5612598,38944898,68549097]⟩,⟨[fr122,fr18,fr37,fr1,fr24,fr32,fr4,fr38,fr123,fr6,fr7,fr27,fr57,fr45,fr54,fr11,fr31,fr46,fr50],[8,81874092,1200064766,47538010,774641752,407693508,39688440816,160,129698448,75574000,160,33637872,305380206,305380366,10764089,7223624,22450392,26081144,129698448]⟩,⟨[fr122,fr18,fr1,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr26,fr27,fr56,fr57,fr45,fr31,fr46,fr47],[2,22362490,17266547,192132997,10896434,9922110204,215188616,215188656,18893500,40,1805906,8409468,72248970,60066573,2413950,5612598,38944898,68549097]⟩,⟨[fr122,fr18,fr37,fr1,fr32,fr4,fr5,fr38,fr123,fr6,fr7,fr26,fr27,fr124,fr57,fr45,fr31,fr46,fr50],[2,18662617,122501887,17266547,112687466,9922110204,215188616,215188656,32424612,18893500,40,1805906,8409468,21528178,70963007,70963047,5612598,6520286,32424612]⟩,⟨[fr122,fr18,fr1,fr32,fr2,fr3,fr4,fr5,fr19,fr44,fr7,fr59,fr77,fr78,fr74,fr75,fr46,fr79],[2,1278392,17266547,163628282,22436141,70963007,9922110204,68549057,68549097,18893500,40,20022191,1805906,8409468,5612598,45955724,38944898,135099892]⟩,⟨[fr122,fr18,fr37,fr1,fr32,fr3,fr4,fr19,fr123,fr44,fr7,fr59,fr60,fr77,fr78,fr74,fr75,fr99,fr133],[2,1278392,146438853,17266547,254613480,70963007,9922110204,40,38944898,18893500,40,20022191,67549946,1805906,8409468,5612598,45955724,38944898,101325048]⟩,⟨[fr122,fr18,fr37,fr135,fr32,fr3,fr4,fr38,fr123,fr6,fr7,fr56,fr85,fr96,fr88,fr31,fr89,fr11,fr35],[4,191431288,682,197821415,384466766,124760121,19844220408,80,77889796,37787000,80,275601400,(-202649778),73,124760201,11225196,53797154,3611812,16818936]⟩,⟨[fr122,fr18,fr37,fr135,fr32,fr3,fr4,fr38,fr123,fr6,fr7,fr26,fr56,fr85,fr96,fr88,fr31,fr90,fr12],[4,150841258,682,197821415,384466766,124760121,19844220408,80,77889796,37787000,80,3611812,275601400,(-202649778),73,124760201,11225196,53797154,16818936]⟩,⟨[fr122,fr18,fr37,fr135,fr32,fr3,fr4,fr38,fr123,fr6,fr7,fr27,fr56,fr85,fr96,fr88,fr31,fr54,fr11],[4,67018044,682,197821415,384466766,124760121,19844220408,80,77889796,37787000,80,16818936,275601400,(-202649778),73,124760201,11225196,53797154,3611812]⟩,⟨[fr122,fr18,fr37,fr135,fr32,fr3,fr4,fr38,fr123,fr6,fr7,fr26,fr27,fr56,fr85,fr96,fr88,fr29,fr91],[4,43284666,682,197821415,384466766,124760121,19844220408,80,77889796,37787000,80,3611812,16818936,275601400,(-202649778),73,124760201,11225196,53797154]⟩,⟨[fr122,fr18,fr37,fr135,fr32,fr3,fr4,fr38,fr123,fr6,fr7,fr56,fr85,fr96,fr88,fr36,fr92,fr11,fr35],[4,21143456,682,197821415,384466766,124760121,19844220408,80,77889796,37787000,80,275601400,(-202649778),73,124760201,11225196,53797154,3611812,16818936]⟩,⟨[fr122,fr18,fr37,fr135,fr32,fr3,fr4,fr38,fr123,fr6,fr7,fr26,fr56,fr85,fr96,fr88,fr23,fr93,fr12],[4,3003818,682,197821415,384466766,124760121,19844220408,80,77889796,37787000,80,3611812,275601400,(-202649778),73,124760201,11225196,53797154,16818936]⟩,⟨[fr122,fr18,fr37,fr1,fr48,fr32,fr4,fr55,fr123,fr44,fr7,fr27,fr85,fr96,fr75,fr23,fr95,fr11,fr79],[12,7062134,219185808,529377324,40,903880096,59532661224,80,233669388,113361000,240,50456808,1637733564,623801024,1055997376,33675588,(-212889021),10835436,2994244024]⟩,⟨[fr122,fr18,fr37,fr1,fr32,fr4,fr15,fr123,fr44,fr7,fr27,fr85,fr87,fr75,fr23,fr95,fr11,fr98,fr99],[12,7062134,842986832,529377324,1527681120,59532661104,120,233669388,113361000,240,50456808,390131516,1247602048,1055997376,33675588,(-212889021),10835436,(-1996164088),623800904]⟩,⟨[fr122,fr18,fr37,fr1,fr48,fr32,fr4,fr55,fr123,fr44,fr7,fr26,fr27,fr85,fr96,fr75,fr31,fr97,fr79],[12,7062191,219185808,529377324,40,903880096,59532661224,80,233669388,113361000,240,10835436,50456808,1637733564,623801024,1055997376,33675588,(-212889021),2994244024]⟩,⟨[fr122,fr18,fr37,fr1,fr32,fr4,fr15,fr123,fr44,fr7,fr26,fr27,fr85,fr87,fr75,fr31,fr97,fr98,fr99],[12,7062191,842986832,529377324,1527681120,59532661104,120,233669388,113361000,240,10835436,50456808,390131516,1247602048,1055997376,33675588,(-212889021),(-1996164088),623800904]⟩,⟨[fr122,fr18,fr37,fr1,fr32,fr4,fr5,fr38,fr123,fr44,fr7,fr26,fr27,fr87,fr94,fr96,fr75,fr31,fr100],[12,219951212,219185928,529377324,903880216,59532661224,1902420688,1902420928,233669388,113361000,240,10835436,50456808,272955794,272955554,77889796,1055997376,33675588,212889021]⟩,⟨[fr122,fr18,fr37,fr135,fr32,fr3,fr4,fr38,fr123,fr7,fr26,fr27,fr85,fr96,fr88,fr101,fr102,fr36,fr103],[4,82902338,682,197821415,384466766,124760121,19844220408,80,77889796,80,3611812,16818936,(-202649778),73,124760201,(-313388400),(-37787000),11225196,53797154]⟩,⟨[fr122,fr18,fr37,fr135,fr32,fr3,fr4,fr38,fr123,fr7,fr27,fr85,fr96,fr88,fr101,fr102,fr36,fr104,fr11],[4,32716996,682,197821415,384466766,124760121,19844220408,80,77889796,80,16818936,(-202649778),73,124760201,(-313388400),(-37787000),11225196,53797154,3611812]⟩,⟨[fr122,fr18,fr37,fr1,fr32,fr4,fr5,fr38,fr123,fr7,fr26,fr27,fr85,fr87,fr94,fr101,fr102,fr36,fr105],[12,50684251,219185928,529377324,903880216,59532661224,1746641096,1746641336,233669388,240,10835436,50456808,(-233669388),311900692,311900452,1055997376,(-113361000),33675588,212889021]⟩,⟨[fr122,fr18,fr37,fr135,fr32,fr3,fr4,fr38,fr123,fr7,fr26,fr27,fr85,fr96,fr88,fr106,fr107,fr36,fr108],[12,107162442,2046,593464245,1153400298,374280363,59532661224,240,233669388,240,10835436,50456808,(-607949334),219,374280603,(-902378200),37787000,33675588,161391462]⟩]
private theorem frk10:FQ.allOk 18 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr122,fr18,fr37,fr1,fr32,fr4,fr15,fr123,fr44,fr7,fr85,fr96,fr88,fr106,fr36,fr109,fr11,fr35,fr79],[4,2354408,73061976,176458948,301293352,19844220368,40,77889796,37787000,80,545910948,207933608,80,351998912,11225196,(-70962967),3611812,16818936,998081048]⟩,⟨[fr122,fr18,fr37,fr32,fr4,fr15,fr123,fr7,fr85,fr87,fr88,fr106,fr107,fr36,fr109,fr11,fr35,fr99,fr80],[60,35316120,5386695960,6314962290,297663305520,600,1168346940,1200,(-1104261156),2419361820,1323443310,(-640915592),188935000,168377940,81149421,54177180,252284040,1387529094,967745742]⟩,⟨[fr122,fr18,fr37,fr1,fr24,fr32,fr4,fr38,fr123,fr44,fr7,fr26,fr27,fr87,fr94,fr96,fr106,fr36,fr110],[12,158660001,2121606616,529377324,1902420688,903880216,59532661224,240,233669388,113361000,240,10835436,50456808,272955794,272955554,77889796,1055997376,33675588,212889021]⟩,⟨[fr122,fr18,fr37,fr1,fr32,fr3,fr4,fr38,fr123,fr44,fr7,fr26,fr27,fr87,fr94,fr96,fr88,fr111,fr36],[30,261481130,1474261599,120849879,3402664028,926296779,148831653060,600,584173470,84875660,600,27088590,126142020,806957310,18808257,240773932,138148326,198526840,84188970]⟩,⟨[fr143,fr139,fr1,fr24,fr42,fr3,fr4,fr5,fr38,fr43,fr6,fr7,fr26,fr27,fr45,fr40,fr46,fr47],[4,(-46703300),564856296,182146320,116587648,188923200,20000000000,576245340,723615708,14620171,39965896,42044364,6318008,13926488,209309780,21405916,14620171,97743446]⟩,⟨[fr143,fr139,fr1,fr24,fr48,fr3,fr4,fr5,fr38,fr43,fr6,fr7,fr26,fr27,fr45,fr49,fr40,fr46,fr50],[4,(-46703300),493412598,84402874,97743446,260366898,20000000000,388213994,535584362,1470297,39965896,42044364,6318008,13926488,209309780,6574937,21405916,1470297,97743446]⟩,⟨[fr143,fr139,fr1,fr24,fr3,fr4,fr5,fr38,fr43,fr6,fr7,fr26,fr27,fr45,fr53,fr31,fr46,fr47],[12,(-105039064),1577981240,546438960,683357248,60000000000,1262385428,1704496532,102154337,119897688,126133092,18954024,41779464,627929340,35070836,64217748,102154337,293230338]⟩,⟨[fr143,fr139,fr37,fr1,fr24,fr48,fr3,fr4,fr38,fr43,fr6,fr7,fr26,fr27,fr45,fr53,fr31,fr46,fr50],[4,(-18722447),388213994,493412598,472616868,97743446,260366898,20000000000,147370368,1470297,39965896,42044364,6318008,13926488,209309780,27980853,21405916,1470297,97743446]⟩,⟨[fr143,fr139,fr1,fr24,fr3,fr4,fr5,fr38,fr43,fr6,fr7,fr27,fr45,fr54,fr11,fr31,fr46,fr47],[12,(-88922252),1577981240,546438960,683357248,60000000000,1262385428,1704496532,102154337,119897688,126133092,41779464,627929340,35070836,18954024,64217748,102154337,293230338]⟩,⟨[fr143,fr139,fr1,fr24,fr48,fr32,fr3,fr4,fr38,fr6,fr7,fr56,fr59,fr60,fr61,fr62,fr63,fr64,fr65],[3,(-24227064),412030728,170048889,140288484,156982335,153303894,15000000000,110527776,29974422,31533273,133961799,64298246,47552948,4738506,10444866,19888749,16054437,35072121]⟩,⟨[fr143,fr139,fr1,fr24,fr48,fr32,fr3,fr4,fr38,fr6,fr7,fr56,fr59,fr60,fr62,fr70,fr71,fr72,fr65],[3,(-89349006),412030728,170048889,140288484,156982335,153303894,15000000000,110527776,29974422,31533273,133961799,64298246,47552948,10444866,24627255,4738506,16054437,35072121]⟩,⟨[fr143,fr139,fr1,fr24,fr48,fr32,fr2,fr3,fr4,fr38,fr44,fr7,fr59,fr60,fr61,fr62,fr74,fr75,fr65],[3,(-45550191),412030728,90493893,60733488,117204837,39777498,153303894,15000000000,110527776,29974422,31533273,37779914,140367110,4738506,10444866,16054437,(-4826229),15183372]⟩,⟨[fr143,fr139,fr1,fr24,fr48,fr32,fr3,fr4,fr38,fr6,fr7,fr26,fr27,fr56,fr59,fr60,fr81,fr82,fr65],[3,(-52518711),412030728,162146897,132386492,156982335,153303894,15000000000,110527776,29974422,31533273,4738506,10444866,110255823,60347250,59405936,16054437,3950996,32108874]⟩,⟨[fr143,fr139,fr1,fr4,fr15,fr165,fr44,fr7,fr26,fr27,fr51,fr85,fr75,fr31,fr97,fr79,fr163,fr166,fr167],[1,252347424,188444874,4981578704,18421296,170839312,9991474,10511091,1579502,3481622,326193771,170839312,380558873,5351479,(-25550649),89169936,378521216,170839312,436011650]⟩,⟨[fr143,fr139,fr1,fr24,fr32,fr4,fr15,fr123,fr44,fr7,fr26,fr27,fr85,fr96,fr31,fr97,fr79,fr168,fr169],[4,(-512845796),753779496,702405103,598019281,19926314816,73685184,458319371,39965896,42044364,6318008,13926488,683357248,380558873,21405916,(-102202596),959049725,458319371,769268374]⟩,⟨[fr190,fr139,fr1,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr26,fr27,fr56,fr45,fr49,fr40,fr46,fr47],[3,(-101375542),182633530,450923760,159454685,14854473006,328160347,328160407,30303975,60,3765873,14179077,183528112,9250731,7939243,9879879,72763497,150204014]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr5,fr38,fr123,fr44,fr7,fr26,fr27,fr57,fr45,fr40,fr46,fr50],[2,(-14579322),118408999,132341344,150449869,35101847,9902982004,261116194,261116234,28858647,20202650,40,2510582,9452718,60615619,95717506,6586586,19650351,28858647]⟩,⟨[fr190,fr139,fr1,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr26,fr27,fr56,fr45,fr53,fr31,fr46,fr47],[3,(-83556420),182633530,450923760,159454685,14854473006,328160347,328160407,30303975,60,3765873,14179077,183528112,9250731,17819122,9879879,72763497,150204014]⟩,⟨[fr190,fr139,fr37,fr1,fr24,fr32,fr4,fr38,fr123,fr6,fr7,fr26,fr27,fr57,fr45,fr53,fr31,fr46,fr50],[8,(-100281283),1633507638,554365898,1144466864,511393132,39611928016,160,155839888,80810600,160,10042328,37810872,357869342,357869502,13846083,26346344,38196104,155839888]⟩,⟨[fr190,fr139,fr1,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr27,fr56,fr57,fr45,fr11,fr31,fr46,fr47],[1,(-11288309),72757258,114669676,5633903,4951491002,156904441,156904461,10101325,20,4726359,37417208,35638244,3083577,1255291,3293293,24254499,38188590]⟩,⟨[fr190,fr139,fr37,fr1,fr24,fr32,fr4,fr38,fr123,fr6,fr7,fr27,fr57,fr45,fr54,fr11,fr31,fr46,fr50],[8,(-96477528),1633507638,554365898,1144466864,511393132,39611928016,160,155839888,80810600,160,37810872,357869342,357869502,13846083,10042328,26346344,38196104,155839888]⟩,⟨[fr190,fr139,fr1,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr26,fr27,fr56,fr57,fr45,fr31,fr46,fr47],[1,(-10033018),72757258,114669676,5633903,4951491002,156904441,156904461,10101325,20,1255291,4726359,37417208,35638244,3083577,3293293,24254499,38188590]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr4,fr5,fr38,fr123,fr6,fr7,fr26,fr27,fr124,fr57,fr45,fr31,fr46,fr50],[1,(-10804400),71514659,72757258,70847183,4951491002,156904441,156904461,19479986,10101325,20,1255291,4726359,13846083,41272147,41272167,3293293,4774513,19479986]⟩,⟨[fr190,fr139,fr1,fr2,fr3,fr4,fr5,fr19,fr44,fr7,fr153,fr77,fr78,fr74,fr75,fr46,fr79,fr137],[1,(-27),110997801,3083577,3031604,4951491002,150307900,150307920,10101325,20,(-76481086),1255291,4726359,3293293,28858647,24254499,309866633,150359873]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr19,fr44,fr7,fr59,fr77,fr78,fr74,fr75,fr46,fr79,fr157],[3,(-81),114565710,218271774,300719746,123816441,14854473006,60,30303975,60,35638244,3765873,14179077,9879879,86575941,72763497,328160407,159454685]⟩,⟨[fr190,fr139,fr1,fr2,fr4,fr15,fr44,fr7,fr51,fr153,fr77,fr78,fr74,fr75,fr46,fr79,fr167,fr194],[1,(-27),114029405,159454705,4951490992,10,10101325,20,6063208,(-82544294),1255291,4726359,3293293,28858647,24254499,315929841,162434336,159454685]⟩,⟨[fr190,fr139,fr1,fr24,fr32,fr3,fr4,fr15,fr44,fr7,fr153,fr77,fr78,fr74,fr75,fr46,fr79,fr195],[2,(-54),68604105,6167154,306782994,159454705,9902981984,20,20202650,40,153820822,2510582,9452718,6586586,57717294,48508998,124,159454745]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr5,fr38,fr123,fr44,fr7,fr59,fr77,fr78,fr74,fr75,fr99,fr157],[3,(-81),260092764,218271774,155192752,123816441,14854473006,328160347,328160407,72763497,30303975,60,35638244,3765873,14179077,9879879,86575941,72763497,304981739]⟩,⟨[fr190,fr139,fr1,fr32,fr3,fr4,fr38,fr6,fr7,fr56,fr85,fr86,fr87,fr88,fr31,fr89,fr11,fr35,fr46],[8,(-62411322),20262257,942141959,321992949,39611928016,160,80810600,160,258300258,(-284990017),297324493,37003092,284990017,26346344,138402895,10042328,37810872,194035992]⟩,⟨[fr190,fr139,fr37,fr32,fr3,fr4,fr38,fr123,fr6,fr7,fr26,fr56,fr85,fr86,fr87,fr88,fr31,fr90,fr12],[32,(-1420182591),1511763422,3728043322,1287971796,158447712064,640,776143968,323242400,640,40169312,2666537996,(-1956628550),453678518,107487854,1180484582,105385376,573873837,151243488]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr38,fr123,fr6,fr7,fr27,fr56,fr85,fr87,fr88,fr31,fr54,fr11],[16,(-65156286),982720970,453678518,2090860920,643985898,79223856032,320,388071984,161621200,320,75621744,879590480,(-751475016),280583186,363403032,52692688,173517289,20084656]⟩,⟨[fr190,fr139,fr37,fr1,fr24,fr32,fr3,fr4,fr38,fr123,fr6,fr7,fr26,fr27,fr56,fr85,fr88,fr29,fr91],[10,(-141275397),859710894,38038786,280583186,1166496482,367418288,49514910020,200,242544990,101013250,200,12552910,47263590,830327236,(-609963478),367418488,32932930,161057653]⟩]
private theorem frk11:FQ.allOk 18 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr5,fr38,fr123,fr6,fr7,fr56,fr85,fr88,fr36,fr92,fr11,fr35],[10,(-72967174),579127708,38038786,1166496482,367418288,49514910020,280583186,280583386,242544990,101013250,200,830327236,(-609963478),367418488,32932930,161057653,12552910,47263590]⟩,⟨[fr190,fr139,fr37,fr135,fr32,fr4,fr15,fr6,fr7,fr26,fr56,fr85,fr88,fr23,fr93,fr12,fr160,fr79,fr166],[4,(-92405733),644,181701120,419529916,19805963968,40,40405300,80,5021164,481978852,(-318909370),318909370,13173172,76910391,18905436,124873298,12334716,97017996]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr15,fr123,fr6,fr7,fr26,fr56,fr85,fr23,fr93,fr12,fr79,fr168],[10,(-12486061),579127708,405457274,1533914970,734836776,49514909920,100,609963478,101013250,200,12552910,830327236,(-609963478),32932930,161057653,47263590,280583386,367418488]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr38,fr123,fr6,fr7,fr26,fr56,fr85,fr23,fr93,fr12,fr161,fr79],[6,249701305,494444020,316758062,552930494,367418368,29708946012,120,145526994,60607950,120,7531746,57294156,(-145526994),19759758,59892743,28358154,367418488,462284702]⟩,⟨[fr190,fr139,fr37,fr32,fr4,fr5,fr38,fr123,fr44,fr7,fr26,fr85,fr88,fr75,fr23,fr93,fr12,fr161,fr99],[4,225571227,363402884,56127676,19805964008,375736876,375736956,97017996,40405300,80,5021164,(-46357690),228058810,22719208,13173172,31485111,18905436,329379502,278719116]⟩,⟨[fr190,fr139,fr37,fr1,fr48,fr32,fr4,fr55,fr123,fr44,fr7,fr27,fr85,fr96,fr75,fr23,fr95,fr11,fr79],[6,(-8639838),127025592,684176430,20,552930594,29708946012,40,145526994,60607950,120,28358154,956728110,367418388,616934550,19759758,(-123816441),7531746,1931958254]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr4,fr15,fr123,fr44,fr7,fr27,fr85,fr87,fr75,fr23,fr95,fr11,fr98,fr99],[2,(-2879946),164814660,228058810,306782994,9902981984,20,48508998,20202650,40,9452718,73963778,244945592,205644850,6586586,(-41272147),2510582,(-335796270),122472776]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr4,fr15,fr123,fr44,fr7,fr26,fr27,fr87,fr94,fr96,fr75,fr31,fr97,fr162],[20,(-883979386),423418840,2280588100,3568621052,99029819840,200,485089980,202026500,400,25105820,94527180,1609965245,315825691,161696660,1193689064,65865860,(-412721470),1294139154]⟩,⟨[fr190,fr139,fr37,fr1,fr4,fr38,fr44,fr7,fr26,fr27,fr87,fr94,fr75,fr31,fr97,fr79,fr166,fr14],[2,(-2121995),90850882,228058810,9902982004,40,20202650,40,2510582,9452718,133999925,36981889,205644850,6586586,(-41272147),107986358,48508998,232819216]⟩,⟨[fr190,fr139,fr37,fr1,fr4,fr15,fr44,fr7,fr26,fr27,fr85,fr75,fr31,fr97,fr79,fr163,fr166,fr17,fr199],[2,487769189,409760252,228058810,9902981984,20,20202650,40,2510582,9452718,318909370,695536034,6586586,(-41272147),643986098,734836776,48508998,428053782,318909370]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr4,fr15,fr44,fr7,fr26,fr27,fr85,fr96,fr75,fr31,fr97,fr79,fr166,fr200],[2,(-2121995),42341864,228058810,184310198,9902981984,20,20202650,40,2510582,9452718,318909370,122472796,205644850,6586586,(-41272147),643986098,48508998,48509018]⟩,⟨[fr190,fr139,fr1,fr32,fr4,fr15,fr44,fr7,fr26,fr27,fr85,fr96,fr75,fr31,fr97,fr79,fr163,fr166,fr167],[6,187670087,684176430,310385504,29708945952,60,60607950,120,7531746,28358154,956728110,318909370,810970622,19759758,(-123816441),1931958294,291054108,145526994,272552646]⟩,⟨[fr190,fr139,fr1,fr24,fr32,fr4,fr15,fr123,fr44,fr7,fr26,fr27,fr94,fr96,fr75,fr31,fr97,fr168,fr169],[2,(-874704695),228058810,643986098,1243147636,9902981984,20,734836980,20202650,40,2510582,9452718,63781874,244945660,(-666937850),6586586,(-41272147),686327982,1308874050]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr4,fr15,fr123,fr44,fr7,fr26,fr27,fr85,fr94,fr75,fr31,fr97,fr79,fr170],[10,234335737,211709420,1140294050,431659666,49514909920,100,242544990,101013250,200,12552910,47263590,(-242544990),367418368,1273169962,32932930,(-206360735),3219930490,367418568]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr4,fr15,fr123,fr44,fr7,fr26,fr27,fr85,fr87,fr75,fr31,fr97,fr98,fr99],[2,(-2121995),164814660,228058810,306782994,9902981984,20,48508998,20202650,40,2510582,9452718,73963778,244945592,205644850,6586586,(-41272147),(-335796270),122472776]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr4,fr5,fr38,fr123,fr44,fr7,fr26,fr27,fr87,fr94,fr96,fr75,fr31,fr100],[2,(-43394142),42341884,228058810,184310218,9902982004,431379678,431379718,48508998,20202650,40,2510582,9452718,53151595,53151555,16169666,205644850,6586586,41272147]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr38,fr123,fr7,fr26,fr27,fr85,fr87,fr88,fr101,fr102,fr36,fr103],[16,(-244054239),982720970,453678518,2090860920,643985898,79223856032,320,388071984,320,20084656,75621744,(-751475016),280583186,363403032,(-1041211680),(-161621200),52692688,173517289]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr38,fr123,fr7,fr27,fr85,fr87,fr88,fr101,fr102,fr36,fr104,fr11],[16,(-90621606),982720970,453678518,2090860920,643985898,79223856032,320,388071984,320,75621744,(-751475016),280583186,363403032,(-1041211680),(-161621200),52692688,173517289,20084656]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr4,fr15,fr123,fr7,fr26,fr27,fr87,fr94,fr96,fr101,fr102,fr36,fr105,fr79],[2,(-8114727),42341884,228058810,184310218,9902981984,20,48508998,40,2510582,9452718,53151595,53151555,16169666,205644850,(-20202650),6586586,41272147,431379718]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr4,fr15,fr123,fr7,fr26,fr27,fr85,fr87,fr94,fr101,fr102,fr36,fr105,fr99],[4,(-16229454),217697230,456117620,501633898,19805963968,40,97017996,80,5021164,18905436,35995466,321993049,55966045,411289700,(-40405300),13173172,82544294,133013462]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr38,fr123,fr7,fr26,fr27,fr85,fr87,fr88,fr106,fr107,fr36,fr108],[48,(-247622955),2948162910,1361035554,6272582760,1931957694,237671568096,960,1164215952,960,60253968,226865232,(-2254425048),841749558,1090209096,(-2962013840),161621200,158078064,520551867]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr4,fr15,fr123,fr7,fr87,fr96,fr88,fr106,fr107,fr36,fr11,fr35,fr79,fr180],[3,(-462349119),63512826,94455333,501562517,14854472976,30,72763497,60,106914732,65526646,123816441,(-165429318),10101325,9879879,3765873,14179077,43054455,230731113]⟩,⟨[fr190,fr139,fr37,fr1,fr4,fr38,fr7,fr87,fr94,fr96,fr88,fr106,fr107,fr36,fr11,fr35,fr79,fr166,fr14],[6,(-1773786),272552646,188910666,29708946012,120,120,71822599,28401373,82544294,247632882,(-23217152),20202650,19759758,7531746,28358154,654136250,145526994,533369060]⟩,⟨[fr190,fr139,fr37,fr1,fr4,fr15,fr165,fr44,fr7,fr85,fr106,fr36,fr109,fr11,fr35,fr79,fr181,fr166,fr17],[2,1469082290,409760252,228058810,9902981984,20,318909370,20202650,40,318909370,695536034,6586586,(-41272147),2510582,9452718,643986098,734836776,367418368,428053782]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr15,fr44,fr7,fr96,fr88,fr36,fr109,fr11,fr35,fr79,fr207,fr183],[12,1397395048,923196209,470806297,793922890,378090917,59417891904,120,121215900,240,86575941,259727823,39519516,71276488,15063492,56716308,1312641628,291053988,700471310]⟩,⟨[fr190,fr139,fr1,fr32,fr3,fr4,fr15,fr123,fr7,fr94,fr96,fr107,fr36,fr109,fr11,fr35,fr79,fr181,fr167],[36,3814908244,2193306010,3316220044,1911752570,178253675712,360,873161964,720,1022190,291053988,121215900,118558548,212977639,45190476,170148924,3944739484,1912775480,2673906482]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr15,fr7,fr85,fr106,fr107,fr36,fr109,fr11,fr35,fr79,fr207,fr208],[30,(-8868930),1737383124,1216371822,4601744910,2204510328,148544729760,300,600,(-1829890434),(-2693008208),101013250,98798790,483172959,37658730,141790770,841750158,727634970,1829890434]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr15,fr123,fr7,fr85,fr106,fr107,fr36,fr109,fr11,fr35,fr79,fr209],[30,(-8868930),1737383124,1216371822,4601744910,2204510328,148544729760,300,1829890434,600,(-1829890434),(-2693008208),101013250,98798790,483172959,37658730,141790770,841750158,1102255464]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr4,fr15,fr123,fr7,fr85,fr87,fr107,fr36,fr109,fr11,fr35,fr98,fr99,fr182],[6,(-1913185386),175875380,684176430,1876054782,29708945952,60,145526994,120,(-96677266),1053405376,20202650,19759758,(-123816441),7531746,28358154,(-2281663210),48849728,955705800]⟩,⟨[fr190,fr139,fr37,fr1,fr4,fr5,fr38,fr123,fr44,fr7,fr85,fr87,fr88,fr106,fr36,fr11,fr35,fr99,fr183],[3,671829207,318069193,94455333,14854473006,274960111,274960171,72763497,30303975,60,57976429,48938303,123816441,202528799,9879879,3765873,14179077,254556367,336358050]⟩,⟨[fr190,fr139,fr37,fr1,fr24,fr32,fr4,fr38,fr123,fr44,fr7,fr26,fr27,fr85,fr87,fr94,fr106,fr36,fr110],[2,(-29900109),441382230,228058810,399040346,184310218,9902982004,40,48508998,20202650,40,2510582,9452718,(-48508998),61236428,61236388,205644850,6586586,41272147]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr38,fr123,fr44,fr7,fr26,fr27,fr85,fr87,fr96,fr88,fr111,fr36],[24,(-210893960),1474081455,1721621511,3483325958,965978847,118835784048,480,582107976,68752592,480,30126984,113432616,(-86108790),941426646,173517289,24552681,173679208,79039032]⟩]
private theorem frk12:FQ.allOk 18 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr122,fr18,fr37,fr1,fr48,fr32,fr3,fr4,fr5,fr19,fr123,fr6,fr7,fr56,fr59,fr125,fr126,fr127,fr64,fr128],[8,326438097,180455220,69066188,249520084,1018453404,283852028,39688440816,516,676,155779592,75574000,160,551202456,215188656,7223624,33637872,60463423,22450392,101324919]⟩,⟨[fr122,fr18,fr1,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr56,fr59,fr60,fr125,fr126,fr127,fr64,fr46,fr129],[4,14229123,34533094,509227040,141926014,19844220408,180455140,180455220,37787000,80,144497940,40044382,44872282,3611812,16818936,48118349,11225196,77889796,68549097]⟩,⟨[fr122,fr18,fr37,fr1,fr32,fr2,fr3,fr4,fr19,fr123,fr6,fr7,fr56,fr59,fr60,fr126,fr130,fr71,fr72,fr128],[12,16755198,644963730,103599282,1153399980,374280900,425778042,59532661224,240,233669388,113361000,240,78243432,198022942,249520084,50456808,7960539,10835436,33675588,58417347]⟩,⟨[fr122,fr18,fr37,fr1,fr24,fr32,fr3,fr4,fr38,fr6,fr7,fr56,fr59,fr126,fr130,fr71,fr72,fr46,fr129],[2,35360424,112663711,17266547,135099852,254613520,70963007,9922110204,40,18893500,40,117121252,20022191,8409468,37083151,1805906,5612598,38944898,45492619]⟩,⟨[fr122,fr18,fr37,fr1,fr32,fr2,fr3,fr4,fr19,fr123,fr44,fr7,fr59,fr60,fr125,fr126,fr131,fr74,fr75,fr128],[12,177172599,644963730,103599282,1153399980,374280900,425778042,59532661224,240,233669388,113361000,240,198022942,249520084,10835436,47581911,2874897,33675588,(-191604432),58417347]⟩,⟨[fr122,fr18,fr37,fr1,fr24,fr32,fr3,fr4,fr38,fr6,fr7,fr56,fr59,fr125,fr126,fr132,fr74,fr46,fr129],[2,26340263,112663711,17266547,135099852,254613520,70963007,9922110204,40,18893500,40,117121252,20022191,1805906,8409468,35277245,5612598,38944898,45492619]⟩,⟨[fr122,fr18,fr37,fr1,fr48,fr32,fr3,fr4,fr19,fr123,fr6,fr7,fr26,fr56,fr59,fr60,fr35,fr134,fr46,fr128],[2,3511774,45113805,17266547,34168018,254613480,70963007,9922110204,40,10732766,18893500,40,1805906,24952344,34989119,37616090,8409468,5612598,28212132,11225196]⟩,⟨[fr122,fr18,fr37,fr1,fr32,fr3,fr4,fr5,fr38,fr44,fr7,fr59,fr60,fr125,fr126,fr83,fr134,fr46,fr129],[2,30869574,25667957,17266547,254613520,70963007,9922110204,38891656,38891696,18893500,40,20022191,48104098,1805906,8409468,39806556,5612598,38944898,21440570]⟩,⟨[fr190,fr139,fr37,fr1,fr48,fr32,fr3,fr4,fr19,fr123,fr6,fr7,fr56,fr59,fr60,fr125,fr126,fr127,fr64,fr128],[24,(-607992585),953529828,1746174192,545103828,3681395448,990531528,118835784048,480,582107976,242431800,480,1319384280,660843220,561167092,30126984,113432616,138243351,79039032,281802951]⟩,⟨[fr190,fr139,fr1,fr24,fr32,fr3,fr4,fr5,fr38,fr6,fr7,fr56,fr59,fr125,fr126,fr127,fr64,fr46,fr129],[6,(-137207217),436543548,89777950,920348982,247632882,29708946012,566542744,566542864,60607950,120,404059148,71276488,7531746,28358154,123564845,19759758,145526994,159454745]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr2,fr3,fr4,fr19,fr123,fr6,fr7,fr56,fr59,fr60,fr126,fr130,fr71,fr72,fr128],[12,(-38707818),749316828,873087096,1568145810,272551914,495265764,59417892024,240,291053988,121215900,240,114588312,239570972,462284822,56716308,16047189,15063492,39519516,72763497]⟩,⟨[fr190,fr139,fr37,fr1,fr24,fr32,fr3,fr4,fr38,fr6,fr7,fr56,fr59,fr126,fr130,fr71,fr72,fr46,fr129],[6,(-119972908),566542744,436543548,656320694,920348982,247632882,29708946012,120,60607950,120,404059148,71276488,28358154,131096591,7531746,19759758,145526994,159454745]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr2,fr3,fr4,fr19,fr123,fr44,fr7,fr59,fr60,fr125,fr126,fr74,fr75,fr46,fr128],[2,(-35889954),124230340,145514516,262013433,44769521,82544294,9902982004,40,47853200,20202650,40,39709896,77484669,2510582,9452718,6586586,(-37989106),655798,11963300]⟩,⟨[fr190,fr139,fr37,fr1,fr24,fr32,fr3,fr4,fr38,fr6,fr7,fr56,fr59,fr125,fr126,fr132,fr74,fr46,fr129],[6,(-87675107),566542744,436543548,656320694,920348982,247632882,29708946012,120,60607950,120,404059148,71276488,7531746,28358154,123564845,19759758,145526994,159454745]⟩,⟨[fr190,fr139,fr37,fr1,fr48,fr32,fr3,fr4,fr5,fr19,fr123,fr6,fr7,fr56,fr59,fr60,fr11,fr35,fr134,fr128],[6,(-14518626),238382457,436543548,12551070,796623975,247632882,29708946012,123724887,123725007,145526994,60607950,120,82396296,123969176,222775031,7531746,28358154,19759758,39519516]⟩,⟨[fr190,fr139,fr37,fr1,fr32,fr3,fr4,fr5,fr38,fr44,fr7,fr59,fr60,fr125,fr126,fr83,fr134,fr46,fr129],[3,(-46298022),39156354,218271774,460174491,123816441,14854473006,160069689,160069749,30303975,60,35638244,84045329,3765873,14179077,64242891,9879879,72763497,37704708]⟩]
private theorem frk13:FQ.allOk 19 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
section
theorem siteP128x0x60 {P:ℤ} (hp:128≤P):Rules53 .p P ⟨250123908,115228183,-420346023,103865173,107965017,-211830150,-68976822,0,9436059,158556276,0,5000000000,-50642028,12338526,1932798,3865596,5284064⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hL
  have F:=h.bi
  have I:=h.so
  have J:=h.q.hX
  have K:=h.cz
  have M:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·rcases step53 e 0 with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 0 ζ F re I A un B K ezr erz t l x y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 1 ζ F re A ut B K ez ezr erz t l x y s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 0 ζ lev F I A ue cm ez ezr erz kwz t l x qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 1 ζ lev F h.q.hv.2 h.q.hr re A ut B K D J ezr erz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 2 ζ lev F I A ue B D J ez ezr erz kwz t qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 3 ζ lev F h.q.hv.2 re I A B K D J ez ezr erz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 4 ζ lev F M I A B K D ez ezr kz kwz t x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 5 ζ lev F M I A ue B D J ez erz kz kwz qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 6 ζ lev h.q.hi F M I A uv B K D J ez kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hv.2
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 0 ζ lev J D h.q.hK K A un uv yn cm M I F her y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 1 ζ lev J D h.q.ha K A un uv yn cm M I F her t y B s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 0 ζ lev h.q.hi J K A un uv cm M I F ie gr her j y
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 2 ζ lev J D K A un uv yn h.q.hc M F her t l y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 0 ζ lev h.q.hi J D h.q.he.2 K A un av h.q.hc M F hg t l y s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 1 ζ lev h.q.hi J D A uv cm M I F ie ef gr her t y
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
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hi;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 3 ζ lev I B N D J A uv F K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 1 ζ lev I B D J A un uv F K hg hs lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 4 ζ lev I B N D J A uv F K hg hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 2 ζ lev I B D J A uv F K hg hs rv xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 5 ζ lev I B N D re J A uv cm K hs rv lmu xmu y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 3 ζ lev I B D re J A uv F K hs rv lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 2 ζ lev I B re J A ue cm K hs rv l x y g s0
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 3 ζ lev I B D J A ut cm K hs rv l x y g s03
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 6 ζ lev I B N D J A uv F K h.q.hL h.q.hX hg hs rv y h.limit s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 4 ζ lev I B D re J A uv F K hs rv lmu xmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.bi
  have M:=h.so
  have N:=h.q.hc
  have Q:=h.q.hi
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 5 ζ lev K B M A uv N J hg high.eq hw high.w2 la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 6 ζ lev K B M A uv N J I hg high.eq hw high.w2 la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 7 ζ lev B M A un uv N J F hg ie high.eq high.w2 la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 8 ζ lev Q B M A uv N J I F hg ie high.eq high.w2 la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 9 ζ lev Q B M A uv N J hg ie high.eq high.w2 la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 10 ζ lev B M A un uv N J I hg ie high.eq high.w2 la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 4 ζ lev K B D M A uv cm J F high.w2 high.w5 g y t l
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 11 ζ lev K B D A ut cm J I F high.eq high.w2 lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=Q;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 12 ζ lev K B D A ut cm J I F high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 5 ζ lev K B D M A uv cm J I F high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 13 ζ lev K B D M A uv J I F high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 14 ζ lev K B D M A uv J F high.eq high.w2 la g cg y s0 s02
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 6 ζ lev K B D M A uv J I F high.w2 high.w5 g cg y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 15 ζ lev Q K B M A uv J I F high.eq high.w2 la g cg y s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 16 ζ lev B M A ut J ie high.eq lm la g cg y s0 s02 s03 s1
    ·have s16:1≤e:=by have:=Q;omega
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 17 ζ lev K D A ut cm J high.eq high.w2 la g y s0 s02 s03 s11 s13
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 7 ζ lev K B D M A uv cm J I F high.w2 high.w5 g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 18 ζ lev K B D M A uv cm J I F high.eq high.w2 lm la cg y
theorem siteP128x1x60 {P:ℤ} (hp:128≤P):Rules53 .p P ⟨218330517,174215740,-249520342,70963007,104459708,-127306760,-65514790,-19472449,9446750,0,0,5000000000,-32424612,20,902953,4204734,2806299⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.he.2
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.bi
  have M:=h.q.hv.1
  have N:=h.so
  have Q:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 8 ζ K M re h.q.hs N A uk D Q erz t l x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 19 ζ lev K M re h.q.hs N A uk D erz t l x qz y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 20 ζ lev K M h.q.hr h.q.he.1 A ut ya D Q I J erz ar t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 21 ζ lev K h.q.hK F re N A ue D I J erz t qz y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 22 ζ lev K h.q.hK F re N A ue D Q I J erz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 23 ζ lev K F N A ue D Q I ez kz kwz t x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 24 ζ lev K F N A ue D I J ez kz kwz t qz y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 25 ζ lev K F N A D Q I J ez ezr kz kwz t y B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hc
  have K:=h.q.hL
  have M:=h.cz
  have N:=h.bi
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 7 ζ lev F D Q A un uv J M K I ef her t y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 8 ζ lev F N D Q A un uv ya cm M K I ef her y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 9 ζ lev D Q A un uv J M K I hg ef her j y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 10 ζ lev F N h.q.hv.2 D A uv ya J M K I ef her j y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 11 ζ lev N D Q A un uv J M I hg ef her l y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 12 ζ lev F N h.q.hv.2 D A uv ya J M I ef her t l y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 13 ζ lev N D Q A un uv J M K I hg ef her y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 14 ζ lev F N D A un uv ya J M K I hw ef her y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 0 ζ lev F I h.q.ha D J A un ue ya K N hg hs lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 1 ζ lev I D J A un uv K N hg hs rv lmu xmu t y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 2 ζ lev F I D re J A ue ya K N hg hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 3 ζ lev F I h.q.hv.2 D J A uv K N hg hs xmu t l y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 4 ζ lev F I D re J A ue ya cm N hs rv lmu xmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 5 ζ lev F I h.q.hv.2 D J A uv K N hg hs lmu xmu t y B s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 15 ζ lev I D re J A un ue cm N hs l x y g B s0
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 16 ζ lev F I D J A ue ya cm N hs rv l x y g s01 s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 6 ζ lev F I h.q.ha D J A ue ya K N h.q.hL hg hs rv hX y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 7 ζ lev F I D J A un uv cm N hs rv lmu xmu g y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.so
  have M:=h.q.hc
  have N:=h.b0
  have Q:=h.bi
  have R:=h.vCases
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 17 ζ lev D N B K A uv ya M I hg high.eq lm la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 18 ζ lev D N B K A uv ya M I J hg high.eq lm la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 19 ζ lev D N B K A uv ya M I F hg high.eq lm la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 20 ζ lev D N B K A uv ya M I J F hg high.eq lm la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 21 ζ lev D N B K A uv ya M I hg high.eq lm la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 22 ζ lev D N B K A uv ya M I J hg high.eq lm la y t x
   ·rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 23 ζ lev D Q h.q.ha B A av ya cm I F high.eq lm g y t l s0
    ·have s06:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 24 ζ lev D Q B A ut ya cm I F high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases R with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 25 ζ lev D Q h.q.ha B A av ya cm I J F high.eq lm g y7 eq7 s0
     ·have s06:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 26 ζ lev D Q B A ut ya cm I J F high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 27 ζ lev D Q B A un uv ya cm I J F high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 28 ζ lev D N B K A uv ya I J F high.eq lm la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 29 ζ lev D N B K A uv ya I F high.eq lm la g cg y s0 s02
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 30 ζ lev D Q B A un uv ya I J F high.eq high.w2 high.w5 g cg y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 31 ζ lev D N B K A uv ya I J F high.eq lm la g cg y s0
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 0 ζ lev D Q B A ut ya cm I high.eq lm la g y s0 s02 s03 s1
    ·have s16:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 1 ζ lev D B A ut ya I high.eq high.w2 la g cg y s0 s02 s03 s11 s13
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 2 ζ lev D Q h.q.hv.2 B A uv ya cm I J F high.w2 high.w5 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 3 ζ lev D Q B K A uv ya cm I J F high.w2 high.w5 lm la cg y
end
section
theorem siteP64x0x60:Rules53 .p 64 ⟨298262753,109817879,-415363707,102202596,105479308,-135875186,-68636716,0,9991474,83547741,0,5000000000,-48871723,10511091,1579502,3481622,5351479⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hL
  have F:=h.bi
  have I:=h.so
  have J:=h.q.hX
  have K:=h.q.hv.2
  have M:=h.cz
  have N:=h.q.he.2
  have Q:=h.q.hr
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·rcases step53 e 0 with s0|s0
   ·rcases step53 w (0) with s1|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 2 ζ F re I A un B M ezr erz l x y s0 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 3 ζ F re I A B M ez ezr erz t l x y s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk4 4 ζ F re I A B M ez ezr erz t l x y s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 7 ζ lev F Q re I A B ez ezr erz kz l x qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 8 ζ lev F K Q h.q.he.1 A ut B M D J ezr erz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 9 ζ lev F K re I A B D J ez ezr erz kz qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 10 ζ lev F K Q h.q.he.1 I A B M D J ezr erz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 11 ζ lev F N I A B M D ez ezr kz kwz t x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 9 ζ lev F K re I A B D J ez ezr erz kz qz y
  ·rcases splitGap53 h.q.hp (by decide) (15) with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 12 ζ lev F N I A ut B M D J ez kwz t y s0
   ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 13 ζ lev F N I A uv B M D J ez kz y s0 s1
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk5 14 ζ lev F A ut uv B M D J ez kz t y s0 s16
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.oddLimit
  have F:=h.q.hX
  have I:=h.q.hc
  have J:=h.bi
  have K:=h.cz
  have M:=h.so
  have N:=h.q.ha
  have Q:=h.q.hi
  have R:=h.q.hL
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 4 ζ lev J B h.q.hK M A un uv yn I K R F her y D s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 5 ζ lev J B N M A un uv yn I K R F her t y D s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 6 ζ lev J B M A un uv yn I K R F her j y D s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 7 ζ lev Q J B N M A uv yn I K R F her j y D s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 8 ζ lev J B M A un uv yn I K F her t l y D s0
   ·rcases splitGap53 h.q.hp (by decide) (32) with s1|s1
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 9 ζ lev J M A ut I cm K F ie ef gr her l y s2
     ·have s26:1≤e:=by have:=Q;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 0 lev h.q.he.2 hg t s0 s1 s21 s23
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 10 ζ lev Q J B M A uv cm K F ie t l y s1 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 26 ζ lev J B N M A un uv K F ie t l y s0 s1 s21
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 27 ζ lev Q J B N M A uv K F ie t l y s0 s1 s21
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 28 ζ lev Q J B N M A uv K F ie t l y s0 s1 s21
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 11 ζ lev Q J B A uv cm K R F hw ef gr her t y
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 9 ζ lev I B N D J A uv F K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 29 ζ lev I B D J A un uv F K hg hs lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 10 ζ lev I B N D J A uv F K hg hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 30 ζ lev I B D J A uv F K hg hs rv xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 11 ζ lev I B N D re J A uv cm K hs rv lmu xmu y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 31 ζ lev I B D re J A uv F K hs rv lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 12 ζ lev I re J A ut cm K ie hk rv l x y g s0
    ·have s06:1≤e:=by have:=h.q.hi;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 D s07 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 13 ζ lev I B J A un uv cm K hs rv l x y g s1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 12 ζ lev I B N D J A uv F K h.q.hL h.q.hX hg hs rv y h.limit s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 0 ζ lev I B D re J A uv F K hs rv lmu xmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hL
  have I:=h.bi
  have J:=h.cz
  have K:=h.q.hX
  have M:=h.so
  have N:=h.q.hc
  have Q:=h.q.hi
  have R:=h.q.hp
  have S:=h.vCases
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 1 ζ lev I B M A uv N J hg high.eq hw high.w2 la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 2 ζ lev I B M A uv N J F hg high.eq hw high.w2 la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 3 ζ lev h.q.hv.1 B M A ut N J K hg ie high.eq hw la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 4 ζ lev Q I B M A uv N J F K hg ie high.eq la y t
   ·rcases splitGap53 R (by decide) (25) with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 5 ζ lev I B D A ut av N J hg high.eq la y t l x s0
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 6 ζ lev I M A uv N J hg ie high.eq la y t l x s0 s1
     ·have s16:1≤e:=by have:=Q;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 7 ζ lev Q I A un uv cm J ie high.eq g y t l x s0 s11
   ·rcases splitGap53 R (by decide) (22) with s0|s0
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 8 ζ lev I B M A ut N J F hg ie high.eq la y t x s1
     ·have s16:1≤e:=by have:=Q;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 9 ζ lev I B D A ut N J F hg high.eq la y t x s0 s11
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 14 ζ lev Q I B M A uv cm J F ie g y t x s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 15 ζ lev I B D A un uv cm J K high.w2 high.w5 g y t l
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 R (by decide) (20) with s1|s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 10 ζ lev I B h.q.ha D A ut cm J F K high.w5 lm g y7 eq7 s1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·rcases step53 e 0 with s3|s3
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 11 ζ lev I A ut cm J F K ie high.eq high.w2 lm g y7 eq7 s0 s3
        ·rcases step53 i 0 with s4|s4
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 12 ζ lev I A ut cm J F K high.eq lm g y7 eq7 s0 s1 s3 s4
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 13 ζ lev I A ut ay cm J F K ie high.eq g y7 eq7 s0 s1 s2 s4
       ·rcases splitGap53 R (by decide) (21) with s3|s3
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 14 ζ lev I B D A ut ya cm J F K high.eq lm y7 eq7 s0 s2 s3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 16 ζ lev I A ut cm J F K ie high.w2 high.w5 g y7 eq7 s0 s3
     ·have s06:1≤e:=by have:=Q;omega
      rcases splitGap53 R (by decide) (21) with s1|s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 0 lev B D high.eq high.w2 g s0 s01 s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 13 ζ lev I A ut cm J F K ie high.eq high.w2 high.w5 g y7 eq7 s01 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 17 ζ lev I B D A un uv cm J F K high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 14 ζ lev I B D M A uv J F K high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 15 ζ lev I B D M A uv J K high.eq high.w2 la g cg y s0 s02
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 18 ζ lev I B D M A uv J F K high.w2 high.w5 g cg y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 16 ζ lev Q I B M A uv J F K high.eq high.w2 la g cg y s0
   ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 R (by decide) (63) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 17 ζ lev I B D A av J high.eq high.w2 lm la g cg y s02 s03 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 18 ζ lev I M A ut cm J ie high.eq lm la y s0 s02 s03 s1 s2
    ·have s16:1≤e:=by have:=Q;omega
     rcases splitGap53 R (by decide) (64) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 19 ζ lev I D A ut cm J high.eq high.w2 y s0 s02 s03 s1 s11 s13 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 20 ζ lev I M A un uv cm J ie high.eq high.w2 la g y s02 s03 s2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 21 ζ lev I B D M A ut cm J F K high.w2 lm la g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 22 ζ lev I B D M A uv cm J F K high.eq high.w2 lm la cg y
theorem siteP64x1x60:Rules53 .p 64 ⟨318909531,204880126,-321993049,82544294,125419409,-153391497,-76910391,-24254499,10101325,0,0,5000000000,-38959972,20,1255291,4726359,3293293⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hi
  have I:=h.bi
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.q.he.2
  have N:=h.cz
  have Q:=h.so
  have R:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·rcases step53 e 0 with s0|s0
   ·rcases step53 w (0) with s1|s1
    ·rcases R with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 19 ζ I re Q A D N ezr erz kz l x y B s0 s2
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 20 ζ I A un ya D N ezr erz kz l x y B s0 s21 s27
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 21 ζ F I Q A uv D N ez erz l x y B s0 s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk6 22 ζ F I A un D N ez ezr erz t l x y B s0
  ·rcases step53 e 0 with s0|s0
   ·rcases step53 w (0) with s1|s1
    ·rcases R with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 23 ζ lev I re Q A D ezr erz kwz l x qz y B s0 s2
     ·obtain ⟨s26,s27,s28,_⟩:=hz.hv s2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 24 ζ lev I A un ya D ezr erz kz l x qz y B s0 s21 s27
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 25 ζ lev F I Q A uv D ez erz l x qz y B s0 s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 26 ζ lev F I A un D ez ezr erz t l x qz y B s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 27 ζ lev I h.q.hv.2 h.q.he.1 A un uv yn D N J K erz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 28 ζ lev F I A D J K ez ezr erz kz kwz t qz y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 29 ζ lev F I A D N J K ez ezr erz kz kwz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 30 ζ lev F I M A ue D N J ez kz t x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 31 ζ lev F I M A ue D J K ez kz t qz y B
  ·rcases splitGap53 h.q.hp (by decide) (15) with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 0 ζ lev I M Q A ut D N J K ez kwz t y B s0
   ·rcases R with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases step53 w (0) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 1 ζ lev F I Q A ut D N J K ez y B s0 s1 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 2 ζ lev F I M Q A ut D N J K ez t y B s2
    ·obtain ⟨s16,s17,s18,_⟩:=hz.hv s1
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 3 ζ lev F I Q A uv ya D N J K ez erz kz y s0 s11
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.q.hc
  have K:=h.q.hL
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 15 ζ lev M D Q A un uv J N K I hg her t y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 16 ζ lev F M D Q A un uv ya cm N K I ef her y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 17 ζ lev M D Q A un uv J N K I hg her j y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 18 ζ lev F M h.q.hv.2 D A uv ya J N K I ef her j y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 19 ζ lev M D Q A un uv J N I hg ef her l y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 20 ζ lev F M h.q.hv.2 D A uv ya J N I ef her t l y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 21 ζ lev M D Q A un uv J N K I hg ef her y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 22 ζ lev F M D A un uv ya J N K I hw ef her y B s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.oddLimit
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 8 ζ lev F I h.q.ha B J A ue ya N K hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 9 ζ lev I Q B J A un uv N K hg hs lmu xmu t y D s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 10 ζ lev F I B re J A ue ya N K hg hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 11 ζ lev F I Q B J A uv N K hg hs xmu t l y D s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 12 ζ lev F I B re J A ue ya cm K hs rv lmu xmu y g D s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 13 ζ lev F I Q B J A uv N K hg hs lmu xmu t y D s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 i 0 with s1|s1
     ·rcases step53 w (0) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 23 ζ lev I re J A un ue cm K hk l x y g D s0 s2
      ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 h.q.hv.1 B hs s1 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 24 ζ lev F I B J A ue cm K hs l x y g D s0 s3
     ·rcases step53 w (1) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 25 ζ lev I re A ut cm K ie hk l x y g D s0 s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 26 ζ lev I Q B J A ut cm K hk l x y g D s0 s2
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 B s07 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 27 ζ lev F I B J A un uv ya cm K hs l x y g s01 s1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 14 ζ lev F I h.q.ha B J A un ue ya N K hg hs rv hL hX y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 15 ζ lev F I B J A un uv cm K hs rv lmu xmu g y D s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.q.hX
  have M:=h.so
  have N:=h.q.hc
  have Q:=h.vCases
  have R:=h.q.hp
  have S:=h.oddLimit
  have U:=h.q.hv.2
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 28 ζ lev J B M A uv N F hg high.eq hw high.w2 la y t l x S
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 29 ζ lev D B M A uv ya N F I hg high.eq hw high.w2 la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 30 ζ lev D J B M A uv ya N F K hg high.eq high.w2 la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 31 ζ lev D J U B M A uv ya N F I K hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 0 ζ lev D J B M A un uv ya N F hg high.eq la y t l x
   ·rcases splitGap53 R (by decide) (22) with s0|s0
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 1 ζ lev D h.b0 B A ut N F I hg high.eq la y t x s0 s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 2 ζ lev D J B M A ut ya N F I hg high.eq y t x s1 s2
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 1 lev B hg high.eq t s0 s11 s13
    ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 3 ζ lev D J B M A uv ya N F I hg high.eq y t x s0 s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 4 ζ lev D B A un uv ya cm F I high.eq la g y t x s0 s11
   ·rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 5 ζ lev D J h.q.ha B A av ya cm F K high.eq lm g y t l s0
    ·have s06:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 6 ζ lev D J B A ut ya cm F K high.eq high.w2 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases Q with s0|⟨s0,s01,s02,s03,s04,s05⟩
     ·rcases splitGap53 R (by decide) (20) with s1|s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 7 ζ lev D J B A ut ya cm F I K high.w2 high.w5 lm g y7 eq7 s1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
       ·rcases step53 e 0 with s3|s3
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 8 ζ lev D J A uv cm F I K high.w2 high.w5 g y7 eq7 s0 s2 s3
        ·rcases step53 i 0 with s4|s4
         ·rcases step53 a (0) with s5|s5
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 9 ζ lev D J A ut cm F I K high.eq g y7 eq7 s0 s1 s2 s3 s5
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 10 ζ lev D J B A ut cm F I K high.eq lm g y7 eq7 s0 s2 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 11 ζ lev J B A ut cm F I K high.eq lm g y7 eq7 s0 s1 s2 s4
       ·rcases splitGap53 R (by decide) (21) with s3|s3
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 12 ζ lev J U B A ut ya cm F I K high.w5 lm g y7 eq7 s2 s3
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 13 ζ lev D J B A ut ya cm F I K high.eq high.w5 g y7 eq7 s0 s3
     ·have s06:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 14 ζ lev D J B A ut ya cm F I K high.eq high.w2 g y7 eq7 s0 s01
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 15 ζ lev D J B A un uv ya cm F I K high.w2 high.w5 lm g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 16 ζ lev D J B M A uv ya F I K high.eq high.w2 la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 17 ζ lev D J B M A uv ya F K high.eq high.w2 la g cg y s0 s02
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 18 ζ lev D J B A ut ya F I K high.w2 high.w5 lm g cg y s0 s1
    ·have s16:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 19 ζ lev D J B A ut ya F I K high.eq high.w2 high.w5 g cg y s0 s11
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 20 ζ lev D J B M A uv ya F I K high.eq high.w2 la g cg y s0
   ·rcases Q with s1|⟨s1,s11,s12,s13,s14,s15⟩
    ·rcases splitGap53 R (by decide) (63) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 21 ζ lev D J B A ut ya F high.w2 lm la g cg y s02 s03 s1 s2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
      ·rcases step53 a (2) with s4|s4
       ·rcases step53 i 0 with s5|s5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s6|s6
         ·rcases step53 e 0 with s7|s7
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 22 ζ lev D J A uv F high.w2 high.w5 lm la g cg y s02 s03 s1 s6 s7
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 23 ζ lev D J A ut ay cm F high.eq g y s0 s02 s03 s1 s2 s6 s7
         ·rcases splitGap53 R (by decide) (64) with s7|s7
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 2 lev B ya lm g s5 s6 s7
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 24 ζ lev D J B M A ut cm F lm la y s0 s02 s03 s1 s3 s7
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 25 ζ lev J B M A ut ya F high.w5 lm cg y s0 s02 s03 s1 s2 s5
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 26 ζ lev D J B M A ut F high.eq g cg y s0 s02 s03 s1 s3 s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 27 ζ lev D J B M A ut ya F high.eq g cg y s0 s02 s03 s1 s3
    ·have s16:1≤e:=by have:=D;omega
     rcases splitGap53 R (by decide) (64) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 28 ζ lev D J B A ut ya F high.eq high.w2 cg y s0 s02 s03 s1 s11 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 29 ζ lev D J A un uv ya cm F high.eq high.w2 la g y s02 s03 s11 s2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 30 ζ lev D J U B A uv ya cm F I K high.eq high.w2 high.w5 g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 31 ζ lev D J B M A uv ya cm F I K high.eq high.w2 lm la cg y
