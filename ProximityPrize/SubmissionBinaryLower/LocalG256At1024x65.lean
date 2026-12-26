import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1752578300 (.sub (.v 0) (.v 1))) (.mul 1785595500 (.v 1))) (.mul (-1677261300) (.v 2))) (.mul 397218100 (.v 3))) (.mul 988591800 (.sub (.v 4) (.v 5)))) (.mul (-1385749900) (.v 6))) (.mul (-279433000) (.sub (.v 7) (.v 5)))) (.mul 43491500 (.v 8))) (.mul 25212000 (.v 9))) (.mul 189024500 (.v 10))) (.mul 52997500 (.v 11))) (.mul 37130900 (.v 12))) (.mul 23286100 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr16:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr17:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr18:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr19:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr20:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 1024)
private noncomputable def fr21:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr22:FQ.R:=.le (.neg (.k 1024)) (.v 11)
private noncomputable def fr23:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 12)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr25:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr26:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr27:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def fr30:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 13)
private noncomputable def fr31:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr32:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr33:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr34:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr36:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr38:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr39:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr43:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr44:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr46:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr47:FQ.R:=.le (.v 3) (.k 289)
private noncomputable def fr48:FQ.R:=.le (.v 9) (.k 4059)
private noncomputable def fr49:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr51:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 1024)
private noncomputable def fr52:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr53:FQ.R:=.le (.v 2) (.k 289)
private noncomputable def fr54:FQ.R:=.le (.v 6) (.k 4059)
private noncomputable def fr55:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr56:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr57:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr58:FQ.R:=.le (.v 3) (.k 288)
private noncomputable def fr59:FQ.R:=.le (.add (.k 4059) (.k 1)) (.v 9)
private noncomputable def fr60:FQ.R:=.le (.add (.k 288) (.k 1)) (.v 3)
private noncomputable def fr61:FQ.R:=.le (.add (.k 289) (.k 1)) (.v 3)
private noncomputable def fr62:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr63:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr64:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr65:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 1024))
private noncomputable def fr66:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 13)
private noncomputable def fr67:FQ.R:=.le (.mul 3 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr68:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 13)
private noncomputable def fr69:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr70:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr72:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def fr73:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr74:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1752578300 (.sub (.v 0) (.v 1))) (.mul 1785595500 (.v 1))) (.mul (-1677261300) (.v 2))) (.mul 397218100 (.v 3))) (.mul 988591800 (.sub (.v 4) (.v 5)))) (.mul (-1385749900) (.v 6))) (.mul (-279433000) (.sub (.v 7) (.v 5)))) (.mul 43491500 (.v 8))) (.mul 5000 (.v 6))) (.mul 25212000 (.v 9))) (.mul 189024500 (.v 10))) (.mul (-532952600) (.v 11))) (.mul 52997500 (.v 12))) (.mul 37130900 (.v 13))) (.mul 23286100 (.v 14))) (.k 0)
private noncomputable def fr75:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def fr76:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def fr77:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr78:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr79:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr80:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr81:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def fr82:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def fr83:FQ.R:=.le (.add (.mul (-12) (.k 1024)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr84:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr85:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr86:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr87:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr88:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 14)
private noncomputable def fr89:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr90:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def fr91:FQ.R:=.le (.mul 2 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr92:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 1024))) (.v 14)
private noncomputable def fr93:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr94:FQ.R:=.le (.mul 5 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr95:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 14)
private noncomputable def fr96:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr97:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr98:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def fr99:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def fr100:FQ.R:=.le (.mul (-5) (.k 1024)) (.v 14)
private noncomputable def fr101:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr102:FQ.R:=.le (.v 15) (.k 1024)
private noncomputable def fr103:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr104:FQ.R:=.le (.v 16) (.mul 2 (.k 1024))
private noncomputable def fr105:FQ.R:=.le (.mul 2 (.k 1024)) (.v 12)
private noncomputable def fr106:FQ.R:=.le (.mul 2 (.k 1024)) (.v 14)
private noncomputable def fr107:FQ.R:=.le (.v 15) (.mul 2 (.k 1024))
private noncomputable def fr108:FQ.R:=.le (.v 16) (.mul 3 (.k 1024))
private noncomputable def fr109:FQ.R:=.le (.k 1024) (.v 13)
private noncomputable def fr110:FQ.R:=.le (.mul 9 (.k 1024)) (.v 14)
private noncomputable def fr111:FQ.R:=.le (.v 15) (.mul 3 (.k 1024))
private noncomputable def fr112:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr113:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def fr114:FQ.R:=.le (.mul 4 (.k 1024)) (.v 12)
private noncomputable def fr115:FQ.R:=.le (.mul 3 (.k 1024)) (.v 13)
private noncomputable def fr116:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr117:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr118:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr119:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr120:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr121:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr122:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr123:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr124:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr125:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr126:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr127:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr128:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr129:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 12)
private noncomputable def fr130:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 1024))) (.v 13)
private noncomputable def fr131:FQ.R:=.le (.mul 2 (.k 1024)) (.v 11)
private noncomputable def fr132:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul 3 (.v 16))) (.v 14)
private noncomputable def fr133:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr134:FQ.R:=.le (.sub (.v 15) (.k 1024)) (.v 12)
private noncomputable def fr135:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 1024))) (.v 13)
private noncomputable def fr136:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul 3 (.v 15))) (.v 14)
private noncomputable def fr137:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr138:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr139:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def fr140:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr141:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 1024))
private noncomputable def fr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 1024))
private noncomputable def fr144:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr145:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr146:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 15)) (.v 4))
private noncomputable def fr147:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 14)
private noncomputable def fr148:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 1024))
private noncomputable def fr149:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 14)
private noncomputable def fr150:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 460))
private noncomputable def fr151:FQ.R:=.le (.mul 2 (.add (.k 460) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr152:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 1024))
private noncomputable def fr153:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 14)
private noncomputable def fr154:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 1024))
private noncomputable def fr155:FQ.R:=.le (.mul 0 (.k 1024)) (.v 14)
private noncomputable def fr156:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr157:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr158:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 1024))
private noncomputable def fr159:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr160:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr161:FQ.R:=.le (.k 1024) (.v 4)
private noncomputable def fr162:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def fr163:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 340))
private noncomputable def fr164:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr165:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr166:FQ.R:=.le (.v 3) (.k 853)
private noncomputable def fr167:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr168:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr169:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr170:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr171:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def fr172:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr173:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr174:FQ.R:=.le (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6))))
private noncomputable def fr175:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr176:FQ.R:=.eq (.v 6) (.k 1024)
private noncomputable def fr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 1024))
private noncomputable def fr178:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr179:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr180:FQ.R:=.le (.v 2) (.k 853)
private noncomputable def fr181:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr182:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr183:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr184:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr185:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr186:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr187:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr188:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 14)
private noncomputable def fr189:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr190:FQ.R:=.le (.mul 8 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr191:FQ.R:=.eq (.v 11) (.mul 2 (.k 1024))
private noncomputable def fr192:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr193:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 1024))
private noncomputable def fr194:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 1024))
private noncomputable def fr195:FQ.R:=.le (.mul 11 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr196:FQ.R:=.eq (.v 4) (.mul 2 (.k 1024))
private noncomputable def fr197:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr198:FQ.R:=.le (.v 2) (.k 1365)
private noncomputable def fr199:FQ.R:=.le (.add (.k 1365) (.k 1)) (.v 4)
private noncomputable def fr200:FQ.R:=.eq (.v 11) (.mul 3 (.k 1024))
private noncomputable def fr201:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr202:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 1024))
private noncomputable def fr203:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr204:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr205:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 1024))
private noncomputable def fr206:FQ.R:=.le (.mul 17 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr207:FQ.R:=.le (.mul 4 (.k 1024)) (.v 11)
private noncomputable def fr208:FQ.R:=.le (.mul 4 (.k 1024)) (.v 8)
private noncomputable def fr209:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1780659500 (.sub (.v 0) (.v 1))) (.mul 1776230100 (.v 1))) (.mul (-1668401300) (.v 2))) (.mul 356666300 (.v 3))) (.mul 1021852800 (.sub (.v 4) (.v 5)))) (.mul (-1378459100) (.v 6))) (.mul (-274119100) (.sub (.v 7) (.v 5)))) (.mul 15000005000 (.v 8))) (.mul 25079400 (.v 9))) (.mul 233100800 (.v 10))) (.mul 51416600 (.v 11))) (.mul 12150400 (.v 12))) (.mul 33147400 (.v 13))) (.k 0)
private noncomputable def fr210:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr211:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1780659500 (.sub (.v 0) (.v 1))) (.mul 1776230100 (.v 1))) (.mul (-1668401300) (.v 2))) (.mul 356666300 (.v 3))) (.mul 1021852800 (.sub (.v 4) (.v 5)))) (.mul (-1378459100) (.v 6))) (.mul (-274119100) (.sub (.v 7) (.v 5)))) (.mul 15000005000 (.v 8))) (.mul 2274102800 (.v 6))) (.mul 25079400 (.v 9))) (.mul 233100800 (.v 10))) (.mul (-540438800) (.v 11))) (.mul 51416600 (.v 12))) (.mul 12150400 (.v 13))) (.mul 33147400 (.v 14))) (.k 0)
private noncomputable def fr212:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr213:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1023))
private noncomputable def fr214:FQ.R:=.le (.mul 2 (.add (.k 1023) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr215:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1024 (.neg (.k 49)))
private noncomputable def fr216:FQ.R:=.le (.mul 1024 (.add (.neg (.k 49)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr217:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr218:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr219:FQ.R:=.le (.v 4) (.k 921)
private noncomputable def fr220:FQ.R:=.le (.add (.k 921) (.k 1)) (.v 4)
private noncomputable def fr221:FQ.R:=.le (.v 3) (.k 563)
private noncomputable def fr222:FQ.R:=.le (.add (.k 563) (.k 1)) (.v 3)
private noncomputable def fr223:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr224:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 1024))
private noncomputable def fr225:FQ.R:=.le (.v 4) (.k 716)
private noncomputable def fr226:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 358))
private noncomputable def fr227:FQ.R:=.le (.add (.k 716) (.k 1)) (.v 4)
private noncomputable def fr228:FQ.R:=.le (.mul 2 (.add (.k 358) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr229:FQ.R:=.le (.k 1024) (.v 5)
private noncomputable def fr230:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5))))
private noncomputable def fr231:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr232:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr233:FQ.R:=.le (.v 2) (.k 682)
private noncomputable def fr234:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 341))
private noncomputable def fr235:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 4)
private noncomputable def fr236:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr237:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr238:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr239:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr240:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr241:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr242:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr243:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1771003996 (.sub (.v 0) (.v 1))) (.mul 1779440297 (.v 1))) (.mul (-2115392752) (.v 2))) (.mul 370174275 (.v 3))) (.mul 1010799786 (.sub (.v 4) (.v 5)))) (.mul (-1380967041) (.v 6))) (.mul (-276342096) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 25124449 (.v 9))) (.mul 217959104 (.v 10))) (.mul 15000010000 (.v 11))) (.mul 51980458 (.v 12))) (.mul 9375383 (.v 13))) (.mul 40959376 (.v 14))) (.k 0)


private noncomputable def fr246:FQ.R:=.le (.mul 2 (.k 1024)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))


private noncomputable def fr249:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr250:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr251:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr252:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr253:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr254:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr255:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr256:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr257:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr258:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr260:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr261:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr262:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 1024))
private noncomputable def fr263:FQ.R:=.le (.mul 3 (.k 1024)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))

private noncomputable def fr265:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def fr266:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 1024))
private noncomputable def fr267:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr268:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1771003996 (.sub (.v 0) (.v 1))) (.mul 1779440297 (.v 1))) (.mul (-2115392752) (.v 2))) (.mul 370174275 (.v 3))) (.mul 1010799786 (.sub (.v 4) (.v 5)))) (.mul (-1380967041) (.v 6))) (.mul (-276342096) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 2115422762 (.v 6))) (.mul 25124449 (.v 9))) (.mul 217959104 (.v 10))) (.mul (-538048530) (.v 11))) (.mul 15000010000 (.v 12))) (.mul 51980458 (.v 13))) (.mul 9375383 (.v 14))) (.mul 40959376 (.v 15))) (.k 0)
private noncomputable def fr269:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr270:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr271:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr272:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr273:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)

private noncomputable def fr275:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr276:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr277:FQ.R:=.le (.mul 2 (.k 1024)) (.v 0)
private noncomputable def fr278:FQ.R:=.eq (.v 0) (.k 1024)
private noncomputable def fr279:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 1024)

private noncomputable def fr281:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr282:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr283:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def fr284:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 15)
private noncomputable def fr285:FQ.R:=.le (.mul 2 (.k 1024)) (.v 13)
private noncomputable def fr286:FQ.R:=.le (.mul 0 (.k 1024)) (.v 15)
private noncomputable def fr287:FQ.R:=.le (.mul 4 (.k 1024)) (.v 13)
private noncomputable def fr288:FQ.R:=.le (.mul 6 (.k 1024)) (.v 15)
private noncomputable def fr289:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr290:FQ.R:=.le (.k 1024) (.v 0)
private noncomputable def fr291:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr292:FQ.R:=.le (.v 1) (.k 1024)
private noncomputable def fr293:FQ.R:=.le (.v 1) (.mul 2 (.k 1024))
private noncomputable def fr294:FQ.R:=.le (.v 1) (.mul 3 (.k 1024))
private noncomputable def fr295:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr296:FQ.R:=.le (.v 17) (.mul 2 (.k 1024))
private noncomputable def fr297:FQ.R:=.le (.v 17) (.mul 3 (.k 1024))
private noncomputable def fr298:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 11)) (.k 1024))
private noncomputable def fr299:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 1024))
private noncomputable def fr300:FQ.R:=.le (.sub (.v 17) (.k 1024)) (.v 13)
private noncomputable def fr301:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr302:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr303:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr304:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr305:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr306:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr307:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 1024))
private noncomputable def fr308:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 13)
private noncomputable def fr309:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr310:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr311:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def fr312:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)


private noncomputable def fr315:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))



private noncomputable def fr319:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 6 (.k 1024))
private noncomputable def fr320:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr321:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr322:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr323:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 15)
private noncomputable def fr324:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr325:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 1))
private noncomputable def fr326:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 1024))
private noncomputable def fr327:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 358))
private noncomputable def fr328:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr329:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr330:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr331:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def fr332:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr333:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr334:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 341))
private noncomputable def fr335:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr336:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr337:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr338:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr339:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr340:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr341:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr342:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr343:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)

private noncomputable def fr345:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1771624699 (.sub (.v 0) (.v 1))) (.mul 1779233286 (.v 1))) (.mul (-1671227201) (.v 2))) (.mul 370509347 (.v 3))) (.mul 1010303560 (.sub (.v 4) (.v 5)))) (.mul (-1380805886) (.v 6))) (.mul (-274993212) (.sub (.v 7) (.v 5)))) (.mul 30779057 (.v 8))) (.mul 25121519 (.v 9))) (.mul 167693982 (.v 10))) (.mul 10000 (.v 11))) (.mul 51882821 (.v 12))) (.mul 9145429 (.v 13))) (.mul 41312016 (.v 14))) (.k 0)
private noncomputable def fr346:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr347:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 1024))
private noncomputable def fr348:FQ.R:=.le (.mul 3 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr349:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1771624699 (.sub (.v 0) (.v 1))) (.mul 1779233286 (.v 1))) (.mul (-1671227201) (.v 2))) (.mul 370509347 (.v 3))) (.mul 1010303560 (.sub (.v 4) (.v 5)))) (.mul (-1380805886) (.v 6))) (.mul (-274993212) (.sub (.v 7) (.v 5)))) (.mul 30779057 (.v 8))) (.mul 10 (.v 6))) (.mul 25121519 (.v 9))) (.mul 167693982 (.v 10))) (.mul (-537704240) (.v 11))) (.mul 10000 (.v 12))) (.mul 51882821 (.v 13))) (.mul 9145429 (.v 14))) (.mul 41312016 (.v 15))) (.k 0)
private noncomputable def fr350:FQ.R:=.le (.sub (.v 18) (.k 1024)) (.v 13)
private noncomputable def fr351:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr352:FQ.R:=.le (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9))))
private noncomputable def fr353:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def fr354:FQ.R:=.eq (.v 9) (.k 1024)
private noncomputable def fr355:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 1024))
private noncomputable def fr356:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 18 (.v 8))) (.mul 10 (.v 4))) (.v 7)
private noncomputable def fr357:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 76))
private noncomputable def fr358:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 3) (.v 5))
private noncomputable def fr359:FQ.R:=.le (.v 7) (.k 1319)
private noncomputable def fr360:FQ.R:=.le (.v 10) (.k 1)
private noncomputable def fr361:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr362:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr363:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr364:FQ.R:=.le (.v 2) (.k 852)
private noncomputable def fr365:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 76))
private noncomputable def fr366:FQ.R:=.le (.v 9) (.k 1319)
private noncomputable def fr367:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 3)
private noncomputable def fr368:FQ.R:=.le (.v 7) (.k 1365)
private noncomputable def fr369:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr370:FQ.R:=.eq (.v 5) (.k 1024)
private noncomputable def fr371:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr372:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr373:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr374:FQ.R:=.le (.v 7) (.k 1366)
private noncomputable def fr375:FQ.R:=.le (.add (.k 1319) (.k 1)) (.v 9)
private noncomputable def fr376:FQ.R:=.le (.add (.k 1366) (.k 1)) (.v 7)
private noncomputable def fr377:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr378:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr379:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 3)) (.v 5)
private noncomputable def fr380:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def fr381:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr382:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul 6 (.k 1024))
private noncomputable def fr383:FQ.R:=.le (.v 5) (.k 1307)
private noncomputable def fr384:FQ.R:=.le (.mul 4 (.add (.k 76) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr385:FQ.R:=.le (.v 1) (.k 853)
private noncomputable def fr386:FQ.R:=.le (.add (.k 1307) (.k 1)) (.v 9)
private noncomputable def fr387:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr388:FQ.R:=.eq (.v 4) (.mul 3 (.k 1024))
private noncomputable def fr389:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 1023))
private noncomputable def fr390:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr391:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr392:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr393:FQ.R:=.le (.v 4) (.k 2048)
private noncomputable def fr394:FQ.R:=.le (.add (.k 2048) (.k 1)) (.v 4)
private noncomputable def fr395:FQ.R:=.le (.v 7) (.k 4096)
private noncomputable def fr396:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr397:FQ.R:=.eq (.v 7) (.mul 3 (.k 1024))
private noncomputable def fr398:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 1024))
private noncomputable def fr399:FQ.R:=.le (.mul 2 (.add (.k 1023) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr400:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr401:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr402:FQ.R:=.le (.add (.k 4096) (.k 1)) (.v 6)
private noncomputable def fr403:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def fr404:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr405:FQ.R:=.eq (.v 6) (.mul 3 (.k 1024))
private noncomputable def fr406:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 16 (.k 1024))
private noncomputable def fr407:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fr408:FQ.R:=.le (.v 3) (.k 2048)
private noncomputable def fr409:FQ.R:=.le (.add (.k 2048) (.k 1)) (.v 3)
private noncomputable def fr410:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 1024))
private noncomputable def fr411:FQ.R:=.le (.mul 2 (.add (.k 1024) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr412:FQ.R:=.eq (.v 5) (.mul 3 (.k 1024))
private noncomputable def fr413:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1776834566 (.sub (.v 0) (.v 1))) (.mul 1777495741 (.v 1))) (.mul (-2758876506) (.v 2))) (.mul 555809358 (.v 3))) (.mul 823650895 (.sub (.v 4) (.v 5)))) (.mul (-1379453233) (.v 6))) (.mul (-81183782) (.sub (.v 7) (.v 5)))) (.mul 232966481 (.v 8))) (.mul 25096925 (.v 9))) (.mul 167529811 (.v 10))) (.mul 132540264 (.v 11))) (.mul 51578149 (.v 12))) (.mul 45684619 (.v 13))) (.mul 6765315 (.v 14))) (.mul 22088377 (.v 15))) (.k 0)
private noncomputable def fr414:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 16))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr415:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr416:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul 2 (.v 7)))
private noncomputable def fr417:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr418:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.v 16) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr419:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 16))
private noncomputable def fr420:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr421:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 16)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr422:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 16)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr423:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 16)
private noncomputable def fr424:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr425:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr426:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 1024))
private noncomputable def fr427:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 127))
private noncomputable def fr428:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr429:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def fr430:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr431:FQ.R:=.le (.v 4) (.k 256)
private noncomputable def fr432:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr433:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr434:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 4)
private noncomputable def fr435:FQ.R:=.le (.add (.sub (.v 16) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr436:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr437:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr438:FQ.R:=.le (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.neg (.k 1024))
private noncomputable def fr439:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr440:FQ.R:=.eq (.v 3) (.k 0)
private noncomputable def fr441:FQ.R:=.le (.v 0) (.add (.v 1) (.v 4))
private noncomputable def fr442:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 128))
private noncomputable def fr443:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr444:FQ.R:=.le (.mul 2 (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr445:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr446:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1776834566 (.sub (.v 0) (.v 1))) (.mul 1777495741 (.v 1))) (.mul (-2758876506) (.v 2))) (.mul 555809358 (.v 3))) (.mul 823650895 (.sub (.v 4) (.v 5)))) (.mul (-1379453233) (.v 6))) (.mul (-81183782) (.sub (.v 7) (.v 5)))) (.mul 232966481 (.v 8))) (.mul 10 (.v 6))) (.mul 25096925 (.v 9))) (.mul 167529811 (.v 10))) (.mul (-735571952) (.v 11))) (.mul 132540264 (.v 12))) (.mul 51578149 (.v 13))) (.mul 45684619 (.v 14))) (.mul 6765315 (.v 15))) (.mul 22088377 (.v 16))) (.k 0)
private noncomputable def fr447:FQ.R:=.le (.add (.mul (-12) (.k 1024)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr448:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fr449:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 16)
private noncomputable def fr450:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 17)
private noncomputable def fr451:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fr452:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 15)
private noncomputable def fr453:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 1024))) (.v 15)
private noncomputable def fr454:FQ.R:=.le (.v 3) (.k 512)
private noncomputable def fr455:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 3)
private noncomputable def fr456:FQ.R:=.le (.k 1024) (.v 2)
private noncomputable def fr457:FQ.R:=.le (.add (.mul 2 (.v 2)) (.v 3)) (.add (.v 1) (.v 0))
private noncomputable def fr458:FQ.R:=.le (.v 0) (.k 1025)
private noncomputable def fr459:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def fr460:FQ.R:=.eq (.v 1) (.mul 2 (.k 1024))
private noncomputable def fr461:FQ.R:=.eq (.v 1) (.mul 3 (.k 1024))
private noncomputable def fr462:FQ.R:=.le (.mul 4 (.k 1024)) (.v 1)
private noncomputable def fr463:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def fr464:FQ.R:=.le (.add (.mul 2 (.v 3)) (.v 4)) (.add (.v 2) (.v 1))
private noncomputable def fr465:FQ.R:=.le (.v 1) (.k 1025)
private noncomputable def fr466:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr467:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr468:FQ.R:=.le (.add (.k 1025) (.k 1)) (.v 0)
private noncomputable def fr469:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 512))
private noncomputable def fr470:FQ.R:=.le (.mul 2 (.add (.k 512) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr471:FQ.R:=.le (.mul 2 (.k 1024)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr472:FQ.R:=.le (.mul 2 (.add (.k 512) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr473:FQ.R:=.le (.v 2) (.k 514)
private noncomputable def fr474:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 2)) (.v 5))
private noncomputable def fr475:FQ.R:=.le (.add (.k 514) (.k 1)) (.v 3)
private noncomputable def fr476:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fr477:FQ.R:=.le (.neg (.k 1024)) (.v 14)
private noncomputable def fr478:FQ.R:=.le (.mul (-5) (.k 1024)) (.v 15)
private noncomputable def fr479:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr480:FQ.R:=.le (.v 18) (.k 1024)
private noncomputable def fr481:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 16)
private noncomputable def fr482:FQ.R:=.le (.mul 0 (.k 1024)) (.v 16)
private noncomputable def fr483:FQ.R:=.le (.k 1024) (.v 14)
private noncomputable def fr484:FQ.R:=.le (.mul 3 (.k 1024)) (.v 16)
private noncomputable def fr485:FQ.R:=.le (.mul 3 (.k 1024)) (.v 14)
private noncomputable def fr486:FQ.R:=.le (.mul 15 (.k 1024)) (.v 16)
private noncomputable def fr487:FQ.R:=.le (.mul 2 (.k 1024)) (.v 15)
private noncomputable def fr488:FQ.R:=.le (.v 18) (.mul 2 (.k 1024))
private noncomputable def fr489:FQ.R:=.le (.mul 9 (.k 1024)) (.v 15)
private noncomputable def fr490:FQ.R:=.le (.v 18) (.mul 3 (.k 1024))
private noncomputable def fr491:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 1024))) (.v 14)
private noncomputable def fr492:FQ.R:=.eq (.v 2) (.sub (.v 3) (.v 5))
private noncomputable def fr493:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr494:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr495:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr496:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul 2 (.v 18))) (.v 16)
private noncomputable def fr497:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul 3 (.v 19))) (.v 15)
private noncomputable def fr498:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fr499:FQ.R:=.le (.sub (.v 19) (.k 1024)) (.v 13)
private noncomputable def fr500:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fr501:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul 2 (.v 19))) (.v 16)
private noncomputable def fr502:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul 3 (.v 18))) (.v 15)
private noncomputable def fr503:FQ.R:=.le (.v 19) (.sub (.mul 4 (.v 11)) (.k 1024))
private noncomputable def fr504:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 1024))) (.v 14)
private noncomputable def fr505:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul 2 (.v 17))) (.v 16)
private noncomputable def fr506:FQ.R:=.le (.mul 4 (.v 11)) (.v 19)
private noncomputable def fr507:FQ.R:=.le (.mul 4 (.v 11)) (.v 17)
private noncomputable def fr508:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul 3 (.v 17))) (.v 15)
private noncomputable def fr509:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 1024))
private noncomputable def fr510:FQ.R:=.le (.v 4) (.k 1023)
private noncomputable def fr511:FQ.R:=.le (.add (.k 1023) (.k 1)) (.v 0)
private noncomputable def fr512:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 511))
private noncomputable def fr513:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr514:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr515:FQ.R:=.le (.mul 2 (.add (.k 511) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr516:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fr517:FQ.R:=.le (.add (.v 1) (.k 1)) (.v 2)
private noncomputable def fr518:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr519:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fr520:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 17)) (.v 4))
private noncomputable def fr521:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr522:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fr523:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr524:FQ.R:=.le (.v 17) (.k 0)
private noncomputable def fr525:FQ.R:=.le (.add (.mul 3 (.sub (.v 17) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr526:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 17)
private noncomputable def fr527:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul 2 (.v 9))
private noncomputable def fr528:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fr529:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fr530:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr531:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fr532:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr533:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr534:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 15)
private noncomputable def fr535:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 16)
private noncomputable def fr536:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1788226195 (.sub (.v 0) (.v 1))) (.mul 1773696515 (.v 1))) (.mul (-1665989212) (.v 2))) (.mul 342762827 (.v 3))) (.mul 1033739784 (.sub (.v 4) (.v 5)))) (.mul (-1376495590) (.v 6))) (.mul (-429171883) (.sub (.v 7) (.v 5)))) (.mul 127783123 (.v 8))) (.mul 25043150 (.v 9))) (.mul 168217142 (.v 10))) (.mul 10000 (.v 11))) (.mul 54315033 (.v 12))) (.mul 24957319 (.v 13))) (.k 0)
private noncomputable def fr537:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr538:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr539:FQ.R:=.le (.v 9) (.k 5019)
private noncomputable def fr540:FQ.R:=.le (.v 14) (.k 3)
private noncomputable def fr541:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 14)
private noncomputable def fr542:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr543:FQ.R:=.le (.add (.k 5019) (.k 1)) (.v 9)
private noncomputable def fr544:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1788226195 (.sub (.v 0) (.v 1))) (.mul 1773696515 (.v 1))) (.mul (-1665989212) (.v 2))) (.mul 342762827 (.v 3))) (.mul 1033739784 (.sub (.v 4) (.v 5)))) (.mul (-1376495590) (.v 6))) (.mul (-429171883) (.sub (.v 7) (.v 5)))) (.mul 127783123 (.v 8))) (.mul 10 (.v 6))) (.mul 25043150 (.v 9))) (.mul 168217142 (.v 10))) (.mul (-387552968) (.v 11))) (.mul 10000 (.v 12))) (.mul 54315033 (.v 13))) (.mul 24957319 (.v 14))) (.k 0)
private noncomputable def fr545:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr546:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fr547:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr548:FQ.R:=.le (.v 4) (.k 819)
private noncomputable def fr549:FQ.R:=.le (.add (.k 819) (.k 1)) (.v 4)
private noncomputable def fr550:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def fr551:FQ.R:=.le (.v 8) (.k 760)
private noncomputable def fr552:FQ.R:=.le (.v 7) (.k 3351)
private noncomputable def fr553:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr554:FQ.R:=.le (.v 2) (.k 1108)
private noncomputable def fr555:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 1024))
private noncomputable def fr556:FQ.R:=.le (.v 10) (.k 760)
private noncomputable def fr557:FQ.R:=.le (.v 9) (.k 3351)
private noncomputable def fr558:FQ.R:=.le (.add (.k 1108) (.k 1)) (.v 3)
private noncomputable def fr559:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr560:FQ.R:=.le (.v 5) (.k 1366)
private noncomputable def fr561:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr562:FQ.R:=.le (.v 1) (.k 1109)
private noncomputable def fr563:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 1))
private noncomputable def fr564:FQ.R:=.eq (.v 7) (.k 1024)
private noncomputable def fr565:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 4))) (.mul 7 (.k 1024))
private noncomputable def fr566:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 0)) (.mul 4 (.v 4))) (.v 8)) (.v 3))) (.mul 18 (.v 6))) (.mul 10 (.v 2))) (.v 5)
private noncomputable def fr567:FQ.R:=.le (.v 6) (.k 760)
private noncomputable def fr568:FQ.R:=.le (.v 4) (.k 1366)
private noncomputable def fr569:FQ.R:=.le (.v 5) (.k 3406)
private noncomputable def fr570:FQ.R:=.le (.add (.k 1109) (.k 1)) (.v 0)
private noncomputable def fr571:FQ.R:=.le (.add (.k 1109) (.k 1)) (.v 3)
private noncomputable def fr572:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr573:FQ.R:=.le (.add (.k 1366) (.k 1)) (.v 4)
private noncomputable def fr574:FQ.R:=.le (.add (.k 3351) (.k 1)) (.v 9)
private noncomputable def fr575:FQ.R:=.le (.add (.k 1108) (.k 1)) (.v 1)
private noncomputable def fr576:FQ.R:=.le (.v 5) (.k 3355)
private noncomputable def fr577:FQ.R:=.le (.add (.k 760) (.k 1)) (.v 1)
private noncomputable def fr578:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 190))
private noncomputable def fr579:FQ.R:=.le (.mul 4 (.add (.k 190) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr580:FQ.R:=.le (.add (.k 3355) (.k 1)) (.v 9)
private noncomputable def fr581:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 189))
private noncomputable def fr582:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr583:FQ.R:=.le (.v 1) (.k 760)
private noncomputable def fr584:FQ.R:=.le (.mul 4 (.add (.k 189) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr585:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr586:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 189))
private noncomputable def fr587:FQ.R:=.le (.mul 4 (.add (.k 189) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr588:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr589:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 4))
private noncomputable def fr590:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr591:FQ.R:=.le (.v 0) (.k 682)
private noncomputable def fr592:FQ.R:=.eq (.v 3) (.k 1024)
private noncomputable def fr593:FQ.R:=.le (.v 0) (.k 1109)
private noncomputable def fr594:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 1)
private noncomputable def fr595:FQ.R:=.le (.v 2) (.k 1109)
private noncomputable def fr596:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1771487005 (.sub (.v 0) (.v 1))) (.mul 1855349239 (.v 1))) (.mul (-1743283100) (.v 2))) (.mul 380208232 (.v 3))) (.mul 1059895330 (.sub (.v 4) (.v 5)))) (.mul (-1440087563) (.v 6))) (.mul (-280925635) (.sub (.v 7) (.v 5)))) (.mul 32641154 (.v 8))) (.mul 26199718 (.v 9))) (.mul 39216022 (.v 10))) (.mul 564 (.v 11))) (.mul 56066134 (.v 12))) (.mul 8522229 (.v 13))) (.mul 44664720 (.v 14))) (.k 0)
private noncomputable def fr597:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr598:FQ.R:=.le (.add (.sub (.v 2) (.mul 2 (.v 1))) (.k 1)) (.v 0)
private noncomputable def fr599:FQ.R:=.le (.v 0) (.sub (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr600:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr601:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr602:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr603:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr604:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr605:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1771487005 (.sub (.v 0) (.v 1))) (.mul 1855349239 (.v 1))) (.mul (-1743283100) (.v 2))) (.mul 380208232 (.v 3))) (.mul 1059895330 (.sub (.v 4) (.v 5)))) (.mul (-1440087563) (.v 6))) (.mul (-280925635) (.sub (.v 7) (.v 5)))) (.mul 32641154 (.v 8))) (.mul 2219054258 (.v 6))) (.mul 26199718 (.v 9))) (.mul 39216022 (.v 10))) (.mul (-568946921) (.v 11))) (.mul 564 (.v 12))) (.mul 56066134 (.v 13))) (.mul 8522229 (.v 14))) (.mul 44664720 (.v 15))) (.k 0)
private noncomputable def fr606:FQ.R:=.le (.v 7) (.k 1126)
private noncomputable def fr607:FQ.R:=.le (.add (.k 1126) (.k 1)) (.v 7)
private noncomputable def fr608:FQ.R:=.le (.k 1024) (.v 7)
private noncomputable def fr609:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 1024))
private noncomputable def fr610:FQ.R:=.le (.mul 2 (.add (.k 358) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr611:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr612:FQ.R:=.le (.v 4) (.k 718)
private noncomputable def fr613:FQ.R:=.le (.add (.k 718) (.k 1)) (.v 4)
private noncomputable def fr614:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr615:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 342))
private noncomputable def fr616:FQ.R:=.le (.v 9) (.k 1346)
private noncomputable def fr617:FQ.R:=.le (.add (.k 1346) (.k 1)) (.v 9)
private noncomputable def fr618:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 343))
private noncomputable def fr619:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 2)
private noncomputable def fr620:FQ.R:=.le (.v 10) (.k 1376)
private noncomputable def fr621:FQ.R:=.le (.add (.k 1376) (.k 1)) (.v 10)
private noncomputable def fr622:FQ.R:=.le (.mul 4 (.add (.k 343) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr623:FQ.R:=.le (.mul 4 (.add (.k 343) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr624:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr625:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 7)
private noncomputable def fr626:FQ.R:=.le (.v 7) (.k 1328)
private noncomputable def fr627:FQ.R:=.le (.v 8) (.k 1364)
private noncomputable def fr628:FQ.R:=.le (.v 9) (.k 1328)
private noncomputable def fr629:FQ.R:=.le (.v 10) (.k 1364)
private noncomputable def fr630:FQ.R:=.le (.add (.k 1328) (.k 1)) (.v 9)
private noncomputable def fr631:FQ.R:=.le (.v 10) (.k 1371)
private noncomputable def fr632:FQ.R:=.le (.add (.k 1371) (.k 1)) (.v 10)
private noncomputable def fr633:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr634:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr635:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr636:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr637:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr638:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr639:FQ.R:=.le (.v 2) (.k 684)
private noncomputable def fr640:FQ.R:=.le (.add (.k 684) (.k 1)) (.v 4)
private noncomputable def fr641:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr642:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 0)
private noncomputable def fr643:FQ.R:=.le (.v 1) (.k 684)
private noncomputable def fr644:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 342))
private noncomputable def fr645:FQ.R:=.le (.mul 2 (.add (.k 342) (.k 1))) (.sub (.v 4) (.v 6))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr119,fr125],[1,1]⟩,⟨[fr277,fr278],[1,1]⟩,⟨[fr125,fr119],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr124,fr125,fr126],[1,1,1]⟩,⟨[fr290,fr291,fr292],[4,1,1]⟩,⟨[fr290,fr291,fr293],[4,1,1]⟩,⟨[fr290,fr291,fr294],[4,1,1]⟩,⟨[fr361,fr362,fr126],[1,1,1]⟩,⟨[fr119,fr390,fr391],[2,1,1]⟩,⟨[fr361,fr125,fr126],[1,1,1]⟩,⟨[fr210,fr458,fr460],[1,1,(-1)]⟩,⟨[fr210,fr458,fr461],[1,1,(-1)]⟩,⟨[fr210,fr458,fr462],[1,1,1]⟩,⟨[fr124,fr468,fr469],[1,1,1]⟩,⟨[fr124,fr511,fr512],[1,1,1]⟩,⟨[fr119,fr577,fr578],[2,1,1]⟩,⟨[fr582,fr583,fr584],[2,1,1]⟩,⟨[fr585,fr577,fr586],[2,1,1]⟩,⟨[fr2,fr623,fr179],[2,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr246,fr279],[1,1]⟩,⟨[fr262,fr263],[1,1]⟩,⟨[fr263,fr262],[1,1]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr598,fr599],[1,1]⟩]
private theorem frk4:FQ.allOk 3 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr456,fr210,fr457,fr458,fr459],[2,1,1,2,1]⟩]
private theorem frk5:FQ.allOk 4 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr438,fr439,fr440,fr441,fr442],[1,(-4),4,4,4]⟩,⟨[fr463,fr262,fr464,fr465,fr466,fr467],[12,1,6,10,(-6),2]⟩,⟨[fr463,fr517,fr518,fr262,fr466,fr467],[2,5,(-1),1,(-1),2]⟩,⟨[fr24,fr463,fr588,fr589,fr590,fr591],[2,2,(-1),1,1,4]⟩,⟨[fr518,fr592,fr281,fr593,fr258,fr594],[4,8,1,4,4,8]⟩,⟨[fr463,fr518,fr319,fr641,fr642,fr643],[8,(-4),1,4,4,8]⟩]
private theorem frk6:FQ.allOk 5 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr160,fr3,fr50,fr7,fr161,fr162,fr163],[5,3,3,3,4,1,6]⟩,⟨[fr160,fr2,fr182,fr183,fr55,fr184],[2,1,1,1,(-3),1]⟩,⟨[fr160,fr7,fr162,fr196,fr197,fr179,fr198],[7,6,2,(-8),3,3,12]⟩,⟨[fr324,fr161,fr325,fr326,fr327,fr184,fr328],[10,12,(-6),1,10,(-6),2]⟩,⟨[fr160,fr3,fr50,fr161,fr162,fr377,fr334],[5,3,3,4,1,3,6]⟩,⟨[fr160,fr3,fr50,fr7,fr162,fr388,fr389],[5,3,3,3,1,(-4),6]⟩,⟨[fr160,fr3,fr50,fr162,fr388,fr377,fr410],[5,3,3,1,(-4),3,6]⟩,⟨[fr3,fr424,fr425,fr426,fr427],[4,4,4,1,4]⟩,⟨[fr2,fr363,fr471,fr472,fr473,fr55,fr474],[4,4,1,4,12,(-4),4]⟩,⟨[fr2,fr363,fr492,fr55,fr474,fr493,fr494],[1,1,(-1),(-1),1,1,3]⟩,⟨[fr3,fr7,fr161,fr369,fr162,fr371,fr233],[3,3,4,3,1,2,8]⟩,⟨[fr3,fr50,fr7,fr161,fr369,fr162,fr233],[3,2,3,4,1,1,6]⟩,⟨[fr160,fr3,fr50,fr161,fr162,fr334,fr377],[5,3,3,4,1,6,3]⟩]
private theorem frk7:FQ.allOk 6 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr3,fr50,fr37,fr229,fr230,fr231,fr232,fr233],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr160,fr50,fr229,fr231,fr182,fr334,fr55,fr335],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[fr3,fr369,fr230,fr231,fr370,fr371,fr372,fr199],[3,3,1,8,12,2,5,8]⟩,⟨[fr378,fr230,fr231,fr370,fr382,fr385,fr119],[4,4,12,8,(-3),12,12]⟩,⟨[fr3,fr369,fr230,fr231,fr34,fr403],[3,3,1,2,1,2]⟩,⟨[fr160,fr50,fr231,fr182,fr412,fr55,fr335,fr410],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[fr15,fr16,fr3,fr17,fr513,fr514,fr347,fr515],[14,4,2,2,2,6,1,2]⟩,⟨[fr160,fr50,fr229,fr231,fr182,fr55,fr335,fr334],[3,1,2,(-1),1,(-5),(-1),3]⟩,⟨[fr378,fr230,fr231,fr370,fr561,fr119,fr562],[4,4,12,8,3,12,12]⟩,⟨[fr160,fr3,fr50,fr230,fr231,fr370,fr573,fr334],[2,3,3,1,3,2,3,3]⟩,⟨[fr230,fr231,fr370,fr382,fr334,fr619,fr385,fr119],[4,12,8,(-3),4,4,12,12]⟩,⟨[fr3,fr636,fr161,fr369,fr162,fr637,fr638,fr639],[3,3,4,3,1,2,3,8]⟩]
private theorem frk8:FQ.allOk 7 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr7,fr15,fr16,fr3,fr17,fr18,fr19,fr20,fr21],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr24,fr50,fr51,fr52,fr53,fr54,fr55,fr56,fr57],[5,42,(-25),1,60,2,(-42),80,140]⟩,⟨[fr15,fr16,fr137,fr3,fr138,fr139,fr140,fr141,fr142],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr15,fr16,fr137,fr3,fr138,fr139,fr140,fr141,fr143],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr173,fr174,fr175,fr176,fr177,fr178,fr179,fr180],[14,4,12,8,(-3),6,6,12]⟩,⟨[fr15,fr16,fr137,fr3,fr138,fr139,fr141,fr224,fr225],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr7,fr15,fr16,fr3,fr17,fr18,fr19,fr347,fr21],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr7,fr15,fr16,fr3,fr17,fr18,fr19,fr348,fr21],[1,51,43,2,2,1,4,1,1]⟩,⟨[fr3,fr50,fr363,fr174,fr175,fr176,fr177,fr364],[12,8,4,4,12,8,(-3),12]⟩,⟨[fr378,fr137,fr379,fr380,fr381,fr176,fr382,fr383,fr119],[49,1,9,8,20,96,(-18),9,379]⟩,⟨[fr15,fr3,fr138,fr141,fr405,fr406,fr407,fr408,fr119],[32,8,8,(-4),(-8),(-1),4,20,24]⟩,⟨[fr15,fr16,fr137,fr3,fr138,fr139,fr141,fr509,fr510],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr15,fr16,fr3,fr138,fr139,fr140,fr141,fr509,fr516],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[fr3,fr50,fr363,fr174,fr175,fr176,fr553,fr554],[12,8,4,4,12,8,3,12]⟩,⟨[fr3,fr363,fr174,fr175,fr176,fr553,fr559,fr560,fr554],[12,12,4,12,8,5,8,8,20]⟩,⟨[fr378,fr379,fr380,fr381,fr176,fr561,fr575,fr576,fr119],[20,4,4,8,40,7,4,4,164]⟩,⟨[fr173,fr174,fr175,fr176,fr553,fr178,fr179,fr595],[14,4,12,8,3,6,6,12]⟩,⟨[fr379,fr380,fr381,fr176,fr382,fr334,fr619,fr383,fr119],[5,5,11,54,(-10),27,28,5,210]⟩]
private theorem frk9:FQ.allOk 8 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr15,fr3,fr17,fr396,fr397,fr398,fr399,fr400,fr401,fr402],[5,2,2,13,26,1,9,13,3,19]⟩,⟨[fr378,fr15,fr563,fr564,fr565,fr566,fr567,fr568,fr569,fr570],[20,40,20,40,5,4,72,40,4,180]⟩,⟨[fr15,fr3,fr17,fr608,fr513,fr396,fr609,fr610,fr611,fr612],[14,2,2,12,6,(-6),1,6,6,16]⟩,⟨[fr3,fr633,fr363,fr174,fr175,fr176,fr177,fr634,fr180,fr635],[3,1,3,1,4,4,(-1),2,4,1]⟩]
private theorem frk10:FQ.allOk 9 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr3,fr351,fr352,fr353,fr354,fr355,fr356,fr357,fr258,fr358,fr359,fr360],[315,315,105,480,540,(-80),8,144,208,170,8,125]⟩,⟨[fr3,fr24,fr351,fr352,fr353,fr354,fr550,fr356,fr358,fr551,fr552,fr360],[315,80,315,105,480,540,80,8,170,144,8,125]⟩,⟨[fr3,fr24,fr351,fr352,fr353,fr624,fr354,fr355,fr625,fr626,fr627,fr180],[292,80,292,92,316,80,584,(-139),8,8,32,236]⟩]
private theorem frk11:FQ.allOk 11 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,43491500,528747950,33047200,30000,25212000,189024500,162039550,547179250,162009550,676561100,(-397158100),52997500,37130900,23286100]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr6,fr7,fr27,fr9,fr29,fr30,fr59,fr60],[1,43491500,52997500,37130900,417647400,2011522000,33017200,189024500,709158800,258943700,709158800,69858250,23286100,25212000,676651100]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr5,fr38,fr69,fr27,fr70,fr71,fr72,fr73],[1,43491500,52997500,37130900,399571200,1352947100,33017200,25212000,189024500,331109800,986178700,345541300,709158800,177289650,23286100]⟩,⟨[fr209,fr1,fr2,fr15,fr210,fr5,fr6,fr43,fr69,fr9,fr10,fr11,fr12,fr13,fr14],[1,15000005000,1145444700,340723200,4429400,25079400,233100800,373896850,60000,373836850,630725400,(-356606300),51416600,12150400,33147400]⟩,⟨[fr209,fr1,fr22,fr23,fr34,fr2,fr210,fr6,fr7,fr27,fr9,fr29,fr30,fr59,fr60],[1,15000005000,51416600,12150400,457791500,1949164000,4429400,233100800,747733700,172933900,747733700,68529775,33147400,25079400,630785400]⟩,⟨[fr209,fr1,fr22,fr23,fr37,fr15,fr210,fr63,fr38,fr64,fr27,fr9,fr10,fr65,fr66],[1,15000005000,51416600,12150400,651972300,1740549200,4429400,290828700,32465600,8359800,651912300,246145700,1132373400,(-172764575),33147400]⟩,⟨[fr209,fr1,fr22,fr23,fr37,fr15,fr210,fr63,fr38,fr64,fr27,fr9,fr10,fr67,fr68],[1,15000005000,51416600,12150400,651972300,1740549200,4429400,290828700,32465600,8359800,651912300,246145700,1132373400,172764575,33147400]⟩,⟨[fr209,fr1,fr22,fr23,fr34,fr2,fr210,fr5,fr38,fr69,fr27,fr70,fr71,fr72,fr73],[1,15000005000,51416600,12150400,408564400,1367605700,4429400,25079400,233100800,281532100,969894700,349253300,747733700,156021000,33147400]⟩,⟨[fr536,fr1,fr2,fr15,fr218,fr210,fr12,fr5,fr6,fr7,fr9,fr10,fr11,fr13,fr14],[5,638915615,5008809025,5435009840,7021,72648400,50000,125215750,841085710,3022853547,3022846526,3859631424,(-1713786051),271575165,124786595]⟩,⟨[fr536,fr1,fr23,fr34,fr2,fr210,fr12,fr5,fr38,fr69,fr27,fr70,fr71,fr72,fr73],[1,127783123,54315033,718108564,1055580930,14529680,10000,25043150,168217142,268133617,658387026,503801093,604567901,183562989,24957319]⟩]
private theorem frk12:FQ.allOk 14 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr0,fr1,fr22,fr23,fr15,fr24,fr3,fr25,fr26,fr27,fr9,fr10,fr28,fr29,fr30,fr31],[9,391423500,476977500,334178100,7562782050,2151383350,297154800,132395750,604957000,1680407450,1811217850,8375166800,4974177100,(-2103654725),209574900,94512250]⟩,⟨[fr0,fr1,fr22,fr23,fr15,fr3,fr7,fr27,fr9,fr10,fr32,fr28,fr29,fr30,fr33,fr31],[27,1174270500,1430932500,1002534300,17166394150,891464400,8368175100,8218720350,12340047600,14776816850,3403620000,21641472850,(-6840547175),628724700,132395750,283536750]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr33,fr36],[1,43491500,52997500,37130900,123507400,679358900,33017200,1054831100,189024500,204918800,763183700,457038800,(-478567300),23286100,8404000,1180891100]⟩,⟨[fr0,fr1,fr22,fr23,fr37,fr2,fr15,fr24,fr3,fr35,fr38,fr10,fr29,fr30,fr39,fr40],[1,43491500,52997500,37130900,110291200,168295200,936640900,204918800,33017200,126060000,354579400,1433011100,(-225364525),23286100,165554900,12606000]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr15,fr3,fr35,fr6,fr7,fr9,fr10,fr29,fr30,fr41],[1,43491500,52997500,37130900,189030000,420415200,590118500,33017200,378180000,189024500,709158800,709158800,424531100,(-225364525),23286100,12606000]⟩,⟨[fr0,fr1,fr22,fr23,fr15,fr42,fr3,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr44,fr45],[1,43491500,52997500,37130900,432640900,120000,33017200,99593600,270491800,168175200,1054951100,(-225364525),23286100,81467300,189030000,12606000]⟩,⟨[fr0,fr1,fr22,fr23,fr3,fr35,fr43,fr38,fr27,fr29,fr30,fr39,fr46,fr47,fr48,fr49],[107,4653590500,5670732500,3973006300,3532840400,194333552000,27296603600,37939995800,108832788700,(-53254402250),2491612700,17714374300,2429169400,73348496300,2160654800,70634170400]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr46,fr58],[1,43491500,52997500,37130900,102497400,977830000,33017200,1008480000,189024500,204918800,763183700,457038800,(-245291750),23286100,12606000,79708900]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr6,fr7,fr27,fr9,fr29,fr30,fr33,fr46,fr61],[9,391423500,476977500,334178100,1090556600,15859830000,297154800,1701220500,1844269200,6868653300,4113349200,649734250,209574900,67232000,12606000,9367419900]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr62],[1,43491500,52997500,37130900,274908500,586656700,33017200,882420000,189024500,204918800,418361500,457038800,172411100,(-225364525),23286100,12606000]⟩,⟨[fr0,fr1,fr22,fr23,fr15,fr3,fr25,fr63,fr64,fr27,fr9,fr10,fr32,fr28,fr65,fr66],[6,260949000,317985000,222785400,2433264200,198103200,9503625,2020870200,47256125,4113159550,1400578050,2791258175,9503625,4199052175,(-1087395650),139716600]⟩,⟨[fr0,fr1,fr22,fr23,fr37,fr15,fr16,fr3,fr25,fr63,fr64,fr9,fr10,fr32,fr67,fr68],[6,260949000,317985000,222785400,85892625,10831368550,4113159550,198103200,9503625,2020870200,47256125,1400578050,6990310350,9503625,1087395650,139716600]⟩,⟨[fr74,fr75,fr76,fr34,fr2,fr16,fr3,fr4,fr5,fr6,fr79,fr81,fr82,fr29,fr88,fr84],[3,158992500,111392700,4157234700,621357200,197703100,775702700,676651100,75636000,567073500,2127476400,130474500,4139871700,40411975,69858300,2804127500]⟩,⟨[fr74,fr75,fr76,fr34,fr2,fr16,fr3,fr4,fr5,fr38,fr79,fr81,fr89,fr90,fr91,fr92],[3,158992500,111392700,2821490500,4559631700,1331850100,775702700,676651100,75636000,567073500,993329400,130474500,1468383300,1335744200,169162925,69858300]⟩,⟨[fr74,fr1,fr2,fr3,fr5,fr43,fr38,fr69,fr8,fr112,fr113,fr114,fr115,fr110,fr49,fr116],[1,43491500,1421468500,33017200,25212000,1054700100,189024500,65000,331044800,(-397153100),532952600,52997500,37130900,23286100,1677261300,676586100]⟩,⟨[fr74,fr1,fr34,fr15,fr3,fr4,fr5,fr6,fr97,fr113,fr114,fr115,fr110,fr117,fr118,fr119],[1,43491500,1385744900,1094358500,231626250,198609050,25212000,189024500,494295900,532952600,52997500,37130900,23286100,1402063750,709158800,326136550]⟩,⟨[fr74,fr1,fr34,fr3,fr4,fr5,fr6,fr43,fr97,fr113,fr114,fr115,fr110,fr49,fr118,fr120],[3,130474500,1353107200,694878750,595827150,75636000,567073500,2804127500,80823950,1598857800,158992500,111392700,69858300,2325179500,2127476400,3227781600]⟩,⟨[fr74,fr1,fr34,fr2,fr3,fr5,fr69,fr121,fr112,fr113,fr114,fr115,fr110,fr49,fr122,fr123],[1,43491500,1385744900,366768400,33017200,25212000,676651100,709158800,279433000,532952600,52997500,37130900,23286100,1677261300,1385809900,189024500]⟩,⟨[fr74,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr97,fr113,fr114,fr115,fr110,fr127,fr118,fr128],[3,130474500,1353107200,3227781600,694878750,595827150,75636000,567073500,80823950,1598857800,158992500,111392700,69858300,2325179500,2127476400,2804127500]⟩,⟨[fr209,fr1,fr22,fr23,fr37,fr15,fr24,fr210,fr25,fr26,fr27,fr9,fr10,fr29,fr30,fr31],[9,135000045000,462749400,109353600,5388104950,18502863500,2217763150,39864600,109164200,691916200,1378082300,1744175350,13980063000,(-2186331575),298326600,116550400]⟩,⟨[fr209,fr1,fr22,fr23,fr2,fr210,fr35,fr38,fr79,fr64,fr27,fr9,fr29,fr30,fr39,fr36],[1,15000005000,51416600,12150400,480401100,4429400,1132373400,155981700,43796500,8359800,1132313400,246145700,(-455857925),33147400,123516100,1132373400]⟩,⟨[fr209,fr1,fr22,fr23,fr37,fr2,fr15,fr24,fr210,fr35,fr38,fr10,fr29,fr30,fr39,fr40],[1,15000005000,51416600,12150400,67406800,242586300,847139500,246145700,4429400,125397000,373866850,1383167400,(-214563575),33147400,140766050,12539700]⟩,⟨[fr209,fr1,fr22,fr23,fr34,fr2,fr15,fr210,fr35,fr6,fr7,fr9,fr10,fr29,fr30,fr41],[1,15000005000,51416600,12150400,188035500,493380300,587048900,4429400,376191000,233100800,747733700,747733700,379991400,(-214563575),33147400,12539700]⟩,⟨[fr209,fr1,fr22,fr23,fr15,fr42,fr210,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr44,fr45],[1,15000005000,51416600,12150400,345791500,120000,4429400,66197900,252633700,242466300,1007096400,(-214563575),33147400,19532900,188035500,12539700]⟩,⟨[fr209,fr1,fr22,fr23,fr2,fr210,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr46,fr47,fr48],[1,15000005000,51416600,12150400,447607880,4429400,1464932800,233100800,15267300,905400300,381500500,(-389261725),33147400,18311660,467914200,11543920]⟩,⟨[fr209,fr1,fr22,fr23,fr34,fr2,fr210,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr46,fr58],[1,15000005000,51416600,12150400,144299000,920908600,4429400,1003176000,233100800,246145700,674521900,496939700,(-244962725),33147400,12539700,121596600]⟩,⟨[fr209,fr1,fr22,fr23,fr34,fr2,fr210,fr6,fr7,fr27,fr9,fr29,fr30,fr46,fr33,fr61],[3,45000015000,154249800,36451200,488629000,5103469800,13288200,699302400,738437100,2023565700,1490819100,212555825,99442200,4179900,22292800,2979130200]⟩,⟨[fr209,fr1,fr22,fr23,fr34,fr2,fr210,fr35,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr62],[1,15000005000,51416600,12150400,273496400,658713400,4429400,877779000,233100800,246145700,416127100,496939700,129197400,(-214563575),33147400,12539700]⟩,⟨[fr211,fr75,fr76,fr2,fr77,fr210,fr38,fr79,fr69,fr81,fr82,fr185,fr212,fr83,fr214,fr215],[1,51416600,12150400,489877100,875865200,4429400,32465600,526611900,256508200,15000005000,14459566200,1141789400,8359800,33147400,246145700,10886575]⟩,⟨[fr211,fr75,fr76,fr37,fr2,fr3,fr4,fr5,fr38,fr79,fr81,fr82,fr185,fr29,fr88,fr84],[1,51416600,12150400,349821700,737700600,205832400,210261800,25079400,233100800,281532100,15000005000,16375557200,545822000,15964325,33147400,957995500]⟩,⟨[fr211,fr75,fr76,fr2,fr3,fr5,fr38,fr79,fr81,fr82,fr185,fr217,fr89,fr93,fr91,fr92],[1,51416600,12150400,2381567900,93815700,25079400,233100800,281532100,15000005000,15305545000,993888800,98245100,845978800,237805000,139486225,33147400]⟩,⟨[fr211,fr1,fr37,fr2,fr218,fr210,fr5,fr38,fr69,fr121,fr97,fr133,fr113,fr114,fr115,fr110],[9,135000045000,8060793300,9295790700,675657750,39864600,225714600,2097907200,507365700,1013211600,371918800,6763968250,4863949200,462749400,109353600,298326600]⟩]
private theorem frk13:FQ.allOk 15 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr211,fr1,fr75,fr76,fr15,fr3,fr4,fr5,fr6,fr185,fr113,fr148,fr149,fr220,fr118,fr221],[3,45000015000,154249800,36451200,8386940000,2663015000,2676303200,75238200,699302400,2686931100,1621316400,(-463486475),99442200,4919504300,2243201100,6136553400]⟩,⟨[fr211,fr1,fr75,fr76,fr37,fr2,fr210,fr5,fr6,fr113,fr148,fr149,fr220,fr118,fr222,fr49],[1,15000005000,51416600,12150400,895643700,1776230100,4429400,25079400,233100800,540438800,68529775,33147400,747733700,747733700,630785400,1668401300]⟩,⟨[fr211,fr1,fr75,fr37,fr2,fr3,fr4,fr5,fr6,fr185,fr113,fr154,fr14,fr155,fr228,fr118],[1,15000005000,51416600,1026285100,1977228200,205832400,210261800,25079400,233100800,827354100,540438800,15964325,12150400,33147400,957995500,747733700]⟩,⟨[fr243,fr1,fr2,fr3,fr12,fr5,fr6,fr7,fr8,fr9,fr10,fr71,fr11,fr13,fr14,fr42],[1,15000000020,801209940,8436301,15000010000,25124449,217959104,411172985,323270665,411180005,646516371,7020,(-370167255),51980458,9375383,40959376]⟩,⟨[fr243,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr71,fr11,fr13,fr14,fr82,fr155],[1,15000000020,801209940,8436301,25124449,217959104,411172985,323270665,411180005,646516371,7020,(-370167255),51980458,9375383,15000010000,40959376]⟩,⟨[fr243,fr1,fr75,fr34,fr2,fr3,fr12,fr6,fr8,fr29,fr30,fr49,fr153,fr59,fr60],[1,15000000020,51980458,646509351,1036546306,8436301,15000010000,217959104,734457690,69085524,9375383,2115392752,40959376,25124449,646516371]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr12,fr5,fr38,fr79,fr69,fr27,fr70,fr71,fr72,fr73,fr265],[6,90000000120,311882748,10625981856,50617806,90000060000,150746694,1307754624,76943866,1714293026,8285802246,2164805200,4406746140,1347442785,56252298,245756256]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr5,fr38,fr79,fr69,fr27,fr70,fr71,fr72,fr73,fr82,fr155],[6,90000000120,311882748,10625981856,50617806,150746694,1307754624,76943866,1714293026,8285802246,2164805200,4406746140,1347442785,56252298,90000060000,245756256]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr12,fr5,fr38,fr79,fr69,fr27,fr70,fr71,fr73,fr266,fr267],[6,90000000120,311882748,10625981856,50617806,90000060000,150746694,1307754624,76943866,1714293026,8285802246,2164805200,4406746140,56252298,1101686529,245756256]⟩,⟨[fr345,fr1,fr2,fr3,fr12,fr5,fr6,fr7,fr8,fr9,fr10,fr71,fr11,fr13,fr14,fr42],[2,61558114,1161845667,15217174,20000,50243038,335387964,380208041,1090384571,380222083,1291005118,14042,(-741004652),103765642,18290858,82624032]⟩,⟨[fr345,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr71,fr11,fr13,fr14,fr82,fr155],[2,61558114,1161845667,15217174,50243038,335387964,380208041,1090384571,380222083,1291005118,14042,(-741004652),103765642,18290858,20000,82624032]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr6,fr7,fr27,fr9,fr29,fr30,fr153,fr59,fr60],[1,30779057,51882821,444889033,1972231204,7608587,10000,167693982,735310348,200606505,735310348,68748303,9145429,41312016,25121519,645502559]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr4,fr12,fr5,fr38,fr69,fr27,fr71,fr72,fr73,fr265],[3,92337171,155648463,111056755,4958216104,268405936,245580175,30000,75364557,503081946,1199767152,4031360903,2451511219,675418809,27436287,123936048]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr4,fr5,fr38,fr69,fr27,fr71,fr72,fr73,fr82,fr155],[3,92337171,155648463,111056755,4958216104,268405936,245580175,75364557,503081946,1199767152,4031360903,2451511219,675418809,27436287,30000,123936048]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr5,fr38,fr69,fr27,fr70,fr71,fr73,fr266,fr267],[1,30779057,51882821,200739035,1570878643,7608587,10000,25121519,167693982,399922384,1180066851,245580175,735310348,9145429,183827587,41312016]⟩,⟨[fr536,fr1,fr23,fr37,fr15,fr16,fr24,fr210,fr12,fr25,fr26,fr9,fr10,fr29,fr30,fr31],[36,4600192428,1955341188,13279700282,71866934924,8422754048,6946167298,523068480,360000,565119116,2247290536,5829114994,54757135992,(-7579446515),898463484,336434284]⟩,⟨[fr536,fr1,fr23,fr37,fr15,fr16,fr24,fr210,fr12,fr26,fr9,fr10,fr29,fr30,fr33,fr31],[108,13800577284,5866023564,44360053774,242726522340,38831120928,3884928414,1569205440,1080000,13523301000,7315200894,177834266760,(-24998816009),2695390452,565119116,1009302852]⟩,⟨[fr536,fr1,fr23,fr34,fr2,fr210,fr12,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr33,fr36],[12,1533397476,651780396,274850348,9689919780,174356160,120000,13770983520,2018605704,1244458812,11492596920,4249636812,(-5848407611),299487828,100172600,15273572520]⟩,⟨[fr536,fr1,fr23,fr37,fr2,fr15,fr24,fr210,fr12,fr35,fr38,fr10,fr29,fr30,fr39,fr40],[4,511132492,217260132,837365980,400833620,4520150832,414819604,58118720,40000,500863000,1209135802,6092916840,(-843625827),99829276,536267234,50086300]⟩,⟨[fr536,fr1,fr23,fr15,fr24,fr210,fr12,fr38,fr8,fr9,fr10,fr29,fr30,fr39,fr44,fr45],[4,511132492,217260132,3045477632,28084,58118720,40000,744329592,400833620,264389400,4590327840,(-843625827),99829276,71461024,751294500,50086300]⟩,⟨[fr536,fr1,fr23,fr210,fr12,fr35,fr38,fr27,fr29,fr30,fr39,fr46,fr539,fr49,fr137,fr540],[348,44468526804,18901631484,5056328640,3480000,633421982234,105194814774,429781649330,(-128297997929),8685147012,46655249358,9847763198,10980510196,149982596446,322232512800,154399073606]⟩,⟨[fr536,fr1,fr23,fr34,fr2,fr210,fr12,fr35,fr38,fr10,fr29,fr30,fr39,fr46,fr49,fr541],[4,511132492,217260132,5172990020,193423818,58118720,40000,4715176802,1209135802,82560840,(-843625827),99829276,536267234,50086300,6498835168,708272802]⟩,⟨[fr536,fr1,fr23,fr34,fr210,fr12,fr35,fr6,fr38,fr8,fr27,fr29,fr30,fr46,fr49,fr443],[4,511132492,217260132,3241595432,58118720,40000,4006904000,213285988,459582580,1499106444,514848984,(-843625827),99829276,50086300,6149107864,82560840]⟩,⟨[fr536,fr1,fr23,fr2,fr210,fr12,fr6,fr29,fr30,fr46,fr539,fr127,fr542,fr118,fr251,fr252],[4,511132492,217260132,4933368872,58118720,40000,672868568,(-857385967),99829276,51462314,2752028,6663956848,4116985120,2418271604,5248670790,9622995564]⟩,⟨[fr536,fr1,fr23,fr2,fr15,fr210,fr12,fr35,fr6,fr7,fr9,fr10,fr29,fr30,fr46,fr543],[300,38334936900,16294509900,300526800292,326100309560,4358904000,3000000,2246720,50465142600,181369246940,181369808620,231578727960,(-25707492865),7487195700,28084,7512888832]⟩,⟨[fr536,fr1,fr23,fr34,fr2,fr210,fr12,fr35,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr62],[4,511132492,217260132,1092426456,2063125580,58118720,40000,3506041000,672868568,414819604,1662291960,1416545604,1084286840,(-843625827),99829276,50086300]⟩,⟨[fr536,fr1,fr23,fr15,fr210,fr12,fr25,fr63,fr64,fr27,fr9,fr10,fr32,fr28,fr65,fr66],[12,1533397476,651780396,4813178596,174356160,120000,48192087,4040284908,84108571,8134460846,2111916378,6223377769,48192087,8568273881,(-1965758365),299487828]⟩,⟨[fr536,fr1,fr23,fr37,fr15,fr16,fr210,fr12,fr25,fr63,fr64,fr9,fr10,fr32,fr67,fr68],[12,1533397476,651780396,433813035,21949726358,8134460846,174356160,120000,48192087,4040284908,84108571,2111916378,14791651650,48192087,1965758365,299487828]⟩,⟨[fr544,fr76,fr34,fr2,fr16,fr77,fr3,fr4,fr13,fr5,fr38,fr79,fr81,fr82,fr83,fr84],[1,54315033,1376495580,1161158904,879119375,382882545,115154375,129684055,10000,25043150,168217142,268133617,127783123,1208734067,24957319,734251956]⟩,⟨[fr544,fr76,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr79,fr81,fr89,fr90,fr29,fr88],[4,217260132,3097543816,5539603200,1474437260,971127560,1029246280,40000,100172600,672868568,1072534468,511132492,1039079380,2408438504,171860313,99829276]⟩,⟨[fr544,fr76,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr79,fr81,fr89,fr90,fr91,fr92],[4,217260132,3097543816,5539603200,1474437260,971127560,1029246280,40000,100172600,672868568,1072534468,511132492,1039079380,2408438504,127627515,99829276]⟩,⟨[fr544,fr1,fr15,fr3,fr4,fr13,fr5,fr6,fr7,fr8,fr112,fr113,fr115,fr110,fr545,fr119],[1,127783123,1421721504,757397999,771927679,10000,25043150,168217142,771927679,1376495580,(-342755796),387552968,54315033,24957319,1543848327,1904052422]⟩]
private theorem frk14:FQ.allOk 15 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr544,fr1,fr34,fr3,fr4,fr13,fr5,fr6,fr43,fr112,fr113,fr115,fr110,fr49,fr118,fr120],[1,127783123,514616109,242781890,257311570,10000,25043150,168217142,861879471,171860313,387552968,54315033,24957319,636742932,604567901,1016291485]⟩,⟨[fr544,fr1,fr34,fr210,fr13,fr5,fr69,fr112,fr113,fr115,fr110,fr49,fr545,fr122,fr123,fr546],[1,127783123,1376495580,14529680,10000,25043150,1169128614,429171883,387552968,54315033,24957319,1665989212,397193904,564560713,168217142,604567901]⟩,⟨[fr544,fr1,fr34,fr2,fr210,fr13,fr5,fr43,fr38,fr8,fr112,fr113,fr115,fr110,fr49,fr547],[1,127783123,771927679,1505562898,14529680,10000,25043150,336434284,168217142,268133617,429171883,387552968,54315033,24957319,1665989212,771934710]⟩,⟨[fr544,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr97,fr113,fr115,fr110,fr127,fr118,fr128],[2,255566246,1029232218,2032582970,313703467,342762827,20000,50086300,336434284,171860313,775105936,108630066,49914638,1273485864,1209135802,1723758942]⟩,⟨[fr544,fr1,fr76,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr79,fr113,fr148,fr149,fr151],[4,511132492,217260132,2058464436,4065165940,971127560,1029246280,40000,100172600,672868568,128700124,2546971728,1550211872,171860313,99829276,3447517884]⟩,⟨[fr544,fr1,fr76,fr34,fr13,fr113,fr555,fr188,fr49,fr165,fr118,fr558,fr580,fr179,fr120,fr579],[4,511132492,217260132,3087710716,40000,1550211872,429171883,99829276,6663956848,2418271604,1072534468,3087738840,100172600,58118720,7152904780,672868568]⟩,⟨[fr544,fr1,fr76,fr34,fr210,fr13,fr113,fr555,fr188,fr49,fr165,fr118,fr558,fr580,fr572,fr579],[4,511132492,217260132,3087710716,7152904780,40000,1550211872,429171883,99829276,6663956848,2418271604,1072534468,3087738840,100172600,7094786060,672868568]⟩,⟨[fr544,fr2,fr15,fr210,fr13,fr5,fr6,fr157,fr200,fr201,fr153,fr205,fr98,fr118,fr214,fr393],[12,12021141660,17060995536,174356160,120000,300517800,2018605704,9263216520,3628370632,511132492,299487828,(-1028288481),651780396,7254814812,16517946960,18526348668]⟩,⟨[fr544,fr34,fr3,fr4,fr13,fr5,fr6,fr200,fr201,fr153,fr205,fr98,fr118,fr214,fr49,fr120],[12,6175393308,2913382680,3087738840,120000,300517800,2018605704,3628370632,511132492,299487828,515580939,651780396,7254814812,10342553652,7640915184,12195497820]⟩,⟨[fr544,fr34,fr2,fr3,fr4,fr13,fr5,fr79,fr200,fr201,fr153,fr205,fr98,fr122,fr123,fr411],[12,6175393308,12195497820,2913382680,3087738840,120000,300517800,7640915184,3628370632,511132492,299487828,515580939,651780396,386100372,2018605704,10342553652]⟩,⟨[fr596,fr1,fr2,fr3,fr12,fr5,fr6,fr7,fr8,fr9,fr10,fr71,fr11,fr13,fr14,fr42],[1,32641154,541891126,83862234,564,26199718,39216022,210491684,568446013,210507683,661133867,15999,(-380192233),56066134,8522229,44664720]⟩,⟨[fr596,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr71,fr11,fr13,fr14,fr82,fr155],[1,32641154,541891126,83862234,26199718,39216022,210491684,568446013,210507683,661133867,15999,(-380192233),56066134,8522229,564,44664720]⟩,⟨[fr596,fr1,fr75,fr2,fr3,fr12,fr5,fr38,fr79,fr69,fr27,fr70,fr71,fr72,fr73,fr265],[6,195846924,336396804,10628826036,503173404,3384,157198308,235296132,764006210,3439219696,8640525378,527583506,4673818170,1436442873,51133374,267988320]⟩,⟨[fr596,fr1,fr75,fr2,fr3,fr5,fr38,fr79,fr69,fr27,fr70,fr71,fr72,fr73,fr82,fr155],[6,195846924,336396804,10628826036,503173404,157198308,235296132,764006210,3439219696,8640525378,527583506,4673818170,1436442873,51133374,3384,267988320]⟩,⟨[fr596,fr1,fr75,fr2,fr3,fr12,fr5,fr38,fr79,fr69,fr27,fr70,fr71,fr73,fr266,fr267],[6,195846924,336396804,10628826036,503173404,3384,157198308,235296132,764006210,3439219696,8640525378,527583506,4673818170,51133374,1168454553,267988320]⟩]
private theorem frk15:FQ.allOk 15 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr74,fr75,fr76,fr34,fr2,fr16,fr77,fr3,fr5,fr78,fr38,fr79,fr80,fr81,fr82,fr83,fr84],[1,52997500,37130900,1385744850,1712918050,1346151600,676651700,33017200,25211950,50,189024500,331109650,50,43491500,928856100,23286100,709158600]⟩,⟨[fr74,fr75,fr76,fr34,fr2,fr15,fr85,fr3,fr4,fr5,fr38,fr80,fr81,fr82,fr86,fr83,fr87],[3,158992500,111392700,4157234700,1545305100,249232300,1351366700,1336528200,1237476600,75636000,567073500,331109800,130474500,1896569700,111249825,69858300,1682476500]⟩,⟨[fr74,fr75,fr76,fr34,fr2,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr81,fr82,fr29,fr88,fr87],[3,158992500,111392700,4157234700,1545305100,627281300,973317700,1336528200,1237476600,75636000,567073500,709158800,130474500,1896569700,320824725,69858300,1682476500]⟩,⟨[fr74,fr75,fr76,fr34,fr2,fr16,fr3,fr6,fr78,fr79,fr80,fr81,fr89,fr90,fr93,fr94,fr95],[1,52997500,37130900,1241683200,1989532800,1018526500,33017200,189024500,25212000,633522800,25212000,43491500,489461100,118849700,979195100,149728525,23286100]⟩,⟨[fr74,fr75,fr76,fr34,fr2,fr16,fr3,fr6,fr78,fr79,fr80,fr81,fr89,fr90,fr93,fr96,fr88],[1,52997500,37130900,1241683200,1989532800,1018526500,33017200,189024500,25212000,633522800,25212000,43491500,489461100,118849700,979195100,149728525,23286100]⟩,⟨[fr74,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr79,fr82,fr97,fr13,fr98,fr102,fr100,fr103],[3,130474500,4157234700,423654100,694878750,595827150,75636000,567073500,197703100,2325179500,4009397200,80823950,158992500,111392700,1402063750,69858300,1402063750]⟩,⟨[fr74,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr79,fr82,fr97,fr107,fr105,fr14,fr106,fr103],[3,130474500,4157234700,423654100,694878750,595827150,75636000,567073500,197703100,2325179500,4009397200,80823950,1402063750,158992500,111392700,69858300,1402063750]⟩,⟨[fr74,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr79,fr82,fr97,fr111,fr105,fr109,fr110,fr103],[3,130474500,4157234700,423654100,694878750,595827150,75636000,567073500,197703100,2325179500,4009397200,80823950,1402063750,158992500,111392700,69858300,1402063750]⟩,⟨[fr74,fr34,fr2,fr3,fr4,fr5,fr38,fr79,fr8,fr81,fr97,fr133,fr134,fr135,fr131,fr136,fr103],[3,3371713200,1482339900,694878750,595827150,75636000,567073500,207807900,785521500,130474500,80823950,1058685800,158992500,111392700,451457100,69858300,479960100]⟩,⟨[fr74,fr1,fr76,fr34,fr15,fr3,fr5,fr6,fr38,fr80,fr82,fr144,fr145,fr146,fr65,fr13,fr147],[4,173966000,148523600,3790401300,843296450,3637225400,100848000,150823075,605274925,542028450,2457403100,1752578300,256523750,(-2294606750),479071050,211990000,93144400]⟩,⟨[fr74,fr1,fr75,fr76,fr34,fr15,fr3,fr4,fr5,fr6,fr80,fr82,fr144,fr146,fr148,fr149,fr150],[9,391423500,476977500,334178100,10123738400,3025818700,8073512500,220489300,226908000,1701220500,2127476400,7014247800,3777934200,(-5905410600),1105471025,209574900,1429968500]⟩,⟨[fr74,fr1,fr75,fr76,fr34,fr2,fr3,fr4,fr5,fr6,fr80,fr82,fr144,fr146,fr148,fr149,fr151],[6,260949000,317985000,222785400,5740552700,3025818700,3365129200,1155599100,151272000,1134147000,1418317600,1650346500,1005713450,(-2424031050),484829125,139716600,1568203250]⟩,⟨[fr74,fr1,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr80,fr82,fr144,fr146,fr152,fr13,fr98,fr153],[1,43491500,973252700,102609500,121040800,858001600,25212000,56945050,132079450,148333300,588698400,412492200,(-560825500),106941575,52997500,37130900,23286100]⟩,⟨[fr74,fr1,fr75,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr80,fr82,fr144,fr146,fr154,fr14,fr155],[1,43491500,52997500,973252700,102609500,121040800,858001600,25212000,56945050,132079450,148333300,588698400,412492200,(-560825500),106941575,37130900,23286100]⟩,⟨[fr74,fr1,fr76,fr34,fr16,fr3,fr78,fr79,fr80,fr156,fr146,fr157,fr113,fr158,fr13,fr95,fr159],[81,3522811500,3007602900,71977642550,21786520300,2674393200,1191561750,12613361550,12107466250,34823081350,97806390800,22337704300,99489616800,(-18932892525),4292797500,1886174100,850610250]⟩,⟨[fr74,fr1,fr76,fr3,fr38,fr156,fr146,fr113,fr158,fr13,fr95,fr39,fr164,fr165,fr49,fr166,fr167],[3,130474500,111392700,99051600,1063738200,1223126300,4829054900,6364462400,(-997688975),158992500,69858300,496664700,37818000,2934108400,5031783900,1286381600,781496000]⟩,⟨[fr74,fr1,fr76,fr34,fr3,fr38,fr146,fr113,fr158,fr13,fr95,fr39,fr168,fr169,fr164,fr49,fr170],[1,43491500,37130900,406622450,33017200,354579400,325324100,1183600800,(-225364525),52997500,23286100,165554900,244003850,611563150,12606000,1065698150,656302900]⟩,⟨[fr74,fr1,fr76,fr34,fr2,fr85,fr3,fr38,fr146,fr113,fr158,fr13,fr95,fr39,fr164,fr49,fr171],[1,43491500,37130900,1385744900,1223126300,228519400,33017200,354579400,(-102459400),328033800,95473100,52997500,23286100,165554900,12606000,1677261300,1283350500]⟩,⟨[fr74,fr1,fr76,fr34,fr2,fr3,fr6,fr146,fr157,fr113,fr158,fr13,fr95,fr164,fr127,fr172,fr118],[1,43491500,37130900,1385744900,367559300,33017200,189024500,325324100,855567000,1183600800,(-225364525),52997500,23286100,12606000,(-1745006700),199264100,709158800]⟩,⟨[fr74,fr1,fr76,fr34,fr2,fr85,fr3,fr38,fr146,fr113,fr158,fr13,fr95,fr39,fr181,fr49,fr171],[1,43491500,37130900,1889984900,1727366300,102459400,33017200,354579400,(-228519400),75913800,190018100,52997500,23286100,165554900,12606000,1929381300,1661530500]⟩,⟨[fr74,fr1,fr76,fr34,fr15,fr3,fr38,fr185,fr156,fr146,fr113,fr158,fr13,fr95,fr39,fr186,fr187],[1,43491500,37130900,682025600,77001100,33017200,354579400,1754262400,992462900,2646409900,1855920800,(-351424525),52997500,23286100,165554900,457038800,25212000]⟩,⟨[fr74,fr1,fr75,fr76,fr34,fr16,fr3,fr78,fr79,fr80,fr156,fr146,fr157,fr113,fr96,fr188,fr159],[81,3522811500,4292797500,3007602900,71977642550,21786520300,2674393200,1191561750,12613361550,12107466250,34823081350,97806390800,22337704300,99489616800,18932892525,1886174100,850610250]⟩,⟨[fr74,fr1,fr75,fr76,fr34,fr15,fr85,fr3,fr38,fr146,fr157,fr113,fr96,fr188,fr39,fr169,fr164],[1,43491500,52997500,37130900,650626300,642328800,168295200,33017200,354579400,325324100,488007700,1183600800,225364525,23286100,165554900,367559300,12606000]⟩,⟨[fr74,fr1,fr75,fr76,fr34,fr2,fr3,fr38,fr79,fr146,fr157,fr189,fr113,fr96,fr188,fr39,fr181],[1,43491500,52997500,37130900,1438600800,168295200,33017200,251110450,206937900,(-126060000),430610850,225692050,1183600800,225364525,23286100,62085950,12606000]⟩,⟨[fr74,fr1,fr75,fr76,fr34,fr15,fr3,fr38,fr185,fr156,fr146,fr113,fr96,fr188,fr39,fr186,fr187],[1,43491500,52997500,37130900,682025600,77001100,33017200,354579400,1754262400,992462900,2646409900,1855920800,351424525,23286100,165554900,457038800,25212000]⟩,⟨[fr74,fr1,fr75,fr76,fr34,fr16,fr3,fr6,fr78,fr38,fr80,fr156,fr146,fr157,fr113,fr88,fr190],[3,130474500,158992500,111392700,3316023050,419257750,99051600,208826325,75636000,358247175,470327350,765575650,1902035600,1035549700,2340626400,69858300,449185575]⟩,⟨[fr74,fr75,fr76,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr80,fr144,fr146,fr191,fr192,fr153,fr193],[1,52997500,37130900,973252700,102609500,121040800,858001600,25212000,56945050,132079450,148333300,412492200,(-560825500),(-632189900),(-43491500),23286100,106941575]⟩,⟨[fr74,fr76,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr80,fr144,fr146,fr191,fr192,fr153,fr194,fr13],[1,37130900,973252700,102609500,121040800,858001600,25212000,56945050,132079450,148333300,412492200,(-560825500),(-632189900),(-43491500),23286100,106941575,52997500]⟩,⟨[fr74,fr75,fr76,fr34,fr16,fr3,fr78,fr79,fr80,fr156,fr146,fr157,fr191,fr192,fr153,fr195,fr159],[81,4292797500,3007602900,71977642550,21786520300,2674393200,1191561750,12613361550,12107466250,34823081350,97806390800,22337704300,95966805300,(-3522811500),1886174100,18932892525,850610250]⟩,⟨[fr74,fr75,fr76,fr34,fr15,fr85,fr3,fr38,fr146,fr157,fr191,fr192,fr153,fr195,fr39,fr169,fr164],[1,52997500,37130900,650626300,642328800,168295200,33017200,354579400,325324100,488007700,1140109300,(-43491500),23286100,225364525,165554900,367559300,12606000]⟩,⟨[fr74,fr75,fr76,fr34,fr2,fr3,fr38,fr156,fr146,fr191,fr192,fr153,fr195,fr39,fr181,fr49,fr199],[3,158992500,111392700,4110883600,504885600,99051600,1063738200,1559071100,4299033300,3830165500,(-130474500),69858300,676093575,496664700,37818000,5788143900,614756400]⟩,⟨[fr74,fr75,fr76,fr34,fr15,fr3,fr38,fr185,fr156,fr146,fr191,fr192,fr153,fr195,fr39,fr186,fr187],[1,52997500,37130900,682025600,77001100,33017200,354579400,1754262400,992462900,2646409900,1812429300,(-43491500),23286100,351424525,165554900,457038800,25212000]⟩]
private theorem frk16:FQ.allOk 16 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr74,fr75,fr76,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr80,fr144,fr146,fr200,fr201,fr153,fr202],[3,158992500,111392700,2919758100,307828500,363122400,2574004800,75636000,170835150,396238350,444999900,1237476600,(-1682476500),(-1853078200),43491500,69858300,320824725]⟩,⟨[fr74,fr75,fr76,fr34,fr16,fr3,fr6,fr78,fr38,fr80,fr156,fr146,fr157,fr200,fr201,fr153,fr206],[3,158992500,111392700,3316023050,419257750,99051600,208826325,75636000,358247175,470327350,765575650,1902035600,1035549700,2253643400,43491500,69858300,449185575]⟩,⟨[fr74,fr75,fr76,fr34,fr2,fr3,fr5,fr6,fr38,fr80,fr156,fr144,fr146,fr157,fr207,fr208,fr153],[21,1112947500,779748900,23069548400,10774769400,9034941300,529452000,1740529650,2228984850,3478121700,1860304450,4170790050,(-2067998400),3765301350,385210000,913321500,489008100]⟩,⟨[fr211,fr75,fr76,fr34,fr16,fr85,fr210,fr6,fr78,fr7,fr69,fr81,fr82,fr212,fr83,fr84,fr213],[2,102833200,24300800,130429325,3336802600,32659725,8858800,326209000,32659725,438005300,2003469000,30000010000,34857579300,5833025,66294800,2969223450,1954376450]⟩,⟨[fr211,fr75,fr76,fr2,fr16,fr210,fr6,fr78,fr7,fr80,fr69,fr81,fr82,fr185,fr83,fr214,fr216],[1,51416600,12150400,1710352400,75182700,4429400,233100800,25079400,259242700,25079400,931738200,15000005000,14459566200,1568139200,33147400,647416100,5833025]⟩,⟨[fr211,fr75,fr76,fr37,fr2,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr81,fr82,fr86,fr83,fr87],[3,154249800,36451200,2686931100,1725230400,564860600,976658200,1192294500,1205582700,75238200,699302400,747733700,45000015000,46827482400,36965025,99442200,1724391900]⟩,⟨[fr211,fr75,fr76,fr37,fr2,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr81,fr82,fr29,fr88,fr87],[3,154249800,36451200,2686931100,1725230400,564860600,976658200,1192294500,1205582700,75238200,699302400,747733700,45000015000,46827482400,335291625,99442200,1724391900]⟩,⟨[fr211,fr75,fr76,fr2,fr210,fr78,fr38,fr79,fr80,fr81,fr82,fr185,fr89,fr90,fr93,fr94,fr95],[1,51416600,12150400,2435796700,4429400,25079400,233100800,206293900,25079400,15000005000,14590677400,1437028000,131111200,516304900,931738200,139325375,33147400]⟩,⟨[fr211,fr75,fr76,fr2,fr210,fr78,fr38,fr79,fr80,fr81,fr82,fr185,fr89,fr90,fr93,fr96,fr88],[1,51416600,12150400,2435796700,4429400,25079400,233100800,206293900,25079400,15000005000,14590677400,1437028000,131111200,516304900,931738200,139325375,33147400]⟩,⟨[fr211,fr1,fr37,fr2,fr210,fr5,fr38,fr79,fr82,fr185,fr112,fr97,fr13,fr98,fr102,fr100,fr103],[1,15000005000,349821700,733271200,4429400,25079400,233100800,281532100,1375552200,545822000,(-356666300),210261800,51416600,12150400,478997750,33147400,478997750]⟩,⟨[fr211,fr1,fr37,fr2,fr210,fr5,fr38,fr79,fr82,fr185,fr112,fr97,fr107,fr105,fr14,fr106,fr103],[1,15000005000,349821700,733271200,4429400,25079400,233100800,281532100,1375552200,545822000,(-356666300),210261800,478997750,51416600,12150400,33147400,478997750]⟩,⟨[fr211,fr1,fr37,fr2,fr210,fr5,fr38,fr79,fr82,fr185,fr112,fr97,fr111,fr105,fr109,fr110,fr103],[1,15000005000,349821700,733271200,4429400,25079400,233100800,281532100,1375552200,545822000,(-356666300),210261800,478997750,51416600,12150400,33147400,478997750]⟩,⟨[fr211,fr37,fr2,fr210,fr5,fr38,fr69,fr121,fr81,fr112,fr97,fr133,fr134,fr135,fr131,fr136,fr103],[3,2686931100,2268582750,13288200,75238200,699302400,465204000,189696150,45000015000,(-604794900),475717400,1551167150,154249800,36451200,45334809000,99442200,489027600]⟩,⟨[fr211,fr1,fr76,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr82,fr185,fr145,fr146,fr65,fr13,fr147],[3,45000015000,36451200,9134673700,1712018450,2663015000,2676303200,75238200,699302400,747733700,3298187900,2686931100,3676801250,(-2459752150),1070651875,154249800,99442200]⟩,⟨[fr211,fr1,fr75,fr76,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr82,fr185,fr146,fr148,fr149,fr219],[3,45000015000,154249800,36451200,9134673700,5388819700,2663015000,2676303200,75238200,699302400,747733700,10651790400,2686931100,(-6136553400),1070651875,99442200,7353602500]⟩,⟨[fr211,fr1,fr75,fr76,fr2,fr3,fr4,fr5,fr6,fr82,fr185,fr146,fr148,fr149,fr118,fr127,fr172],[1,15000005000,51416600,12150400,1470720500,397431500,401860900,25079400,233100800,609155800,895643700,(-574797300),111763875,33147400,747733700,(-834686000),(-574797300)]⟩,⟨[fr211,fr1,fr75,fr76,fr37,fr2,fr3,fr4,fr5,fr63,fr79,fr82,fr146,fr148,fr149,fr123,fr223],[1,15000005000,51416600,12150400,895643700,575076800,397431500,401860900,25079400,686776000,60957700,609155800,(-574797300),111763875,33147400,233100800,574797300]⟩,⟨[fr211,fr1,fr37,fr2,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr82,fr146,fr152,fr13,fr98,fr153],[3,45000015000,2686931100,1725230400,564860600,976658200,1192294500,1205582700,75238200,699302400,747733700,1827467400,(-1724391900),335291625,154249800,36451200,99442200]⟩,⟨[fr211,fr1,fr75,fr2,fr85,fr3,fr5,fr38,fr80,fr82,fr144,fr146,fr154,fr14,fr155,fr226,fr227],[3,45000015000,154249800,618306700,187947600,2348547700,75238200,699302400,281532100,1679478900,1180917950,(-1650397650),322959250,36451200,99442200,3867849050,3991172800]⟩,⟨[fr211,fr1,fr75,fr37,fr2,fr3,fr4,fr5,fr63,fr79,fr82,fr146,fr154,fr14,fr155,fr123,fr223],[1,15000005000,51416600,895643700,575076800,397431500,401860900,25079400,686776000,60957700,609155800,(-574797300),111763875,12150400,33147400,233100800,574797300]⟩,⟨[fr211,fr1,fr76,fr37,fr2,fr210,fr78,fr80,fr185,fr156,fr146,fr157,fr113,fr158,fr13,fr95,fr159],[27,405000135000,328060800,19918324300,12223681800,119593800,327492600,5564099300,19846279400,13506475200,37031074900,4909114100,34628096600,(-6558994725),1388248200,894979800,349651200]⟩,⟨[fr211,fr1,fr76,fr210,fr6,fr38,fr80,fr146,fr157,fr113,fr158,fr13,fr95,fr169,fr164,fr234,fr235],[7,105000035000,85052800,31005800,1561793800,69911800,1698104100,2752110700,1602067300,9287293000,(-1501945025),359916200,232031800,3572435800,87777900,13414377500,15467115700]⟩,⟨[fr211,fr1,fr76,fr37,fr2,fr210,fr38,fr146,fr113,fr158,fr13,fr95,fr39,fr164,fr236,fr49,fr237],[1,15000005000,12150400,3406536200,1249562700,4429400,373866850,1132373400,2805185600,(-214563575),51416600,33147400,140766050,12539700,2510892500,1668401300,1006976400]⟩,⟨[fr211,fr1,fr76,fr37,fr2,fr210,fr38,fr146,fr113,fr158,fr13,fr95,fr39,fr168,fr49,fr238,fr239],[3,45000015000,36451200,176038600,3748688100,13288200,1121600550,886227700,3393771800,(-643690725),154249800,99442200,422298150,2510892500,5005203900,2000855800,37619100]⟩,⟨[fr211,fr1,fr76,fr2,fr210,fr38,fr146,fr113,fr158,fr13,fr95,fr39,fr168,fr236,fr49,fr240,fr241],[3,45000015000,36451200,6533854900,13288200,1121600550,1886655600,5394627600,(-643690725),154249800,99442200,422298150,2903048000,3001283700,6397787300,640201400,37619100]⟩,⟨[fr211,fr1,fr76,fr2,fr210,fr6,fr185,fr146,fr113,fr158,fr13,fr95,fr164,fr236,fr127,fr172,fr118],[1,15000005000,12150400,4656098900,4429400,233100800,3406536200,1132373400,2805185600,(-214563575),51416600,33147400,12539700,2510892500,(-1738134900),1006976400,747733700]⟩,⟨[fr211,fr1,fr76,fr2,fr85,fr210,fr38,fr82,fr146,fr158,fr13,fr95,fr39,fr240,fr181,fr49,fr171],[4,60000020000,48601600,8580825600,98235700,17717600,1495467400,614115000,(-1387935100),1068924725,205666400,132589600,563064200,788111400,50158800,8464892600,7708716100]⟩,⟨[fr211,fr1,fr76,fr37,fr15,fr210,fr38,fr185,fr156,fr146,fr113,fr158,fr13,fr95,fr39,fr186,fr187],[3,45000015000,36451200,4927902700,258203400,13288200,1121600550,5263407300,3004031800,7897467300,5400123800,(-1019881725),154249800,99442200,422298150,1490819100,75238200]⟩,⟨[fr211,fr1,fr75,fr76,fr37,fr2,fr210,fr78,fr80,fr185,fr156,fr146,fr157,fr113,fr96,fr188,fr159],[27,405000135000,1388248200,328060800,19918324300,12223681800,119593800,327492600,5564099300,19846279400,13506475200,37031074900,4909114100,34628096600,6558994725,894979800,349651200]⟩,⟨[fr211,fr1,fr75,fr76,fr37,fr2,fr15,fr210,fr38,fr146,fr157,fr113,fr96,fr188,fr39,fr168,fr164],[3,45000015000,154249800,36451200,2176894400,1747832300,2998219300,13288200,1121600550,886227700,2000855800,3393771800,643690725,99442200,422298150,510036700,37619100]⟩,⟨[fr211,fr1,fr75,fr76,fr2,fr210,fr38,fr185,fr156,fr157,fr189,fr113,fr96,fr188,fr39,fr242,fr181],[3,45000015000,154249800,36451200,2693646775,13288200,1121600550,1008492025,125397000,1306947950,568510850,3393771800,643690725,99442200,422298150,478697925,37619100]⟩,⟨[fr211,fr1,fr75,fr76,fr37,fr15,fr210,fr38,fr185,fr156,fr146,fr113,fr96,fr188,fr39,fr186,fr187],[3,45000015000,154249800,36451200,4927902700,258203400,13288200,1121600550,5263407300,3004031800,7897467300,5400123800,1019881725,99442200,422298150,1490819100,75238200]⟩]
private theorem frk17:FQ.allOk 16 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr211,fr1,fr75,fr76,fr37,fr2,fr210,fr78,fr80,fr185,fr156,fr146,fr157,fr113,fr88,fr190,fr159],[27,405000135000,1388248200,328060800,19918324300,12223681800,119593800,327492600,5564099300,19846279400,13506475200,37031074900,4909114100,34628096600,894979800,6558994725,349651200]⟩,⟨[fr211,fr1,fr75,fr76,fr37,fr2,fr15,fr210,fr38,fr146,fr157,fr113,fr88,fr190,fr39,fr168,fr164],[3,45000015000,154249800,36451200,2176894400,1747832300,2998219300,13288200,1121600550,886227700,2000855800,3393771800,99442200,643690725,422298150,510036700,37619100]⟩,⟨[fr211,fr1,fr75,fr76,fr2,fr210,fr38,fr185,fr156,fr157,fr189,fr113,fr88,fr190,fr39,fr242,fr181],[3,45000015000,154249800,36451200,2693646775,13288200,1121600550,1008492025,125397000,1306947950,568510850,3393771800,99442200,643690725,422298150,478697925,37619100]⟩,⟨[fr211,fr1,fr75,fr76,fr37,fr15,fr210,fr38,fr185,fr156,fr146,fr113,fr88,fr190,fr39,fr186,fr187],[3,45000015000,154249800,36451200,4927902700,258203400,13288200,1121600550,5263407300,3004031800,7897467300,5400123800,99442200,1019881725,422298150,1490819100,75238200]⟩,⟨[fr211,fr75,fr76,fr37,fr2,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr146,fr157,fr191,fr192,fr153],[3,154249800,36451200,2686931100,2619341400,2353082600,82547200,521711250,534999450,75238200,699302400,747733700,(-830280900),1117638750,(-45039260400),(-45000015000),99442200]⟩,⟨[fr211,fr75,fr76,fr37,fr2,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr146,fr157,fr200,fr201,fr153],[3,154249800,36451200,2686931100,2619341400,2353082600,82547200,521711250,534999450,75238200,699302400,747733700,(-830280900),1117638750,(-30039255400),15000005000,99442200]⟩,⟨[fr211,fr75,fr76,fr37,fr2,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr146,fr157,fr207,fr208,fr153],[3,154249800,36451200,2686931100,2619341400,2353082600,82547200,521711250,534999450,75238200,699302400,747733700,(-830280900),1117638750,39245400,45000015000,99442200]⟩,⟨[fr243,fr1,fr75,fr37,fr15,fr16,fr24,fr3,fr12,fr78,fr80,fr9,fr10,fr29,fr30,fr159,fr153],[36,540000000720,1871296488,15054182714,56557402400,5821702088,8779446970,303706836,540000360000,468561956,2648152996,7068417886,55052425308,(-8627874467),337513788,435918208,1474537536]⟩,⟨[fr243,fr1,fr75,fr37,fr15,fr16,fr24,fr3,fr78,fr80,fr9,fr10,fr29,fr30,fr159,fr82,fr155],[36,540000000720,1871296488,15054182714,56557402400,5821702088,8779446970,303706836,468561956,2648152996,7068417886,55052425308,(-8627874467),337513788,435918208,540000360000,1474537536]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr12,fr249,fr38,fr8,fr64,fr27,fr29,fr30,fr39,fr250,fr49,fr153],[6,90000000120,311882748,1445590406,50617806,90000060000,6894032106,1808960328,1391812260,50248898,5448399580,(-2781258419),56252298,1707179256,6894032106,7243956932,245756256]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr249,fr38,fr8,fr64,fr27,fr29,fr30,fr39,fr250,fr49,fr82,fr155],[6,90000000120,311882748,1445590406,50617806,6894032106,1808960328,1391812260,50248898,5448399580,(-2781258419),56252298,1707179256,6894032106,7243956932,90000060000,245756256]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr12,fr6,fr64,fr29,fr30,fr250,fr127,fr172,fr118,fr251,fr252,fr153],[6,90000000120,311882748,2837444786,50617806,90000060000,101781072,50248898,(-2781258419),56252298,6894032106,12692356512,6894032106,5009732916,8285802246,15179876472,245756256]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr6,fr64,fr29,fr30,fr250,fr127,fr172,fr118,fr251,fr252,fr82,fr155],[6,90000000120,311882748,2837444786,50617806,101781072,50248898,(-2781258419),56252298,6894032106,12692356512,6894032106,5009732916,8285802246,15179876472,90000060000,245756256]⟩,⟨[fr243,fr1,fr75,fr2,fr15,fr3,fr12,fr249,fr6,fr38,fr9,fr10,fr28,fr29,fr30,fr253,fr153],[4,60000000080,207921832,880029844,1078698380,33745204,60000040000,502488980,330795876,541040540,927874840,4344748834,1256250530,(-872663255),37501532,50248898,163837504]⟩,⟨[fr243,fr1,fr75,fr2,fr15,fr3,fr249,fr6,fr38,fr9,fr10,fr28,fr29,fr30,fr253,fr82,fr155],[4,60000000080,207921832,880029844,1078698380,33745204,502488980,330795876,541040540,927874840,4344748834,1256250530,(-872663255),37501532,50248898,60000040000,163837504]⟩,⟨[fr243,fr1,fr75,fr34,fr2,fr15,fr3,fr12,fr249,fr6,fr7,fr9,fr10,fr29,fr30,fr254,fr153],[4,60000000080,207921832,753705390,1885007804,576265560,33745204,60000040000,1507466940,871836416,2937830760,2937830760,1581087524,(-872663255),37501532,50248898,163837504]⟩,⟨[fr243,fr1,fr75,fr34,fr2,fr15,fr3,fr249,fr6,fr7,fr9,fr10,fr29,fr30,fr254,fr82,fr155],[4,60000000080,207921832,753705390,1885007804,576265560,33745204,1507466940,871836416,2937830760,2937830760,1581087524,(-872663255),37501532,50248898,60000040000,163837504]⟩,⟨[fr243,fr1,fr75,fr85,fr3,fr12,fr43,fr38,fr8,fr9,fr10,fr29,fr30,fr39,fr255,fr256,fr153],[4,60000000080,207921832,56160,33745204,60000040000,161864486,891731618,879973684,137196920,4093588584,(-872663255),37501532,19895202,753705390,50248898,163837504]⟩,⟨[fr243,fr1,fr75,fr85,fr3,fr43,fr38,fr8,fr9,fr10,fr29,fr30,fr39,fr255,fr256,fr82,fr155],[4,60000000080,207921832,56160,33745204,161864486,891731618,879973684,137196920,4093588584,(-872663255),37501532,19895202,753705390,50248898,60000040000,163837504]⟩,⟨[fr243,fr1,fr75,fr3,fr12,fr249,fr43,fr38,fr29,fr30,fr39,fr257,fr49,fr153,fr47,fr48,fr258],[61,915000001220,3170807938,514614361,915000610000,70840159840,79811479511,22400959545,(-17923332986),571898363,9105454201,885501998,129038957872,2498521936,13692621249,238412607,52719600381]⟩,⟨[fr243,fr1,fr75,fr3,fr12,fr249,fr38,fr27,fr29,fr30,fr39,fr257,fr49,fr153,fr47,fr48,fr259],[127,1905000002540,6601518166,1071410227,1905001270000,252157682960,46638063315,159622959022,(-70025414377),1190673641,18957257107,3151971037,109031920482,5201840752,107010683103,3113137051,30236705890]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr12,fr249,fr6,fr38,fr8,fr27,fr29,fr30,fr257,fr49,fr153,fr58],[2,30000000040,103960916,1180284251,16872602,30000020000,2009955920,184673718,251244490,966426400,489601186,(-489940177),18750766,25124449,3741184318,81918752,214434198]⟩,⟨[fr243,fr1,fr75,fr34,fr2,fr3,fr12,fr6,fr38,fr8,fr29,fr30,fr257,fr49,fr153,fr260,fr61],[54,810000001080,2806944732,46091884759,28989842298,455560254,810000540000,4986190386,6783601230,26093512800,3856240541,506270682,75373347,114231208608,2211806304,401991184,54508954254]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr249,fr6,fr38,fr8,fr64,fr27,fr29,fr30,fr257,fr49,fr82,fr155],[100,1500000002000,5198045800,65840367853,843630100,91920428080,6017172930,14063263886,46176978020,71478066,20334331472,(-21459191045),937538300,1149005351,191204943728,1500001000000,4095937600]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr12,fr6,fr64,fr29,fr30,fr257,fr127,fr172,fr118,fr251,fr252,fr153],[100,1500000002000,5198045800,117763074628,843630100,1500001000000,20080436816,71478066,(-21459191045),937538300,1149005351,211539275200,91920428080,74303505792,132351677345,230017834180,4095937600]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr6,fr64,fr29,fr30,fr257,fr127,fr172,fr118,fr251,fr252,fr82,fr155],[100,1500000002000,5198045800,117763074628,843630100,20080436816,71478066,(-21459191045),937538300,1149005351,211539275200,91920428080,74303505792,132351677345,230017834180,1500001000000,4095937600]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr12,fr249,fr6,fr38,fr8,fr27,fr10,fr29,fr30,fr261,fr49,fr153],[4,60000000080,207921832,1710838354,33745204,60000040000,3517422860,369347436,502488980,1932852800,1052822956,576109564,(-872663255),37501532,50248898,6256528924,163837504]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr249,fr6,fr38,fr8,fr27,fr10,fr29,fr30,fr261,fr49,fr82,fr155],[4,60000000080,207921832,1710838354,33745204,3517422860,369347436,502488980,1932852800,1052822956,576109564,(-872663255),37501532,50248898,6256528924,60000040000,163837504]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr12,fr6,fr29,fr30,fr261,fr127,fr172,fr118,fr251,fr252,fr116,fr153],[4,60000000080,207921832,4973562268,33745204,60000040000,871836416,(-872663255),37501532,50248898,8461571008,3517422860,2937830760,5272623674,9543808084,576109564,163837504]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr6,fr29,fr30,fr261,fr127,fr172,fr118,fr251,fr252,fr116,fr82,fr155],[4,60000000080,207921832,4973562268,33745204,871836416,(-872663255),37501532,50248898,8461571008,3517422860,2937830760,5272623674,9543808084,576109564,60000040000,163837504]⟩,⟨[fr243,fr1,fr75,fr37,fr15,fr16,fr24,fr3,fr12,fr78,fr80,fr9,fr10,fr65,fr66,fr159,fr149],[36,540000000720,1871296488,15054182714,56557402400,5821702088,8779446970,303706836,540000360000,468561956,2648152996,7068417886,55052425308,(-8627874467),337513788,435918208,1474537536]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr12,fr249,fr38,fr8,fr64,fr27,fr65,fr66,fr39,fr250,fr49,fr149],[6,90000000120,311882748,1445590406,50617806,90000060000,6894032106,1808960328,1391812260,50248898,5448399580,(-2781258419),56252298,1707179256,6894032106,7243956932,245756256]⟩]
private theorem frk18:FQ.allOk 16 frc18=true:=by decide +kernel
@[reducible] private noncomputable def frc19:List FQ.C:=[⟨[fr243,fr1,fr75,fr2,fr3,fr12,fr6,fr64,fr65,fr66,fr250,fr127,fr172,fr118,fr251,fr252,fr149],[6,90000000120,311882748,2837444786,50617806,90000060000,101781072,50248898,(-2781258419),56252298,6894032106,12692356512,6894032106,5009732916,8285802246,15179876472,245756256]⟩,⟨[fr243,fr1,fr75,fr2,fr15,fr3,fr12,fr249,fr6,fr38,fr9,fr10,fr28,fr65,fr66,fr253,fr149],[4,60000000080,207921832,880029844,1078698380,33745204,60000040000,502488980,330795876,541040540,927874840,4344748834,1256250530,(-872663255),37501532,50248898,163837504]⟩,⟨[fr243,fr1,fr75,fr34,fr2,fr15,fr3,fr12,fr249,fr6,fr7,fr9,fr10,fr65,fr66,fr254,fr149],[4,60000000080,207921832,753705390,1885007804,576265560,33745204,60000040000,1507466940,871836416,2937830760,2937830760,1581087524,(-872663255),37501532,50248898,163837504]⟩,⟨[fr243,fr1,fr75,fr85,fr3,fr12,fr43,fr38,fr8,fr9,fr10,fr65,fr66,fr39,fr255,fr256,fr149],[4,60000000080,207921832,56160,33745204,60000040000,161864486,891731618,879973684,137196920,4093588584,(-872663255),37501532,19895202,753705390,50248898,163837504]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr12,fr249,fr6,fr38,fr8,fr64,fr27,fr65,fr66,fr257,fr49,fr149],[100,1500000002000,5198045800,65840367853,843630100,1500001000000,91920428080,6017172930,14063263886,46176978020,71478066,20334331472,(-21459191045),937538300,1149005351,191204943728,4095937600]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr12,fr6,fr64,fr65,fr66,fr257,fr127,fr172,fr118,fr251,fr252,fr149],[100,1500000002000,5198045800,117763074628,843630100,1500001000000,20080436816,71478066,(-21459191045),937538300,1149005351,211539275200,91920428080,74303505792,132351677345,230017834180,4095937600]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr12,fr249,fr6,fr38,fr8,fr27,fr10,fr65,fr66,fr261,fr49,fr149],[4,60000000080,207921832,1710838354,33745204,60000040000,3517422860,369347436,502488980,1932852800,1052822956,576109564,(-872663255),37501532,50248898,6256528924,163837504]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr12,fr6,fr65,fr66,fr261,fr127,fr172,fr118,fr251,fr252,fr116,fr149],[4,60000000080,207921832,4973562268,33745204,60000040000,871836416,(-872663255),37501532,50248898,8461571008,3517422860,2937830760,5272623674,9543808084,576109564,163837504]⟩,⟨[fr243,fr1,fr75,fr37,fr15,fr16,fr24,fr3,fr12,fr78,fr80,fr9,fr10,fr67,fr68,fr159,fr149],[36,540000000720,1871296488,15054182714,56557402400,5821702088,8779446970,303706836,540000360000,468561956,2648152996,7068417886,55052425308,8627874467,337513788,435918208,1474537536]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr12,fr249,fr38,fr8,fr64,fr27,fr67,fr68,fr39,fr250,fr49,fr149],[6,90000000120,311882748,1445590406,50617806,90000060000,6894032106,1808960328,1391812260,50248898,5448399580,2781258419,56252298,1707179256,6894032106,7243956932,245756256]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr12,fr6,fr64,fr67,fr68,fr250,fr127,fr172,fr118,fr251,fr252,fr149],[6,90000000120,311882748,2837444786,50617806,90000060000,101781072,50248898,2781258419,56252298,6894032106,12692356512,6894032106,5009732916,8285802246,15179876472,245756256]⟩,⟨[fr243,fr1,fr75,fr2,fr15,fr3,fr12,fr249,fr6,fr38,fr9,fr10,fr28,fr67,fr68,fr253,fr149],[4,60000000080,207921832,880029844,1078698380,33745204,60000040000,502488980,330795876,541040540,927874840,4344748834,1256250530,872663255,37501532,50248898,163837504]⟩,⟨[fr243,fr1,fr75,fr34,fr2,fr15,fr3,fr12,fr249,fr6,fr7,fr9,fr10,fr67,fr68,fr254,fr149],[4,60000000080,207921832,753705390,1885007804,576265560,33745204,60000040000,1507466940,871836416,2937830760,2937830760,1581087524,872663255,37501532,50248898,163837504]⟩,⟨[fr243,fr1,fr75,fr85,fr3,fr12,fr43,fr38,fr8,fr9,fr10,fr67,fr68,fr39,fr255,fr256,fr149],[4,60000000080,207921832,56160,33745204,60000040000,161864486,891731618,879973684,137196920,4093588584,872663255,37501532,19895202,753705390,50248898,163837504]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr12,fr249,fr6,fr38,fr8,fr64,fr27,fr67,fr68,fr257,fr49,fr149],[100,1500000002000,5198045800,65840367853,843630100,1500001000000,91920428080,6017172930,14063263886,46176978020,71478066,20334331472,21459191045,937538300,1149005351,191204943728,4095937600]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr12,fr6,fr64,fr67,fr68,fr257,fr127,fr172,fr118,fr251,fr252,fr149],[100,1500000002000,5198045800,117763074628,843630100,1500001000000,20080436816,71478066,21459191045,937538300,1149005351,211539275200,91920428080,74303505792,132351677345,230017834180,4095937600]⟩,⟨[fr243,fr1,fr75,fr34,fr3,fr12,fr249,fr6,fr38,fr8,fr27,fr10,fr67,fr68,fr261,fr49,fr149],[4,60000000080,207921832,1710838354,33745204,60000040000,3517422860,369347436,502488980,1932852800,1052822956,576109564,872663255,37501532,50248898,6256528924,163837504]⟩,⟨[fr243,fr1,fr75,fr2,fr3,fr12,fr6,fr67,fr68,fr261,fr127,fr172,fr118,fr251,fr252,fr116,fr149],[4,60000000080,207921832,4973562268,33745204,60000040000,871836416,872663255,37501532,50248898,8461571008,3517422860,2937830760,5272623674,9543808084,576109564,163837504]⟩,⟨[fr268,fr98,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr79,fr81,fr82,fr185,fr83,fr84,fr272,fr273],[4,207921832,3635920796,895767032,862021828,60000040000,100497796,440751442,431084974,2075660812,60000000080,65447511136,2937822884,37501532,3799852588,51667957,163837504]⟩,⟨[fr268,fr98,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr79,fr81,fr82,fr185,fr29,fr88,fr84,fr273],[4,207921832,3635920796,895767032,862021828,60000040000,100497796,440751442,431084974,2075660812,60000000080,65447511136,2937822884,60836639,37501532,3799852588,163837504]⟩,⟨[fr268,fr98,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr79,fr185,fr29,fr88,fr84,fr131,fr192,fr273],[4,207921832,3635920796,895767032,862021828,60000040000,100497796,440751442,431084974,2075660812,2937822884,60836639,37501532,3799852588,65447511136,(-60000000080),163837504]⟩,⟨[fr268,fr98,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr79,fr185,fr29,fr88,fr84,fr200,fr201,fr273],[12,623765496,10907762388,2687301096,2586065484,180000120000,301493388,1322254326,1293254922,6226982436,8813468652,182509917,112504596,11399557764,(-136342533328),60000000080,491512512]⟩,⟨[fr268,fr98,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr79,fr185,fr29,fr88,fr84,fr207,fr208,fr273],[4,207921832,3635920796,895767032,862021828,60000040000,100497796,440751442,431084974,2075660812,2937822884,60836639,37501532,3799852588,5447511056,60000000080,163837504]⟩,⟨[fr268,fr2,fr3,fr4,fr13,fr5,fr38,fr79,fr81,fr82,fr185,fr89,fr90,fr91,fr92,fr14,fr273],[4,8317276268,895767032,862021828,60000040000,100497796,871836416,1194157928,60000000080,60766155664,3819325768,2918349704,881502884,51667957,37501532,207921832,163837504]⟩,⟨[fr268,fr1,fr2,fr24,fr3,fr4,fr13,fr5,fr6,fr121,fr185,fr97,fr133,fr113,fr287,fr110,fr288],[2,30000000040,2983429002,646553401,387046877,370174275,30000020000,50248898,435918208,734457690,1468911442,60836639,518915203,1076097060,103960916,18750766,81918752]⟩,⟨[fr268,fr1,fr98,fr15,fr3,fr4,fr13,fr5,fr6,fr185,fr113,fr148,fr149,fr284,fr220,fr118,fr221],[4,60000000080,207921832,7838703700,3374358160,3340612956,60000040000,100497796,871836416,2937822884,2152194120,(-558811143),37501532,163837504,6278443716,2937830760,7435773384]⟩,⟨[fr268,fr1,fr98,fr37,fr2,fr3,fr13,fr5,fr6,fr113,fr148,fr149,fr284,fr220,fr49,fr118,fr222],[1,15000000020,51980458,734455721,1771003996,8436301,15000010000,25124449,217959104,538048530,69085524,9375383,40959376,734457690,2115392752,734457690,646516371]⟩,⟨[fr268,fr1,fr98,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr185,fr113,fr154,fr155,fr286,fr228,fr118],[4,60000000080,207921832,1724191776,9511434196,895767032,862021828,60000040000,100497796,871836416,5013483696,2152194120,60836639,37501532,163837504,3799852588,2937830760]⟩,⟨[fr345,fr1,fr75,fr15,fr24,fr3,fr12,fr78,fr80,fr27,fr9,fr10,fr28,fr29,fr30,fr159,fr153],[12,369348684,622593852,10986202752,3099236578,91303044,120000,189662240,748642180,1349769920,2729918878,11741339654,4988397214,(-2608812401),109745148,111795988,495744192]⟩,⟨[fr345,fr1,fr75,fr15,fr24,fr3,fr78,fr80,fr27,fr9,fr10,fr28,fr29,fr30,fr159,fr82,fr155],[12,369348684,622593852,10986202752,3099236578,91303044,189662240,748642180,1349769920,2729918878,11741339654,4988397214,(-2608812401),109745148,111795988,120000,495744192]⟩,⟨[fr345,fr1,fr75,fr15,fr3,fr12,fr43,fr27,fr9,fr10,fr346,fr28,fr29,fr30,fr260,fr159,fr153],[36,1108046052,1867781556,13664580508,273909132,360000,5868779244,8601203520,11558646444,21055131668,4521873420,24642225856,(-8585086163),329235444,189662240,335387964,1487232576]⟩,⟨[fr345,fr1,fr75,fr15,fr3,fr43,fr27,fr9,fr10,fr346,fr28,fr29,fr30,fr260,fr159,fr82,fr155],[36,1108046052,1867781556,13664580508,273909132,5868779244,8601203520,11558646444,21055131668,4521873420,24642225856,(-8585086163),329235444,189662240,335387964,360000,1487232576]⟩]
private theorem frk19:FQ.allOk 16 frc19=true:=by decide +kernel
@[reducible] private noncomputable def frc20:List FQ.C:=[⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr29,fr30,fr260,fr250,fr153],[6,184674342,311296926,910827868,4041414906,45651522,60000,6133952064,1006163892,1397279808,4218221310,2904570948,(-2780093809),54872574,50243038,6887597634,247872096]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr249,fr6,fr7,fr27,fr9,fr29,fr30,fr260,fr250,fr82,fr155],[6,184674342,311296926,910827868,4041414906,45651522,6133952064,1006163892,1397279808,4218221310,2904570948,(-2780093809),54872574,50243038,6887597634,60000,247872096]⟩,⟨[fr345,fr1,fr75,fr37,fr2,fr15,fr24,fr3,fr12,fr249,fr38,fr10,fr29,fr30,fr39,fr253,fr153],[4,123116228,207531284,324584162,886989824,3503415468,931519872,30434348,40000,502430380,1470620696,5596592516,(-872939727),36581716,799844768,50243038,165248064]⟩,⟨[fr345,fr1,fr75,fr37,fr2,fr15,fr24,fr3,fr249,fr38,fr10,fr29,fr30,fr39,fr253,fr82,fr155],[4,123116228,207531284,324584162,886989824,3503415468,931519872,30434348,502430380,1470620696,5596592516,(-872939727),36581716,799844768,50243038,40000,165248064]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr15,fr3,fr12,fr249,fr6,fr7,fr9,fr10,fr29,fr30,fr254,fr153],[4,123116228,207531284,753617486,1891850584,2351872932,30434348,40000,1507291140,670775928,2941241392,2941241392,1577149476,(-872939727),36581716,50243038,165248064]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr15,fr3,fr249,fr6,fr7,fr9,fr10,fr29,fr30,fr254,fr82,fr155],[4,123116228,207531284,753617486,1891850584,2351872932,30434348,1507291140,670775928,2941241392,2941241392,1577149476,(-872939727),36581716,50243038,40000,165248064]⟩,⟨[fr345,fr1,fr75,fr2,fr15,fr85,fr3,fr12,fr43,fr38,fr10,fr29,fr30,fr39,fr255,fr256,fr153],[4,123116228,207531284,886933656,1493806284,56168,30434348,40000,1182650810,1470620696,4089357544,(-872939727),36581716,799844768,753617486,50243038,165248064]⟩,⟨[fr345,fr1,fr75,fr2,fr15,fr85,fr3,fr43,fr38,fr10,fr29,fr30,fr39,fr255,fr256,fr82,fr155],[4,123116228,207531284,886933656,1493806284,56168,30434348,1182650810,1470620696,4089357544,(-872939727),36581716,799844768,753617486,50243038,40000,165248064]⟩,⟨[fr345,fr1,fr75,fr3,fr12,fr249,fr43,fr38,fr29,fr30,fr39,fr257,fr153,fr47,fr48,fr49,fr258],[122,3755044954,6329704162,928247614,1220000,141729975920,159600194597,44853931228,(-35903324509),1115742338,24395265424,1771624699,5040065952,27546169742,478424080,203889718522,105324826121]⟩,⟨[fr345,fr1,fr75,fr3,fr12,fr249,fr38,fr27,fr29,fr30,fr39,fr257,fr153,fr47,fr48,fr49,fr259],[127,3908940239,6589118267,966290549,1270000,252194446800,46692207098,159600194597,(-70079730144),1161469483,25395071384,3152430585,5246626032,107167010107,3114428257,52645659930,30335802496]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr29,fr30,fr257,fr153,fr58],[2,61558114,103765642,261740091,1884497850,15217174,20000,2009721520,335387964,465759936,1406073770,968190316,(-490541369),18290858,25121519,82624032,216286022]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr6,fr7,fr27,fr9,fr29,fr30,fr260,fr257,fr153,fr61],[54,1662069078,2801672334,8071843217,93085593870,410863698,540000,9055475028,12575518272,37963991790,26141138532,3838015957,493853166,401944304,75364557,2230848864,54451923006]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr249,fr6,fr7,fr27,fr9,fr29,fr30,fr260,fr257,fr82,fr155],[300,9233717100,15564846300,39801728705,305384709810,2282576100,272259615030,50308194600,69863990400,210911065500,145228547400,(-64389049415),2743628700,216286022,3443798817,3000000,12393604800]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr261,fr153],[4,123116228,207531284,1095768898,2554559932,30434348,40000,3517012660,670775928,931519872,1667570108,1936380632,572288716,(-872939727),36581716,50243038,165248064]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr249,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr261,fr82,fr155],[4,123116228,207531284,1095768898,2554559932,30434348,3517012660,670775928,931519872,1667570108,1936380632,572288716,(-872939727),36581716,50243038,40000,165248064]⟩,⟨[fr345,fr1,fr75,fr15,fr24,fr3,fr12,fr78,fr80,fr27,fr9,fr10,fr28,fr65,fr66,fr159,fr149],[12,369348684,622593852,10986202752,3099236578,91303044,120000,189662240,748642180,1349769920,2729918878,11741339654,4988397214,(-2608812401),109745148,111795988,495744192]⟩,⟨[fr345,fr1,fr75,fr15,fr3,fr12,fr43,fr27,fr9,fr10,fr346,fr28,fr65,fr66,fr260,fr159,fr149],[36,1108046052,1867781556,13664580508,273909132,360000,5868779244,8601203520,11558646444,21055131668,4521873420,24642225856,(-8585086163),329235444,189662240,335387964,1487232576]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr65,fr66,fr260,fr250,fr149],[6,184674342,311296926,910827868,4041414906,45651522,60000,6133952064,1006163892,1397279808,4218221310,2904570948,(-2780093809),54872574,50243038,6887597634,247872096]⟩,⟨[fr345,fr1,fr75,fr37,fr2,fr15,fr24,fr3,fr12,fr249,fr38,fr10,fr65,fr66,fr39,fr253,fr149],[4,123116228,207531284,324584162,886989824,3503415468,931519872,30434348,40000,502430380,1470620696,5596592516,(-872939727),36581716,799844768,50243038,165248064]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr15,fr3,fr12,fr249,fr6,fr7,fr9,fr10,fr65,fr66,fr254,fr149],[4,123116228,207531284,753617486,1891850584,2351872932,30434348,40000,1507291140,670775928,2941241392,2941241392,1577149476,(-872939727),36581716,50243038,165248064]⟩,⟨[fr345,fr1,fr75,fr15,fr85,fr3,fr12,fr38,fr8,fr9,fr10,fr65,fr66,fr39,fr255,fr256,fr149],[4,123116228,207531284,2085240592,56168,30434348,40000,731436714,886933656,295717154,4089357544,(-872939727),36581716,60660786,753617486,50243038,165248064]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr65,fr66,fr260,fr257,fr149],[300,9233717100,15564846300,39801728705,305384709810,2282576100,3000000,272259615030,50308194600,69863990400,210911065500,145228547400,(-64389049415),2743628700,216286022,3443798817,12393604800]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr10,fr65,fr66,fr261,fr149],[4,123116228,207531284,1095768898,2554559932,30434348,40000,3517012660,670775928,931519872,1667570108,1936380632,572288716,(-872939727),36581716,50243038,165248064]⟩,⟨[fr345,fr1,fr75,fr37,fr15,fr16,fr24,fr3,fr12,fr78,fr80,fr9,fr10,fr67,fr68,fr159,fr149],[12,369348684,622593852,3638627294,20962997180,1349769920,3099236578,91303044,120000,189662240,748642180,2729918878,16729736868,2608812401,109745148,111795988,495744192]⟩,⟨[fr345,fr1,fr75,fr37,fr15,fr16,fr24,fr3,fr12,fr80,fr9,fr10,fr67,fr68,fr260,fr159,fr149],[36,1108046052,1867781556,12433179802,71992779060,8601203520,3607842534,273909132,360000,4521873420,4775836314,54741104364,8585086163,329235444,189662240,335387964,1487232576]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr67,fr68,fr260,fr250,fr149],[6,184674342,311296926,910827868,4041414906,45651522,60000,6133952064,1006163892,1397279808,4218221310,2904570948,2780093809,54872574,50243038,6887597634,247872096]⟩,⟨[fr345,fr1,fr75,fr2,fr15,fr3,fr12,fr249,fr6,fr38,fr9,fr10,fr28,fr67,fr68,fr253,fr149],[4,123116228,207531284,886989824,2854247144,30434348,40000,502430380,131675104,539100824,931519872,4340488482,1256104034,872939727,36581716,50243038,165248064]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr15,fr3,fr12,fr249,fr6,fr7,fr9,fr10,fr67,fr68,fr254,fr149],[4,123116228,207531284,753617486,1891850584,2351872932,30434348,40000,1507291140,670775928,2941241392,2941241392,1577149476,872939727,36581716,50243038,165248064]⟩,⟨[fr345,fr1,fr75,fr2,fr15,fr24,fr3,fr12,fr43,fr38,fr10,fr67,fr68,fr39,fr255,fr256,fr149],[4,123116228,207531284,886989824,1493693948,28084,30434348,40000,1182706978,1470620696,4089301376,872939727,36581716,799844768,753645570,50243038,165248064]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr67,fr68,fr260,fr257,fr149],[300,9233717100,15564846300,39801728705,305384709810,2282576100,3000000,272259615030,50308194600,69863990400,210911065500,145228547400,64389049415,2743628700,216286022,3443798817,12393604800]⟩,⟨[fr345,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr10,fr67,fr68,fr261,fr149],[4,123116228,207531284,1095768898,2554559932,30434348,40000,3517012660,670775928,931519872,1667570108,1936380632,572288716,872939727,36581716,50243038,165248064]⟩,⟨[fr349,fr98,fr34,fr2,fr16,fr77,fr3,fr13,fr5,fr6,fr79,fr81,fr82,fr83,fr84,fr271],[1,51882821,1380805876,1326728645,935916853,645502559,7608587,10000,25121519,167693982,735310348,30779057,963695513,9145429,735310348,41312016]⟩]
private theorem frk20:FQ.allOk 16 frc20=true:=by decide +kernel
@[reducible] private noncomputable def frc21:List FQ.C:=[⟨[fr349,fr98,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr79,fr81,fr82,fr83,fr84,fr272,fr273],[12,622593852,16569670512,3010692560,902961292,2673313280,2582010236,120000,301458228,2012327784,8823724176,369348684,16728366628,109745148,11405734412,149758367,495744192]⟩,⟨[fr349,fr98,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr79,fr81,fr82,fr29,fr88,fr84,fr273],[12,622593852,16569670512,3010692560,902961292,2673313280,2582010236,120000,301458228,2012327784,8823724176,369348684,16728366628,179477077,109745148,11405734412,495744192]⟩,⟨[fr349,fr98,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr79,fr29,fr88,fr84,fr131,fr192,fr273],[12,622593852,16569670512,3010692560,902961292,2673313280,2582010236,120000,301458228,2012327784,8823724176,179477077,109745148,11405734412,16728366628,(-369348684),495744192]⟩,⟨[fr349,fr98,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr79,fr29,fr88,fr84,fr200,fr201,fr273],[12,622593852,16569670512,3010692560,902961292,2673313280,2582010236,120000,301458228,2012327784,8823724176,179477077,109745148,11405734412,(-16605250400),123116228,495744192]⟩,⟨[fr349,fr98,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr79,fr29,fr88,fr84,fr207,fr208,fr273],[12,622593852,16569670512,3010692560,902961292,2673313280,2582010236,120000,301458228,2012327784,8823724176,179477077,109745148,11405734412,16359017944,369348684,495744192]⟩,⟨[fr349,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr79,fr81,fr89,fr90,fr91,fr92,fr14,fr273],[12,11247038296,14416426972,902961292,2673313280,2582010236,120000,301458228,2012327784,8823724176,369348684,6083102196,5322632216,149758367,109745148,622593852,495744192]⟩,⟨[fr349,fr1,fr2,fr3,fr13,fr5,fr43,fr38,fr69,fr8,fr112,fr113,fr287,fr110,fr288,fr49,fr116],[1,30779057,1371702315,7608587,10000,25121519,980890523,167693982,7031,399915353,(-370502316),537704240,51882821,9145429,41312016,1671227201,645495528]⟩,⟨[fr349,fr1,fr34,fr15,fr3,fr4,fr13,fr5,fr6,fr97,fr113,fr287,fr110,fr288,fr117,fr118,fr119],[2,61558114,2761611752,2180797226,385726521,370509347,20000,50243038,335387964,1010303560,1075408480,103765642,18290858,82624032,2851433603,1470620696,599189323]⟩,⟨[fr349,fr1,fr34,fr3,fr4,fr13,fr5,fr6,fr43,fr97,fr113,fr287,fr110,fr288,fr49,fr118,fr120],[6,184674342,2581968050,1157179563,1111528041,60000,150729114,1006163892,5702867206,179477077,3226225440,311296926,54872574,247872096,4863342734,4411862088,6756732840]⟩,⟨[fr349,fr1,fr34,fr2,fr3,fr13,fr5,fr69,fr121,fr112,fr113,fr287,fr110,fr288,fr49,fr122,fr123],[1,30779057,1380805876,390811792,7608587,10000,25121519,645502559,735310348,274993212,537704240,51882821,9145429,41312016,1671227201,1380812907,167693982]⟩,⟨[fr349,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr97,fr113,fr287,fr110,fr288,fr127,fr118,fr128],[6,184674342,2581968050,6756732840,1157179563,1111528041,60000,150729114,1006163892,179477077,3226225440,311296926,54872574,247872096,4863342734,4411862088,5702867206]⟩,⟨[fr349,fr34,fr2,fr3,fr4,fr13,fr5,fr200,fr201,fr153,fr323,fr205,fr14,fr214,fr49,fr118,fr392],[12,5163936100,13513465680,2673313280,2582010236,120000,301458228,6206218424,123116228,109745148,495744192,179477077,622593852,11405734412,9726685468,4799068608,2012327784]⟩,⟨[fr349,fr2,fr15,fr3,fr13,fr5,fr6,fr157,fr200,fr201,fr153,fr323,fr205,fr14,fr214,fr118,fr393],[12,13513465680,10929396420,91303044,120000,301458228,2012327784,7746030708,6206218424,123116228,109745148,495744192,(-1111528041),622593852,16569670512,8823724176,15491977044]⟩,⟨[fr349,fr34,fr3,fr4,fr13,fr5,fr6,fr200,fr201,fr153,fr323,fr205,fr14,fr214,fr49,fr118,fr120],[12,5163936100,2673313280,2582010236,120000,301458228,2012327784,6206218424,123116228,109745148,495744192,179477077,622593852,11405734412,9726685468,8823724176,13513465680]⟩,⟨[fr349,fr34,fr2,fr3,fr4,fr13,fr5,fr63,fr200,fr201,fr153,fr323,fr205,fr14,fr49,fr123,fr411],[12,5163936100,13513465680,2673313280,2582010236,120000,301458228,8823724176,6206218424,123116228,109745148,495744192,179477077,622593852,9726685468,2012327784,11405734412]⟩,⟨[fr413,fr1,fr2,fr3,fr12,fr5,fr6,fr7,fr8,fr9,fr10,fr70,fr11,fr13,fr14,fr42,fr85],[1,232966481,1139819426,661175,132540264,25096925,167529811,742445113,22000,742445113,636986120,7020,(-555802338),51578149,45684619,6765315,22088377]⟩,⟨[fr413,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr70,fr11,fr13,fr14,fr42,fr82,fr273],[1,232966481,1139819426,661175,25096925,167529811,742445113,22000,742445113,636986120,7020,(-555802338),51578149,45684619,6765315,132540264,22088377]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr12,fr6,fr8,fr29,fr95,fr49,fr284,fr59,fr60],[2,465932962,103156298,91369238,1273972240,2068734906,1322350,265080528,335059622,1484934226,40591891,13530630,5517753012,44176754,50193850,1273986280]⟩,⟨[fr413,fr1,fr75,fr34,fr2,fr3,fr4,fr12,fr5,fr428,fr429,fr98,fr284,fr49,fr430,fr118,fr392],[6,1397798886,309468894,2547930440,6839048556,1277953330,1273986280,795241584,150581550,40591890,(-318496567),274107714,132530262,11457313916,5728788958,2444444946,1005178866]⟩,⟨[fr413,fr1,fr75,fr2,fr77,fr3,fr12,fr5,fr6,fr72,fr428,fr98,fr284,fr49,fr430,fr118,fr431],[2,465932962,103156298,2279682852,1273986280,1322350,265080528,50193850,335059622,1,13530630,91369238,44176754,5517753012,2758906466,1484934226,1273972240]⟩,⟨[fr413,fr1,fr75,fr2,fr3,fr12,fr5,fr6,fr71,fr428,fr429,fr98,fr284,fr49,fr430,fr118,fr116],[2,465932962,103156298,3553655092,1322350,265080528,50193850,335059622,14040,13530630,(-318493059),91369238,44176754,5517753012,2758906466,1484934226,1273986280]⟩,⟨[fr413,fr1,fr75,fr34,fr15,fr3,fr4,fr12,fr5,fr6,fr27,fr72,fr428,fr98,fr284,fr118,fr117],[4,931865924,206312596,4348389678,1169599254,2761565206,2758920506,530161056,100387700,670119244,1169423254,742467115,27061260,182738476,88353508,2969868452,5728788958]⟩,⟨[fr413,fr1,fr75,fr34,fr2,fr3,fr12,fr5,fr69,fr72,fr428,fr98,fr284,fr49,fr430,fr122,fr392],[2,465932962,103156298,1273972240,2279682852,1322350,265080528,50193850,1273986280,1,13530630,91369238,44176754,5517753012,1484934226,459171298,335059622]⟩,⟨[fr413,fr1,fr75,fr2,fr3,fr12,fr5,fr6,fr72,fr428,fr98,fr284,fr127,fr437,fr118,fr251,fr137],[4,931865924,206312596,7107338264,2644700,530161056,100387700,670119244,742467115,27061260,182738476,88353508,11035506024,2758920506,2969868452,5517812932,5728788958]⟩,⟨[fr413,fr1,fr75,fr37,fr2,fr3,fr12,fr5,fr6,fr428,fr429,fr98,fr284,fr127,fr118,fr443,fr444],[2,465932962,103156298,14040,3553669132,1322350,265080528,50193850,335059622,13530630,(-318496569),91369238,44176754,5517753012,1484934226,1273986280,2758920506]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr5,fr38,fr79,fr69,fr27,fr70,fr71,fr72,fr428,fr82,fr273],[12,2795597772,618937788,548215428,21321930552,7934100,301163100,2010357732,3681007900,1207881992,16553438796,6436035688,8909605356,2227401345,81183780,1590483168,265060524]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr5,fr38,fr79,fr69,fr27,fr70,fr71,fr428,fr266,fr445],[12,2795597772,618937788,548215428,21321930552,7934100,1590483168,301163100,2010357732,3681007900,1207881992,16553438796,6436035688,8909605356,81183780,2227401345,265060524]⟩,⟨[fr536,fr1,fr23,fr34,fr15,fr210,fr12,fr6,fr537,fr7,fr538,fr27,fr9,fr10,fr29,fr30,fr41],[4,511132492,217260132,651237036,2444641420,58118720,40000,672868568,1502589000,2418271604,1502589000,100029380,2418271604,2086012840,(-843625827),99829276,50086300]⟩,⟨[fr544,fr76,fr34,fr2,fr15,fr85,fr3,fr4,fr13,fr5,fr6,fr80,fr81,fr82,fr86,fr83,fr87],[60,3258901980,82589734800,29949828144,15256996708,18936302936,24909467052,25781247852,600000,1502589000,10093028520,12091358020,7666987380,46469131212,3256864101,1497439140,31027660956]⟩,⟨[fr544,fr76,fr34,fr2,fr16,fr210,fr13,fr78,fr38,fr79,fr80,fr81,fr89,fr90,fr93,fr94,fr95],[4,217260132,4427307896,9781203040,5791767580,58118720,40000,100172600,672868568,772016668,100172600,511132492,1039079380,978501824,4289810040,543108027,99829276]⟩,⟨[fr544,fr76,fr34,fr2,fr16,fr210,fr13,fr78,fr38,fr79,fr80,fr81,fr89,fr90,fr93,fr96,fr88],[4,217260132,4427307896,9781203040,5791767580,58118720,40000,100172600,672868568,772016668,100172600,511132492,1039079380,978501824,4289810040,543108027,99829276]⟩,⟨[fr544,fr1,fr34,fr2,fr16,fr210,fr13,fr5,fr38,fr79,fr82,fr112,fr97,fr98,fr102,fr100,fr103],[2,255566246,2752991160,1016983298,737218630,29059360,20000,50086300,336434284,536267234,2672411948,(-685525654),514623140,108630066,861879471,49914638,861879471]⟩]
private theorem frk21:FQ.allOk 16 frc21=true:=by decide +kernel
@[reducible] private noncomputable def frc22:List FQ.C:=[⟨[fr544,fr1,fr34,fr2,fr16,fr210,fr13,fr5,fr38,fr79,fr82,fr112,fr97,fr107,fr14,fr106,fr103],[2,255566246,2752991160,1016983298,737218630,29059360,20000,50086300,336434284,536267234,2672411948,(-685525654),514623140,861879471,108630066,49914638,861879471]⟩,⟨[fr544,fr1,fr34,fr2,fr16,fr210,fr13,fr5,fr38,fr79,fr82,fr112,fr97,fr111,fr109,fr110,fr103],[2,255566246,2752991160,1016983298,737218630,29059360,20000,50086300,336434284,536267234,2672411948,(-685525654),514623140,861879471,108630066,49914638,861879471]⟩,⟨[fr544,fr34,fr2,fr210,fr13,fr5,fr6,fr38,fr8,fr81,fr112,fr97,fr133,fr135,fr131,fr136,fr103],[1,1091361555,458253800,14529680,10000,25043150,8500204,159716938,285134025,127783123,(-342762827),257311570,318371466,54315033,256978115,24957319,129186990]⟩,⟨[fr544,fr1,fr76,fr34,fr15,fr3,fr4,fr13,fr5,fr38,fr80,fr82,fr144,fr145,fr146,fr65,fr147],[84,10733782332,4562462772,78837676752,18795378684,73375141652,1019730836,840000,2103624600,14130239928,7507741276,56036937176,36787951968,4284839528,(-44295693244),11705822035,2096414796]⟩,⟨[fr544,fr1,fr76,fr34,fr15,fr85,fr3,fr4,fr13,fr5,fr6,fr82,fr146,fr148,fr149,fr118,fr150],[12,1533397476,651780396,26501223008,8619748576,12195497820,6978548620,7152904780,120000,300517800,2018605704,19740360024,(-12195497820),2548163909,299487828,7254814812,9983276048]⟩,⟨[fr544,fr1,fr76,fr34,fr2,fr15,fr3,fr4,fr13,fr5,fr63,fr82,fr146,fr148,fr149,fr123,fr223],[20,2555662460,1086300660,27529911600,9983276048,1055212896,8303155684,8593749284,200000,500863000,12091358020,12934047944,(-10342553652),2583060507,499146380,3364342840,10342553652]⟩,⟨[fr544,fr1,fr34,fr15,fr85,fr3,fr13,fr5,fr6,fr82,fr144,fr146,fr152,fr98,fr153,fr118,fr548],[8,1022264984,7435512250,977895864,977427100,7036667340,80000,200345200,1345737136,6007335236,3576452390,(-4553879490),1102700541,434520264,199658552,4836543208,694763382]⟩,⟨[fr544,fr1,fr34,fr2,fr3,fr13,fr5,fr6,fr80,fr82,fr144,fr146,fr152,fr98,fr153,fr118,fr549],[12,1533397476,11642099116,1955322964,9577339528,120000,300517800,2018605704,488479168,6078018408,4875847844,(-5364327012),1409635441,651780396,299487828,5789377308,1402008632]⟩,⟨[fr544,fr1,fr34,fr2,fr15,fr3,fr4,fr13,fr5,fr63,fr82,fr146,fr152,fr98,fr153,fr123,fr223],[20,2555662460,27529911600,9983276048,1055212896,8303155684,8593749284,200000,500863000,12091358020,12934047944,(-10342553652),2583060507,1086300660,499146380,3364342840,10342553652]⟩,⟨[fr544,fr1,fr34,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr80,fr82,fr144,fr146,fr154,fr14,fr155],[60,7666987380,56924746184,4284839528,8528311028,50574455668,116259236,600000,1502589000,10093028520,5362672340,38802143832,25664988616,(-31027660956),7749181521,3258901980,1497439140]⟩,⟨[fr544,fr1,fr76,fr34,fr210,fr13,fr7,fr146,fr189,fr113,fr555,fr188,fr159,fr49,fr556,fr557,fr558],[10,1277831230,543150330,1873633720,145296800,100000,3547393030,4796536020,3547393030,27658173840,236090435,249573190,959307204,16659892120,15585358252,708875704,42744278170]⟩,⟨[fr544,fr1,fr76,fr34,fr2,fr85,fr13,fr113,fr555,fr188,fr159,fr49,fr165,fr118,fr556,fr179,fr571],[4,511132492,217260132,4590299716,7152904780,500863000,40000,1550211872,930034883,99829276,100172600,6663956848,414819604,1416545604,1130238232,58118720,9098094840]⟩,⟨[fr544,fr1,fr76,fr34,fr13,fr146,fr113,fr188,fr159,fr49,fr165,fr118,fr556,fr374,fr558,fr179,fr120],[1,127783123,54315033,92324296,10000,125215750,637984468,24957319,25043150,1665989212,1158955534,354136401,282559558,804819133,1344488827,14529680,1788226195]⟩,⟨[fr544,fr1,fr76,fr34,fr210,fr13,fr146,fr113,fr188,fr159,fr49,fr165,fr118,fr556,fr374,fr558,fr572],[1,127783123,54315033,92324296,1788226195,10000,125215750,637984468,24957319,25043150,1665989212,1158955534,354136401,282559558,804819133,1344488827,1773696515]⟩,⟨[fr544,fr1,fr76,fr210,fr13,fr78,fr185,fr146,fr189,fr113,fr96,fr188,fr159,fr49,fr118,fr574,fr236],[3276,418617510948,177936048108,47599231680,32760000,39660231510,67811641660,192737830730,929794849598,5374278583020,666198416773,81760177044,30615519844,5389969016852,1674409245236,11765608046,2524883631814]⟩,⟨[fr544,fr1,fr76,fr34,fr13,fr78,fr146,fr113,fr555,fr188,fr49,fr165,fr118,fr558,fr179,fr120,fr579],[4,511132492,217260132,3187883316,40000,100172600,100172600,1750557072,504301333,99829276,6663956848,2217926404,1072534468,4189637440,58118720,4047554180,672868568]⟩,⟨[fr544,fr1,fr76,fr34,fr210,fr13,fr78,fr146,fr113,fr555,fr188,fr49,fr165,fr118,fr558,fr572,fr579],[4,511132492,217260132,3187883316,4047554180,40000,100172600,100172600,1750557072,504301333,99829276,6663956848,2217926404,1072534468,4189637440,3989435460,672868568]⟩,⟨[fr544,fr1,fr76,fr34,fr2,fr85,fr13,fr78,fr82,fr146,fr555,fr188,fr49,fr118,fr179,fr579,fr571],[8,1022264984,434520264,10811619440,8095108360,2217926404,80000,200345200,934738664,(-2017581204),1563084267,199658552,13327913696,2145068936,116237440,1345737136,10597201284]⟩,⟨[fr544,fr1,fr76,fr210,fr13,fr63,fr185,fr156,fr146,fr189,fr113,fr96,fr188,fr159,fr49,fr236,fr581],[4,511132492,217260132,58118720,40000,3677022068,1502445780,84149510,753311530,1668956662,9396063540,1344488827,99829276,100172600,5161511068,3085502266,1130238232]⟩,⟨[fr544,fr1,fr76,fr34,fr16,fr210,fr13,fr78,fr63,fr146,fr189,fr113,fr96,fr188,fr49,fr236,fr587],[4,511132492,217260132,674100852,200201980,58118720,40000,100172600,1072534468,100172600,837927488,5102267024,543108027,99829276,6463754868,3055853892,672868568]⟩,⟨[fr544,fr1,fr76,fr16,fr210,fr13,fr38,fr146,fr113,fr96,fr188,fr39,fr168,fr169,fr164,fr49,fr170],[12,1533397476,651780396,3103281116,174356160,120000,3627407406,4676371236,14003378088,2530877481,299487828,1608801702,1558818536,9038382748,150258900,7850206680,7423419048]⟩,⟨[fr544,fr1,fr76,fr34,fr2,fr85,fr210,fr13,fr38,fr146,fr113,fr555,fr188,fr39,fr164,fr49,fr571],[8,1022264984,434520264,11011964640,9982322920,1416545604,116237440,80000,2418271604,(-414819604),2270784536,962048667,199658552,1072534468,100172600,13327913696,10597201284]⟩,⟨[fr544,fr1,fr76,fr34,fr2,fr210,fr13,fr6,fr146,fr157,fr113,fr96,fr188,fr164,fr127,fr172,fr118],[4,511132492,217260132,5505982320,1458761032,58118720,40000,672868568,1558790412,3532400428,4667792696,843625827,99829276,50086300,(-7465644864),1057927412,2418271604]⟩,⟨[fr544,fr1,fr76,fr34,fr2,fr85,fr210,fr13,fr38,fr146,fr113,fr555,fr188,fr39,fr181,fr49,fr571],[8,1022264984,434520264,15018868640,13989226920,414819604,116237440,80000,2418271604,(-1416545604),267332536,1713343167,199658552,1072534468,100172600,15331365696,13602379284]⟩,⟨[fr544,fr1,fr76,fr16,fr210,fr13,fr38,fr185,fr156,fr146,fr113,fr96,fr188,fr39,fr186,fr532,fr187],[12,1533397476,651780396,7909964604,174356160,120000,3627407406,11857110680,11430323048,31543921332,22017186088,4033466481,299487828,1608801702,4249636812,224795260,300517800]⟩,⟨[fr544,fr1,fr76,fr34,fr16,fr210,fr13,fr78,fr79,fr80,fr156,fr146,fr157,fr113,fr88,fr190,fr159],[324,41401731852,17598070692,286359599888,89258578540,4707616320,3240000,5086072044,64562693568,33679406932,139399353208,404744267516,88069956412,377458283832,8086171356,68215018635,3027908556]⟩,⟨[fr544,fr1,fr76,fr15,fr16,fr85,fr210,fr13,fr38,fr146,fr157,fr113,fr88,fr190,fr39,fr169,fr164],[4,511132492,217260132,500901512,1294230128,1695063748,58118720,40000,1209135802,1558790412,779409268,4667792696,99829276,843625827,536267234,2752991160,50086300]⟩,⟨[fr544,fr1,fr76,fr34,fr2,fr210,fr13,fr6,fr38,fr79,fr146,fr157,fr189,fr113,fr88,fr190,fr181],[4,511132492,217260132,5449780908,400833620,58118720,40000,407281570,265586998,1887097608,(-500863000),1444646310,1029826706,4667792696,99829276,843625827,50086300]⟩,⟨[fr544,fr1,fr76,fr16,fr210,fr13,fr38,fr185,fr156,fr146,fr113,fr88,fr190,fr39,fr186,fr532,fr187],[12,1533397476,651780396,7909964604,174356160,120000,3627407406,11857110680,11430323048,31543921332,22017186088,299487828,4033466481,1608801702,4249636812,224795260,300517800]⟩,⟨[fr544,fr1,fr76,fr34,fr210,fr13,fr38,fr185,fr156,fr146,fr113,fr88,fr190,fr39,fr186,fr532,fr187],[12,1533397476,651780396,7909964604,174356160,120000,3627407406,19767075284,11430323048,31543921332,22017186088,299487828,4033466481,1608801702,4249636812,224795260,300517800]⟩,⟨[fr544,fr76,fr34,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr80,fr144,fr146,fr191,fr192,fr153,fr193],[60,3258901980,56924746184,4284839528,8528311028,50574455668,116259236,600000,1502589000,10093028520,5362672340,25664988616,(-31027660956),(-46469131212),(-7666987380),1497439140,7749181521]⟩,⟨[fr544,fr76,fr34,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr80,fr144,fr146,fr191,fr192,fr153,fr194],[60,3258901980,56924746184,4284839528,8528311028,50574455668,116259236,600000,1502589000,10093028520,5362672340,25664988616,(-31027660956),(-46469131212),(-7666987380),1497439140,7749181521]⟩]
private theorem frk22:FQ.allOk 16 frc22=true:=by decide +kernel
@[reducible] private noncomputable def frc23:List FQ.C:=[⟨[fr544,fr76,fr34,fr16,fr210,fr13,fr6,fr78,fr38,fr80,fr156,fr146,fr157,fr191,fr192,fr153,fr195],[12,651780396,13041742750,1804581314,174356160,120000,197161359,300517800,1821444345,1203975374,3175686410,8623601656,4245828464,7661695812,(-1533397476),299487828,1629324081]⟩,⟨[fr544,fr76,fr34,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr80,fr144,fr146,fr200,fr201,fr153,fr202],[60,3258901980,56924746184,4284839528,8528311028,50574455668,116259236,600000,1502589000,10093028520,5362672340,25664988616,(-31027660956),(-43913468752),2555662460,1497439140,7749181521]⟩,⟨[fr544,fr34,fr2,fr210,fr13,fr5,fr156,fr146,fr200,fr201,fr153,fr205,fr98,fr118,fr214,fr49,fr392],[12,6175393308,12021141660,174356160,120000,300517800,3087738840,9263216520,9803848312,511132492,299487828,(-1028288481),651780396,3217603404,7254814812,19991870544,2018605704]⟩,⟨[fr544,fr2,fr210,fr13,fr5,fr156,fr146,fr200,fr201,fr153,fr205,fr98,fr118,fr214,fr49,fr237,fr123],[60,78631888224,871780800,600000,1502589000,9263300892,46316082600,73720814792,2555662460,1497439140,(-5141442405),3258901980,36274074060,73326433908,99959352720,18526179924,10093028520]⟩,⟨[fr544,fr34,fr2,fr210,fr13,fr5,fr6,fr146,fr200,fr201,fr153,fr205,fr98,fr118,fr49,fr237,fr394],[12,16517946960,21284358180,174356160,120000,300517800,2018605704,9263216520,22154803672,511132492,299487828,(-1028288481),651780396,7254814812,19991870544,9263216520,25781247852]⟩,⟨[fr544,fr2,fr210,fr13,fr5,fr6,fr146,fr200,fr201,fr153,fr205,fr98,fr118,fr214,fr49,fr240,fr395],[12,21284526924,174356160,120000,300517800,2018605704,(-84372),3628201888,511132492,299487828,(-1028288481),651780396,7254814812,16518115704,19991954916,84372,9263385264]⟩,⟨[fr544,fr2,fr3,fr4,fr13,fr5,fr6,fr146,fr200,fr201,fr153,fr205,fr98,fr118,fr49,fr238,fr169],[60,21690854664,132546612,1004327412,600000,1502589000,10093028520,2008232964,22158319088,2555662460,1497439140,(-4639278699),3258901980,36274074060,54647175672,39286634436,41294867400]⟩,⟨[fr544,fr34,fr2,fr210,fr13,fr5,fr6,fr146,fr200,fr201,fr153,fr205,fr98,fr118,fr49,fr238,fr409],[24,33035893920,42568716360,348712320,240000,601035600,4037211408,(-7254814812),(-7252888360),1022264984,598975656,4388735001,1303560792,14509629624,39983741088,7254814812,25781247852]⟩,⟨[fr544,fr2,fr210,fr13,fr6,fr78,fr185,fr146,fr200,fr201,fr153,fr205,fr98,fr118,fr127,fr172,fr411],[12,27542481072,174356160,120000,2018605704,300517800,15574174692,12869430120,29367230872,511132492,299487828,(-1629324081),651780396,7254814812,4417695852,12568912320,31791603852]⟩,⟨[fr544,fr76,fr34,fr16,fr210,fr13,fr6,fr78,fr38,fr80,fr156,fr146,fr157,fr200,fr201,fr153,fr206],[12,651780396,13041742750,1804581314,174356160,120000,197161359,300517800,1821444345,1203975374,3175686410,8623601656,4245828464,8172828304,511132492,299487828,1629324081]⟩,⟨[fr544,fr76,fr34,fr2,fr3,fr13,fr5,fr7,fr38,fr80,fr81,fr156,fr144,fr146,fr157,fr208,fr153],[14,760410462,15385768368,7924836428,4595264058,140000,350604100,759823714,2355039988,1504564784,589592332,1485829963,2399339789,553585316,3055481257,1199371390,349402466]⟩,⟨[fr596,fr1,fr75,fr15,fr24,fr3,fr12,fr78,fr121,fr8,fr9,fr10,fr346,fr29,fr30,fr597,fr153],[2,65282308,112132268,1994507304,610943343,167724468,1128,32791425,566571975,8806894,109954218,2630582534,130831480,(-451767076),17044458,19608011,89329440]⟩,⟨[fr596,fr1,fr75,fr15,fr24,fr3,fr78,fr121,fr8,fr9,fr10,fr346,fr29,fr30,fr597,fr82,fr155],[2,65282308,112132268,1994507304,610943343,167724468,32791425,566571975,8806894,109954218,2630582534,130831480,(-451767076),17044458,19608011,1128,89329440]⟩,⟨[fr596,fr1,fr75,fr15,fr24,fr3,fr12,fr121,fr9,fr10,fr346,fr28,fr29,fr30,fr260,fr597,fr153],[2,65282308,112132268,1968399192,353015390,167724468,1128,313047469,367882171,2359600525,261997180,270982009,(-495488976),17044458,10930475,19608011,89329440]⟩,⟨[fr596,fr1,fr75,fr15,fr24,fr3,fr121,fr9,fr10,fr346,fr28,fr29,fr30,fr260,fr597,fr82,fr155],[2,65282308,112132268,1968399192,353015390,167724468,313047469,367882171,2359600525,261997180,270982009,(-495488976),17044458,10930475,19608011,1128,89329440]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr29,fr30,fr260,fr250,fr153],[12,391693848,672793608,2041329376,7374050160,1006346808,6768,12649555644,470592264,3059704020,8512056840,6203670180,(-5743998097),102266748,104798872,14221538724,535976640]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr3,fr249,fr6,fr7,fr27,fr9,fr29,fr30,fr260,fr250,fr82,fr155],[12,391693848,672793608,2041329376,7374050160,1006346808,12649555644,470592264,3059704020,8512056840,6203670180,(-5743998097),102266748,104798872,14221538724,6768,535976640]⟩,⟨[fr596,fr1,fr75,fr37,fr2,fr15,fr3,fr12,fr249,fr38,fr9,fr10,fr29,fr30,fr39,fr253,fr153],[2,65282308,112132268,655024948,334326580,2797842408,167724468,1128,261997180,269019025,509950670,2894250814,(-452101296),17044458,190586981,26199718,89329440]⟩,⟨[fr596,fr1,fr75,fr37,fr2,fr15,fr3,fr249,fr38,fr9,fr10,fr29,fr30,fr39,fr253,fr82,fr155],[2,65282308,112132268,655024948,334326580,2797842408,167724468,261997180,269019025,509950670,2894250814,(-452101296),17044458,190586981,26199718,1128,89329440]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr15,fr3,fr12,fr249,fr6,fr7,fr9,fr10,fr29,fr30,fr254,fr153],[1,32641154,56066134,196481886,429160470,612929664,83862234,564,392995770,39216022,778969695,778969695,399136687,(-226050648),8522229,13099859,44664720]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr15,fr3,fr249,fr6,fr7,fr9,fr10,fr29,fr30,fr254,fr82,fr155],[1,32641154,56066134,196481886,429160470,612929664,83862234,392995770,39216022,778969695,778969695,399136687,(-226050648),8522229,13099859,564,44664720]⟩,⟨[fr596,fr1,fr75,fr15,fr85,fr3,fr12,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr255,fr256,fr153],[2,65282308,112132268,730080340,63996,167724468,1128,306590682,611838403,334262584,2108323270,(-452101296),17044458,533406359,392963772,26199718,89329440]⟩,⟨[fr596,fr1,fr75,fr15,fr85,fr3,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr255,fr256,fr82,fr155],[2,65282308,112132268,730080340,63996,167724468,306590682,611838403,334262584,2108323270,(-452101296),17044458,533406359,392963772,26199718,1128,89329440]⟩,⟨[fr596,fr1,fr75,fr37,fr2,fr15,fr24,fr3,fr12,fr249,fr38,fr10,fr29,fr30,fr39,fr153,fr600],[2,65282308,112132268,1324061588,334326580,1777941068,509950670,167724468,1128,261997180,778969695,2894250814,(-452101296),17044458,700537651,89329440,26199718]⟩,⟨[fr596,fr1,fr75,fr2,fr15,fr24,fr3,fr12,fr249,fr38,fr8,fr10,fr29,fr30,fr39,fr153,fr601],[2,65282308,112132268,86405088,205957988,786023538,167724468,1128,261997180,655008949,247921492,1846262094,(-452101296),17044458,576576905,89329440,26199718]⟩,⟨[fr596,fr1,fr75,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr28,fr29,fr30,fr39,fr257,fr153,fr602],[22,718105388,1233454948,4463583920,3265858632,11373395330,1844969148,12408,8568666645,20809043416,1595817058,(-4973114256),187489038,7705914161,78599154,982623840,209597744]⟩,⟨[fr596,fr1,fr75,fr2,fr15,fr24,fr3,fr12,fr249,fr38,fr8,fr10,fr29,fr30,fr39,fr153,fr603],[6,195846924,336396804,521212444,617873964,2620067794,503173404,3384,523994360,2096025437,481767296,5538786282,(-1356303888),51133374,1860729305,267988320,13099859]⟩,⟨[fr596,fr1,fr75,fr2,fr15,fr24,fr3,fr12,fr249,fr38,fr10,fr28,fr29,fr30,fr39,fr153,fr604],[12,391693848,672793608,2005959480,3162817112,6203670180,1006346808,6768,523994360,4673818170,12041107156,84454128,(-2712607776),102266748,4203225906,535976640,13099859]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr3,fr249,fr6,fr7,fr27,fr9,fr29,fr30,fr260,fr257,fr82,fr155],[300,9792346200,16819840200,45107593265,291012794430,25158670200,280685044290,11764806600,76492600500,212801421000,155091754500,(-66566617670),2556668700,249715346,3555384681,169200,13399416000]⟩,⟨[fr596,fr1,fr75,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr28,fr29,fr30,fr39,fr261,fr153,fr602],[10,326411540,560661340,1671632900,1806023190,5169725150,838622340,5640,3894848475,9619427095,921869275,(-2260506480),85222290,3502688255,39299577,446647200,91699013]⟩,⟨[fr596,fr1,fr75,fr37,fr2,fr15,fr24,fr3,fr12,fr249,fr38,fr10,fr29,fr30,fr39,fr153,fr604],[12,391693848,672793608,84454128,2005959480,3331725368,6203670180,1006346808,6768,523994360,4673818170,12125561284,(-2712607776),102266748,4203225906,535976640,13099859]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr3,fr249,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr261,fr82,fr155],[1,32641154,56066134,285417190,602222346,83862234,916990130,39216022,254975335,435059056,516972515,137139507,(-226050648),8522229,13099859,564,44664720]⟩]
private theorem frk23:FQ.allOk 16 frc23=true:=by decide +kernel
@[reducible] private noncomputable def frc24:List FQ.C:=[⟨[fr596,fr1,fr75,fr15,fr24,fr3,fr12,fr78,fr121,fr8,fr9,fr10,fr346,fr65,fr66,fr597,fr149],[2,65282308,112132268,1994507304,610943343,167724468,1128,32791425,566571975,8806894,109954218,2630582534,130831480,(-451767076),17044458,19608011,89329440]⟩,⟨[fr596,fr1,fr75,fr15,fr24,fr3,fr12,fr121,fr9,fr10,fr346,fr28,fr65,fr66,fr260,fr597,fr149],[2,65282308,112132268,1968399192,353015390,167724468,1128,313047469,367882171,2359600525,261997180,270982009,(-495488976),17044458,10930475,19608011,89329440]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr65,fr66,fr260,fr250,fr149],[12,391693848,672793608,2041329376,7374050160,1006346808,6768,12649555644,470592264,3059704020,8512056840,6203670180,(-5743998097),102266748,104798872,14221538724,535976640]⟩,⟨[fr596,fr1,fr75,fr37,fr2,fr15,fr3,fr12,fr249,fr38,fr9,fr10,fr65,fr66,fr39,fr253,fr149],[2,65282308,112132268,655024948,334326580,2797842408,167724468,1128,261997180,269019025,509950670,2894250814,(-452101296),17044458,190586981,26199718,89329440]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr15,fr3,fr12,fr249,fr6,fr7,fr9,fr10,fr65,fr66,fr254,fr149],[1,32641154,56066134,196481886,429160470,612929664,83862234,564,392995770,39216022,778969695,778969695,399136687,(-226050648),8522229,13099859,44664720]⟩,⟨[fr596,fr1,fr75,fr15,fr85,fr3,fr12,fr43,fr38,fr8,fr10,fr65,fr66,fr39,fr255,fr256,fr149],[2,65282308,112132268,730080340,63996,167724468,1128,306590682,611838403,334262584,2108323270,(-452101296),17044458,533406359,392963772,26199718,89329440]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr65,fr66,fr260,fr257,fr149],[300,9792346200,16819840200,45107593265,291012794430,25158670200,169200,280685044290,11764806600,76492600500,212801421000,155091754500,(-66566617670),2556668700,249715346,3555384681,13399416000]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr10,fr65,fr66,fr261,fr149],[1,32641154,56066134,285417190,602222346,83862234,564,916990130,39216022,254975335,435059056,516972515,137139507,(-226050648),8522229,13099859,44664720]⟩,⟨[fr596,fr1,fr75,fr37,fr15,fr24,fr85,fr3,fr12,fr78,fr121,fr9,fr10,fr67,fr68,fr597,fr149],[2,65282308,112132268,248452619,2509026330,353683830,130831480,167724468,1128,32791425,575378869,105550771,2892245494,451767076,17044458,19608011,89329440]⟩,⟨[fr596,fr1,fr75,fr37,fr15,fr85,fr3,fr12,fr80,fr121,fr9,fr10,fr67,fr68,fr260,fr597,fr149],[2,65282308,112132268,623997399,3330379970,148011200,167724468,1128,113985980,313047469,196903201,3154576894,495488976,17044458,10930475,19608011,89329440]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr67,fr68,fr260,fr250,fr149],[12,391693848,672793608,2041329376,7374050160,1006346808,6768,12649555644,470592264,3059704020,8512056840,6203670180,5743998097,102266748,104798872,14221538724,535976640]⟩,⟨[fr596,fr1,fr75,fr37,fr2,fr15,fr3,fr12,fr249,fr38,fr9,fr10,fr67,fr68,fr39,fr253,fr149],[2,65282308,112132268,655024948,334326580,2797842408,167724468,1128,261997180,269019025,509950670,2894250814,452101296,17044458,190586981,26199718,89329440]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr15,fr3,fr12,fr249,fr6,fr7,fr9,fr10,fr67,fr68,fr254,fr149],[1,32641154,56066134,196481886,429160470,612929664,83862234,564,392995770,39216022,778969695,778969695,399136687,226050648,8522229,13099859,44664720]⟩,⟨[fr596,fr1,fr75,fr2,fr15,fr24,fr3,fr12,fr43,fr38,fr10,fr67,fr68,fr39,fr255,fr256,fr149],[2,65282308,112132268,334326580,729952348,31998,167724468,1128,640917262,778969695,2108259274,452101296,17044458,700537651,392995770,26199718,89329440]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr67,fr68,fr260,fr257,fr149],[300,9792346200,16819840200,45107593265,291012794430,25158670200,169200,280685044290,11764806600,76492600500,212801421000,155091754500,66566617670,2556668700,249715346,3555384681,13399416000]⟩,⟨[fr596,fr1,fr75,fr34,fr2,fr3,fr12,fr249,fr6,fr7,fr27,fr9,fr10,fr67,fr68,fr261,fr149],[1,32641154,56066134,285417190,602222346,83862234,564,916990130,39216022,254975335,435059056,516972515,137139507,226050648,8522229,13099859,44664720]⟩,⟨[fr605,fr98,fr2,fr16,fr77,fr3,fr4,fr13,fr5,fr6,fr79,fr81,fr82,fr185,fr83,fr84,fr271],[1,56066134,1295696813,185346682,661133846,83862241,7,564,26199718,39216022,778969695,32641154,1021633637,778966695,8522229,778969702,44664720]⟩,⟨[fr605,fr98,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr79,fr81,fr82,fr185,fr83,fr84,fr272,fr273],[6,336396804,5339833094,1825441138,1322267734,3384,157198308,3706398412,235296132,496827494,195846924,8774337206,4673800170,51133374,5996085904,62578603,267988320]⟩,⟨[fr605,fr98,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr79,fr81,fr82,fr185,fr29,fr88,fr84,fr273],[6,336396804,5339833094,1825441138,1322267734,3384,157198308,3706398412,235296132,496827494,195846924,8774337206,4673800170,90821519,51133374,5996085904,267988320]⟩,⟨[fr605,fr98,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr79,fr185,fr29,fr88,fr84,fr131,fr192,fr273],[6,336396804,5339833094,1825441138,1322267734,3384,157198308,3706398412,235296132,496827494,4673800170,90821519,51133374,5996085904,8774337206,(-195846924),267988320]⟩,⟨[fr605,fr98,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr79,fr185,fr29,fr88,fr84,fr200,fr201,fr273],[6,336396804,5339833094,1825441138,1322267734,3384,157198308,3706398412,235296132,496827494,4673800170,90821519,51133374,5996085904,(-8709054898),65282308,267988320]⟩,⟨[fr605,fr98,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr79,fr185,fr29,fr88,fr84,fr207,fr208,fr273],[6,336396804,5339833094,1825441138,1322267734,3384,157198308,3706398412,235296132,496827494,4673800170,90821519,51133374,5996085904,8578490282,195846924,267988320]⟩,⟨[fr605,fr2,fr3,fr13,fr5,fr63,fr38,fr81,fr82,fr185,fr217,fr89,fr90,fr91,fr92,fr14,fr273],[8,17540018968,1993165606,4512,209597744,5604301208,313728176,261129232,2160386588,8657193864,1322267734,6450832724,1103192570,303816093,68177832,448529072,357317760]⟩,⟨[fr605,fr1,fr2,fr24,fr218,fr3,fr13,fr5,fr6,fr7,fr8,fr185,fr97,fr113,fr287,fr110,fr288],[3,97923462,5667959499,183223639,285156174,251586702,1692,78599154,117648066,192754054,2529663139,4866563224,90821519,1706840763,168198402,25566687,133994160]⟩,⟨[fr605,fr1,fr98,fr37,fr15,fr3,fr4,fr13,fr5,fr6,fr185,fr113,fr148,fr149,fr284,fr607,fr118],[2,65282308,112132268,780596714,3051184724,1607828030,1440103562,1128,52399436,78432044,777336676,1137893842,529947665,17044458,89329440,2998042952,1557939390]⟩,⟨[fr605,fr1,fr98,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr185,fr113,fr154,fr155,fr286,fr228,fr118],[6,195846924,336396804,5499258410,11832746492,1825441138,1322267734,3384,157198308,235296132,5170627664,3413681526,90821519,51133374,267988320,5996085904,4673818170]⟩,⟨[fr605,fr1,fr98,fr37,fr2,fr3,fr4,fr13,fr5,fr79,fr113,fr154,fr155,fr286,fr122,fr123,fr613],[6,195846924,336396804,4673800170,6662118828,1825441138,1322267734,3384,157198308,5170627664,3413681526,90821519,51133374,267988320,496809494,235296132,5996085904]⟩]
private theorem frk24:FQ.allOk 16 frc24=true:=by decide +kernel
@[reducible] private noncomputable def frc25:List FQ.C:=[⟨[fr74,fr1,fr34,fr2,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr82,fr97,fr13,fr98,fr99,fr100,fr101],[3,130474500,4157234700,1545305100,627281300,973317700,694878750,595827150,75636000,567073500,709158800,1766095200,641649450,158992500,111392700,420619125,69858300,420619125]⟩,⟨[fr74,fr1,fr34,fr2,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr82,fr97,fr104,fr105,fr14,fr106,fr101],[3,130474500,4157234700,1545305100,627281300,973317700,694878750,595827150,75636000,567073500,709158800,1766095200,641649450,420619125,158992500,111392700,69858300,420619125]⟩,⟨[fr74,fr1,fr34,fr2,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr82,fr97,fr108,fr105,fr109,fr110,fr101],[3,130474500,4157234700,1545305100,627281300,973317700,694878750,595827150,75636000,567073500,709158800,1766095200,641649450,420619125,158992500,111392700,69858300,420619125]⟩,⟨[fr74,fr34,fr2,fr15,fr85,fr3,fr4,fr5,fr6,fr80,fr81,fr97,fr98,fr129,fr130,fr131,fr132,fr101],[3,4157234700,1545305100,627281300,973317700,694878750,595827150,75636000,567073500,709158800,130474500,641649450,59340975,158992500,52051725,1896569700,69858300,420619125]⟩,⟨[fr74,fr34,fr2,fr15,fr3,fr5,fr38,fr80,fr203,fr204,fr144,fr146,fr200,fr201,fr153,fr205,fr13,fr98],[3,2919758100,307828500,249232300,2574004800,75636000,567073500,331109800,113890100,113890100,1237476600,(-1682476500),(-1853078200),43491500,69858300,320824725,158992500,111392700]⟩,⟨[fr211,fr1,fr37,fr2,fr15,fr85,fr210,fr5,fr6,fr80,fr82,fr112,fr97,fr13,fr98,fr99,fr100,fr101],[3,45000015000,2686931100,1711942200,564860600,976658200,13288200,75238200,699302400,747733700,1827467400,(-1069998900),1205582700,154249800,36451200,431097975,99442200,431097975]⟩,⟨[fr211,fr1,fr37,fr2,fr15,fr85,fr210,fr5,fr6,fr80,fr82,fr112,fr97,fr104,fr105,fr14,fr106,fr101],[3,45000015000,2686931100,1711942200,564860600,976658200,13288200,75238200,699302400,747733700,1827467400,(-1069998900),1205582700,431097975,154249800,36451200,99442200,431097975]⟩,⟨[fr211,fr1,fr37,fr2,fr15,fr85,fr210,fr5,fr6,fr80,fr82,fr112,fr97,fr108,fr105,fr109,fr110,fr101],[3,45000015000,2686931100,1711942200,564860600,976658200,13288200,75238200,699302400,747733700,1827467400,(-1069998900),1205582700,431097975,154249800,36451200,99442200,431097975]⟩,⟨[fr211,fr37,fr2,fr15,fr85,fr210,fr5,fr6,fr80,fr81,fr112,fr97,fr13,fr98,fr129,fr131,fr132,fr101],[3,2686931100,1711942200,564860600,976658200,13288200,75238200,699302400,747733700,45000015000,(-1069998900),1205582700,21478425,36451200,132771375,46827482400,99442200,431097975]⟩,⟨[fr268,fr98,fr2,fr16,fr77,fr3,fr13,fr5,fr269,fr38,fr79,fr270,fr81,fr82,fr185,fr83,fr84,fr271],[1,51980458,2206883168,1082397550,646516383,8436301,15000010000,25124448,1,217959104,298539479,1,15000000020,15930866862,734455722,9375383,734457686,40959376]⟩,⟨[fr268,fr98,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr81,fr82,fr86,fr83,fr276,fr271],[20,1039609160,14689114420,11090194736,1531549636,8278687748,8109961728,300000200000,502488980,4359182080,14914870584,9868008128,300000000400,312038145328,822398989,187507660,11399557764,819187520]⟩,⟨[fr268,fr98,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr81,fr82,fr86,fr83,fr276,fr273],[20,1039609160,14689114420,11090194736,1531549636,8278687748,8109961728,300000200000,502488980,4359182080,14914870584,9868008128,300000000400,312038145328,1641586509,187507660,11399557764,819187520]⟩,⟨[fr268,fr98,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr81,fr82,fr29,fr88,fr276,fr273],[20,1039609160,14689114420,11090194736,1531549636,8278687748,8109961728,300000200000,502488980,4359182080,14914870584,9868008128,300000000400,312038145328,2204109489,187507660,11399557764,819187520]⟩,⟨[fr268,fr98,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr29,fr88,fr276,fr131,fr192,fr273],[20,1039609160,14689114420,11090194736,1531549636,8278687748,8109961728,300000200000,502488980,4359182080,14914870584,9868008128,2204109489,187507660,11399557764,312038145328,(-300000000400),819187520]⟩,⟨[fr268,fr98,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr29,fr88,fr276,fr200,fr201,fr273],[60,3118827480,44067343260,33270584208,4594648908,24836063244,24329885184,900000600000,1507466940,13077546240,44744611752,29604024384,6612328467,562522980,34198673292,(-636114435584),300000000400,2457562560]⟩,⟨[fr268,fr98,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr29,fr88,fr276,fr207,fr208,fr273],[20,1039609160,14689114420,11090194736,1531549636,8278687748,8109961728,300000200000,502488980,4359182080,14914870584,9868008128,2204109489,187507660,11399557764,12038144928,300000000400,819187520]⟩,⟨[fr268,fr98,fr2,fr16,fr3,fr13,fr6,fr269,fr79,fr270,fr81,fr82,fr185,fr90,fr93,fr92,fr67,fr273],[4,207921832,9693320148,150575584,33745204,60000040000,871836416,100497796,2636337372,100497796,60000000080,57847805960,5574160256,2535839576,3792039036,37501532,683674463,163837504]⟩,⟨[fr268,fr98,fr2,fr16,fr3,fr13,fr6,fr269,fr79,fr270,fr81,fr82,fr185,fr90,fr93,fr94,fr95,fr273],[4,207921832,9693320148,150575584,33745204,60000040000,871836416,100497796,2636337372,100497796,60000000080,57847805960,5574160256,2535839576,3792039036,571169867,37501532,163837504]⟩,⟨[fr268,fr98,fr2,fr16,fr3,fr13,fr6,fr269,fr79,fr270,fr81,fr82,fr185,fr90,fr93,fr96,fr88,fr273],[4,207921832,9693320148,150575584,33745204,60000040000,871836416,100497796,2636337372,100497796,60000000080,57847805960,5574160256,2535839576,3792039036,571169867,37501532,163837504]⟩,⟨[fr268,fr1,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr79,fr82,fr185,fr97,fr14,fr99,fr100,fr289,fr284],[2,30000000040,1817960398,387046877,370174275,30000020000,50248898,220375721,215542487,1037830406,2723755528,1468911442,60836639,103960916,949963147,18750766,949963147,81918752]⟩,⟨[fr268,fr1,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr79,fr82,fr185,fr97,fr14,fr100,fr289,fr99,fr284],[2,30000000040,1817960398,387046877,370174275,30000020000,50248898,220375721,215542487,1037830406,2723755528,1468911442,60836639,103960916,18750766,949963147,949963147,81918752]⟩,⟨[fr268,fr1,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr79,fr82,fr185,fr97,fr104,fr285,fr106,fr289,fr286],[2,30000000040,1817960398,387046877,370174275,30000020000,50248898,220375721,215542487,1037830406,2723755528,1468911442,60836639,949963147,103960916,18750766,949963147,81918752]⟩,⟨[fr268,fr1,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr79,fr82,fr185,fr97,fr285,fr106,fr289,fr104,fr286],[2,30000000040,1817960398,387046877,370174275,30000020000,50248898,220375721,215542487,1037830406,2723755528,1468911442,60836639,103960916,18750766,949963147,949963147,81918752]⟩]
private theorem frk25:FQ.allOk 17 frc25=true:=by decide +kernel
@[reducible] private noncomputable def frc26:List FQ.C:=[⟨[fr268,fr1,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr79,fr185,fr97,fr113,fr285,fr110,fr289,fr299,fr286],[2,30000000040,1817960398,387046877,370174275,30000020000,50248898,220375721,215542487,1037830406,1468911442,60836639,1076097060,103960916,18750766,949963147,949963147,81918752]⟩,⟨[fr268,fr1,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr185,fr145,fr315,fr65,fr14,fr147,fr273],[4,60000000080,8817980620,2159944938,3374358160,3340612956,60000040000,100497796,871836416,979276920,4126249596,2937822884,4296551526,(-3139221858),1300132203,207921832,37501532,163837504]⟩,⟨[fr268,fr1,fr98,fr15,fr3,fr13,fr5,fr6,fr7,fr270,fr82,fr185,fr320,fr315,fr148,fr149,fr284,fr219],[4,60000000080,207921832,15274477084,6714971116,60000040000,100497796,871836416,9347650524,4095160428,12719352648,6278435840,3340612956,(-7435773384),1300132203,37501532,163837504,8593103052]⟩,⟨[fr268,fr1,fr98,fr37,fr2,fr3,fr4,fr13,fr5,fr63,fr82,fr315,fr148,fr149,fr284,fr49,fr123,fr321],[20,300000000400,1039609160,14689114420,11090194736,8278687748,8109961728,300000200000,502488980,14689153800,12038144928,(-11399557764),2204109489,187507660,819187520,9868008128,4359182080,11399557764]⟩,⟨[fr268,fr1,fr98,fr2,fr3,fr4,fr13,fr5,fr6,fr82,fr185,fr315,fr148,fr149,fr284,fr127,fr322,fr118],[20,300000000400,1039609160,25779309156,8278687748,8109961728,300000200000,502488980,4359182080,12038144928,14689114420,(-11399557764),2204109489,187507660,819187520,(-4821106292),(-11399557764),14689153800]⟩,⟨[fr268,fr1,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr82,fr315,fr152,fr14,fr153,fr323],[20,300000000400,14689114420,11090194736,1531549636,8278687748,8109961728,300000200000,502488980,4359182080,14914870584,9868008128,12038144928,(-11399557764),2204109489,1039609160,187507660,819187520]⟩,⟨[fr268,fr1,fr98,fr2,fr3,fr13,fr5,fr38,fr270,fr82,fr320,fr315,fr154,fr155,fr286,fr226,fr227,fr49],[6,90000000120,311882748,1673669596,4526794996,90000060000,150746694,1307754624,597078964,2442043938,2238088595,(-2835167559),563782885,56252298,245756256,6644822921,7619322538,3142923168]⟩,⟨[fr268,fr1,fr98,fr37,fr2,fr3,fr4,fr13,fr5,fr63,fr79,fr82,fr315,fr154,fr155,fr286,fr123,fr321],[20,300000000400,1039609160,14689114420,11090194736,8278687748,8109961728,300000200000,502488980,4821145672,9868008128,12038144928,(-11399557764),2204109489,187507660,819187520,4359182080,11399557764]⟩,⟨[fr268,fr1,fr37,fr2,fr3,fr13,fr269,fr270,fr185,fr329,fr315,fr157,fr113,fr158,fr14,fr95,fr330,fr331],[108,1620000002160,11305642720,97699488324,911120508,1620001080000,1405685868,22081294760,129301430360,53341396224,145887352900,19269923024,136518362144,(-25883623401),5613889464,1012541364,1307754624,4423612608]⟩,⟨[fr268,fr1,fr275,fr3,fr13,fr38,fr315,fr113,fr158,fr14,fr95,fr39,fr332,fr333,fr331,fr234,fr235,fr49],[4,60000000080,880029844,33745204,60000040000,1468915380,2109240270,6370674660,(-872663255),207921832,37501532,597078964,2486781134,50248898,163837504,7911385152,10570959398,5974789874]⟩,⟨[fr268,fr1,fr37,fr2,fr3,fr13,fr38,fr315,fr113,fr158,fr14,fr95,fr39,fr333,fr331,fr236,fr49,fr336],[4,60000000080,13057740532,4973562268,33745204,60000040000,1468915380,4596021404,11344236928,(-872663255),207921832,37501532,597078964,50248898,163837504,10119917648,8461571008,4093532424]⟩,⟨[fr268,fr1,fr37,fr2,fr3,fr13,fr38,fr315,fr113,fr158,fr14,fr95,fr39,fr337,fr331,fr236,fr49,fr338],[4,60000000080,4870675684,4973562268,33745204,60000040000,1468915380,2549255192,7250704504,(-872663255),207921832,37501532,597078964,2046766212,163837504,3979619012,8461571008,50248898]⟩,⟨[fr268,fr1,fr2,fr3,fr13,fr38,fr315,fr113,fr158,fr14,fr95,fr39,fr337,fr331,fr236,fr49,fr339,fr340],[12,180000000240,24662038172,101235612,180000120000,4406746140,7647765576,21752113512,(-2617989765),623765496,112504596,1791236892,11010974320,491512512,11938857036,30255388708,1855741804,150746694]⟩,⟨[fr268,fr1,fr2,fr3,fr13,fr6,fr185,fr315,fr113,fr158,fr14,fr95,fr333,fr331,fr236,fr127,fr322,fr118],[4,60000000080,18031302800,33745204,60000040000,871836416,13057740532,4596021404,11344236928,(-872663255),207921832,37501532,50248898,163837504,10119917648,(-4596169524),4093532424,2937830760]⟩,⟨[fr268,fr1,fr2,fr275,fr3,fr13,fr38,fr82,fr315,fr158,fr14,fr95,fr39,fr339,fr341,fr331,fr49,fr171],[16,240000000320,31645540608,927882716,134980816,240000160000,5875661520,978368648,(-4793572564),3772672967,831687328,150006128,2388315856,1855733928,200995592,655350016,39721929800,29053303948]⟩,⟨[fr268,fr1,fr37,fr2,fr3,fr13,fr38,fr185,fr329,fr315,fr113,fr158,fr14,fr95,fr39,fr342,fr343,fr331],[12,180000000240,13266199412,4367950236,101235612,180000120000,4406746140,25384713024,11979149864,31646358132,21832699168,(-4125456705),623765496,112504596,1791236892,5798558400,301493388,491512512]⟩,⟨[fr268,fr1,fr98,fr37,fr2,fr3,fr13,fr269,fr270,fr185,fr329,fr315,fr157,fr113,fr96,fr188,fr330,fr273],[108,1620000002160,5613889464,11305642720,97699488324,911120508,1620001080000,1405685868,22081294760,129301430360,53341396224,145887352900,19269923024,136518362144,25883623401,1012541364,1307754624,4423612608]⟩,⟨[fr268,fr1,fr98,fr37,fr2,fr15,fr3,fr13,fr38,fr315,fr157,fr113,fr96,fr188,fr39,fr337,fr333,fr273],[12,180000000240,623765496,6652789028,6961448780,6452239072,101235612,180000120000,4406746140,3668146564,7959238024,13792875488,2617989765,112504596,1791236892,2160679624,150746694,491512512]⟩,⟨[fr268,fr1,fr98,fr2,fr3,fr13,fr38,fr185,fr329,fr157,fr189,fr113,fr96,fr188,fr39,fr242,fr341,fr273],[12,180000000240,623765496,10589225273,101235612,180000120000,4406746140,7928978431,502488980,5120186782,2336562262,13792875488,2617989765,112504596,1791236892,10078655,150746694,491512512]⟩,⟨[fr268,fr1,fr98,fr37,fr2,fr3,fr13,fr38,fr185,fr329,fr315,fr113,fr96,fr188,fr39,fr342,fr343,fr273],[12,180000000240,623765496,13266199412,4367950236,101235612,180000120000,4406746140,25384713024,11979149864,31646358132,21832699168,4125456705,112504596,1791236892,5798558400,301493388,491512512]⟩,⟨[fr268,fr1,fr98,fr37,fr2,fr3,fr13,fr269,fr270,fr185,fr329,fr315,fr157,fr113,fr88,fr190,fr330,fr273],[108,1620000002160,5613889464,11305642720,97699488324,911120508,1620001080000,1405685868,22081294760,129301430360,53341396224,145887352900,19269923024,136518362144,1012541364,25883623401,1307754624,4423612608]⟩,⟨[fr268,fr1,fr98,fr37,fr2,fr15,fr3,fr13,fr38,fr315,fr157,fr113,fr88,fr190,fr39,fr337,fr333,fr273],[12,180000000240,623765496,6652789028,6961448780,6452239072,101235612,180000120000,4406746140,3668146564,7959238024,13792875488,112504596,2617989765,1791236892,2160679624,150746694,491512512]⟩,⟨[fr268,fr1,fr98,fr2,fr3,fr13,fr38,fr185,fr315,fr157,fr189,fr113,fr88,fr190,fr39,fr242,fr341,fr273],[12,180000000240,623765496,10337980783,101235612,180000120000,4406746140,7175244961,(-1507466940),5371431272,2587806752,13792875488,112504596,2617989765,1791236892,261323145,150746694,491512512]⟩,⟨[fr268,fr1,fr98,fr37,fr2,fr3,fr13,fr38,fr185,fr329,fr315,fr113,fr88,fr190,fr39,fr342,fr343,fr273],[12,180000000240,623765496,13266199412,4367950236,101235612,180000120000,4406746140,25384713024,11979149864,31646358132,21832699168,112504596,4125456705,1791236892,5798558400,301493388,491512512]⟩,⟨[fr268,fr98,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr329,fr315,fr157,fr191,fr192,fr153,fr323],[14,727726412,11023297588,11136556534,2709328139,2591219925,210000140000,351742286,3051427456,3536402988,4606270216,740917494,(-2383517734),3661087153,(-210198026304),(-210000000280),131255362,573431264]⟩,⟨[fr268,fr98,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr329,fr315,fr157,fr200,fr201,fr153,fr323],[42,2183179236,33069892764,33409669602,8127984417,7773659775,630000420000,1055226858,9154282368,10609208964,13818810648,2222752482,(-7150553202),10983261459,(-420594078632),210000000280,393766086,1720293792]⟩,⟨[fr268,fr98,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr329,fr315,fr157,fr207,fr208,fr153,fr323],[14,727726412,11023297588,11136556534,2709328139,2591219925,210000140000,351742286,3051427456,3536402988,4606270216,740917494,(-2383517734),3661087153,198026024,210000000280,131255362,573431264]⟩]
private theorem frk26:FQ.allOk 17 frc26=true:=by decide +kernel
@[reducible] private noncomputable def frc27:List FQ.C:=[⟨[fr349,fr98,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr81,fr82,fr86,fr83,fr276,fr271],[60,3112969260,82848352560,33350125164,11695717268,19510996276,24772300812,24315785592,600000,1507291140,10061638920,14706206960,1846743420,38018895492,2475354411,548725740,34217203236,2478720960]⟩,⟨[fr349,fr98,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr81,fr82,fr86,fr83,fr276,fr273],[60,3112969260,82848352560,33350125164,11695717268,19510996276,24772300812,24315785592,600000,1507291140,10061638920,14706206960,1846743420,38018895492,4954075371,548725740,34217203236,2478720960]⟩,⟨[fr349,fr98,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr81,fr82,fr29,fr88,fr276,fr273],[60,3112969260,82848352560,33350125164,11695717268,19510996276,24772300812,24315785592,600000,1507291140,10061638920,14706206960,1846743420,38018895492,6600252591,548725740,34217203236,2478720960]⟩,⟨[fr349,fr98,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr29,fr88,fr276,fr131,fr192,fr273],[60,3112969260,82848352560,33350125164,11695717268,19510996276,24772300812,24315785592,600000,1507291140,10061638920,14706206960,6600252591,548725740,34217203236,38018895492,(-1846743420),2478720960]⟩,⟨[fr349,fr98,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr29,fr88,fr276,fr200,fr201,fr273],[60,3112969260,82848352560,33350125164,11695717268,19510996276,24772300812,24315785592,600000,1507291140,10061638920,14706206960,6600252591,548725740,34217203236,(-37403314352),615581140,2478720960]⟩,⟨[fr349,fr98,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr29,fr88,fr276,fr207,fr208,fr273],[60,3112969260,82848352560,33350125164,11695717268,19510996276,24772300812,24315785592,600000,1507291140,10061638920,14706206960,6600252591,548725740,34217203236,36172152072,1846743420,2478720960]⟩,⟨[fr349,fr98,fr34,fr2,fr16,fr3,fr13,fr6,fr269,fr79,fr270,fr81,fr89,fr90,fr93,fr92,fr67,fr273],[4,207531284,4911141072,7916070004,3944639564,30434348,40000,670775928,100486076,2639783164,100486076,123116228,2027700732,511596356,3787843148,36581716,681226647,165248064]⟩,⟨[fr349,fr98,fr34,fr2,fr16,fr3,fr13,fr6,fr269,fr79,fr270,fr81,fr89,fr90,fr93,fr94,fr95,fr273],[4,207531284,4911141072,7916070004,3944639564,30434348,40000,670775928,100486076,2639783164,100486076,123116228,2027700732,511596356,3787843148,571481499,36581716,165248064]⟩,⟨[fr349,fr98,fr34,fr2,fr16,fr3,fr13,fr6,fr269,fr79,fr270,fr81,fr89,fr90,fr93,fr96,fr88,fr273],[4,207531284,4911141072,7916070004,3944639564,30434348,40000,670775928,100486076,2639783164,100486076,123116228,2027700732,511596356,3787843148,571481499,36581716,165248064]⟩,⟨[fr349,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr79,fr82,fr97,fr14,fr99,fr100,fr289,fr284],[6,184674342,8284835256,1053865634,1157179563,1111528041,60000,150729114,1006163892,451480646,4863342734,8179508972,179477077,311296926,2851433603,54872574,2851433603,247872096]⟩,⟨[fr349,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr79,fr82,fr97,fr14,fr100,fr289,fr99,fr284],[6,184674342,8284835256,1053865634,1157179563,1111528041,60000,150729114,1006163892,451480646,4863342734,8179508972,179477077,311296926,54872574,2851433603,2851433603,247872096]⟩,⟨[fr349,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr79,fr82,fr97,fr104,fr285,fr106,fr289,fr286],[6,184674342,8284835256,1053865634,1157179563,1111528041,60000,150729114,1006163892,451480646,4863342734,8179508972,179477077,2851433603,311296926,54872574,2851433603,247872096]⟩,⟨[fr349,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr79,fr82,fr97,fr285,fr106,fr289,fr104,fr286],[6,184674342,8284835256,1053865634,1157179563,1111528041,60000,150729114,1006163892,451480646,4863342734,8179508972,179477077,311296926,54872574,2851433603,2851433603,247872096]⟩,⟨[fr349,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr79,fr97,fr113,fr285,fr110,fr289,fr299,fr286],[6,184674342,8284835256,1053865634,1157179563,1111528041,60000,150729114,1006163892,451480646,4863342734,179477077,3226225440,311296926,54872574,2851433603,2851433603,247872096]⟩,⟨[fr349,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr97,fr113,fr287,fr110,fr289,fr288,fr127,fr118,fr299],[6,184674342,8284835256,1053865634,1157179563,1111528041,60000,150729114,1006163892,179477077,3226225440,311296926,54872574,2851433603,247872096,4863342734,4411862088,2851433603]⟩,⟨[fr349,fr1,fr34,fr15,fr3,fr13,fr5,fr6,fr38,fr270,fr82,fr320,fr145,fr315,fr65,fr14,fr147,fr273],[16,492464912,15006395220,3945593354,14294734984,160000,401944304,309471007,2373632705,2339233386,10248196524,7086498796,1505723262,(-9425732182),2061212010,830125136,146326864,660992256]⟩,⟨[fr349,fr1,fr98,fr34,fr15,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr320,fr315,fr148,fr149,fr284,fr150],[36,1108046052,1867781556,40770239548,12553081916,32105629808,115047812,360000,904374684,6036983352,8823724176,30006768576,15858336432,(-24682060608),4652107999,329235444,1487232576,6919564444]⟩,⟨[fr349,fr1,fr98,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr320,fr315,fr148,fr149,fr284,fr151],[24,738697368,1245187704,22995799060,12553081916,13035031928,4261059180,240000,602916456,4024655568,5882482784,7451430468,4295683330,(-10178166114),2055315173,219490296,991488384,5847858634]⟩]
private theorem frk27:FQ.allOk 17 frc27=true:=by decide +kernel
@[reducible] private noncomputable def frc28:List FQ.C:=[⟨[fr349,fr1,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr270,fr82,fr320,fr315,fr152,fr14,fr153,fr323],[20,615581140,19510855656,3011446524,2296975984,16362695468,200000,502430380,951484982,2402394658,3300472548,12057384024,8105261864,(-11405734412),2200084197,1037656420,182908580,826240320]⟩,⟨[fr349,fr1,fr98,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr270,fr82,fr320,fr315,fr154,fr155,fr286],[20,615581140,1037656420,19510855656,3011446524,2296975984,16362695468,200000,502430380,951484982,2402394658,3300472548,12057384024,8105261864,(-11405734412),2200084197,182908580,826240320]⟩,⟨[fr349,fr1,fr34,fr3,fr13,fr315,fr189,fr113,fr158,fr14,fr95,fr330,fr331,fr49,fr365,fr118,fr366,fr367],[200,6155811400,25467670500,1521717400,2000000,108963528780,70864987960,608927857400,6891072235,10376564200,1829085800,21792705756,8262403200,334245440200,358729907208,646594826456,16768401956,973374388580]⟩,⟨[fr349,fr1,fr34,fr2,fr275,fr3,fr13,fr82,fr315,fr158,fr14,fr95,fr330,fr331,fr49,fr365,fr118,fr368],[4,123116228,5020793124,7086498796,10045125048,30434348,40000,16934572376,(-9542694668),(-1375370107),207531284,36581716,100486076,165248064,6684908804,1137973440,4212327512,18153869464]⟩,⟨[fr349,fr1,fr34,fr3,fr13,fr329,fr315,fr113,fr158,fr14,fr95,fr330,fr331,fr49,fr365,fr118,fr373,fr119],[12,369348684,5985444640,91303044,120000,9076934732,25833524388,21811760728,(-4126110321),622593852,109745148,301458228,495744192,20054726412,3413920320,12636982536,2904570948,5971307808]⟩,⟨[fr349,fr1,fr3,fr13,fr185,fr113,fr158,fr14,fr95,fr330,fr331,fr49,fr365,fr118,fr165,fr374,fr373,fr120],[4,123116228,30434348,40000,4521901544,2150816960,(-1375370107),207531284,36581716,100486076,165248064,2163007260,1137973440,4212327512,9542694668,8611174796,502430380,11608400340]⟩,⟨[fr349,fr1,fr34,fr16,fr3,fr13,fr329,fr315,fr113,fr158,fr14,fr95,fr330,fr331,fr49,fr118,fr375,fr376],[12,369348684,8810499124,341077956,91303044,120000,7200191448,22159554284,21970793656,(-2229487921),622593852,109745148,111795988,495744192,19713648456,7705764296,189662240,7705764296]⟩,⟨[fr349,fr1,fr3,fr13,fr269,fr63,fr185,fr329,fr315,fr189,fr113,fr158,fr14,fr95,fr330,fr331,fr49,fr236],[12,369348684,91303044,120000,189662240,7705764296,601127740,616175696,2597169268,2826513520,20488140712,(-2608812401),622593852,109745148,111795988,495744192,19453598672,10152953336]⟩,⟨[fr349,fr1,fr34,fr3,fr13,fr269,fr315,fr113,fr158,fr14,fr95,fr331,fr49,fr384,fr165,fr118,fr120,fr367],[4,123116228,2682468188,30434348,40000,100486076,100486076,2351789112,350357769,207531284,36581716,165248064,6684908804,670775928,2740269240,1599689536,3971430440,3687357072]⟩,⟨[fr349,fr1,fr34,fr3,fr13,fr329,fr315,fr113,fr158,fr14,fr95,fr331,fr49,fr384,fr165,fr118,fr386,fr120],[12,369348684,5163936100,91303044,120000,2582010236,7746030708,11616471352,(-1111528041),622593852,109745148,495744192,20054726412,2012327784,8823724176,4799068608,301458228,13513465680]⟩,⟨[fr349,fr1,fr34,fr2,fr275,fr3,fr13,fr269,fr82,fr315,fr158,fr14,fr95,fr331,fr49,fr384,fr118,fr171],[1,30779057,1355684357,992857610,342533655,7608587,10000,25121519,97120032,(-317412136),173222856,51882821,9145429,41312016,1671227201,167693982,399922384,1264372923]⟩,⟨[fr349,fr1,fr34,fr2,fr3,fr13,fr269,fr63,fr315,fr189,fr113,fr158,fr14,fr95,fr331,fr49,fr384,fr236],[20,615581140,2350269724,1420366840,152171740,200000,502430380,7998447680,502430380,3687357072,26508373848,(-2857407495),1037656420,182908580,826240320,33424544020,3353879640,17388703272]⟩,⟨[fr349,fr1,fr3,fr13,fr38,fr329,fr315,fr113,fr158,fr14,fr95,fr39,fr333,fr331,fr165,fr49,fr166,fr387],[6,184674342,45651522,60000,2205931044,2488145600,9664141724,12601926488,(-2003545613),311296926,54872574,1199767152,75364557,247872096,5796689656,10027363206,2776544090,1446059354]⟩,⟨[fr349,fr1,fr34,fr3,fr13,fr38,fr315,fr113,fr158,fr14,fr95,fr39,fr337,fr332,fr333,fr331,fr49,fr373],[4,123116228,1430447832,30434348,40000,1470620696,1220070628,4590958216,(-872939727),207531284,36581716,799844768,883515528,2488145600,50243038,165248064,4196763204,2654020880]⟩,⟨[fr349,fr1,fr34,fr2,fr275,fr3,fr13,fr38,fr315,fr113,fr14,fr95,fr39,fr332,fr333,fr331,fr49,fr171],[2,61558114,1717789896,1444323744,745050622,15217174,20000,735310348,28075496,1131559472,103765642,18290858,399922384,521910928,25121519,82624032,2820543474,1745879454]⟩,⟨[fr349,fr1,fr34,fr2,fr3,fr13,fr6,fr315,fr157,fr113,fr158,fr14,fr95,fr333,fr331,fr127,fr322,fr118],[4,123116228,5523223504,1604630072,30434348,40000,670775928,1220070628,3371661128,4590958216,(-872939727),207531284,36581716,50243038,165248064,(-6801735708),717640248,2941241392]⟩,⟨[fr349,fr1,fr34,fr2,fr275,fr3,fr13,fr38,fr315,fr113,fr158,fr14,fr95,fr39,fr341,fr49,fr331,fr171],[4,123116228,7532945024,6986012720,465759936,30434348,40000,1470620696,(-968190316),214436328,768255981,207531284,36581716,799844768,50243038,7689769564,165248064,6564782832]⟩,⟨[fr349,fr1,fr34,fr15,fr3,fr13,fr38,fr185,fr329,fr315,fr113,fr158,fr14,fr95,fr39,fr342,fr343,fr331],[12,369348684,7736337256,960917028,91303044,120000,4411862088,21015643440,11981505680,31642666284,21811760728,(-4126110321),622593852,109745148,2399534304,5809141896,301458228,495744192]⟩,⟨[fr349,fr1,fr98,fr34,fr16,fr3,fr13,fr269,fr79,fr270,fr329,fr315,fr157,fr113,fr96,fr188,fr330,fr273],[108,3324138156,5603344668,98867365484,22968074548,821727396,1080000,1706960160,16678104000,17557924888,43521889504,119745523244,30822108568,123475546392,23479311609,987706332,1006163892,4461697728]⟩,⟨[fr349,fr1,fr98,fr34,fr15,fr275,fr3,fr13,fr38,fr315,fr157,fr113,fr96,fr188,fr39,fr332,fr333,fr273],[4,123116228,207531284,2313963360,1987845492,886989824,30434348,40000,1470620696,1220070628,1767031056,4590958216,872939727,36581716,799844768,1604630072,50243038,165248064]⟩,⟨[fr349,fr1,fr98,fr34,fr2,fr275,fr3,fr13,fr38,fr329,fr315,fr113,fr96,fr188,fr39,fr341,fr49,fr273],[4,123116228,207531284,5344684080,421229888,465759936,30434348,40000,1470620696,2188260944,5596592516,4590958216,872939727,36581716,799844768,50243038,7689769564,165248064]⟩,⟨[fr349,fr1,fr98,fr34,fr15,fr3,fr13,fr38,fr185,fr329,fr315,fr113,fr96,fr188,fr39,fr342,fr343,fr273],[12,369348684,622593852,7736337256,960917028,91303044,120000,4411862088,21015643440,11981505680,31642666284,21811760728,4126110321,109745148,2399534304,5809141896,301458228,495744192]⟩,⟨[fr349,fr1,fr98,fr34,fr16,fr3,fr13,fr269,fr79,fr270,fr329,fr315,fr157,fr113,fr88,fr190,fr330,fr273],[108,3324138156,5603344668,98867365484,22968074548,821727396,1080000,1706960160,16678104000,17557924888,43521889504,119745523244,30822108568,123475546392,987706332,23479311609,1006163892,4461697728]⟩,⟨[fr349,fr1,fr98,fr34,fr15,fr275,fr3,fr13,fr38,fr315,fr157,fr113,fr88,fr190,fr39,fr332,fr333,fr273],[4,123116228,207531284,2313963360,1987845492,886989824,30434348,40000,1470620696,1220070628,1767031056,4590958216,36581716,872939727,799844768,1604630072,50243038,165248064]⟩,⟨[fr349,fr1,fr98,fr34,fr2,fr275,fr3,fr13,fr38,fr329,fr315,fr113,fr88,fr190,fr39,fr341,fr49,fr273],[4,123116228,207531284,5344684080,421229888,465759936,30434348,40000,1470620696,2188260944,5596592516,4590958216,36581716,872939727,799844768,50243038,7689769564,165248064]⟩,⟨[fr349,fr1,fr98,fr34,fr15,fr3,fr13,fr38,fr185,fr329,fr315,fr113,fr88,fr190,fr39,fr342,fr343,fr273],[12,369348684,622593852,7736337256,960917028,91303044,120000,4411862088,21015643440,11981505680,31642666284,21811760728,109745148,4126110321,2399534304,5809141896,301458228,495744192]⟩,⟨[fr349,fr1,fr98,fr15,fr16,fr3,fr13,fr38,fr185,fr329,fr315,fr113,fr88,fr190,fr39,fr342,fr343,fr273],[12,369348684,622593852,960917028,7736337256,91303044,120000,4411862088,13279306184,11981505680,31642666284,21811760728,109745148,4126110321,2399534304,5809141896,301458228,495744192]⟩,⟨[fr349,fr98,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr270,fr320,fr315,fr191,fr192,fr153,fr323,fr193],[20,1037656420,19510855656,3011446524,2296975984,16362695468,200000,502430380,951484982,2402394658,3300472548,8105261864,(-11405734412),(-12672965164),(-615581140),182908580,826240320,2200084197]⟩,⟨[fr349,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr270,fr320,fr315,fr191,fr192,fr153,fr323,fr194,fr14],[20,19510855656,3011446524,2296975984,16362695468,200000,502430380,951484982,2402394658,3300472548,8105261864,(-11405734412),(-12672965164),(-615581140),182908580,826240320,2200084197,1037656420]⟩,⟨[fr349,fr98,fr34,fr16,fr3,fr13,fr269,fr79,fr270,fr329,fr315,fr157,fr191,fr192,fr153,fr323,fr195,fr330],[108,5603344668,98867365484,22968074548,821727396,1080000,1706960160,16678104000,17557924888,43521889504,119745523244,30822108568,120151408236,(-3324138156),987706332,4461697728,23479311609,1006163892]⟩,⟨[fr349,fr98,fr34,fr15,fr275,fr3,fr13,fr38,fr315,fr157,fr191,fr192,fr153,fr323,fr195,fr39,fr332,fr333],[4,207531284,2313963360,1987845492,886989824,30434348,40000,1470620696,1220070628,1767031056,4467841988,(-123116228),36581716,165248064,872939727,799844768,1604630072,50243038]⟩,⟨[fr349,fr98,fr34,fr2,fr3,fr13,fr38,fr79,fr315,fr157,fr189,fr191,fr192,fr153,fr323,fr195,fr39,fr341],[4,207531284,5810444016,886989824,30434348,40000,1211276666,518688060,(-502430380),1792770376,861250504,4467841988,(-123116228),36581716,165248064,872939727,540500738,50243038]⟩]
private theorem frk28:FQ.allOk 17 frc28=true:=by decide +kernel
@[reducible] private noncomputable def frc29:List FQ.C:=[⟨[fr349,fr98,fr34,fr15,fr3,fr13,fr38,fr185,fr329,fr315,fr191,fr192,fr153,fr323,fr195,fr39,fr342,fr343],[12,622593852,7736337256,960917028,91303044,120000,4411862088,21015643440,11981505680,31642666284,21442412044,(-369348684),109745148,495744192,4126110321,2399534304,5809141896,301458228]⟩,⟨[fr349,fr98,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr270,fr320,fr315,fr200,fr201,fr153,fr323,fr202],[60,3112969260,58532566968,9034339572,6890927952,49088086404,600000,1507291140,2854454946,7207183974,9901417644,24315785592,(-34217203236),(-37403314352),615581140,548725740,2478720960,6600252591]⟩,⟨[fr349,fr2,fr3,fr4,fr13,fr5,fr315,fr200,fr201,fr153,fr323,fr205,fr14,fr214,fr49,fr118,fr336,fr123],[12,16611827340,1640526060,1549223016,120000,301458228,3098361660,12402941744,123116228,109745148,495744192,(-336916533),622593852,16569670512,13857834348,8823724176,3098361660,2012327784]⟩,⟨[fr349,fr34,fr2,fr3,fr13,fr5,fr6,fr315,fr200,fr201,fr153,fr323,fr205,fr14,fr49,fr118,fr336,fr394],[12,16569670512,21259496388,91303044,120000,301458228,2012327784,7746030708,21698279840,123116228,109745148,495744192,(-1111528041),622593852,20054726412,8823724176,7746030708,24315785592]⟩,⟨[fr349,fr2,fr3,fr13,fr5,fr6,fr315,fr200,fr201,fr153,fr323,fr205,fr14,fr214,fr49,fr118,fr339,fr395],[12,21259665132,91303044,120000,301458228,2012327784,(-84372),6206049680,123116228,109745148,495744192,(-1111528041),622593852,16569839256,20054810784,8823724176,84372,7746199452]⟩,⟨[fr349,fr34,fr2,fr3,fr13,fr5,fr6,fr315,fr200,fr201,fr153,fr323,fr205,fr14,fr49,fr118,fr404,fr332],[12,359146784,5048972660,91303044,120000,301458228,2012327784,(-359231156),5487756112,123116228,109745148,495744192,(-1111528041),622593852,11949464548,8823724176,8464493020,8105261864]⟩,⟨[fr349,fr34,fr2,fr3,fr13,fr5,fr6,fr315,fr200,fr201,fr153,fr323,fr205,fr14,fr49,fr118,fr404,fr409],[6,8284835256,10629748194,45651522,60000,150729114,1006163892,(-2205931044),(-1308752876),61558114,54872574,247872096,963972579,311296926,10027363206,4411862088,2205931044,6078946398]⟩,⟨[fr349,fr2,fr3,fr13,fr6,fr269,fr185,fr315,fr200,fr201,fr153,fr323,fr205,fr14,fr127,fr322,fr118,fr411],[12,25991029188,91303044,120000,2012327784,301458228,14076737868,11363529444,28933277312,123116228,109745148,495744192,(-1714444497),622593852,5977988544,11062071216,8823724176,30344950152]⟩,⟨[fr349,fr98,fr34,fr16,fr3,fr13,fr6,fr269,fr38,fr270,fr329,fr315,fr157,fr200,fr201,fr153,fr323,fr206],[12,622593852,13325077058,1143827290,91303044,120000,594536787,301458228,1417790997,1996047394,2943135226,7134816512,4228712932,8703310544,123116228,109745148,495744192,1714444497]⟩,⟨[fr349,fr98,fr34,fr2,fr3,fr13,fr5,fr6,fr38,fr270,fr329,fr320,fr315,fr157,fr207,fr208,fr153,fr323],[14,726359494,15481313278,8038550720,5293651076,140000,351701266,1010585885,1337129863,2540028382,1256403557,2593565429,(-1364383140),2620722679,226521148,430906798,128036006,578368224]⟩,⟨[fr413,fr1,fr75,fr76,fr37,fr15,fr16,fr24,fr275,fr3,fr12,fr269,fr9,fr10,fr29,fr95,fr330,fr284],[18,4193396658,928406682,822323142,7064503910,13641700381,1755881069,3032397496,1121863894,11901150,2385724752,284214839,5844554962,24928243248,(-4744869899),121775670,167529811,397590786]⟩,⟨[fr413,fr1,fr75,fr76,fr37,fr15,fr16,fr24,fr275,fr3,fr269,fr9,fr10,fr29,fr95,fr330,fr82,fr273],[18,4193396658,928406682,822323142,7064503910,13641700381,1755881069,3032397496,1121863894,11901150,284214839,5844554962,24928243248,(-4744869899),121775670,167529811,2385724752,397590786]⟩,⟨[fr413,fr1,fr75,fr76,fr16,fr3,fr12,fr7,fr270,fr27,fr9,fr10,fr28,fr29,fr95,fr414,fr330,fr284],[108,25160379948,5570440092,4933938852,13179054473,71406900,14314348512,22476539364,13552339500,10998544213,25977090204,104137272027,59074499733,(-30742938106),730654020,568429678,1005178866,2385544716]⟩,⟨[fr413,fr1,fr75,fr76,fr16,fr3,fr7,fr270,fr27,fr9,fr10,fr28,fr29,fr95,fr414,fr330,fr82,fr273],[108,25160379948,5570440092,4933938852,13179054473,71406900,22476539364,13552339500,10998544213,25977090204,104137272027,59074499733,(-30742938106),730654020,568429678,1005178866,14314348512,2385544716]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr3,fr12,fr415,fr43,fr38,fr27,fr29,fr95,fr414,fr39,fr416,fr49,fr284],[6,1397798886,309468894,274107714,4989060226,3967050,795241584,6080682090,2948987178,2227401339,87702744,(-3044049997),40591890,50193850,1222222473,6833589840,16465556292,132530262]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr3,fr415,fr43,fr38,fr27,fr29,fr95,fr414,fr39,fr416,fr49,fr82,fr273],[6,1397798886,309468894,274107714,4989060226,3967050,6080682090,2948987178,2227401339,87702744,(-3044049997),40591890,50193850,1222222473,6833589840,16465556292,795241584,132530262]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr29,fr95,fr414,fr416,fr127,fr322,fr118,fr251,fr252,fr284],[6,1397798886,309468894,274107714,5992979346,3967050,795241584,1005178866,(-3044049997),40591890,50193850,6833589840,16553259036,6080682090,4454802678,8025750148,15110351358,132530262]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr6,fr29,fr95,fr414,fr416,fr127,fr322,fr118,fr251,fr252,fr82,fr273],[6,1397798886,309468894,274107714,5992979346,3967050,1005178866,(-3044049997),40591890,50193850,6833589840,16553259036,6080682090,4454802678,8025750148,15110351358,795241584,132530262]⟩,⟨[fr413,fr1,fr75,fr76,fr37,fr2,fr24,fr3,fr12,fr415,fr38,fr9,fr10,fr29,fr95,fr39,fr417,fr284],[2,465932962,103156298,91369238,376423915,472704252,251013250,1322350,265080528,250969250,512423137,230043976,2779801780,(-528873929),13530630,177363515,25096925,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr37,fr2,fr24,fr3,fr415,fr38,fr9,fr10,fr29,fr95,fr39,fr417,fr82,fr273],[2,465932962,103156298,91369238,376423915,472704252,251013250,1322350,250969250,512423137,230043976,2779801780,(-528873929),13530630,177363515,25096925,265080528,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr12,fr415,fr43,fr38,fr10,fr29,fr95,fr39,fr418,fr49,fr284],[2,465932962,103156298,91369238,376439835,974642752,1322350,265080528,752907750,1484934226,742467113,772047780,(-528873929),13530630,407407491,25096925,3973657452,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr415,fr43,fr38,fr10,fr29,fr95,fr39,fr418,fr49,fr82,fr273],[2,465932962,103156298,91369238,376439835,974642752,1322350,752907750,1484934226,742467113,772047780,(-528873929),13530630,407407491,25096925,3973657452,265080528,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr29,fr95,fr418,fr127,fr322,fr118,fr251,fr252,fr116,fr284],[2,465932962,103156298,91369238,2499598282,1322350,265080528,335059622,(-528873929),13530630,25096925,5517753012,752907750,1484934226,2633421841,3762797506,772047780,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr6,fr29,fr95,fr418,fr127,fr322,fr118,fr251,fr252,fr116,fr82,fr273],[2,465932962,103156298,91369238,2499598282,1322350,335059622,(-528873929),13530630,25096925,5517753012,752907750,1484934226,2633421841,3762797506,772047780,265080528,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr38,fr79,fr270,fr27,fr10,fr29,fr95,fr419,fr420,fr284],[4,931865924,206312596,182738476,541019190,2644700,530161056,446983393,223135851,97429346,808722468,404333154,4862510528,(-1057747858),27061260,348546516,50193850,88353508]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr6,fr38,fr79,fr270,fr27,fr10,fr29,fr95,fr419,fr420,fr82,fr273],[4,931865924,206312596,182738476,541019190,2644700,446983393,223135851,97429346,808722468,404333154,4862510528,(-1057747858),27061260,348546516,50193850,530161056,88353508]⟩,⟨[fr413,fr1,fr75,fr76,fr3,fr12,fr415,fr43,fr38,fr29,fr95,fr39,fr421,fr49,fr284,fr47,fr48,fr258],[122,28421910682,6292534178,5573523518,80663350,16169912208,142146765280,159409121596,45290493893,(-41944758799),825368430,24851856951,1776834566,336582933732,2694781994,28896910880,491844282,104364825130]⟩,⟨[fr413,fr1,fr75,fr76,fr3,fr12,fr415,fr38,fr27,fr29,fr95,fr39,fr421,fr49,fr284,fr47,fr48,fr259],[254,59173486174,13100849846,11603893226,167938450,33665227056,505006047840,94293323351,318818243192,(-152659219793),1718390010,51740751357,6312575598,381936389332,5610447758,216958278320,6250532246,62335134742]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr3,fr12,fr415,fr43,fr38,fr8,fr29,fr95,fr39,fr421,fr49,fr284,fr58],[2,465932962,103156298,91369238,1650426115,1322350,265080528,2007754000,491151444,496544972,491844282,(-586831234),13530630,161485350,25096925,5517753012,44176754,231829220]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr12,fr43,fr38,fr29,fr95,fr414,fr39,fr421,fr49,fr284,fr61],[54,12580189974,2785220046,2466969426,45565382105,55442629614,35703450,7157174256,26540884602,20046612051,1221465682,365327010,401550800,11000002257,75290775,148979331324,1192772358,53973231060]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr415,fr43,fr38,fr29,fr95,fr414,fr39,fr421,fr49,fr82,fr273],[30,6988994430,1547344470,1370538570,24814349030,9811871040,19835250,26986615530,14744935890,11137006695,(-7817194325),202959450,23182922,6111112365,341679492,82766295180,3976207920,662651310]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr29,fr95,fr414,fr421,fr127,fr322,fr118,fr251,fr252,fr284],[30,6988994430,1547344470,1370538570,36798486570,19835250,3976207920,5025894330,(-7817194325),202959450,23182922,341679492,82766295180,26986615530,22274013390,39559284920,68718166950,662651310]⟩]
private theorem frk29:FQ.allOk 17 frc29=true:=by decide +kernel
@[reducible] private noncomputable def frc30:List FQ.C:=[⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr6,fr29,fr95,fr414,fr421,fr127,fr322,fr118,fr251,fr252,fr82,fr273],[30,6988994430,1547344470,1370538570,36798486570,19835250,5025894330,(-7817194325),202959450,23182922,341679492,82766295180,26986615530,22274013390,39559284920,68718166950,3976207920,662651310]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr12,fr415,fr43,fr38,fr10,fr29,fr95,fr39,fr422,fr49,fr284],[2,465932962,103156298,91369238,1380316835,472704252,1322350,265080528,1756784750,982995726,742467113,270109280,(-528873929),13530630,407407491,25096925,4977534452,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr415,fr43,fr38,fr10,fr29,fr95,fr39,fr422,fr49,fr82,fr273],[2,465932962,103156298,91369238,1380316835,472704252,1322350,1756784750,982995726,742467113,270109280,(-528873929),13530630,407407491,25096925,4977534452,265080528,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr29,fr95,fr422,fr127,fr322,fr118,fr251,fr252,fr116,fr284],[2,465932962,103156298,91369238,2499598282,1322350,265080528,335059622,(-528873929),13530630,25096925,5517753012,1756784750,1484934226,2633421841,4766674506,270109280,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr6,fr29,fr95,fr422,fr127,fr322,fr118,fr251,fr252,fr116,fr82,fr273],[2,465932962,103156298,91369238,2499598282,1322350,335059622,(-528873929),13530630,25096925,5517753012,1756784750,1484934226,2633421841,4766674506,270109280,265080528,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr37,fr15,fr16,fr24,fr275,fr3,fr12,fr269,fr9,fr10,fr65,fr188,fr330,fr273],[18,4193396658,928406682,822323142,7064503910,13641700381,1755881069,3032397496,1121863894,11901150,2385724752,284214839,5844554962,24928243248,(-4744869899),121775670,167529811,397590786]⟩,⟨[fr413,fr1,fr75,fr76,fr16,fr3,fr12,fr7,fr270,fr27,fr9,fr10,fr28,fr65,fr188,fr414,fr330,fr273],[108,25160379948,5570440092,4933938852,13179054473,71406900,14314348512,22476539364,13552339500,10998544213,25977090204,104137272027,59074499733,(-30742938106),730654020,568429678,1005178866,2385544716]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr3,fr12,fr415,fr43,fr38,fr27,fr65,fr188,fr414,fr39,fr416,fr49,fr273],[6,1397798886,309468894,274107714,4989060226,3967050,795241584,6080682090,2948987178,2227401339,87702744,(-3044049997),40591890,50193850,1222222473,6833589840,16465556292,132530262]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr65,fr188,fr414,fr416,fr127,fr322,fr118,fr251,fr252,fr273],[6,1397798886,309468894,274107714,5992979346,3967050,795241584,1005178866,(-3044049997),40591890,50193850,6833589840,16553259036,6080682090,4454802678,8025750148,15110351358,132530262]⟩,⟨[fr413,fr1,fr75,fr76,fr37,fr2,fr24,fr3,fr12,fr415,fr38,fr9,fr10,fr65,fr188,fr39,fr417,fr273],[2,465932962,103156298,91369238,376423915,472704252,251013250,1322350,265080528,250969250,512423137,230043976,2779801780,(-528873929),13530630,177363515,25096925,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr12,fr415,fr43,fr38,fr10,fr65,fr188,fr39,fr418,fr49,fr273],[2,465932962,103156298,91369238,376439835,974642752,1322350,265080528,752907750,1484934226,742467113,772047780,(-528873929),13530630,407407491,25096925,3973657452,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr65,fr188,fr418,fr127,fr322,fr118,fr251,fr252,fr116,fr273],[2,465932962,103156298,91369238,2499598282,1322350,265080528,335059622,(-528873929),13530630,25096925,5517753012,752907750,1484934226,2633421841,3762797506,772047780,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr38,fr79,fr270,fr27,fr10,fr65,fr188,fr419,fr420,fr273],[4,931865924,206312596,182738476,541019190,2644700,530161056,446983393,223135851,97429346,808722468,404333154,4862510528,(-1057747858),27061260,348546516,50193850,88353508]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr12,fr415,fr43,fr38,fr65,fr188,fr414,fr39,fr421,fr49,fr273],[30,6988994430,1547344470,1370538570,24814349030,9811871040,19835250,3976207920,26986615530,14744935890,11137006695,(-7817194325),202959450,23182922,6111112365,341679492,82766295180,662651310]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr65,fr188,fr414,fr421,fr127,fr322,fr118,fr251,fr252,fr273],[30,6988994430,1547344470,1370538570,36798486570,19835250,3976207920,5025894330,(-7817194325),202959450,23182922,341679492,82766295180,26986615530,22274013390,39559284920,68718166950,662651310]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr12,fr415,fr43,fr38,fr10,fr65,fr188,fr39,fr422,fr49,fr273],[2,465932962,103156298,91369238,1380316835,472704252,1322350,265080528,1756784750,982995726,742467113,270109280,(-528873929),13530630,407407491,25096925,4977534452,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr65,fr188,fr422,fr127,fr322,fr118,fr251,fr252,fr116,fr273],[2,465932962,103156298,91369238,2499598282,1322350,265080528,335059622,(-528873929),13530630,25096925,5517753012,1756784750,1484934226,2633421841,4766674506,270109280,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr37,fr15,fr16,fr24,fr275,fr3,fr12,fr269,fr9,fr10,fr67,fr88,fr330,fr273],[18,4193396658,928406682,822323142,7064503910,13641700381,1755881069,3032397496,1121863894,11901150,2385724752,284214839,5844554962,24928243248,4744869899,121775670,167529811,397590786]⟩,⟨[fr413,fr1,fr75,fr76,fr16,fr3,fr12,fr7,fr27,fr9,fr10,fr423,fr28,fr67,fr88,fr414,fr330,fr273],[108,25160379948,5570440092,4933938852,19955224223,71406900,14314348512,36028878864,4222374463,53081769204,83808762777,13552339500,52298329983,30742938106,730654020,568429678,1005178866,2385544716]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr3,fr12,fr415,fr43,fr38,fr27,fr67,fr88,fr414,fr39,fr416,fr49,fr273],[6,1397798886,309468894,274107714,4989060226,3967050,795241584,6080682090,2948987178,2227401339,87702744,3044049997,40591890,50193850,1222222473,6833589840,16465556292,132530262]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr67,fr88,fr414,fr416,fr127,fr322,fr118,fr251,fr252,fr273],[6,1397798886,309468894,274107714,5992979346,3967050,795241584,1005178866,3044049997,40591890,50193850,6833589840,16553259036,6080682090,4454802678,8025750148,15110351358,132530262]⟩,⟨[fr413,fr1,fr75,fr76,fr37,fr2,fr24,fr3,fr12,fr415,fr38,fr9,fr10,fr67,fr88,fr39,fr417,fr273],[2,465932962,103156298,91369238,376423915,472704252,251013250,1322350,265080528,250969250,512423137,230043976,2779801780,528873929,13530630,177363515,25096925,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr12,fr415,fr43,fr38,fr10,fr67,fr88,fr39,fr418,fr49,fr273],[2,465932962,103156298,91369238,376439835,974642752,1322350,265080528,752907750,1484934226,742467113,772047780,528873929,13530630,407407491,25096925,3973657452,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr67,fr88,fr418,fr127,fr322,fr118,fr251,fr252,fr116,fr273],[2,465932962,103156298,91369238,2499598282,1322350,265080528,335059622,528873929,13530630,25096925,5517753012,752907750,1484934226,2633421841,3762797506,772047780,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr38,fr79,fr270,fr27,fr10,fr67,fr88,fr419,fr420,fr273],[4,931865924,206312596,182738476,541019190,2644700,530161056,446983393,223135851,97429346,808722468,404333154,4862510528,1057747858,27061260,348546516,50193850,88353508]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr12,fr415,fr43,fr38,fr67,fr88,fr414,fr39,fr421,fr49,fr273],[30,6988994430,1547344470,1370538570,24814349030,9811871040,19835250,3976207920,26986615530,14744935890,11137006695,7817194325,202959450,23182922,6111112365,341679492,82766295180,662651310]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr67,fr88,fr414,fr421,fr127,fr322,fr118,fr251,fr252,fr273],[30,6988994430,1547344470,1370538570,36798486570,19835250,3976207920,5025894330,7817194325,202959450,23182922,341679492,82766295180,26986615530,22274013390,39559284920,68718166950,662651310]⟩,⟨[fr413,fr1,fr75,fr76,fr34,fr2,fr3,fr12,fr415,fr43,fr38,fr10,fr67,fr88,fr39,fr422,fr49,fr273],[2,465932962,103156298,91369238,1380316835,472704252,1322350,265080528,1756784750,982995726,742467113,270109280,528873929,13530630,407407491,25096925,4977534452,44176754]⟩,⟨[fr413,fr1,fr75,fr76,fr2,fr3,fr12,fr6,fr67,fr88,fr422,fr127,fr322,fr118,fr251,fr252,fr116,fr273],[2,465932962,103156298,91369238,2499598282,1322350,265080528,335059622,528873929,13530630,25096925,5517753012,1756784750,1484934226,2633421841,4766674506,270109280,44176754]⟩,⟨[fr413,fr1,fr75,fr34,fr2,fr3,fr4,fr12,fr6,fr269,fr72,fr428,fr98,fr284,fr49,fr118,fr435,fr419],[4,931865924,206312596,5417425232,343082304,1220057120,1217412420,530161056,670119244,100387700,1739093483,27061260,182738476,88353508,6165856344,2969868452,7872623244,3986505472]⟩,⟨[fr413,fr1,fr75,fr34,fr2,fr3,fr4,fr12,fr6,fr72,fr428,fr98,fr284,fr49,fr118,fr435,fr419,fr418],[4,931865924,206312596,5266843682,1949285504,1019281720,1016637020,530161056,670119244,1739093483,27061260,182738476,88353508,6968957944,2969868452,9478826444,3986505472,50193850]⟩,⟨[fr413,fr1,fr75,fr34,fr2,fr3,fr4,fr12,fr6,fr72,fr428,fr98,fr284,fr49,fr118,fr435,fr419,fr421],[6,1397798886,309468894,7900265523,2171020506,1779891830,1775924780,795241584,1005178866,3047836412,40591890,274107714,132530262,9449559916,4454802678,15473085916,4724911958,75290775]⟩]
private theorem frk30:FQ.allOk 17 frc30=true:=by decide +kernel
@[reducible] private noncomputable def frc31:List FQ.C:=[⟨[fr413,fr1,fr75,fr34,fr2,fr3,fr4,fr12,fr6,fr72,fr428,fr98,fr284,fr49,fr118,fr435,fr419,fr422],[12,2795597772,618937788,15800531046,2836225512,4061722160,4053788060,1590483168,2010357732,6221157449,81183780,548215428,265060524,16891365832,8909605356,30444233332,9951762416,150581550]⟩,⟨[fr413,fr1,fr75,fr34,fr3,fr12,fr69,fr27,fr72,fr428,fr98,fr284,fr49,fr430,fr122,fr321,fr330,fr436],[2,465932962,103156298,1294931842,1322350,265080528,4285617280,731948148,250969251,13530630,91369238,44176754,4785804864,481057226,2165762198,250969250,50193850,568429678]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr79,fr69,fr81,fr82,fr185,fr447,fr84,fr448],[1,51578149,45684619,4032855742,3050776830,661177,2,132540264,25096925,167529811,105473979,636993134,232966481,982328759,2653402519,6765315,742467115,22088377]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr79,fr81,fr82,fr447,fr84,fr272,fr449],[6,309468894,274107714,8276719338,1110259598,1277953330,1273986280,795241584,150581550,1005178866,7002511238,11457313916,1397798886,8441945090,40591890,5728788958,318496567,132530262]⟩,⟨[fr446,fr98,fr34,fr2,fr3,fr4,fr13,fr5,fr38,fr79,fr81,fr82,fr185,fr29,fr452,fr84,fr42,fr449],[6,309468894,17289588308,10123128568,1277953330,1273986280,795241584,150581550,1005178866,2444444946,1397798886,8441945090,9012868970,(-196720897),40591890,5728788958,274107714,132530262]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr79,fr29,fr452,fr84,fr131,fr192,fr449],[6,309468894,274107714,8276719338,10123128568,9012868970,1277953330,1273986280,795241584,150581550,1005178866,2444444946,(-196720897),40591890,5728788958,8441945090,(-1397798886),132530262]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr79,fr29,fr452,fr84,fr200,fr201,fr449],[6,309468894,274107714,8276719338,10123128568,9012868970,1277953330,1273986280,795241584,150581550,1005178866,2444444946,(-196720897),40591890,5728788958,(-7976012128),465932962,132530262]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr3,fr4,fr13,fr5,fr38,fr79,fr185,fr29,fr452,fr84,fr207,fr208,fr449],[6,309468894,274107714,17289588308,10123128568,1277953330,1273986280,795241584,150581550,1005178866,2444444946,9012868970,(-196720897),40591890,5728788958,7044146204,1397798886,132530262]⟩,⟨[fr446,fr265,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr79,fr81,fr82,fr91,fr453,fr14,fr449,fr84],[6,274107714,8276719338,1110259598,1277953330,1273986280,795241584,150581550,1005178866,7002511238,11457313916,1397798886,8441945090,318496567,40591890,309468894,132530262,5728788958]⟩,⟨[fr446,fr1,fr265,fr2,fr3,fr13,fr5,fr6,fr217,fr90,fr91,fr453,fr14,fr449,fr49,fr113,fr118,fr454],[1,232966481,45684619,502862346,319154230,132540264,25096925,167529811,318493055,1060960168,159246527,6765315,51578149,22088377,1484904286,735571952,742467113,636979080]⟩,⟨[fr446,fr1,fr265,fr34,fr2,fr3,fr13,fr5,fr6,fr90,fr453,fr65,fr14,fr449,fr49,fr113,fr118,fr455],[2,465932962,91369238,1273972220,3553669132,1322350,265080528,50193850,335059622,1484934226,13530630,1,103156298,44176754,5517753012,1471143904,1484934226,1273986280]⟩,⟨[fr446,fr1,fr265,fr34,fr2,fr3,fr13,fr5,fr63,fr38,fr217,fr91,fr453,fr14,fr449,fr113,fr470,fr49],[1,232966481,45684619,318489540,1139841426,159909460,132540264,25096925,407407491,167529811,159248285,79624142,6765315,51578149,22088377,735571952,901715398,2121883366]⟩,⟨[fr446,fr1,fr265,fr34,fr2,fr3,fr13,fr5,fr6,fr7,fr79,fr453,fr65,fr14,fr449,fr113,fr470,fr475],[2,465932962,91369238,1273972220,3553669132,1322350,265080528,50193850,335059622,4032818786,5517753012,13530630,1,103156298,44176754,1471143904,1484934226,1273986280]⟩,⟨[fr446,fr1,fr2,fr3,fr13,fr5,fr6,fr7,fr69,fr8,fr112,fr113,fr287,fr485,fr489,fr486,fr49,fr116],[1,232966481,397374313,661175,132540264,25096925,167529811,636993140,7030,1379453223,(-555802328),735571952,51578149,45684619,6765315,22088377,2758876506,636986110]⟩,⟨[fr446,fr1,fr34,fr15,fr3,fr4,fr13,fr5,fr6,fr112,fr113,fr287,fr485,fr489,fr486,fr117,fr118,fr119],[2,465932962,2758906446,88000,1380782603,1379460253,265080528,50193850,335059622,1647301790,1471143904,103156298,91369238,13530630,44176754,2864394479,1484934226,584711627]⟩,⟨[fr446,fr1,fr34,fr3,fr4,fr13,fr5,fr6,fr43,fr112,fr113,fr287,fr485,fr489,fr486,fr49,fr118,fr120],[3,698899443,1273965190,638976665,636993140,397620792,75290775,502589433,2864394479,(-393441794),2206715856,154734447,137053857,20295945,66265131,5728656958,2227401339,3419524278]⟩,⟨[fr446,fr1,fr34,fr2,fr3,fr13,fr5,fr69,fr121,fr112,fr113,fr287,fr485,fr489,fr486,fr49,fr122,fr123],[1,232966481,1379453223,397374313,661175,132540264,25096925,636993140,742467113,81183782,735571952,51578149,45684619,6765315,22088377,2758876506,1379460253,167529811]⟩,⟨[fr446,fr1,fr34,fr2,fr3,fr13,fr5,fr6,fr112,fr113,fr287,fr485,fr489,fr486,fr127,fr118,fr128,fr495],[1,232966481,636986110,1776834566,661175,132540264,25096925,167529811,81183782,735571952,51578149,45684619,6765315,22088377,2758876506,742467113,742467113,636993140]⟩,⟨[fr446,fr1,fr98,fr34,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr113,fr154,fr42,fr286,fr481,fr228,fr49],[6,1397798886,309468894,2547930380,6839048556,1277953330,1273986280,795241584,150581550,2444444946,1005178866,4413431712,(-196720897),274107714,40591890,132530262,5728788958,11457313916]⟩,⟨[fr544,fr1,fr34,fr2,fr15,fr85,fr210,fr13,fr5,fr6,fr80,fr82,fr112,fr97,fr98,fr99,fr100,fr101],[60,7666987380,82589734800,29078047344,15256996708,18936302936,871780800,600000,1502589000,10093028520,12091358020,38802143832,(-20565769620),25781247852,3258901980,7756915239,1497439140,7756915239]⟩,⟨[fr544,fr1,fr34,fr2,fr15,fr85,fr210,fr13,fr5,fr6,fr80,fr82,fr112,fr97,fr104,fr14,fr106,fr101],[60,7666987380,82589734800,29078047344,15256996708,18936302936,871780800,600000,1502589000,10093028520,12091358020,38802143832,(-20565769620),25781247852,7756915239,3258901980,1497439140,7756915239]⟩,⟨[fr544,fr1,fr34,fr2,fr15,fr85,fr210,fr13,fr5,fr6,fr80,fr82,fr112,fr97,fr108,fr109,fr110,fr101],[60,7666987380,82589734800,29078047344,15256996708,18936302936,871780800,600000,1502589000,10093028520,12091358020,38802143832,(-20565769620),25781247852,7756915239,3258901980,1497439140,7756915239]⟩,⟨[fr544,fr34,fr2,fr15,fr85,fr210,fr13,fr5,fr6,fr43,fr80,fr81,fr112,fr97,fr130,fr131,fr132,fr101],[3,4127588127,1455041535,761330945,945675979,43589040,30000,75129450,504651426,1898613,604567901,383349369,(-1028288481),1288682670,162945099,2321178225,74871957,387560970]⟩,⟨[fr605,fr98,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr81,fr82,fr86,fr83,fr276,fr271],[10,560661340,7789666950,5107445476,5373154336,5041097198,4202474858,5640,261997180,392160220,10198560762,5996085904,326411540,6629114138,448402779,85222290,5996085904,446647200]⟩,⟨[fr605,fr98,fr37,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr81,fr82,fr86,fr83,fr276,fr273],[10,560661340,7789666950,5107445476,1973634082,3399520254,5041097198,4202474858,5640,261997180,392160220,2596565650,326411540,6629114138,895049979,85222290,5996085904,446647200]⟩,⟨[fr605,fr98,fr37,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr81,fr82,fr29,fr88,fr276,fr273],[10,560661340,7789666950,5107445476,1973634082,3399520254,5041097198,4202474858,5640,261997180,392160220,2596565650,326411540,6629114138,1150716849,85222290,5996085904,446647200]⟩,⟨[fr605,fr98,fr37,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr29,fr88,fr276,fr131,fr192,fr273],[10,560661340,7789666950,5107445476,1973634082,3399520254,5041097198,4202474858,5640,261997180,392160220,2596565650,1150716849,85222290,5996085904,6629114138,(-326411540),446647200]⟩,⟨[fr605,fr98,fr37,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr29,fr88,fr276,fr200,fr201,fr273],[30,1681984020,23369000850,15322336428,5920902246,10198560762,15123291594,12607424574,16920,785991540,1176480660,7789696950,3452150547,255666870,17988257712,(-19560930874),326411540,1339941600]⟩,⟨[fr605,fr98,fr37,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr29,fr88,fr276,fr207,fr208,fr273],[10,560661340,7789666950,5107445476,1973634082,3399520254,5041097198,4202474858,5640,261997180,392160220,2596565650,1150716849,85222290,5996085904,6302702598,326411540,446647200]⟩,⟨[fr605,fr98,fr34,fr2,fr3,fr13,fr6,fr269,fr79,fr270,fr81,fr185,fr89,fr90,fr93,fr92,fr67,fr273],[1,56066134,73681372,1976008588,83862234,564,39216022,26199718,700370541,26199718,32641154,1016712841,536305767,137865056,975530483,8522229,173018181,44664720]⟩,⟨[fr605,fr98,fr34,fr2,fr3,fr13,fr6,fr269,fr79,fr270,fr81,fr185,fr89,fr90,fr93,fr94,fr95,fr273],[1,56066134,73681372,1976008588,83862234,564,39216022,26199718,700370541,26199718,32641154,1016712841,536305767,137865056,975530483,147451494,8522229,44664720]⟩,⟨[fr605,fr98,fr34,fr2,fr3,fr13,fr6,fr269,fr79,fr270,fr81,fr185,fr89,fr90,fr93,fr96,fr88,fr273],[1,56066134,73681372,1976008588,83862234,564,39216022,26199718,700370541,26199718,32641154,1016712841,536305767,137865056,975530483,147451494,8522229,44664720]⟩]
private theorem frk31:FQ.allOk 17 frc31=true:=by decide +kernel
@[reducible] private noncomputable def frc32:List FQ.C:=[⟨[fr605,fr1,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr79,fr82,fr185,fr97,fr14,fr99,fr100,fr289,fr284],[3,97923462,2669916547,821899050,570312348,1692,78599154,1853199206,117648066,248413747,4289245141,2336900085,90821519,168198402,1499021476,25566687,1499021476,133994160]⟩,⟨[fr605,fr1,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr79,fr82,fr185,fr97,fr14,fr100,fr289,fr99,fr284],[3,97923462,2669916547,821899050,570312348,1692,78599154,1853199206,117648066,248413747,4289245141,2336900085,90821519,168198402,25566687,1499021476,1499021476,133994160]⟩,⟨[fr605,fr1,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr79,fr82,fr185,fr97,fr104,fr285,fr106,fr289,fr286],[3,97923462,2669916547,821899050,570312348,1692,78599154,1853199206,117648066,248413747,4289245141,2336900085,90821519,1499021476,168198402,25566687,1499021476,133994160]⟩,⟨[fr605,fr1,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr79,fr82,fr185,fr97,fr285,fr106,fr289,fr104,fr286],[3,97923462,2669916547,821899050,570312348,1692,78599154,1853199206,117648066,248413747,4289245141,2336900085,90821519,168198402,25566687,1499021476,1499021476,133994160]⟩,⟨[fr605,fr1,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr79,fr185,fr97,fr113,fr285,fr110,fr289,fr299,fr286],[3,97923462,2669916547,821899050,570312348,1692,78599154,1853199206,117648066,248413747,2336900085,90821519,1706840763,168198402,25566687,1499021476,1499021476,133994160]⟩,⟨[fr605,fr1,fr15,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr185,fr320,fr145,fr315,fr65,fr14,fr147,fr273],[6,195846924,19505093955,8933504199,1771484005,3384,157198308,235296132,1557939390,6361044044,8003223565,3329423395,6448556213,(-4887362785),1980141352,336396804,51133374,267988320]⟩,⟨[fr605,fr1,fr98,fr37,fr2,fr3,fr13,fr5,fr6,fr7,fr270,fr82,fr185,fr315,fr148,fr149,fr284,fr606],[1,32641154,56066134,475787157,2074666543,83862234,564,26199718,39216022,3541340991,1440103562,2311260203,303179538,(-1440103562),(-95052058),8522229,44664720,2101237429]⟩,⟨[fr605,fr1,fr98,fr37,fr2,fr3,fr4,fr13,fr5,fr63,fr79,fr82,fr315,fr148,fr149,fr284,fr123,fr321],[10,326411540,560661340,7789666950,5107445476,5041097198,4202474858,5640,261997180,7166765382,622931568,6302702598,(-5996085904),1150716849,85222290,446647200,392160220,5996085904]⟩,⟨[fr605,fr1,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr320,fr315,fr152,fr14,fr153,fr323],[10,326411540,11189187204,1707925222,1973634082,8440617452,802954604,5640,261997180,392160220,2596565650,6302702598,3399520254,(-5996085904),1150716849,560661340,85222290,446647200]⟩,⟨[fr605,fr1,fr98,fr15,fr3,fr4,fr13,fr5,fr38,fr270,fr82,fr320,fr315,fr154,fr155,fr286,fr226,fr227],[36,1175081544,2018380824,9635462348,34798971536,213669956,20304,943189848,1411776792,8406451812,27897075624,15783130578,(-24189582390),4576526179,306800244,1607929920,43825931598,39486476372]⟩,⟨[fr605,fr1,fr3,fr13,fr329,fr315,fr113,fr158,fr14,fr95,fr614,fr331,fr234,fr235,fr49,fr118,fr615,fr616],[21,685464234,1761106914,11844,65697359659,213747376047,176653198799,(-35306687358),1177388814,178966809,3331059414,937959120,98710957324,81758726779,36608945100,8049171843,12500701194,2780865336]⟩,⟨[fr605,fr1,fr3,fr13,fr329,fr315,fr113,fr158,fr14,fr95,fr614,fr331,fr234,fr235,fr49,fr118,fr617,fr166],[24,783387696,2012693616,13536,17936634152,54986383116,51880955728,(-10884561309),1345587216,204533496,235296132,1071953280,37808315492,54150626852,41838794400,16342311360,393497100,25001402388]⟩,⟨[fr605,fr1,fr2,fr275,fr3,fr13,fr113,fr14,fr95,fr614,fr158,fr331,fr234,fr235,fr49,fr118,fr615,fr171],[4,130564616,12116293876,523994360,335448936,2256,2275787684,224264536,34088916,104798872,804919995,178658880,3639861140,4659762480,6973132400,2592552860,262331400,8932467788]⟩,⟨[fr605,fr1,fr3,fr13,fr329,fr315,fr113,fr158,fr14,fr95,fr614,fr331,fr234,fr618,fr235,fr49,fr118,fr166],[3,97923462,251586702,1692,3029073469,9480216177,8550979241,(-1766364048),168198402,25566687,78599154,133994160,5758969324,196748550,7309886869,5229849300,1944414645,2780865336]⟩,⟨[fr605,fr1,fr2,fr275,fr3,fr13,fr113,fr14,fr95,fr614,fr158,fr331,fr234,fr618,fr235,fr49,fr118,fr171],[4,130564616,12116293876,523994360,335448936,2256,2275787684,224264536,34088916,104798872,804919995,178658880,3639861140,262331400,4659762480,6973132400,2592552860,8932467788]⟩,⟨[fr605,fr1,fr3,fr13,fr269,fr185,fr329,fr315,fr113,fr158,fr14,fr95,fr614,fr331,fr235,fr49,fr118,fr120],[2,65282308,167724468,1128,32791425,2609236208,920471338,2892245494,3240499478,(-451767076),112132268,17044458,19608011,89329440,1296276430,877329992,1361859280,3315446557]⟩,⟨[fr605,fr1,fr3,fr13,fr329,fr315,fr113,fr158,fr14,fr95,fr614,fr331,fr234,fr235,fr49,fr118,fr166,fr620],[3,97923462,251586702,1692,3029073469,9480216177,8550979241,(-1766364048),168198402,25566687,78599154,133994160,5758969324,7309886869,5229849300,1550917545,2780865336,196748550]⟩,⟨[fr605,fr1,fr3,fr13,fr185,fr329,fr315,fr113,fr158,fr14,fr95,fr331,fr235,fr49,fr118,fr386,fr621,fr120],[3,97923462,251586702,1692,2998033952,661133867,1983401601,3029108497,(-285156174),168198402,25566687,133994160,2336909085,2231815348,2336909085,78599154,117648066,6329093366]⟩]
private theorem frk32:FQ.allOk 17 frc32=true:=by decide +kernel
@[reducible] private noncomputable def frc33:List FQ.C:=[⟨[fr605,fr1,fr2,fr275,fr3,fr13,fr269,fr113,fr14,fr95,fr158,fr331,fr234,fr622,fr235,fr49,fr118,fr171],[4,130564616,3837182988,104798872,335448936,2256,104798872,2275787684,224264536,34088916,385724507,178658880,3220665652,156864088,5917348944,6973132400,2802150604,3902121932]⟩,⟨[fr605,fr1,fr3,fr13,fr269,fr185,fr315,fr189,fr113,fr158,fr14,fr95,fr614,fr331,fr118,fr628,fr629,fr171],[812,26504617048,68096134008,457968,144156762328,1415545877200,409614341108,186705289876,2028034741572,130857047391,45525700808,6920049948,53091515756,36267752640,101608234780,175974107068,180522653160,4109072002812]⟩,⟨[fr605,fr1,fr15,fr3,fr13,fr269,fr185,fr315,fr189,fr113,fr158,fr14,fr95,fr614,fr331,fr236,fr118,fr166],[16,522258464,73419788756,1341795744,9024,262331400,101312318356,1046651840,25810662652,114439105024,(-30354636895),897058144,136355664,156864088,714635520,36180874092,10894874240,106962001148]⟩,⟨[fr605,fr1,fr34,fr3,fr13,fr269,fr185,fr315,fr113,fr158,fr14,fr95,fr614,fr331,fr236,fr118,fr628,fr171],[248,8095006192,90005849852,20797834032,139872,31882898952,432334208800,44039865772,229178567952,50447288699,13904401232,2113512792,2431393364,11076850560,105104752816,168870550720,27816762252,648399722508]⟩,⟨[fr605,fr1,fr15,fr3,fr13,fr185,fr315,fr189,fr113,fr158,fr14,fr95,fr614,fr331,fr236,fr118,fr630,fr166],[16,522258464,86274027356,1341795744,9024,114166556956,784320440,30007965052,130703651824,(-35798013445),897058144,136355664,156864088,714635520,40902839292,10894874240,262331400,130834158548]⟩,⟨[fr605,fr1,fr37,fr2,fr3,fr13,fr315,fr113,fr158,fr14,fr95,fr614,fr331,fr236,fr118,fr171,fr49,fr631],[4,130564616,5707751200,12116293876,335448936,2256,523994360,3323776404,673921405,224264536,34088916,104798872,178658880,2067890060,2067890060,8408473428,6973132400,262331400]⟩,⟨[fr605,fr1,fr37,fr2,fr3,fr13,fr269,fr315,fr113,fr158,fr14,fr95,fr331,fr236,fr118,fr171,fr49,fr632],[4,130564616,6126946688,3837182988,335448936,2256,104798872,104798872,2485385428,359524789,224264536,34088916,178658880,2906281036,3115878780,3797323060,6973132400,156864088]⟩,⟨[fr605,fr1,fr15,fr3,fr13,fr269,fr63,fr185,fr315,fr189,fr113,fr158,fr14,fr95,fr614,fr331,fr166,fr640],[8,261129232,6559165968,670897872,4512,131165700,5447437120,20505430768,523325920,6875185644,33098969784,(-7639636345),448529072,68177832,78432044,357317760,23330272164,12060291364]⟩,⟨[fr605,fr1,fr2,fr3,fr13,fr269,fr79,fr315,fr113,fr158,fr14,fr95,fr614,fr331,fr122,fr171,fr640,fr644],[4,130564616,6935248726,335448936,2256,65582850,6973132400,261662960,2799113604,477172855,224264536,34088916,39216022,178658880,4249413840,5522828028,5970082600,3377529740]⟩,⟨[fr605,fr1,fr37,fr2,fr3,fr13,fr269,fr79,fr315,fr113,fr158,fr14,fr95,fr614,fr331,fr122,fr171,fr645],[4,130564616,5970082600,6935248726,335448936,2256,65582850,6973132400,261662960,2799113604,477172855,224264536,34088916,39216022,178658880,4249413840,5522828028,2592552860]⟩,⟨[fr605,fr1,fr275,fr3,fr13,fr38,fr315,fr113,fr158,fr14,fr95,fr39,fr332,fr333,fr331,fr234,fr235,fr49],[2,65282308,334326580,167724468,1128,778969695,1148963527,3435820896,(-452101296),112132268,17044458,700537651,1221292927,26199718,89329440,4000519244,5587104041,2265273273]⟩,⟨[fr605,fr1,fr37,fr2,fr3,fr13,fr38,fr315,fr113,fr158,fr14,fr95,fr39,fr333,fr331,fr236,fr49,fr336],[2,65282308,6808396968,2442585854,167724468,1128,778969695,2370256454,5878406750,(-452101296),112132268,17044458,700537651,26199718,89329440,5250463578,3486566200,2108259274]⟩,⟨[fr605,fr1,fr37,fr2,fr3,fr13,fr38,fr315,fr113,fr158,fr14,fr95,fr39,fr337,fr331,fr236,fr49,fr338],[2,65282308,2591878420,2442585854,167724468,1128,778969695,1316126817,3770147476,(-452101296),112132268,17044458,700537651,1054129637,89329440,2088074667,3486566200,26199718]⟩,⟨[fr605,fr1,fr2,fr3,fr13,fr38,fr315,fr113,fr158,fr14,fr95,fr39,fr337,fr331,fr236,fr49,fr339,fr340],[6,195846924,12511514402,503173404,3384,2336909085,3948380451,11310442428,(-1356303888),336396804,51133374,2101612953,5754267331,267988320,6264224001,13051577020,1019895340,78599154]⟩,⟨[fr605,fr1,fr2,fr3,fr13,fr6,fr185,fr315,fr113,fr158,fr14,fr95,fr333,fr331,fr236,fr127,fr322,fr118],[1,32641154,4625491411,83862234,564,39216022,3404198484,1185128227,2939203375,(-226050648),56066134,8522229,13099859,44664720,2625231789,(-1660915384),1054129637,778969695]⟩,⟨[fr605,fr1,fr2,fr275,fr3,fr13,fr38,fr82,fr315,fr158,fr14,fr95,fr39,fr339,fr341,fr331,fr49,fr171],[16,522258464,32004153952,1019913340,1341795744,9024,6231757560,1208188184,(-5155669460),3970553295,897058144,136355664,5604301208,2039778680,209597744,714635520,34124263160,30349454652]⟩,⟨[fr605,fr1,fr37,fr15,fr3,fr13,fr38,fr185,fr329,fr315,fr113,fr158,fr14,fr95,fr39,fr342,fr343,fr331],[6,195846924,8847071594,1028924160,503173404,3384,2336909085,11488622760,6272126774,16500536772,11326247974,(-2142295428),336396804,51133374,2101612953,3101835090,157198308,267988320]⟩,⟨[fr605,fr1,fr98,fr15,fr275,fr3,fr13,fr269,fr270,fr329,fr315,fr157,fr113,fr96,fr188,fr614,fr273,fr234],[24,783387696,1345587216,61834476748,3027087068,2012693616,13536,393497100,5447437120,5685011283,10150487421,24556458507,11215655814,5421204912,204533496,235296132,1071953280,25950189723]⟩,⟨[fr605,fr1,fr98,fr37,fr2,fr3,fr13,fr269,fr270,fr185,fr329,fr315,fr113,fr96,fr188,fr614,fr273,fr236],[18,587540772,1009190412,1046799382,29563833261,1509520212,10152,295122825,4085577840,27293517960,9646101322,26030209446,23717058182,4065903684,153400122,176472099,803964960,3495332190]⟩,⟨[fr605,fr1,fr98,fr37,fr2,fr15,fr3,fr13,fr38,fr315,fr157,fr113,fr96,fr188,fr39,fr337,fr333,fr273],[2,65282308,112132268,1199828642,1050536076,2081632912,167724468,1128,778969695,620101928,1392049778,2378097698,452101296,17044458,700537651,358104748,26199718,89329440]⟩,⟨[fr605,fr1,fr98,fr2,fr3,fr13,fr38,fr185,fr329,fr157,fr189,fr113,fr96,fr188,fr39,fr242,fr341,fr273],[12,391693848,672793608,8841993157,1006346808,6768,4673818170,3803575695,523994360,5444004164,2384300144,14268586188,2712607776,102266748,4203225906,1516228991,157198308,535976640]⟩,⟨[fr605,fr1,fr98,fr37,fr15,fr3,fr13,fr38,fr185,fr329,fr315,fr113,fr96,fr188,fr39,fr342,fr343,fr273],[6,195846924,336396804,8847071594,1028924160,503173404,3384,2336909085,11488622760,6272126774,16500536772,11326247974,2142295428,51133374,2101612953,3101835090,157198308,267988320]⟩,⟨[fr605,fr1,fr98,fr37,fr2,fr3,fr13,fr269,fr270,fr185,fr329,fr315,fr157,fr113,fr88,fr190,fr614,fr273],[6,195846924,336396804,3455895074,5194168167,503173404,3384,98374275,1361859280,4437396400,2826996864,7511625752,1165110730,7128945574,51133374,1355301228,58824033,267988320]⟩,⟨[fr605,fr1,fr98,fr37,fr2,fr15,fr3,fr13,fr38,fr315,fr157,fr113,fr88,fr190,fr39,fr337,fr333,fr273],[2,65282308,112132268,1199828642,1050536076,2081632912,167724468,1128,778969695,620101928,1392049778,2378097698,17044458,452101296,700537651,358104748,26199718,89329440]⟩,⟨[fr605,fr1,fr98,fr2,fr3,fr13,fr38,fr185,fr329,fr157,fr189,fr113,fr88,fr190,fr39,fr242,fr341,fr273],[12,391693848,672793608,8841993157,1006346808,6768,4673818170,3803575695,523994360,5444004164,2384300144,14268586188,102266748,2712607776,4203225906,1516228991,157198308,535976640]⟩,⟨[fr605,fr1,fr98,fr37,fr15,fr3,fr13,fr38,fr185,fr329,fr315,fr113,fr88,fr190,fr39,fr342,fr343,fr273],[6,195846924,336396804,8847071594,1028924160,503173404,3384,2336909085,11488622760,6272126774,16500536772,11326247974,51133374,2142295428,2101612953,3101835090,157198308,267988320]⟩,⟨[fr605,fr98,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr270,fr320,fr315,fr191,fr192,fr153,fr323,fr193],[10,560661340,11189187204,1707925222,1973634082,8440617452,802954604,5640,261997180,392160220,2596565650,3399520254,(-5996085904),(-6629114138),(-326411540),85222290,446647200,1150716849]⟩,⟨[fr605,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr270,fr320,fr315,fr191,fr192,fr153,fr323,fr194,fr14],[10,11189187204,1707925222,1973634082,8440617452,802954604,5640,261997180,392160220,2596565650,3399520254,(-5996085904),(-6629114138),(-326411540),85222290,446647200,1150716849,560661340]⟩,⟨[fr605,fr98,fr37,fr2,fr3,fr13,fr269,fr270,fr185,fr329,fr315,fr157,fr191,fr192,fr153,fr323,fr195,fr614],[6,336396804,3455895074,5194168167,503173404,3384,98374275,1361859280,4437396400,2826996864,7511625752,1165110730,6933098650,(-195846924),51133374,267988320,1355301228,58824033]⟩,⟨[fr605,fr98,fr37,fr2,fr15,fr3,fr13,fr38,fr315,fr157,fr191,fr192,fr153,fr323,fr195,fr39,fr337,fr333],[2,112132268,1199828642,1050536076,2081632912,167724468,1128,778969695,620101928,1392049778,2312815390,(-65282308),17044458,89329440,452101296,700537651,358104748,26199718]⟩,⟨[fr605,fr98,fr2,fr3,fr13,fr38,fr185,fr329,fr157,fr189,fr191,fr192,fr153,fr323,fr195,fr39,fr242,fr341],[12,672793608,8841993157,1006346808,6768,4673818170,3803575695,523994360,5444004164,2384300144,13876892340,(-391693848),102266748,535976640,2712607776,4203225906,1516228991,157198308]⟩,⟨[fr605,fr98,fr37,fr15,fr3,fr13,fr38,fr185,fr329,fr315,fr191,fr192,fr153,fr323,fr195,fr39,fr342,fr343],[6,336396804,8847071594,1028924160,503173404,3384,2336909085,11488622760,6272126774,16500536772,11130401050,(-195846924),51133374,267988320,2142295428,2101612953,3101835090,157198308]⟩]
private theorem frk33:FQ.allOk 17 frc33=true:=by decide +kernel
@[reducible] private noncomputable def frc34:List FQ.C:=[⟨[fr605,fr98,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr270,fr320,fr315,fr200,fr201,fr153,fr323,fr202],[30,1681984020,33567561612,5123775666,5920902246,25321852356,2408863812,16920,785991540,1176480660,7789696950,10198560762,(-17988257712),(-19560930874),326411540,255666870,1339941600,3452150547]⟩,⟨[fr605,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr329,fr157,fr200,fr201,fr153,fr323,fr205,fr14],[18,16295248558,13164812340,4390031058,2880510846,10152,471594924,705888396,6443177922,6821544144,2273848048,3258877068,753958538,195846924,153400122,803964960,(-270681621),1009190412]⟩,⟨[fr605,fr98,fr37,fr2,fr3,fr13,fr269,fr38,fr270,fr185,fr329,fr315,fr157,fr200,fr201,fr153,fr323,fr206],[3,168198402,1924027647,744127044,251586702,1692,78599154,117648066,700537651,1414769749,923298157,2147955974,778635475,2244277775,32641154,25566687,133994160,442354482]⟩,⟨[fr605,fr98,fr37,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr315,fr157,fr207,fr208,fr153,fr323],[1,56066134,778966695,817602374,811079061,33094199,273966350,190104116,564,26199718,39216022,259656565,(-292750764),383572283,16554607,32641154,8522229,44664720]⟩]
private theorem frk34:FQ.allOk 17 frc34=true:=by decide +kernel
@[reducible] private noncomputable def frc35:List FQ.C:=[⟨[fr268,fr1,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr82,fr97,fr14,fr100,fr282,fr283,fr284],[20,300000000400,14689114420,11090194736,1531549636,3870468770,3701742750,300000200000,502488980,4359182080,14914870584,9868008128,12038144928,4408218978,1039609160,187507660,2849889441,2849889441,819187520]⟩,⟨[fr268,fr1,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr82,fr97,fr285,fr106,fr282,fr296,fr286],[20,300000000400,14689114420,11090194736,1531549636,3870468770,3701742750,300000200000,502488980,4359182080,14914870584,9868008128,12038144928,4408218978,1039609160,187507660,2849889441,2849889441,819187520]⟩,⟨[fr268,fr1,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr82,fr97,fr285,fr110,fr282,fr297,fr286],[20,300000000400,14689114420,11090194736,1531549636,3870468770,3701742750,300000200000,502488980,4359182080,14914870584,9868008128,12038144928,4408218978,1039609160,187507660,2849889441,2849889441,819187520]⟩,⟨[fr268,fr1,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr82,fr97,fr285,fr110,fr282,fr298,fr286],[20,300000000400,14689114420,11090194736,1531549636,3870468770,3701742750,300000200000,502488980,4359182080,14914870584,9868008128,638587164,4408218978,1039609160,187507660,2849889441,2849889441,819187520]⟩,⟨[fr268,fr1,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr82,fr97,fr297,fr285,fr110,fr282,fr286],[20,300000000400,14689114420,11090194736,1531549636,3870468770,3701742750,300000200000,502488980,4359182080,14914870584,9868008128,12038144928,4408218978,2849889441,1039609160,187507660,2849889441,819187520]⟩,⟨[fr268,fr1,fr2,fr24,fr3,fr4,fr13,fr5,fr6,fr270,fr121,fr185,fr97,fr133,fr300,fr113,fr110,fr282,fr288],[6,90000000120,9574052502,3187191195,1161140631,1110522825,90000060000,150746694,1307754624,1247530992,332076582,4406734326,598353581,101292785,311882748,733229196,56252298,311882748,245756256]⟩,⟨[fr268,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr79,fr81,fr185,fr97,fr308,fr131,fr309,fr306,fr289,fr299,fr310],[2,1817960398,387046877,370174275,30000020000,50248898,220375721,215542487,1037830406,30000000040,1468911442,60836639,103960916,30220105852,81918752,18750766,893710849,625912429,56252298]⟩,⟨[fr268,fr2,fr24,fr3,fr4,fr13,fr5,fr6,fr121,fr81,fr185,fr97,fr133,fr131,fr309,fr306,fr295,fr312,fr310],[2,2870924406,534048805,387046877,370174275,30000020000,50248898,435918208,734457690,30000000040,1468911442,60836639,518915203,30220105852,81918752,18750766,103960916,163837504,56252298]⟩,⟨[fr349,fr1,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr97,fr14,fr100,fr282,fr283,fr284],[60,1846743420,82848352560,33350125164,11695717268,19510996276,11571795630,11115280410,600000,1507291140,10061638920,14706206960,36172152072,13200505182,3112969260,548725740,8554300809,8554300809,2478720960]⟩,⟨[fr349,fr1,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr97,fr285,fr106,fr282,fr296,fr286],[60,1846743420,82848352560,33350125164,11695717268,19510996276,11571795630,11115280410,600000,1507291140,10061638920,14706206960,36172152072,13200505182,3112969260,548725740,8554300809,8554300809,2478720960]⟩]
private theorem frk35:FQ.allOk 18 frc35=true:=by decide +kernel
@[reducible] private noncomputable def frc36:List FQ.C:=[⟨[fr349,fr1,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr97,fr285,fr110,fr282,fr297,fr286],[60,1846743420,82848352560,33350125164,11695717268,19510996276,11571795630,11115280410,600000,1507291140,10061638920,14706206960,36172152072,13200505182,3112969260,548725740,8554300809,8554300809,2478720960]⟩,⟨[fr349,fr1,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr97,fr285,fr110,fr282,fr298,fr286],[60,1846743420,82848352560,33350125164,11695717268,19510996276,11571795630,11115280410,600000,1507291140,10061638920,14706206960,1954948836,13200505182,3112969260,548725740,8554300809,8554300809,2478720960]⟩,⟨[fr349,fr1,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr97,fr297,fr285,fr110,fr282,fr286],[60,1846743420,82848352560,33350125164,11695717268,19510996276,11571795630,11115280410,600000,1507291140,10061638920,14706206960,36172152072,13200505182,8554300809,3112969260,548725740,8554300809,2478720960]⟩,⟨[fr349,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr8,fr97,fr133,fr300,fr113,fr110,fr282,fr288],[6,184674342,5636233269,2862943149,1157179563,1111528041,60000,150729114,1006163892,1972303011,1245187704,2648601987,594539645,978952379,311296926,735850032,54872574,311296926,247872096]⟩,⟨[fr349,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr79,fr81,fr97,fr308,fr131,fr309,fr306,fr289,fr299,fr310],[6,8284835256,3517674064,2463808430,1157179563,1111528041,60000,150729114,1006163892,2399534304,184674342,179477077,311296926,845084262,247872096,54872574,2686815881,1879774763,164617722]⟩,⟨[fr349,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr8,fr81,fr97,fr133,fr131,fr309,fr306,fr295,fr312,fr310],[12,10685749722,6971074002,2314359126,2223056082,120000,301458228,542426091,1469901693,5883920790,369348684,358954154,4863342734,1690168524,495744192,109745148,622593852,991488384,329235444]⟩,⟨[fr413,fr1,fr75,fr34,fr2,fr3,fr12,fr5,fr6,fr432,fr428,fr429,fr98,fr284,fr49,fr118,fr416,fr433,fr434],[2,465932962,103156298,2758906466,3553669132,1322350,265080528,50193850,335059622,1273986280,13530630,(-636993139),91369238,44176754,5517753012,1484934226,1273986280,1273986280,4032906786]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr81,fr82,fr185,fr86,fr447,fr451,fr448],[5,257890745,228423095,9761440594,5698987130,2019759268,2016453393,662701320,125484625,837649055,4880847872,2864394479,1164832405,3215761603,2864174479,211985274,33826575,2864394479,110441885]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr81,fr82,fr185,fr86,fr447,fr451,fr449],[5,257890745,228423095,9761440594,5698987130,2019759268,2016453393,662701320,125484625,837649055,4880847872,2864394479,1164832405,3215761603,2864174479,211985274,33826575,2864394479,110441885]⟩,⟨[fr446,fr98,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr81,fr82,fr29,fr452,fr451,fr42,fr449],[5,257890745,6897266115,5698987130,2864174479,2019759268,2016453393,662701320,125484625,837649055,4880847872,2864394479,1164832405,3215761603,313464999,33826575,2864394479,228423095,110441885]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr29,fr452,fr451,fr131,fr192,fr449],[5,257890745,228423095,6897266115,5698987130,2864174479,2019759268,2016453393,662701320,125484625,837649055,4880847872,2864394479,313464999,33826575,2864394479,3215761603,(-1164832405),110441885]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr29,fr452,fr451,fr200,fr201,fr449],[15,773672235,685269285,20691798345,17096961390,8592523437,6059277804,6049360179,1988103960,376453875,2512947165,14642543616,8593183437,940394997,101479725,8593183437,(-8482452404),1164832405,331325655]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr185,fr29,fr452,fr451,fr207,fr208,fr449],[5,257890745,228423095,9761440594,5698987130,2019759268,2016453393,662701320,125484625,837649055,4880847872,2864394479,2864174479,313464999,33826575,2864394479,2050929198,1164832405,110441885]⟩,⟨[fr446,fr265,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr453,fr65,fr14,fr449,fr451,fr191,fr192],[5,228423095,6897266115,5698987130,2864174479,2019759268,2016453393,662701320,125484625,837649055,4880847872,2864394479,33826575,211985274,257890745,110441885,2864394479,(-3215761603),(-1164832405)]⟩,⟨[fr446,fr265,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr453,fr65,fr14,fr449,fr451,fr200,fr201],[15,685269285,20691798345,17096961390,8592523437,6059277804,6049360179,1988103960,376453875,2512947165,14642543616,8593183437,101479725,635955822,773672235,331325655,8593183437,(-8482452404),1164832405]⟩,⟨[fr446,fr265,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr185,fr453,fr65,fr14,fr449,fr451,fr207,fr208],[5,228423095,9761440594,5698987130,2019759268,2016453393,662701320,125484625,837649055,4880847872,2864394479,2864174479,33826575,211985274,257890745,110441885,2864394479,2050929198,1164832405]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr3,fr13,fr6,fr476,fr7,fr79,fr450,fr81,fr89,fr90,fr93,fr453,fr67,fr449],[2,103156298,91369238,2429764712,1997659782,1322350,265080528,335059622,50193850,4133206486,5467559162,50193850,465932962,1005210942,278947884,1876312480,13530630,418884269,44176754]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr16,fr3,fr13,fr476,fr38,fr79,fr450,fr81,fr89,fr90,fr93,fr94,fr284,fr449],[2,103156298,91369238,2429764712,6800985512,4803325730,1322350,265080528,50193850,335059622,664233432,50193850,465932962,1005210942,278947884,1876312480,378292379,13530630,44176754]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr16,fr3,fr13,fr476,fr38,fr79,fr450,fr81,fr89,fr90,fr93,fr96,fr452,fr449],[2,103156298,91369238,2429764712,6800985512,4803325730,1322350,265080528,50193850,335059622,664233432,50193850,465932962,1005210942,278947884,1876312480,378292379,13530630,44176754]⟩,⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr79,fr82,fr112,fr14,fr477,fr283,fr478,fr310,fr481],[6,1397798886,8276719338,10123128568,9012868970,1277953330,1273986280,795241584,150581550,1005178866,2444444946,7044146204,(-786883588),309468894,274107714,2864394479,40591890,2864394479,132530262]⟩,⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr79,fr82,fr112,fr14,fr477,fr478,fr310,fr283,fr481],[6,1397798886,8276719338,10123128568,9012868970,1277953330,1273986280,795241584,150581550,1005178866,2444444946,7044146204,(-786883588),309468894,274107714,40591890,2864394479,2864394479,132530262]⟩]
private theorem frk36:FQ.allOk 18 frc36=true:=by decide +kernel
@[reducible] private noncomputable def frc37:List FQ.C:=[⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr79,fr82,fr112,fr296,fr285,fr42,fr487,fr310,fr482],[6,1397798886,8276719338,10123128568,9012868970,1277953330,1273986280,795241584,150581550,1005178866,2444444946,7044146204,(-786883588),2864394479,309468894,274107714,40591890,2864394479,132530262]⟩,⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr79,fr82,fr112,fr285,fr42,fr487,fr310,fr296,fr482],[6,1397798886,8276719338,10123128568,9012868970,1277953330,1273986280,795241584,150581550,1005178866,2444444946,7044146204,(-786883588),309468894,274107714,40591890,2864394479,2864394479,132530262]⟩,⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr79,fr112,fr113,fr285,fr483,fr489,fr310,fr298,fr484],[6,1397798886,8276719338,10123128568,9012868970,1277953330,1273986280,795241584,150581550,1005178866,2444444946,(-786883588),4413431712,309468894,274107714,40591890,2864394479,2864394479,132530262]⟩,⟨[fr446,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr112,fr113,fr287,fr485,fr489,fr310,fr486,fr49,fr298],[6,1397798886,8276719338,1110259598,1277953330,1273986280,795241584,150581550,2444444946,1005178866,(-786883588),4413431712,309468894,274107714,40591890,2864394479,132530262,11457313916,2864394479]⟩,⟨[fr446,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr112,fr113,fr287,fr485,fr489,fr310,fr486,fr127,fr118,fr298],[6,1397798886,8276719338,1110259598,1277953330,1273986280,795241584,150581550,1005178866,(-786883588),4413431712,309468894,274107714,40591890,2864394479,132530262,11457313916,4454802678,2864394479]⟩,⟨[fr446,fr1,fr98,fr265,fr34,fr2,fr16,fr3,fr13,fr5,fr6,fr38,fr450,fr82,fr519,fr520,fr148,fr273,fr482],[10,2329664810,515781490,456846190,9761625444,11397974260,9761255744,8072425322,1325402640,250969250,506785803,1168512307,1695882172,4101858396,4032906786,(-5728788958),626929998,67653150,220883770]⟩,⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr13,fr5,fr6,fr38,fr450,fr82,fr519,fr520,fr152,fr14,fr477,fr331,fr484],[10,2329664810,9761625444,11397974260,9761255744,8072425322,1325402640,250969250,506785803,1168512307,1695882172,4101858396,4032906786,(-5728788958),626929998,515781490,456846190,67653150,220883770]⟩,⟨[fr446,fr1,fr98,fr34,fr2,fr521,fr3,fr13,fr5,fr38,fr450,fr82,fr519,fr520,fr154,fr42,fr286,fr481,fr49],[5,1164832405,257890745,4880812722,818359258,168928601,4036212661,662701320,125484625,837649055,679012485,2050929198,2016453393,(-2864394479),313464999,228423095,33826575,110441885,5049556473]⟩,⟨[fr446,fr1,fr98,fr2,fr3,fr13,fr5,fr6,fr185,fr520,fr113,fr154,fr42,fr286,fr481,fr228,fr127,fr522,fr118],[2,465932962,103156298,4827669472,1322350,265080528,50193850,335059622,1274000340,1273986280,4019116464,(-277904679),91369238,13530630,44176754,4032906786,4243752672,1273986280,1484934226]⟩,⟨[fr446,fr1,fr265,fr34,fr3,fr13,fr520,fr189,fr113,fr158,fr14,fr284,fr523,fr449,fr49,fr365,fr118,fr366,fr367],[200,46593296200,9136923800,23960476700,132235000,26508052800,109783402620,71073382640,650974726200,(-2444987235),10315629800,1353063000,21956680524,4417675400,551775301200,361714287232,652355191824,16937295524,979649143620]⟩,⟨[fr446,fr1,fr265,fr34,fr2,fr3,fr13,fr520,fr113,fr158,fr14,fr284,fr523,fr449,fr49,fr365,fr118,fr524,fr235],[2,465932962,91369238,2507937196,3553669132,1322350,265080528,4285617280,10042378464,(-779843179),103156298,13530630,50193850,44176754,5517753012,568429678,2119855082,4034648030,9052291786]⟩,⟨[fr446,fr1,fr265,fr34,fr3,fr13,fr525,fr520,fr113,fr158,fr14,fr284,fr523,fr449,fr49,fr365,fr118,fr526,fr119],[6,1397798886,274107714,2997665695,3967050,795241584,4526145893,12856851840,12022551820,(-2339529537),309468894,40591890,150581550,132530262,16553259036,1705289034,6359565246,1474493589,2917430283]⟩,⟨[fr446,fr1,fr265,fr3,fr13,fr185,fr113,fr158,fr14,fr284,fr523,fr449,fr49,fr365,fr118,fr165,fr374,fr526,fr120],[2,465932962,91369238,1322350,265080528,2258737310,1471143904,(-779843179),103156298,13530630,50193850,44176754,3259015702,568429678,2119855082,4766674506,4285617280,250969250,5812406442]⟩,⟨[fr446,fr1,fr265,fr34,fr16,fr3,fr13,fr525,fr520,fr113,fr158,fr14,fr284,fr523,fr449,fr49,fr118,fr375,fr376],[18,4193396658,822323142,13202800276,386103861,11901150,2385724752,10789708683,33206775104,36495010612,(-4176440221),928406682,121775670,167529811,397590786,49273673247,11689109924,284214839,11689109924]⟩]
private theorem frk37:FQ.allOk 18 frc37=true:=by decide +kernel
@[reducible] private noncomputable def frc38:List FQ.C:=[⟨[fr446,fr1,fr265,fr3,fr13,fr476,fr63,fr185,fr525,fr520,fr189,fr113,fr158,fr14,fr284,fr523,fr449,fr49,fr236],[72,16773586632,3289292568,47604600,9542899008,1136859356,46756439696,2536068700,5310982817,20420404027,15858513793,135992112502,(-18979479596),3713626728,487102680,670119244,1590363144,196103039732,60341234777]⟩,⟨[fr446,fr1,fr265,fr34,fr3,fr13,fr476,fr520,fr113,fr158,fr14,fr284,fr449,fr49,fr384,fr165,fr118,fr120,fr367],[4,931865924,182738476,2648332140,2644700,530161056,100387700,100387700,3143063208,156474557,206312596,27061260,88353508,11035506024,670119244,2769093052,1629629964,3995319564,3652237260]⟩,⟨[fr446,fr1,fr265,fr34,fr3,fr13,fr525,fr520,fr113,fr158,fr14,fr284,fr449,fr49,fr384,fr165,fr118,fr386,fr120],[6,1397798886,274107714,2547930380,3967050,795241584,1273986280,3821958840,6961404272,(-833714037),309468894,40591890,132530262,16553259036,1005178866,4454802678,2444444946,150581550,6839048556]⟩,⟨[fr446,fr1,fr265,fr34,fr2,fr521,fr3,fr13,fr476,fr113,fr158,fr14,fr284,fr449,fr49,fr384,fr165,fr118,fr171],[2,465932962,91369238,1424553770,1997659782,50193850,1322350,265080528,50193850,1471143904,90785741,103156298,13530630,44176754,5517753012,335059622,1284158826,814814982,1876312480]⟩,⟨[fr446,fr1,fr265,fr34,fr2,fr3,fr13,fr476,fr63,fr520,fr189,fr113,fr158,fr14,fr284,fr449,fr49,fr384,fr236],[2,465932962,91369238,228494892,171541152,1322350,265080528,50193850,814814982,50193850,365223726,3032426508,(-378292379),103156298,13530630,44176754,5517753012,335059622,1749770252]⟩,⟨[fr446,fr1,fr265,fr15,fr3,fr13,fr38,fr520,fr157,fr113,fr158,fr14,fr284,fr39,fr527,fr449,fr165,fr166,fr524],[8,1863731848,365476952,17922560464,5289400,1060322112,2969868452,9554895004,9998393128,24994365624,(-4725954469),412625192,54122520,1629629964,100387700,176707016,11035625784,10441835012,8551018004]⟩,⟨[fr446,fr1,fr265,fr34,fr3,fr13,fr38,fr520,fr113,fr158,fr14,fr284,fr39,fr528,fr529,fr527,fr449,fr49,fr526],[6,1397798886,274107714,2065310855,3967050,795241584,2227401339,1796806054,8007043820,(-1586621787),309468894,40591890,1222222473,1287386363,3749397423,75290775,132530262,12803861613,3992885482]⟩,⟨[fr446,fr1,fr265,fr34,fr2,fr521,fr3,fr13,fr38,fr520,fr113,fr14,fr284,fr39,fr529,fr527,fr449,fr49,fr171],[6,1397798886,274107714,6665134630,5887210138,1877389766,3967050,795241584,2227401339,(-318689662),3776052388,309468894,40591890,1222222473,805792354,75290775,132530262,15747466682,6346487148]⟩,⟨[fr446,fr1,fr265,fr2,fr3,fr13,fr6,fr185,fr520,fr113,fr158,fr14,fr284,fr527,fr449,fr127,fr522,fr118,fr236],[2,465932962,91369238,4777475622,1322350,265080528,335059622,2277877340,2277863280,6026870464,(-528873929),103156298,13530630,25096925,44176754,3239875672,2026894030,1484934226,5036783786]⟩,⟨[fr446,fr1,fr265,fr34,fr2,fr521,fr3,fr13,fr38,fr520,fr113,fr158,fr14,fr284,fr39,fr530,fr49,fr449,fr171],[8,1863731848,365476952,15051133784,14013901128,962114452,5289400,1060322112,2969868452,(-1965991452),1952592712,1155803927,412625192,54122520,1629629964,100387700,24078766048,176707016,13085198572]⟩,⟨[fr446,fr1,fr265,fr16,fr3,fr13,fr38,fr185,fr525,fr520,fr113,fr158,fr14,fr284,fr39,fr531,fr532,fr533,fr449],[6,1397798886,274107714,1790242466,3967050,795241584,2227401339,12746304758,6000639482,15805839018,12022551820,(-2339529537),309468894,40591890,1222222473,2948987178,2016711812,150581550,132530262]⟩,⟨[fr446,fr1,fr265,fr34,fr3,fr13,fr38,fr185,fr525,fr520,fr113,fr158,fr14,fr284,fr39,fr531,fr532,fr533,fr449],[6,1397798886,274107714,1790242466,3967050,795241584,2227401339,14536547224,6000639482,15805839018,12022551820,(-2339529537),309468894,40591890,1222222473,2948987178,2016711812,150581550,132530262]⟩,⟨[fr446,fr1,fr98,fr265,fr34,fr16,fr3,fr13,fr476,fr79,fr450,fr525,fr520,fr157,fr113,fr96,fr534,fr523,fr449],[162,37740569922,8355660138,7400908278,168171478781,12852225550,107110350,21471522768,2557933551,83763776391,7146070975,45203168299,138560208968,85793980264,215470400964,42703829091,1095981030,1507768299,3578317074]⟩,⟨[fr446,fr1,fr98,fr265,fr34,fr2,fr3,fr13,fr38,fr450,fr520,fr157,fr113,fr96,fr534,fr39,fr529,fr527,fr449],[6,1397798886,309468894,274107714,5726741534,1187022158,3967050,795241584,1880765442,231090598,1796806054,3761794884,8007043820,1586621787,40591890,875586576,1274988902,75290775,132530262]⟩,⟨[fr446,fr1,fr98,fr265,fr34,fr2,fr521,fr3,fr13,fr38,fr525,fr520,fr113,fr96,fr534,fr39,fr530,fr49,fr449],[6,1397798886,309468894,274107714,8017050695,696526917,721585839,3967050,795241584,2227401339,3271299643,8339405340,8007043820,1586621787,40591890,1222222473,75290775,18059074536,132530262]⟩,⟨[fr446,fr1,fr98,fr265,fr16,fr3,fr13,fr38,fr185,fr525,fr520,fr113,fr96,fr534,fr39,fr531,fr532,fr533,fr449],[6,1397798886,309468894,274107714,1790242466,3967050,795241584,2227401339,12746304758,6000639482,15805839018,12022551820,2339529537,40591890,1222222473,2948987178,2016711812,150581550,132530262]⟩,⟨[fr446,fr1,fr98,fr265,fr34,fr3,fr13,fr38,fr185,fr525,fr520,fr113,fr96,fr534,fr39,fr531,fr532,fr533,fr449],[6,1397798886,309468894,274107714,1790242466,3967050,795241584,2227401339,14536547224,6000639482,15805839018,12022551820,2339529537,40591890,1222222473,2948987178,2016711812,150581550,132530262]⟩,⟨[fr446,fr1,fr98,fr265,fr34,fr16,fr3,fr13,fr476,fr79,fr450,fr525,fr520,fr157,fr113,fr452,fr190,fr523,fr449],[162,37740569922,8355660138,7400908278,168171478781,12852225550,107110350,21471522768,2557933551,83763776391,7146070975,45203168299,138560208968,85793980264,215470400964,1095981030,42703829091,1507768299,3578317074]⟩,⟨[fr446,fr1,fr98,fr265,fr34,fr2,fr3,fr13,fr38,fr450,fr520,fr157,fr113,fr452,fr190,fr39,fr529,fr527,fr449],[6,1397798886,309468894,274107714,5726741534,1187022158,3967050,795241584,1880765442,231090598,1796806054,3761794884,8007043820,40591890,1586621787,875586576,1274988902,75290775,132530262]⟩,⟨[fr446,fr1,fr98,fr265,fr34,fr2,fr521,fr3,fr13,fr38,fr525,fr520,fr113,fr452,fr190,fr39,fr530,fr49,fr449],[6,1397798886,309468894,274107714,8017050695,696526917,721585839,3967050,795241584,2227401339,3271299643,8339405340,8007043820,40591890,1586621787,1222222473,75290775,18059074536,132530262]⟩,⟨[fr446,fr1,fr98,fr265,fr16,fr3,fr13,fr38,fr185,fr525,fr520,fr113,fr452,fr190,fr39,fr531,fr532,fr533,fr449],[6,1397798886,309468894,274107714,1790242466,3967050,795241584,2227401339,12746304758,6000639482,15805839018,12022551820,40591890,2339529537,1222222473,2948987178,2016711812,150581550,132530262]⟩,⟨[fr446,fr1,fr98,fr265,fr34,fr3,fr13,fr38,fr185,fr525,fr520,fr113,fr452,fr190,fr39,fr531,fr532,fr533,fr449],[6,1397798886,309468894,274107714,1790242466,3967050,795241584,2227401339,14536547224,6000639482,15805839018,12022551820,40591890,2339529537,1222222473,2948987178,2016711812,150581550,132530262]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr450,fr519,fr520,fr157,fr191,fr192,fr331,fr535],[1,51578149,45684619,1109558157,1139797426,675548629,548460920,8009613,132540264,25096925,167529811,135802497,269895066,(-405697563),208976666,(-308789655),(-232966481),6765315,22088377]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr450,fr519,fr520,fr157,fr200,fr201,fr331,fr535],[3,154734447,137053857,3328674471,3419392278,2026645887,1645382760,24028839,397620792,75290775,502589433,407407491,809685198,(-1217092689),626929998,(-693402484),232966481,20295945,66265131]⟩,⟨[fr446,fr98,fr265,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr520,fr157,fr207,fr208,fr331,fr535],[1,51578149,45684619,1379453223,1139797426,405653563,278565854,277904679,132540264,25096925,167529811,474625576,405697563,(-405697563),208976666,75823174,232966481,6765315,22088377]⟩,⟨[fr605,fr1,fr37,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr97,fr14,fr100,fr282,fr283,fr284],[5,163205770,3894833475,2553722738,986817041,1699760127,1369831750,950520580,2820,130998590,196080110,1298282825,3151351299,1150716849,280330670,42611145,749510738,749510738,223323600]⟩]
private theorem frk38:FQ.allOk 18 frc38=true:=by decide +kernel
@[reducible] private noncomputable def frc39:List FQ.C:=[⟨[fr605,fr1,fr37,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr97,fr285,fr106,fr282,fr296,fr286],[5,163205770,3894833475,2553722738,986817041,1699760127,1369831750,950520580,2820,130998590,196080110,1298282825,3151351299,1150716849,280330670,42611145,749510738,749510738,223323600]⟩,⟨[fr605,fr1,fr37,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr97,fr285,fr110,fr282,fr297,fr286],[5,163205770,3894833475,2553722738,986817041,1699760127,1369831750,950520580,2820,130998590,196080110,1298282825,3151351299,1150716849,280330670,42611145,749510738,749510738,223323600]⟩,⟨[fr605,fr1,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr185,fr97,fr285,fr110,fr282,fr298,fr286],[5,163205770,6448556213,4881650516,1699760127,1369831750,950520580,2820,130998590,196080110,1298282825,153308347,3894833475,1150716849,280330670,42611145,749510738,749510738,223323600]⟩,⟨[fr605,fr1,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr82,fr185,fr97,fr297,fr285,fr110,fr282,fr286],[5,163205770,6448556213,4881650516,1699760127,1369831750,950520580,2820,130998590,196080110,1298282825,3151351299,3894833475,1150716849,749510738,280330670,42611145,749510738,223323600]⟩,⟨[fr605,fr1,fr2,fr24,fr3,fr13,fr5,fr6,fr7,fr270,fr69,fr185,fr97,fr133,fr300,fr113,fr110,fr282,fr288],[6,195846924,9990331782,2793629157,503173404,3384,157198308,235296132,1644192870,1345587216,2281249392,4673800170,1010380342,199394923,336396804,722507094,51133374,336396804,267988320]⟩,⟨[fr605,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr79,fr81,fr185,fr97,fr308,fr131,fr309,fr306,fr289,fr299,fr310],[3,2669916547,821899050,570312348,1692,78599154,1853199206,117648066,248413747,97923462,2336900085,90821519,168198402,442629831,133994160,25566687,1422321415,986134693,76700061]⟩,⟨[fr605,fr2,fr24,fr3,fr13,fr5,fr6,fr69,fr121,fr81,fr185,fr97,fr133,fr131,fr309,fr306,fr289,fr295,fr310],[6,8760881085,891384852,503173404,3384,157198308,235296132,2281249392,1196284389,195846924,4673800170,561851270,1769246675,885259662,267988320,51133374,535976640,336396804,153400122]⟩,⟨[fr605,fr1,fr37,fr2,fr3,fr13,fr269,fr432,fr315,fr113,fr158,fr14,fr95,fr614,fr331,fr236,fr118,fr49,fr433],[2,65282308,8507869328,3467624363,167724468,1128,32791425,2761414014,2892245494,6922384830,(-451767076),112132268,17044458,19608011,89329440,6819104458,1361859280,3486566200,2761414014]⟩]
private theorem frk39:FQ.allOk 18 frc39=true:=by decide +kernel
@[reducible] private noncomputable def frc40:List FQ.C:=[⟨[fr268,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr81,fr97,fr14,fr300,fr131,fr301,fr302,fr282,fr303],[20,14689114420,11090194736,1531549636,3870468770,3701742750,300000200000,502488980,4359182080,14914870584,9868008128,300000000400,4408218978,390617739,648991421,312038145328,819187520,187507660,2287366461,562522980]⟩,⟨[fr268,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr81,fr185,fr97,fr133,fr300,fr131,fr301,fr302,fr282,fr304],[2,1465819310,1068369106,387046877,370174275,30000020000,50248898,435918208,1744665660,1071193680,30000000040,3092132,417901199,2098898,103960916,31291299532,81918752,18750766,267798420,56252298]⟩,⟨[fr268,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr81,fr185,fr97,fr300,fr131,fr305,fr306,fr304,fr307,fr282],[6,918835586,5816751320,453643188,1161140631,1110522825,90000060000,150746694,1307754624,1468915380,90000000120,3487898740,823362773,311882748,92582876124,245756256,56252298,1247757301,756244789,480639642]⟩,⟨[fr268,fr2,fr218,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr121,fr81,fr185,fr97,fr300,fr131,fr305,fr306,fr311,fr282],[24,27628587011,686239387,3272083750,3069612526,360000240000,602986776,5231018496,24035356298,7690234272,9295819021,360000000480,17626937304,3293451092,1247530992,370331504496,983025024,225009192,1966050048,1922558568]⟩,⟨[fr349,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr81,fr97,fr14,fr300,fr131,fr301,fr302,fr282,fr303],[60,82848352560,33350125164,11695717268,19510996276,11571795630,11115280410,600000,1507291140,10061638920,14706206960,1846743420,13200505182,1162287591,1950681669,38018895492,2478720960,548725740,6908123589,1646177220]⟩,⟨[fr349,fr34,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr81,fr97,fr300,fr350,fr131,fr301,fr302,fr282,fr304],[42,57993846792,22415257542,6327341942,12262952284,8100256941,7780696287,420000,1055103798,7043147244,10294344872,1292720394,8775438591,2169114945,9963537,28472886990,1735104672,384108018,5639324289,1162287591]⟩,⟨[fr349,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr81,fr97,fr300,fr131,fr305,fr306,fr304,fr307,fr282],[6,8284835256,2744444048,421472686,1157179563,1111528041,60000,150729114,1006163892,1299113688,1903658592,184674342,814029941,311296926,2748742854,247872096,54872574,1265051443,769307251,475914648]⟩,⟨[fr349,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr8,fr81,fr97,fr133,fr300,fr131,fr305,fr306,fr311,fr282],[6,5965468713,2533707705,1157179563,1111528041,60000,150729114,1006163892,3618480231,1903658592,2319366543,184674342,814029941,210736343,311296926,2748742854,247872096,54872574,495744192,475914648]⟩,⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr82,fr97,fr14,fr477,fr478,fr479,fr480,fr481],[20,4659329620,27589064460,22795948520,11456697916,5571317080,5558093580,2650805280,501938500,3350596220,19523391488,11457577916,8203716792,2507719992,1031562980,913692380,135306300,2864394479,2864394479,441767540]⟩,⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr82,fr97,fr285,fr42,fr487,fr479,fr488,fr482],[20,4659329620,27589064460,22795948520,11456697916,5571317080,5558093580,2650805280,501938500,3350596220,19523391488,11457577916,8203716792,2507719992,1031562980,913692380,135306300,2864394479,2864394479,441767540]⟩,⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr82,fr97,fr285,fr483,fr489,fr479,fr490,fr484],[20,4659329620,27589064460,22795948520,11456697916,5571317080,5558093580,2650805280,501938500,3350596220,19523391488,11457577916,8203716792,2507719992,1031562980,913692380,135306300,2864394479,2864394479,441767540]⟩,⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr97,fr113,fr285,fr483,fr489,fr479,fr307,fr484],[20,4659329620,27589064460,22795948520,11456697916,5571317080,5558093580,2650805280,501938500,3350596220,19523391488,11457577916,2507719992,3253861124,1031562980,913692380,135306300,2864394479,2864394479,441767540]⟩,⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr82,fr97,fr490,fr285,fr483,fr489,fr479,fr484],[20,4659329620,27589064460,22795948520,11456697916,5571317080,5558093580,2650805280,501938500,3350596220,19523391488,11457577916,8203716792,2507719992,2864394479,1031562980,913692380,135306300,2864394479,441767540]⟩,⟨[fr446,fr1,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr7,fr38,fr450,fr82,fr97,fr133,fr350,fr491,fr489,fr479,fr486],[3,698899443,4138359669,3419392278,1167021216,835697562,833714037,397620792,75290775,2279237175,502589433,1167153216,127590576,192330175,919139119,154734447,137053857,20295945,291788304,66265131]⟩]
private theorem frk40:FQ.allOk 19 frc40=true:=by decide +kernel
@[reducible] private noncomputable def frc41:List FQ.C:=[⟨[fr446,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr79,fr81,fr112,fr300,fr504,fr131,fr505,fr502,fr310,fr298,fr304],[6,8276719338,8112770836,7002511238,1277953330,1273986280,795241584,150581550,1005178866,4454802678,1397798886,(-786883588),309468894,274107714,866018382,132530262,40591890,2742618809,1893981677,121775670]⟩,⟨[fr446,fr34,fr2,fr3,fr4,fr13,fr5,fr38,fr79,fr8,fr112,fr133,fr504,fr131,fr505,fr502,fr295,fr507,fr304,fr192],[3,3812091958,2971480897,638976665,636993140,397620792,75290775,502589433,895954762,326267711,(-393441794),2416351098,137053857,433009191,66265131,20295945,154734447,269584119,60887835,(-698899443)]⟩,⟨[fr446,fr34,fr2,fr3,fr4,fr13,fr5,fr63,fr38,fr112,fr504,fr505,fr502,fr295,fr507,fr304,fr200,fr201,fr49,fr307],[6,8276719338,1110259598,1277953330,1273986280,795241584,150581550,2444444946,1005178866,(-786883588),274107714,132530262,40591890,309468894,539168238,2864394479,(-400085420),465932962,11457313916,2742618809]⟩,⟨[fr446,fr2,fr3,fr13,fr5,fr6,fr7,fr69,fr8,fr112,fr504,fr496,fr508,fr311,fr200,fr201,fr49,fr295,fr507,fr116],[3,1192122939,1983525,397620792,75290775,502589433,1910979420,21090,4138359669,(-1667406984),137053857,66265131,20295945,132530262,(-200042710),232966481,8276629518,154734447,197941692,1910958330]⟩,⟨[fr446,fr34,fr15,fr3,fr4,fr13,fr5,fr6,fr112,fr504,fr496,fr508,fr311,fr200,fr201,fr295,fr507,fr117,fr118,fr119],[6,8276719338,264000,4142347809,4138380759,795241584,150581550,1005178866,4941905370,274107714,132530262,40591890,265060524,(-400085420),465932962,309468894,395883384,8593183437,4454802678,1754134881]⟩,⟨[fr446,fr34,fr3,fr4,fr13,fr5,fr6,fr43,fr112,fr504,fr496,fr508,fr311,fr200,fr201,fr49,fr295,fr507,fr118,fr120],[3,1273965190,638976665,636993140,397620792,75290775,502589433,2864394479,(-393441794),137053857,66265131,20295945,132530262,(-200042710),232966481,5728656958,154734447,197941692,2227401339,3419524278]⟩,⟨[fr446,fr34,fr2,fr3,fr13,fr5,fr69,fr121,fr112,fr504,fr496,fr508,fr311,fr200,fr201,fr49,fr295,fr507,fr122,fr123],[3,4138359669,1192122939,1983525,397620792,75290775,1910979420,2227401339,243551346,137053857,66265131,20295945,132530262,(-200042710),232966481,8276629518,154734447,197941692,4138380759,502589433]⟩,⟨[fr446,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr112,fr504,fr505,fr502,fr295,fr507,fr304,fr200,fr201,fr127,fr118,fr307],[6,8276719338,1110259598,1277953330,1273986280,795241584,150581550,1005178866,(-786883588),274107714,132530262,40591890,309468894,539168238,2864394479,(-400085420),465932962,11457313916,4454802678,2742618809]⟩,⟨[fr446,fr34,fr2,fr3,fr13,fr5,fr6,fr112,fr504,fr496,fr508,fr311,fr200,fr201,fr127,fr118,fr295,fr507,fr128,fr495],[3,1910958330,5330503698,1983525,397620792,75290775,502589433,243551346,137053857,66265131,20295945,132530262,(-200042710),232966481,8276629518,2227401339,154734447,197941692,2227401339,1910979420]⟩,⟨[fr446,fr34,fr2,fr3,fr4,fr13,fr5,fr38,fr79,fr8,fr81,fr112,fr133,fr504,fr505,fr502,fr295,fr507,fr304,fr208],[3,3812091958,2971480897,638976665,636993140,397620792,75290775,502589433,895954762,326267711,265890252,(-393441794),2416351098,137053857,66265131,20295945,154734447,269584119,60887835,433009191]⟩,⟨[fr605,fr37,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr81,fr112,fr14,fr300,fr131,fr301,fr302,fr282,fr303],[5,3894833475,2553722738,986817041,1699760127,2520548599,2101237429,2820,130998590,196080110,1298282825,163205770,2301433698,105300567,175030103,3314557069,223323600,42611145,621677303,127833435]⟩,⟨[fr605,fr37,fr2,fr15,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr81,fr112,fr300,fr350,fr131,fr301,fr302,fr282,fr304],[7,5452766865,3406730926,1044582043,2126942817,3444527585,2857491947,3948,183398026,274512154,1817595955,228488078,3053526270,360828613,31634325,4977341711,312653040,59655603,986134693,210601134]⟩,⟨[fr605,fr37,fr2,fr275,fr3,fr4,fr13,fr5,fr6,fr270,fr81,fr185,fr112,fr300,fr131,fr305,fr306,fr304,fr307,fr282],[1,612227028,495432677,66874719,413083951,329221717,564,26199718,39216022,259656565,32641154,166739667,278235202,56066134,474074561,44664720,8522229,227564422,138234982,81632821]⟩,⟨[fr605,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr270,fr8,fr81,fr185,fr97,fr300,fr131,fr305,fr306,fr304,fr282],[1,955571711,428557958,273966350,190104116,564,26199718,39216022,477094121,326531284,276469964,32641154,99864948,139117601,56066134,474074561,44664720,8522229,89329440,81632821]⟩]
private theorem frk41:FQ.allOk 19 frc41=true:=by decide +kernel
@[reducible] private noncomputable def frc42:List FQ.C:=[⟨[fr446,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr81,fr185,fr97,fr477,fr350,fr491,fr131,fr496,fr497,fr479,fr498],[20,39045762376,22795948520,5571317080,5558093580,2650805280,501938500,3350596220,19523391488,11457577916,4659329620,11456697916,2507719992,370314861,1031562980,543377519,12863046412,441767540,135306300,2458475579,405918900]⟩,⟨[fr446,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr79,fr450,fr81,fr112,fr350,fr491,fr499,fr131,fr496,fr497,fr479,fr500],[2,2758906446,1091603362,786742858,785420508,265080528,50193850,335059622,3055687242,1293795736,1082275244,465932962,459222300,90846065,91369238,12310233,1370948038,44176754,13530630,270568811,52902123]⟩,⟨[fr446,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr79,fr450,fr81,fr112,fr350,fr491,fr131,fr501,fr502,fr500,fr503,fr479],[6,8276719338,2991199006,2218423034,2214455984,795241584,150581550,1005178866,8883450646,4874025988,2821409112,1397798886,1094055820,309468894,274107714,3687427494,132530262,40591890,513220219,248159695,705352278]⟩,⟨[fr446,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr450,fr81,fr185,fr112,fr133,fr350,fr491,fr131,fr501,fr502,fr506,fr479],[3,5548932225,3419392278,1109211517,1107227992,397620792,75290775,502589433,2004712329,1410704556,698899443,1410572556,547027910,513220219,154734447,137053857,1843713747,66265131,20295945,132530262,352676139]⟩]
private theorem frk42:FQ.allOk 20 frc42=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG256At1024x65_0:Rules53 .g 1024 ⟨1752578300,1785595500,-1677261300,397218100,988591800,-1385749900,-279433000,0,43491500,5000,25212000,189024500,-532952600,0,52997500,37130900,23286100⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 0 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 k (289) with d2x0|d2x0
     ·rcases step53 p (4059) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 6 ζ h.q.hc h.q.hL h.q.hX h.b0 h.limit re ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 1 h.q.he.1 h.q.hv.2 z0x0 d1x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases step53 k (288) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un ez ezr z0x0 z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.pay.floor um rb ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.pay.pos h.pay.floor ut uv av cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 14 ζ h.q.hc h.q.hi h.b0 h.pay.pos re ut uk ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 16 ζ h.q.hc h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 18 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv ue cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (460) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (853) with d3x0|d3x0
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 15 ζ h.q.hc h.q.hX h.b0 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 16 ζ h.q.hc h.q.hX h.q.he.2 h.b0 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (853) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 20 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 20 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut uv high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 26 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 27 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.floor uv av lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 ut high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (1365) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 2 h.q.he.2 h.q.ha lm g0x0 d1x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x3 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos ut av yn ya la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem cLocalG256At1024x65_1:Rules53 .g 1024 ⟨1780659500,1776230100,-1668401300,356666300,1021852800,-1378459100,-274119100,0,15000005000,2274102800,25079400,233100800,-540438800,0,51416600,12150400,33147400⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 3 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 re uk ezr erz z0x0 z0x1 z0x2 z0x3
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.pay.floor av ez ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 23 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi re ut ue erz z0x0 z0x1 d0x0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·rcases step53 k (289) with d2x0|d2x0
     ·rcases step53 p (4059) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d2x0 d3x0
      ·rcases step53 k (288) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi um ut rb ez ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi um ut rb ez ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases splitGap53 h.q.hp (by decide) (1023) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.bi h.pay.pole.1 h.pay.floor un uk cm hg lf z0x1 d0x0 d1x0
    ·rcases splitMultiple53 hb0 (by decide) (-49) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 28 ζ h.q.hL h.q.hX h.q.hi h.q.hK h.bi ut uv uk cm hg ie lf z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 4 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.pay.pole.1 h.pay.floor un av uk cm hg ie z0x1 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 29 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 30 ζ h.q.hL h.q.hX h.q.hi h.b0 h.pay.pos ut uv cm hg ie ef gr hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 7 ζ h.q.hL h.q.hX h.q.hi h.bi h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 8 ζ h.q.hL h.q.hX h.q.hi h.bi h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.pay.pos h.pay.pole.1 av hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos ut uv hg ie hk hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 7 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 31 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.pay.pos ut uk ur hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 8 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.pay.pos h.pay.pole.1 av cm hk hs hL hX lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 12 ζ h.q.he.1 h.q.hi h.bi h.pay.pos ut uk ur cm hk hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases step53 r (921) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 k (563) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax1 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 17 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (358) with d0x0|d0x0
    ·rcases step53 r (716) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 18 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 20 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (341) with d1x0|d1x0
     ·rcases step53 r (682) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 21 ζ h.q.hc h.q.hX h.bi h.pay.pole.1 ut av high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d0x3 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 22 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 23 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x1 d3x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 24 ζ h.q.hc h.q.hX h.q.hi h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 25 ζ h.q.hc h.q.hX h.q.hi h.bi h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (853) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 26 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 27 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 27 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
theorem cLocalG256At1024x65_3:MixRules62 .psi 1024 ⟨1771003996,1779440297,-2115392752,370174275,1010799786,-1380967041,-276342096,0,15000000020,2115422762,25124449,217959104,-538048530,15000010000,51980458,0,9375383⟩ 40959376:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 3 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 4 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1 d1x2
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 9 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 10 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1 d2x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 11 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 12 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1 d2x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 17 ζ h.q.hc h.q.hL h.q.ha h.b0 h.cz re ut ue ezr erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 18 ζ h.q.hc h.q.hL h.q.ha h.b0 re ut ue ezr erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1 d1x2
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
      ·rcases step53 k (289) with d4x0|d4x0
       ·rcases step53 p (4059) with d5x0|d5x0
        ·rcases step53 r (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 19 ζ h.q.hc h.q.hL h.b0 h.cz h.limit re ut z0x0 z0x1 d0x0 d0x3 d1x0 d2x1 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 20 ζ h.q.hc h.q.hL h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d1x0 d2x1 d4x0 d5x0 d6x0
        ·rcases step53 k (288) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 21 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d0x3 d1x0 d2x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 ue z0x0 z0x1 d1x0 d2x1 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 ut ue z0x0 z0x1 d0x3 d1x0 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 23 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.limit h.pay.pole.1 ut ue rb ez z0x0 z0x1 d0x3 d1x0 d2x1 d2x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 24 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 25 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 rb z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr d2x1 d2x2
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 26 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit h.pay.pole.1 ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 27 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.limit h.pay.pole.1 ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1 d2x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 28 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 29 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1 d2x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 31 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 0 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 3 ζ h.q.hc h.q.hL h.q.ha h.b0 h.cz re ut ue ezr erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 4 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit h.pay.pole.1 ut ue rb ez z0x0 z0x1 d0x3 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 5 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr d2x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 6 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit h.pay.pole.1 ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 9 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 11 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 13 ζ h.q.hc h.q.hL h.q.ha h.b0 h.cz re ut ue ezr erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 14 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit h.pay.pole.1 ut ue rb ez z0x0 z0x1 d0x3 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 15 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr d2x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 16 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit h.pay.pole.1 ut ue ez erz z0x0 z0x1 d0x3 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr vw d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 9 ζ h.q.hL h.q.hi h.q.hv.2 h.q.hK h.b0 h.cz h.pay.pos h.pay.floor ut uv av cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 18 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 11 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 19 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 20 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 21 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 22 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 12 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 13 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 14 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 15 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 23 ζ h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 16 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm hg ie her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 17 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm hg ie her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 18 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm hg ie her hw z0x0 z0x1 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 19 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 20 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 20 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 21 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 22 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk25 22 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax1 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 5 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur ie hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 5 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur ie hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 5 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur ie hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 24 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ie hs rv g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 0 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 1 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hs rv lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 2 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 3 ζ h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur cm ie hs lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 7 ζ h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur cm ie hs rv g0x0 y2 y d1x0 d1x1 d2x0

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 1 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (921) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 2 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 d0x1 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (563) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 25 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x1 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d0x1 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 4 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d0x1 d2x0 d2x1 d2x5
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (358) with d1x0|d1x0
    ·rcases step53 r (716) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax2 d0x2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 3 h.q.he.2 hg high.eq wax0 d1x0 d3x1 d3x3
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
     ·rcases step53 r (682) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 9 ζ h.q.hc h.q.ha h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 10 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 12 ζ h.q.hc h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x2 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 13 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (853) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 14 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 18 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 22 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 24 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 25 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk26 26 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG256At1024x65_6:MixRules62 .psi 1024 ⟨1771624699,1779233286,-1671227201,370509347,1010303560,-1380805886,-274993212,0,30779057,10,25121519,167693982,-537704240,10000,51882821,0,9145429⟩ 41312016:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 9 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 10 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 28 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 29 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1 d1x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 30 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz re ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 31 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 re ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 6 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 7 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.b0 re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases step53 k (289) with d3x0|d3x0
      ·rcases step53 p (4059) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 r (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 8 ζ h.q.hc h.q.hL h.b0 h.cz h.limit re ut z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 9 ζ h.q.hc h.q.hL h.b0 h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 1 h.q.he.1 h.q.hv.2 z0x0 d1x3 d3x0 d4x0 d5x0 d5x1 vr
       ·rcases step53 k (288) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d2x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 6 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 16 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz re ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 20 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz ut ue ezr erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 7 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz av ezr erz z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 26 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 28 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 31 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 5 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm gr her z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk35 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 6 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos re ut uk ue hk g0x0 wax0 wax2 d2x2 d3x0 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 8 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax2 d2x2 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk g0x0 wax0 wax2 d2x2 d3x0 d5x0 d5x1
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 14 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d3x0 d3x5 d5x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 5 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 6 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 4 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs rv lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hs rv g0x0 y2 y d1x0 d1x1 d2x0

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (460) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk27 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x1 d1x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax2 d0x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.modT (by decide) (76) with d3x0|d3x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (340) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d5x0
        ·rcases step53 p (1319) with d6x0|d6x0
         ·rcases step53 a (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 0 h.q.hv.1 ie lm high.eq g0x0 wax0 d0x1 d3x0 d4x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d7x0 d8x0
           ·rcases step53 k (852) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 8 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 2 ζ h.q.hc h.q.he.2 h.b0 h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x2 d2x0 d3x0 d4x0 d6x0 d9x0
         ·rcases step53 w (1366) with d7x0|d7x0
          ·rcases step53 a (0) with d8x0|d8x0
           ·rcases step53 w (1365) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz hg high.eq wax0 wax1 wax2 d0x1 d1x2 d2x0 d3x0 d4x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 2 h.q.hv.1 ie lm high.eq g0x0 d5x0 d8x0 d9x0
           ·rcases step53 i (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 4 ζ h.q.hc h.q.he.2 h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x2 d2x0 d3x0 d4x0 d8x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 5 ζ h.q.hc h.b0 h.cz ie g0x0 wax0 wax1 wax2 d0x1 d1x2 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x2 d2x0 d4x0 d6x0 d7x0
       ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 7 ζ h.q.hc h.b0 h.cz h.pay.floor um ie lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x2 d2x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 k (853) with d6x0|d6x0
         ·rcases step53 p (1307) with d7x0|d7x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 9 h.q.he.1 h.q.ha h.pay.floor high.eq high.w5 g0x0 wax0 d7x0 d8x0
           ·rcases step53 k (852) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 8 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 8 ζ h.q.hc h.q.he.2 h.b0 h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d1x2 d2x0 d3x0 d4x0 d5x0 d8x0 d9x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 3 h.q.he.1 lm high.eq g0x0 wax0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 9 ζ h.q.hc h.q.he.2 h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x2 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.floor hg high.eq wax0 wax1 wax2 d1x2 d2x0 d3x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d5x2 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 wax2 d1x2 d2x0 d3x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d2x4
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (853) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 12 ζ h.q.hc h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 13 ζ h.q.hc h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 k (853) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 17 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 17 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 26 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 27 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 28 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 29 ζ h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 30 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk28 31 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz ut uv high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 0 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 0 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·rcases splitGap53 h.q.hp (by decide) (1023) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d2x0 d3x0 d5x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 2 ζ h.q.hi h.b0 h.so h.cz h.pay.pos high.eq g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
        ·rcases step53 r (2048) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 12 ζ h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 3 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 w (4096) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 4 ζ h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d2x0 d3x0 d5x2 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk10 0 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d1x0 d4x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 4 h.q.hv.1 ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 4 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 5 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d3x0 d4x1 d4x2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d4x1 d5x0
        ·rcases step53 k (2048) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 10 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d4x1 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 13 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d2x0 d3x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 6 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d3x0 d4x1 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (1024) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d3x2 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 14 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d3x1 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (1024) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 5 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 7 ζ h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d2x1 d2x5 d3x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 8 ζ h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 9 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG256At1024x65_7:MixRules62 .aux 1024 ⟨1776834566,1777495741,-2758876506,555809358,823650895,-1379453233,-81183782,0,232966481,10,25096925,167529811,-735571952,132540264,51578149,45684619,6765315⟩ 22088377:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 15 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 16 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ezr erz z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.b0 h.pay.floor ezr erz z0x0 z0x1 d0x1 d1x1 d1x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz un av ez ezr erz hz.hw z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 un av ez ezr erz hz.hw z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.pay.pole.1 z0x0 z0x1 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.b0 h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit re ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit re ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1 d3x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ut uv av ez erz z0x0 z0x1 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.pay.pole.1 ut uv av ez erz z0x0 z0x1 d1x2 d1x3 d2x1 d2x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases step53 k (289) with d4x0|d4x0
       ·rcases step53 p (4059) with d5x0|d5x0
        ·rcases step53 r (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 26 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit re ut z0x0 z0x1 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 27 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0 d6x0
        ·rcases step53 k (288) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.limit re ut ue z0x0 z0x1 d1x0 d1x3 d2x0 d3x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 ue z0x0 z0x1 d2x0 d3x1 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz re ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit re ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 31 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit re ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit re ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1 d3x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 6 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz un av ez ezr erz hz.hw z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit re ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ut uv av ez erz z0x0 z0x1 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit re ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit re ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 7 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.limit re ut ez z0x0 z0x1 d0x0 d1x0 d1x1 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit re ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ut uv av ez erz z0x0 z0x1 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit re ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 26 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit re ut erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 28 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw d3x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 7 h.q.hv.1 ez kwz z0x0 d2x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (256) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 19 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ay z0x1 d0x0 d0x1 d0x2 d1x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 20 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kwz z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d4x0
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 1 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz uk ez z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 23 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d1x3 d1x5 ve d2x0
     ·rcases splitGap53 h.q.hp (by decide) (128) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk6 0 z0x0 d1x0 ve d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d1x5 d2x0 d3x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 26 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv uk cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 4 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 8 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x2 d0x1 d1x2 d2x0
     ·rcases step53 r (1025) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 k (512) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 9 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x2 d0x1 d1x2 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 her z0x2 d0x0 d0x1 d1x2 d4x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk5 0 hg hw d2x0 d3x0 d6x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 7 gr d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 8 gr d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 9 gr d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk6 1 hg d0x0 d2x0 d3x0 d4x1 d4x3
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (512) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 10 h.q.he.2 d3x0 d5x0
        ·rcases step53 k (514) with d6x0|d6x0
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um ut ef z0x0 z0x2 d0x1 d1x2 d4x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 8 h.q.hi ie z0x0 d5x0 d6x0 d7x0 d7x3
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uv z0x2 d0x0 d0x1 d1x2 d4x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 13 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 14 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 15 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 18 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 19 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 20 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk36 20 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hs g0x0 wax1 wax2 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos un ut av hg hs rv lmu2 xmu2 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos un ut av hg hs rv lmu2 xmu2 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk40 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos un ut av hg hs rv lmu xmu wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 13 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uk ue hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 15 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d7x1
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d3x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d6x0
         ·rcases step53 k (2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 9 h.q.hi ie hk d3x0 d3x3 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0 d7x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk42 0 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk42 1 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv av cm hk lmu2 xmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk42 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv av cm hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 0 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk42 3 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hk rv lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 1 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 3 ζ h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uk ue hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 4 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d5x0 d5x1 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 5 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 6 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d7x1
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d4x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d6x0
         ·rcases step53 k (2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 9 h.q.hi ie hk d4x0 d4x3 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 8 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x5 d5x0 d5x1 d6x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases step53 r (1023) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (511) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 11 h.q.he.2 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 6 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 12 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d3x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk6 2 hg hw high.eq wax0 d1x1 d1x3
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (358) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 3 h.q.he.2 hg high.eq wax0 d1x0 d2x1 d2x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d2x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.modT (by decide) (76) with d3x0|d3x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (340) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d5x0
        ·rcases step53 p (1319) with d6x0|d6x0
         ·rcases step53 a (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 0 h.q.hv.1 ie lm high.eq g0x0 wax0 d0x1 d3x0 d4x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d7x0 d8x0
           ·rcases step53 k (852) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 8 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 9 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x2 d2x0 d3x0 d4x0 d6x0 d9x0
         ·rcases step53 w (1366) with d7x0|d7x0
          ·rcases step53 a (0) with d8x0|d8x0
           ·rcases step53 r (682) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 10 h.q.hv.1 h.q.ha hg ie lm d5x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d0x1 d1x2 d2x0 d3x0 d4x0 d8x0 d9x0
           ·rcases step53 i (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 11 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x2 d2x0 d3x0 d4x0 d8x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 12 ζ h.q.hc h.q.hX h.b0 h.cz ie g0x0 wax0 wax1 wax2 d0x1 d1x2 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk37 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x2 d2x0 d4x0 d6x0 d7x0
       ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 0 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.floor um ie lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x2 d2x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 k (853) with d6x0|d6x0
         ·rcases step53 p (1307) with d7x0|d7x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 9 h.q.he.1 h.q.ha h.pay.floor high.eq high.w5 g0x0 wax0 d7x0 d8x0
           ·rcases step53 k (852) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 8 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 1 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d1x2 d2x0 d3x0 d4x0 d5x0 d8x0 d9x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 3 h.q.he.1 lm high.eq g0x0 wax0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 2 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x2 d2x0 d3x0 d4x0 d5x0 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.floor g0x0 wax0 wax1 wax2 d1x2 d2x0 d3x0 d4x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d5x2 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 wax1 wax2 d1x2 d2x0 d3x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d2x4
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (340) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0
      ·rcases step53 k (853) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 5 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 6 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 7 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 8 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d2x1 d2x5 d3x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 k (853) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 10 ζ h.q.hc h.q.hX h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 11 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut av high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut av high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 23 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 24 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG256At1024x65_8:MixRules62 .skip 1024 ⟨1788226195,1773696515,-1665989212,342762827,1033739784,-1376495590,-429171883,0,127783123,10,25043150,168217142,-387552968,10000,0,54315033,24957319⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 8 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 16 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz av ezr erz z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.oddLimit un ay ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 19 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ue ezr erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (5019) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 20 ζ h.q.hc h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 22 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 23 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d3x0 d3x1 d3x5 ve vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 24 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 26 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 27 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um rb ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 28 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 28 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 29 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 30 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 29 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 30 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 19 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 31 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg hk hs hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 20 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg hk hs wax0 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 21 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg hk hs wax0 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 31 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue hk g0x0 wax1 wax2 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 0 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk g0x0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 1 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pos uk hk g0x0 wax1 wax2 d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos re ut ue hk g0x0 wax1 wax2 d0x0 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 22 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 re av cm hk hs xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 2 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ue cm hk hs rv xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la hw high.eq wax0 wax2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (460) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv g0x0 wax0 wax1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d0x1 d0x2
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (819) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax2 wax3 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 wax3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 T (760) with d4x0|d4x0
         ·rcases step53 p (3351) with d5x0|d5x0
          ·rcases step53 a (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 1 h.q.hv.1 un ie lm high.eq g0x0 wax0 d0x1 d2x0 d4x0 d5x0 d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d6x0 d7x0
            ·rcases step53 k (1108) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 13 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 10 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz un high.eq high.w5 g0x0 eq7 y7 d0x1 d1x0 d4x0 d5x0 d8x0
          ·rcases step53 w (1366) with d6x0|d6x0
           ·rcases step53 k (1108) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 14 h.q.hv.1 ie lm high.eq g0x0 wax0 d2x0 d6x0 d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 p (3406) with d10x0|d10x0
               ·rcases step53 k (1109) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 8 h.q.he.1 lm high.eq g0x0 wax0 d9x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk10 1 h.q.he.1 un high.eq g0x0 eq7 d0x1 d4x0 d6x0 d10x0 d11x0
               ·rcases step53 k (1109) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 8 h.q.he.1 lm high.eq g0x0 wax0 d9x0 d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 12 ζ h.q.hc h.q.hX h.q.he.2 h.cz high.eq g0x0 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 13 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz high.eq g0x0 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0
           ·rcases splitGap53 h.q.hp (by decide) (341) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 9 h.q.he.2 h.q.hv.1 h.q.hv.2 lm high.eq g0x0 d6x0 d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 14 ζ h.q.hc h.q.hX h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d3x0 d5x0 d7x0
         ·rcases step53 k (1108) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 13 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d5x0
          ·rcases step53 p (3355) with d6x0|d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 15 h.q.he.1 h.pay.floor high.eq high.w5 g0x0 wax0 d5x0 d6x0 d8x0
             ·rcases splitGap53 h.modT (by decide) (190) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 12 d3x0 d4x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 15 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor high.eq g0x0 eq7 y7 d1x0 d2x0 d3x0 d5x0 d7x0 d8x0 d9x0
            ·rcases splitGap53 h.modT (by decide) (190) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 12 d3x0 d4x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 16 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.floor high.eq g0x0 eq7 y7 d1x0 d2x0 d3x0 d5x0 d7x0 d8x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 i (0) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (190) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 12 d3x0 d4x0 d9x0
              ·rcases step53 k (1109) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 8 h.q.he.1 lm high.eq g0x0 wax0 d8x0 d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz h.pay.floor hg high.eq eq7 y7 d1x0 d3x0 d7x0 d9x0 d10x0
             ·rcases splitGap53 h.modT (by decide) (190) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 12 d3x0 d4x0 d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 5 ζ h.q.hc h.q.hX h.q.he.2 h.cz g0x0 eq7 y7 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0 d8x0 d9x0
            ·rcases splitGap53 h.modT (by decide) (190) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 12 d3x0 d4x0 d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 6 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz g0x0 eq7 y7 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0 d8x0
        ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x2 d4x0
         ·rcases step53 T (760) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (189) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 18 ζ h.q.hc h.q.hX h.bi h.cz um ie lm high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d4x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 13 d3x0 d5x0 d6x0
          ·rcases splitGap53 h.modT (by decide) (189) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 14 um d5x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor um high.eq high.w5 g0x0 wax0 y7 d1x0 d4x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x4
     ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 k (1109) with d3x0|d3x0
        ·rcases step53 a (0) with d4x0|d4x0
         ·rcases step53 r (682) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk6 3 h.q.ha hg high.eq d0x1 d1x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk6 4 high.eq g0x0 wax0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 20 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 eq7 y7 d0x0 d0x3 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 y7 d0x3 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (1109) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 16 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 eq7 y7 d0x0 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 24 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 24 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 26 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut uv high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 28 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 29 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 30 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 31 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 0 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 1 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (1023) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 d1x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 2 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos lm high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d5x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 3 ζ h.q.hi h.bi h.cz h.pay.pos lm high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
        ·rcases step53 r (2048) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 7 ζ h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 4 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d3x0 d4x0 d6x0
        ·rcases step53 w (4096) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 5 ζ h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d5x2 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk10 0 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d2x0 d4x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 4 h.q.hv.1 ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 4 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d3x0 d4x1 d4x2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d4x1 d5x0
        ·rcases step53 k (2048) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 10 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d4x1 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 8 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x2 d1x0 d2x0 d3x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 7 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d3x0 d4x1 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (1024) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 5 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 8 ζ h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y d0x0 d0x2 d1x0 d3x0 d3x1 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1024) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 lm g0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 g0x1 y d0x0 d0x2 d1x0 d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 9 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 10 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos un ut av cm lm la high.eq high.w2 g0x1 y
theorem cLocalG256At1024x65_9:MixRules62 .psi 1024 ⟨1771487005,1855349239,-1743283100,380208232,1059895330,-1440087563,-280925635,0,32641154,2219054258,26199718,39216022,-568946921,564,56066134,0,8522229⟩ 44664720:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 10 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 11 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 11 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor ur ue ezr erz az z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.pay.floor ur ue ezr erz az z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 21 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 22 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 24 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 25 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 26 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 27 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk4 0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 24 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 29 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 26 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 6 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor ur ue ezr erz az z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 7 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ur ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.cz av ur ezr erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 12 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 13 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 16 ζ h.q.hL h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 17 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 23 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 24 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 18 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 19 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 20 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 21 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 25 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 26 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 27 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 28 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 22 ζ h.q.hi h.b0 h.cz h.pay.pos um ut cm hg ie ef gr her z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 29 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 30 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 31 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk38 25 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 1 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 1 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 2 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 3 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 3 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 2 ζ h.q.hc h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs wax1 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 3 ζ h.q.hc h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 4 ζ h.q.hc h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk ie hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 4 ζ h.q.hc h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk ie hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 4 ζ h.q.hc h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un av uk ie hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 23 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ie hs g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 10 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 11 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 12 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hk lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 5 ζ h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk41 13 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm ie hs lmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 6 ζ h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 uk ur cm ie hs rv g0x0 y2 y d0x0 d1x0 d2x0

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 5 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 w (1126) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 d0x1 d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d2x1 d2x2
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (358) with d1x0|d1x0
    ·rcases step53 r (716) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 9 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax2 d0x2 d1x0 d2x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d1x0 d2x0
     ·rcases step53 r (718) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk10 2 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 wax0 wax2 d0x2 d2x0 d2x1 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (343) with d4x0|d4x0
       ·rcases step53 r (682) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 11 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases splitGap53 h.modT (by decide) (342) with d8x0|d8x0
           ·rcases step53 p (1346) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 10 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d9x0
            ·rcases step53 k (853) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 11 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d9x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 12 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz g0x0 wax1 wax2 d1x1 d2x0 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d10x0
           ·rcases step53 k (853) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 13 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 14 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz g0x0 wax1 wax2 d1x1 d2x0 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 12 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d6x4
       ·rcases step53 r (682) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 11 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 k (853) with d8x0|d8x0
           ·rcases step53 p (1307) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 17 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d5x0 d9x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 15 ζ h.q.hc h.b0 h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d5x0 d6x0 d7x0 d10x0
            ·rcases step53 T (1376) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 16 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d10x0
             ·rcases step53 i (0) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 10 lm high.eq g0x0 wax0 d3x0 d5x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 17 ζ h.q.hc h.b0 h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d2x2 d5x0 d6x0 d7x0 d9x0 d10x0 d11x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 0 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz h.pay.floor g0x0 wax1 wax2 d2x0 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 12 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 15 un d4x0 d6x4
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 p (1328) with d5x0|d5x0
        ·rcases step53 T (1364) with d6x0|d6x0
         ·rcases step53 k (853) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 2 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 1 ζ h.q.hc h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0
         ·rcases step53 k (853) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 2 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 3 ζ h.q.hc h.q.he.2 h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
        ·rcases step53 k (853) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 4 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk39 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ay high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d7x0 d8x0
           ·rcases step53 T (1371) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d6x0 d7x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d4x0 d6x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d7x4
       ·rcases step53 k (853) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk10 3 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d5x0 d6x0
         ·rcases step53 r (684) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 11 h.q.hv.1 ya hg ie lm d3x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 7 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d5x0 d7x0
        ·rcases step53 r (684) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk6 5 hg high.eq wax0 d4x2 d5x0 d6x0
         ·rcases splitGap53 h.q.hp (by decide) (342) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 8 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d7x0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
     ·rcases step53 r (682) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 10 ζ h.q.hc h.q.ha h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk8 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 12 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 13 ζ h.q.hc h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x2 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 14 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (853) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk9 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 15 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 16 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 16 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 17 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq g0x0 wax0 y7 d1x1 d2x1 d3x0
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 20 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 24 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 26 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 27 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 28 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 29 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 30 ζ h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 31 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 31 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 1 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 2 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
