import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 241557883 (.sub (.v 0) (.v 1))) (.mul 205289274 (.v 1))) (.mul (-194064375) (.v 2))) (.mul 71949313 (.v 3))) (.mul 87872400 (.sub (.v 4) (.v 5)))) (.mul (-159235043) (.v 6))) (.mul (-93891594) (.sub (.v 7) (.v 5)))) (.mul 2863254 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 27916957 (.v 11))) (.mul 2484809 (.v 12))) (.mul 10475733 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr9:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr14:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr16:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr17:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr18:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr19:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr21:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr22:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr23:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def fr24:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr25:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr27:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr28:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def fr29:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr30:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr32:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 4)
private noncomputable def fr33:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr34:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr35:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def fr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 12))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr39:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def fr40:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def fr41:FQ.R:=.le (.v 13) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr43:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def fr44:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 241557883 (.sub (.v 0) (.v 1))) (.mul 205289274 (.v 1))) (.mul (-194064375) (.v 2))) (.mul 71949313 (.v 3))) (.mul 87872400 (.sub (.v 4) (.v 5)))) (.mul (-159235043) (.v 6))) (.mul (-93891594) (.sub (.v 7) (.v 5)))) (.mul 2863254 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 27916957 (.v 11))) (.mul 50 (.v 6))) (.mul 2484809 (.v 12))) (.mul 10475733 (.v 10))) (.mul 215970 (.v 14))) (.k 0)
private noncomputable def fr45:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr46:FQ.R:=.le (.v 13) (.v 14)
private noncomputable def fr47:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr48:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) (-1))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr50:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr51:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr52:FQ.R:=.le (.mulr (.v 13) 0) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr53:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr54:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr55:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr56:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr57:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr58:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr59:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def fr60:FQ.R:=.le (.sub (.add (.v 0) (.v 2)) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr61:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr62:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) 0)
private noncomputable def fr63:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr64:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr65:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr66:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr67:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr68:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr69:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr70:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr71:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr72:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr73:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr74:FQ.R:=.le (.mulr (.v 13) 1) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr75:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr76:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 8)) (.v 4))
private noncomputable def fr77:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) 2)
private noncomputable def fr78:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr79:FQ.R:=.le (.mulr (.v 13) 3) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr80:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 12)
private noncomputable def fr81:FQ.R:=.le (.v 4) (.k 86)
private noncomputable def fr82:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 21))
private noncomputable def fr83:FQ.R:=.eq (.v 14) (.v 13)
private noncomputable def fr84:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr85:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr86:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 4)
private noncomputable def fr87:FQ.R:=.le (.v 13) (.mul 16 (.k 8))
private noncomputable def fr88:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 13)
private noncomputable def fr89:FQ.R:=.le (.v 10) (.k 39)
private noncomputable def fr90:FQ.R:=.le (.add (.k 39) (.k 1)) (.v 10)
private noncomputable def fr91:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr93:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr94:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fr95:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr96:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr97:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr98:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr99:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr100:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fr101:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr102:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fr103:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr104:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr105:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr106:FQ.R:=.le (.mulr (.v 8) 3) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr107:FQ.R:=.eq (.v 9) (.v 8)
private noncomputable def fr108:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 7))
private noncomputable def fr109:FQ.R:=.le (.v 7) (.k 374)
private noncomputable def fr110:FQ.R:=.le (.sub (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9))) (.v 4)) (.mul 2 (.k 2))
private noncomputable def fr111:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 9)) (.v 6)) (.v 3))
private noncomputable def fr112:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr113:FQ.R:=.le (.v 7) (.k 348)
private noncomputable def fr114:FQ.R:=.le (.v 2) (.k 107)
private noncomputable def fr115:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr116:FQ.R:=.le (.add (.k 107) (.k 1)) (.v 3)
private noncomputable def fr117:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 30))
private noncomputable def fr118:FQ.R:=.le (.mulr (.v 5) 3) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def fr119:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 20))
private noncomputable def fr120:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 30))
private noncomputable def fr121:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 5)
private noncomputable def fr122:FQ.R:=.le (.mul 4 (.add (.k 30) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr123:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 6))
private noncomputable def fr124:FQ.R:=.le (.add (.sub (.sub (.v 5) (.v 3)) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 17))
private noncomputable def fr125:FQ.R:=.le (.v 7) (.k 270)
private noncomputable def fr126:FQ.R:=.le (.v 6) (.k 17)
private noncomputable def fr127:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr128:FQ.R:=.le (.mul 5 (.v 3)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr129:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 4)
private noncomputable def fr130:FQ.R:=.le (.sub (.sub (.mul 3 (.v 1)) (.mul 2 (.v 5))) (.v 2)) (.mul 2 (.k 14))
private noncomputable def fr131:FQ.R:=.le (.v 7) (.k 244)
private noncomputable def fr132:FQ.R:=.le (.sub (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9))) (.v 4)) (.mul 2 (.k 17))
private noncomputable def fr133:FQ.R:=.le (.v 7) (.k 218)
private noncomputable def fr134:FQ.R:=.le (.v 2) (.k 109)
private noncomputable def fr135:FQ.R:=.le (.add (.k 109) (.k 1)) (.v 3)
private noncomputable def fr136:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 35))
private noncomputable def fr137:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 15))
private noncomputable def fr138:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 35))
private noncomputable def fr139:FQ.R:=.le (.mul 4 (.add (.k 35) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr140:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 15))
private noncomputable def fr141:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 12))
private noncomputable def fr142:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr143:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr144:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 15))
private noncomputable def fr145:FQ.R:=.le (.add (.k 218) (.k 1)) (.v 12)
private noncomputable def fr146:FQ.R:=.le (.mul 2 (.add (.k 17) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6))
private noncomputable def fr147:FQ.R:=.le (.mul 4 (.add (.k 15) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr148:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 16))
private noncomputable def fr149:FQ.R:=.le (.add (.k 244) (.k 1)) (.v 12)
private noncomputable def fr150:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6))
private noncomputable def fr151:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr152:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 17))
private noncomputable def fr153:FQ.R:=.le (.add (.k 270) (.k 1)) (.v 12)
private noncomputable def fr154:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr155:FQ.R:=.le (.mul 4 (.add (.k 17) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr156:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 20))
private noncomputable def fr157:FQ.R:=.le (.add (.k 348) (.k 1)) (.v 12)
private noncomputable def fr158:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6))
private noncomputable def fr159:FQ.R:=.le (.mul 4 (.add (.k 20) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr160:FQ.R:=.le (.add (.k 374) (.k 1)) (.v 12)
private noncomputable def fr161:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr162:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr163:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr164:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr165:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 12)
private noncomputable def fr166:FQ.R:=.eq (.v 14) (.mul 2 (.v 13))
private noncomputable def fr167:FQ.R:=.eq (.v 11) (.v 14)
private noncomputable def fr168:FQ.R:=.le (.sub (.v 14) (.v 13)) (.v 11)
private noncomputable def fr169:FQ.R:=.eq (.v 14) (.mul 3 (.v 13))
private noncomputable def fr170:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) 7)
private noncomputable def fr171:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr172:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr173:FQ.R:=.le (.mulr (.v 13) 8) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr174:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr175:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr176:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 64))
private noncomputable def fr177:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr178:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr179:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr180:FQ.R:=.eq (.v 7) (.mul 3 (.v 6))
private noncomputable def fr181:FQ.R:=.le (.mul 4 (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def fr182:FQ.R:=.le (.v 6) (.mul 16 (.k 8))
private noncomputable def fr183:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 72))
private noncomputable def fr184:FQ.R:=.le (.mul 4 (.add (.k 72) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def fr185:FQ.R:=.le (.v 6) (.mul 16 (.k 9))
private noncomputable def fr186:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 13)
private noncomputable def fr187:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 80))
private noncomputable def fr188:FQ.R:=.le (.mul 4 (.add (.k 80) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def fr189:FQ.R:=.le (.v 6) (.mul 16 (.k 10))
private noncomputable def fr190:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 13)
private noncomputable def fr191:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 88))
private noncomputable def fr192:FQ.R:=.le (.mul 4 (.add (.k 88) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def fr193:FQ.R:=.le (.v 6) (.mul 16 (.k 11))
private noncomputable def fr194:FQ.R:=.le (.mul 16 (.add (.k 11) (.k 1))) (.v 13)
private noncomputable def fr195:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6))
private noncomputable def fr196:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr197:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr198:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 3) (.v 0))) (.v 2))
private noncomputable def fr199:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr200:FQ.R:=.le (.sub (.sub (.mul 3 (.v 1)) (.mul 2 (.v 4))) (.v 2)) (.mul 2 (.k 1))
private noncomputable def fr201:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 13) 8)
private noncomputable def fr202:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr203:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6))
private noncomputable def fr204:FQ.R:=.le (.mulr (.v 13) 9) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr205:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fr206:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr207:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr208:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr209:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr210:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr211:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr212:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr213:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 230511792 (.sub (.v 0) (.v 1))) (.mul 188706389 (.v 1))) (.mul (-177941918) (.v 2))) (.mul 64166961 (.v 3))) (.mul 82564929 (.sub (.v 4) (.v 5)))) (.mul (-144308410) (.v 6))) (.mul (-87126521) (.sub (.v 7) (.v 5)))) (.mul 1675251 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 27521773 (.v 11))) (.mul 2422166 (.v 12))) (.mul 13274445 (.v 10))) (.k 0)
private noncomputable def fr214:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr215:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 230511792 (.sub (.v 0) (.v 1))) (.mul 188706389 (.v 1))) (.mul (-177941918) (.v 2))) (.mul 64166961 (.v 3))) (.mul 82564929 (.sub (.v 4) (.v 5)))) (.mul (-144308410) (.v 6))) (.mul (-87126521) (.sub (.v 7) (.v 5)))) (.mul 1675251 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 27521773 (.v 11))) (.mul 220435434 (.v 6))) (.mul 2422166 (.v 12))) (.mul 13274445 (.v 10))) (.mul 36 (.v 14))) (.k 0)
private noncomputable def fr216:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr217:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 27))
private noncomputable def fr218:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr219:FQ.R:=.le (.v 4) (.k 97)
private noncomputable def fr220:FQ.R:=.le (.add (.k 97) (.k 1)) (.v 4)
private noncomputable def fr221:FQ.R:=.le (.v 13) (.mul 16 (.k 9))
private noncomputable def fr222:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 28))
private noncomputable def fr223:FQ.R:=.le (.mul 4 (.add (.k 28) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr224:FQ.R:=.le (.v 10) (.k 43)
private noncomputable def fr225:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 10)
private noncomputable def fr226:FQ.R:=.le (.sub (.sub (.v 4) (.v 14)) (.v 6)) (.mul 2 (.neg (.k 22)))
private noncomputable def fr227:FQ.R:=.le (.v 12) (.k 454)
private noncomputable def fr228:FQ.R:=.le (.add (.k 454) (.k 1)) (.v 12)
private noncomputable def fr229:FQ.R:=.le (.mul 2 (.add (.neg (.k 22)) (.k 1))) (.sub (.sub (.v 4) (.v 14)) (.v 6))
private noncomputable def fr230:FQ.R:=.eq (.v 3) (.v 2)
private noncomputable def fr231:FQ.R:=.le (.mul 2 (.add (.k 29) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 3))) (.v 1))
private noncomputable def fr232:FQ.R:=.le (.v 2) (.mul 16 (.k 8))
private noncomputable def fr233:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 12)))
private noncomputable def fr234:FQ.R:=.le (.mul 2 (.add (.neg (.k 12)) (.k 1))) (.sub (.sub (.v 4) (.v 14)) (.v 6))
private noncomputable def fr235:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 41))
private noncomputable def fr236:FQ.R:=.le (.mul 4 (.add (.k 41) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr237:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6)) (.mul 2 (.k 33))
private noncomputable def fr238:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr239:FQ.R:=.eq (.v 5) (.v 4)
private noncomputable def fr240:FQ.R:=.le (.sub (.sub (.v 0) (.v 5)) (.v 1)) (.mul 2 (.neg (.k 14)))
private noncomputable def fr241:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 3)) (.mul 3 (.v 1))) (.mul 2 (.neg (.k 35)))
private noncomputable def fr242:FQ.R:=.le (.v 4) (.mul 16 (.k 9))
private noncomputable def fr243:FQ.R:=.le (.mul 2 (.add (.k 33) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 3))) (.v 1))
private noncomputable def fr244:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 14)))
private noncomputable def fr245:FQ.R:=.le (.v 2) (.mul 16 (.k 9))
private noncomputable def fr246:FQ.R:=.le (.mul 2 (.add (.neg (.k 35)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6)))
private noncomputable def fr247:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 34)))
private noncomputable def fr248:FQ.R:=.le (.mul 2 (.add (.neg (.k 14)) (.k 1))) (.sub (.sub (.v 4) (.v 14)) (.v 6))
private noncomputable def fr249:FQ.R:=.le (.mul 2 (.add (.neg (.k 34)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 8)) (.mul 3 (.v 6)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr66,fr95],[1,1]⟩,⟨[fr95,fr66],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr196,fr95,fr197],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr57,fr58,fr59,fr60],[2,1,3,2]⟩,⟨[fr21,fr105,fr161,fr70],[3,1,1,2]⟩,⟨[fr2,fr161,fr105,fr47],[2,1,1,3]⟩,⟨[fr21,fr161,fr105,fr70],[3,1,1,2]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr162,fr4,fr47,fr163,fr164],[3,2,1,1,2]⟩,⟨[fr162,fr4,fr163,fr47,fr164],[3,2,1,1,2]⟩,⟨[fr57,fr230,fr231,fr232,fr233],[2,1,1,1,3]⟩,⟨[fr57,fr230,fr243,fr244,fr245],[2,1,1,3,1]⟩]
private theorem frk3:FQ.allOk 4 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr21,fr22,fr23,fr24,fr25],[1,1,2,1,1]⟩,⟨[fr3,fr26,fr63,fr64,fr65,fr66],[4,1,1,1,2,3]⟩,⟨[fr21,fr198,fr199,fr200,fr66],[1,1,3,2,3]⟩]
private theorem frk4:FQ.allOk 5 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr3,fr118,fr119,fr120,fr121],[8,1,2,2,3]⟩,⟨[fr21,fr127,fr128,fr66,fr129,fr130],[1,(-5),1,5,5,3]⟩,⟨[fr3,fr118,fr137,fr138,fr121],[8,1,2,2,3]⟩,⟨[fr162,fr2,fr207,fr208,fr209,fr210],[2,1,1,(-3),1,1]⟩,⟨[fr211,fr207,fr208,fr209,fr212],[1,1,(-5),1,1]⟩,⟨[fr238,fr239,fr240,fr241,fr242],[(-1),1,3,1,1]⟩,⟨[fr162,fr2,fr207,fr210,fr208,fr209],[2,1,1,1,(-3),1]⟩]
private theorem frk5:FQ.allOk 6 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr162,fr26,fr177,fr7,fr178,fr179,fr180,fr181,fr182],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr162,fr26,fr177,fr7,fr178,fr179,fr180,fr184,fr185],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr162,fr26,fr177,fr7,fr178,fr179,fr180,fr188,fr189],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr162,fr26,fr177,fr7,fr178,fr179,fr180,fr192,fr193],[5,3,3,3,1,3,2,3,6]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr101,fr102,fr103,fr104,fr105,fr106,fr107,fr108,fr66,fr109,fr110],[66,20,10,36,60,60,160,3,216,6,28]⟩,⟨[fr102,fr111,fr104,fr105,fr106,fr107,fr112,fr108,fr66,fr113,fr114],[345,(-30),120,100,255,420,40,3,526,6,390]⟩,⟨[fr102,fr111,fr104,fr105,fr106,fr107,fr108,fr66,fr124,fr125,fr126],[100,40,60,140,140,320,7,314,80,14,190]⟩,⟨[fr101,fr102,fr111,fr104,fr105,fr106,fr107,fr108,fr66,fr131,fr132],[62,20,(-30),42,60,60,160,3,216,6,26]⟩,⟨[fr102,fr111,fr104,fr105,fr106,fr107,fr112,fr108,fr66,fr133,fr134],[345,(-30),120,100,255,420,40,3,526,6,390]⟩]
private theorem frk7:FQ.allOk 10 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[2,55833914,79483404,251158102,71950548,586670,4969618,585372,649,5725859,318470086,5725859,(-142725286),32404482]⟩,⟨[fr0,fr1,fr2,fr14,fr4,fr5,fr6,fr15,fr7,fr8,fr16,fr17,fr18],[10,279169570,734739883,9745176,22429877,340256213,24848090,162022410,582545758,28632540,289809449,579169375,1302540981]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr15,fr7,fr9,fr10,fr12,fr19,fr20],[1,27916957,42604307,131305559,35975923,292686,2484809,16202241,292686,2863254,162099595,(-74227195),2863254,2864552]⟩,⟨[fr0,fr1,fr2,fr26,fr5,fr6,fr15,fr7,fr9,fr11,fr12,fr27,fr28,fr29],[4,111667828,244603433,48989939,194064375,9939236,64808964,1170744,11453016,69717487,795536141,58264471,444046541,636940172]⟩,⟨[fr0,fr1,fr2,fr4,fr5,fr6,fr15,fr7,fr9,fr30,fr11,fr12,fr31,fr32],[1,27916957,207390743,27561276,8707333,2484809,16202241,292686,69859454,159235043,69859454,(-54534647),66996200,142407047]⟩,⟨[fr0,fr1,fr33,fr2,fr3,fr26,fr5,fr6,fr15,fr7,fr34,fr12,fr27,fr35],[1,27916957,159235043,46160311,66465721,28863915,65132524,2484809,16202241,292686,29556665,87872400,29556665,32419919]⟩,⟨[fr0,fr1,fr33,fr2,fr3,fr4,fr5,fr6,fr15,fr7,fr10,fr12,fr35],[1,27916957,11451718,45467561,125579051,30249415,6019194,2484809,16202241,292686,147783325,(-59910925),2863254]⟩,⟨[fr0,fr1,fr3,fr4,fr6,fr15,fr7,fr9,fr10,fr11,fr12,fr27,fr36,fr31],[67,1870436119,7946565667,2429996803,88758809,1085550147,19609962,590259969,10474439396,823875344,(-3032520716),3342551135,38861697,398421951]⟩,⟨[fr0,fr1,fr33,fr2,fr3,fr4,fr5,fr6,fr15,fr7,fr34,fr10,fr27,fr35],[1,27916957,71362643,57449746,101614681,6285045,29983564,2484809,16202241,292686,11982185,87872400,11982185,14845439]⟩,⟨[fr0,fr1,fr33,fr3,fr4,fr5,fr15,fr7,fr9,fr30,fr10,fr12,fr27,fr37],[2,55833914,12389667,356308752,22255666,50281552,32404482,585372,5726508,44001454,249654920,25482240,168210122,2484809]⟩,⟨[fr213,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[1,27521773,38624647,115521862,40593663,1211740,2422166,1211090,325,1674926,144308410,1674926,(-61743481),16624947]⟩,⟨[fr213,fr1,fr2,fr49,fr14,fr4,fr6,fr15,fr7,fr8,fr10,fr214,fr18],[6,165130638,224477442,34952971,62322523,250832418,14532996,99749682,7266540,10051506,398114080,135711674,467736380]⟩,⟨[fr213,fr1,fr2,fr3,fr4,fr5,fr6,fr15,fr7,fr9,fr10,fr12,fr19,fr20],[1,27521773,40299248,118872364,40594313,1211090,2422166,16624947,1211090,1675251,145984961,(-63420032),1675251,1676551]⟩,⟨[fr213,fr1,fr2,fr26,fr5,fr6,fr15,fr7,fr9,fr11,fr12,fr27,fr28,fr29],[2,55043546,129463537,5360153,88970959,4844332,33249894,2422180,3350502,32323585,367197899,28973083,202068041,288616820]⟩,⟨[fr213,fr1,fr2,fr4,fr5,fr6,fr15,fr7,fr9,fr30,fr11,fr12,fr31,fr32],[2,55043546,380259388,66794052,16816754,4844332,33249894,2422180,126068351,288616820,126068351,(-94700414),122717849,259830272]⟩,⟨[fr213,fr1,fr33,fr2,fr3,fr26,fr5,fr6,fr15,fr7,fr34,fr12,fr27,fr35],[5,137608865,721542050,258482844,302391898,88998357,298025372,12110830,83124735,6055450,137608706,412824645,137608706,145984961]⟩,⟨[fr213,fr1,fr33,fr2,fr3,fr4,fr5,fr6,fr15,fr7,fr10,fr12,fr35],[1,27521773,6699704,41974499,115521862,37243811,4561592,2422166,16624947,1211090,137608706,(-55043777),1675251]⟩,⟨[fr213,fr1,fr3,fr4,fr6,fr15,fr7,fr9,fr10,fr11,fr12,fr27,fr36,fr31],[67,1843958791,7065324164,2800962001,92306268,1113871449,81143030,502707602,9493716335,840027897,(-2562289012),3136474455,34989427,390465785]⟩,⟨[fr213,fr1,fr33,fr3,fr4,fr5,fr15,fr7,fr9,fr30,fr10,fr12,fr27,fr37],[1,27521773,5923456,165771092,16372653,25432750,16624947,1211090,1675251,22677068,109652471,21355778,83100559,1211083]⟩]
private theorem frk8:FQ.allOk 13 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr38,fr3,fr4,fr5,fr15,fr39,fr7,fr9,fr40,fr30,fr10,fr11,fr41],[2,55833914,149122918,454944222,62012610,10524608,32404482,4969618,585372,5726508,81303177,124272232,338351154,10696126,81303177]⟩,⟨[fr0,fr1,fr33,fr2,fr3,fr26,fr5,fr6,fr15,fr7,fr8,fr40,fr42,fr43],[3,83750871,477705129,79367603,81170503,57035080,165840907,7454427,48606723,878058,8589762,131808600,147783325,131808600]⟩,⟨[fr213,fr1,fr3,fr4,fr5,fr15,fr39,fr7,fr9,fr40,fr30,fr10,fr11,fr17,fr41],[2,55043546,138734898,71499962,12110844,33249894,4844332,2422180,3350502,71433445,121369618,162402870,8194834,145593878,71433445]⟩,⟨[fr213,fr1,fr33,fr2,fr45,fr5,fr6,fr15,fr7,fr8,fr40,fr30,fr42,fr43],[2,55043546,267176208,105389610,51754546,83610806,4844332,33249894,2422180,3350502,82564929,21440612,74487622,82564929]⟩]
private theorem frk9:FQ.allOk 14 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr44,fr1,fr33,fr2,fr45,fr4,fr5,fr6,fr15,fr7,fr8,fr40,fr46,fr47,fr48],[1,27916957,159234993,45467561,147783325,30249415,6019194,2484809,16202241,292686,2863254,44152170,215970,169987599,43936200]⟩,⟨[fr44,fr1,fr2,fr49,fr4,fr6,fr15,fr50,fr7,fr8,fr40,fr46,fr51,fr47,fr52],[2,55833914,410578548,1173440,72537218,4969618,32404482,318469986,585372,5726508,431940,431940,331681814,388128750,71949313]⟩,⟨[fr44,fr1,fr33,fr2,fr4,fr5,fr6,fr15,fr7,fr53,fr8,fr40,fr46,fr54,fr48],[1,27916957,159234993,45467561,30249415,6019194,2484809,16202241,148076011,147783325,2863254,44152170,215970,169987599,43936200]⟩,⟨[fr44,fr1,fr33,fr2,fr4,fr6,fr15,fr7,fr8,fr40,fr46,fr54,fr55,fr56,fr52],[2,55833914,318469986,410578548,72537218,4969618,32404482,585372,5726508,431940,431940,388128750,319643426,331681814,71949313]⟩,⟨[fr44,fr1,fr2,fr4,fr6,fr15,fr7,fr8,fr40,fr46,fr61,fr62,fr51,fr54,fr29],[1,27916957,205875994,36268609,2484809,16202241,292686,2863254,215970,215970,586720,43936200,165840907,193477655,159821713]⟩,⟨[fr44,fr1,fr33,fr3,fr67,fr26,fr5,fr6,fr15,fr50,fr7,fr8,fr40,fr46,fr68],[1,27916957,71362593,221618900,40116899,57622985,93891594,2484809,16202241,87872400,292686,2863254,215970,215970,115833875]⟩,⟨[fr44,fr1,fr33,fr67,fr4,fr5,fr6,fr7,fr69,fr8,fr40,fr46,fr62,fr70,fr71],[1,27916957,159234993,169987599,30249415,6019194,2484809,32697168,16202241,2863254,215970,215970,43936200,363238485,147783325]⟩,⟨[fr44,fr1,fr33,fr2,fr4,fr5,fr6,fr15,fr7,fr8,fr40,fr46,fr62,fr72,fr47],[1,27916957,159234993,193250886,30249415,6019194,2484809,16202241,292686,2863254,215970,215970,43936200,147783325,169987599]⟩,⟨[fr44,fr1,fr33,fr2,fr26,fr5,fr6,fr15,fr7,fr8,fr40,fr46,fr62,fr73,fr54],[2,55833914,318469986,3650627,87284495,159821713,4969618,32404482,585372,5726508,431940,431940,87872400,147783325,(-251158102)]⟩,⟨[fr44,fr1,fr33,fr2,fr4,fr5,fr6,fr15,fr7,fr8,fr40,fr46,fr61,fr17,fr74],[2,55833914,658445184,430910320,60498830,12038388,4969618,32404482,585372,5726508,60342865,431940,339975198,295566650,59910925]⟩,⟨[fr44,fr1,fr33,fr2,fr3,fr26,fr5,fr6,fr15,fr7,fr8,fr40,fr46,fr75,fr76,fr77],[2,55833914,259356656,33207292,132931442,116841160,71151718,4969618,32404482,585372,5726508,2027130,118658600,59113330,(-59113330),58315735]⟩,⟨[fr44,fr1,fr38,fr4,fr39,fr7,fr9,fr40,fr46,fr61,fr78,fr47,fr79,fr80,fr81,fr82],[6,167501742,1964797183,217611654,9508107,55763586,17179524,2926309981,1840624060,442511853,459832060,721874397,361895307,5400747,2941154892,1433187546]⟩,⟨[fr44,fr1,fr33,fr67,fr4,fr39,fr7,fr8,fr78,fr76,fr47,fr79,fr83,fr80,fr81,fr84],[12,335003484,1072360938,919382754,435223308,19016214,111527172,34359048,931117136,2949216013,1409389746,723790614,2171371842,10801494,52595854,82840921]⟩,⟨[fr44,fr1,fr33,fr4,fr39,fr7,fr9,fr76,fr85,fr47,fr79,fr83,fr80,fr31,fr86,fr87],[10,279169570,906840642,362686090,15846845,92939310,766152295,827005365,312328109,1940643750,603158845,2901163466,9001245,737519755,1662734619,1091686931]⟩,⟨[fr44,fr1,fr33,fr67,fr4,fr39,fr7,fr9,fr78,fr76,fr47,fr79,fr83,fr80,fr31,fr88],[2,55833914,157176452,135040651,72537218,3169369,18587862,18189808,149122920,477729182,253088099,120631769,358534744,1800249,12463300,3360563]⟩,⟨[fr44,fr1,fr33,fr67,fr4,fr7,fr34,fr40,fr76,fr85,fr47,fr79,fr83,fr80,fr35,fr89],[18,502505226,346022984,2046228268,652834962,452533968,296337964,182374779,(-72705154),1148287040,1446930482,1542075057,4443850392,44726562,347876536,513437778]⟩,⟨[fr44,fr1,fr33,fr67,fr4,fr39,fr7,fr34,fr78,fr85,fr47,fr79,fr83,fr35,fr90,fr87],[2,55833914,149249045,157970133,72537218,4969618,585372,28142911,7724431,78263446,230158617,91827785,281724120,33869419,32404482,6240765]⟩,⟨[fr44,fr1,fr33,fr67,fr4,fr39,fr7,fr34,fr76,fr85,fr47,fr79,fr83,fr80,fr35,fr88],[2,55833914,107468812,184748291,72537218,3169369,18587862,31517832,(-19347218),99415280,203380459,120631769,358534744,1800249,37244340,3360563]⟩,⟨[fr44,fr1,fr33,fr3,fr4,fr15,fr7,fr8,fr40,fr76,fr91,fr79,fr83,fr92,fr93,fr94],[2,55833914,156510489,94862641,72537218,32404482,585372,5726508,3698471,180834974,94252316,121645493,361238008,50004757,105982127,2484809]⟩,⟨[fr44,fr1,fr33,fr4,fr15,fr7,fr8,fr40,fr78,fr76,fr47,fr79,fr83,fr96,fr97,fr98],[2,55833914,334335866,72537218,32404482,585372,5726508,3698471,149967690,480770354,459972000,121645493,361238008,22147070,2484809,55715374]⟩,⟨[fr44,fr1,fr33,fr4,fr15,fr7,fr9,fr40,fr76,fr47,fr79,fr83,fr96,fr99,fr93,fr100],[2,55833914,109384331,72537218,32404482,585372,5726508,3698471,180834974,235020465,121645493,361238008,97130915,99978824,250239200,2484809]⟩,⟨[fr44,fr1,fr33,fr2,fr15,fr7,fr9,fr76,fr85,fr47,fr83,fr115,fr105,fr116,fr117,fr87],[18,502505226,2447737358,2237194492,291640338,5268348,51538572,71193472,413224168,3940424370,1791396156,22363281,652834962,2432906584,243287710,1791396156]⟩,⟨[fr44,fr1,fr33,fr15,fr7,fr9,fr76,fr85,fr47,fr79,fr83,fr115,fr105,fr66,fr122,fr123],[30,837508710,3431314114,486067230,8780580,159861580,(-279432248),1484883016,6567373950,1791396156,5374188468,37272135,1088058270,252222860,66572478,73963960]⟩,⟨[fr44,fr1,fr33,fr2,fr15,fr7,fr9,fr76,fr85,fr47,fr83,fr115,fr105,fr135,fr136,fr87],[18,502505226,2447737358,2237194492,291640338,5268348,51538572,71193472,413224168,3940424370,1791396156,22363281,652834962,2432906584,243287710,1791396156]⟩,⟨[fr44,fr1,fr33,fr15,fr7,fr9,fr76,fr85,fr47,fr79,fr83,fr115,fr105,fr66,fr139,fr140],[30,837508710,3431314114,486067230,8780580,159861580,(-279432248),1484883016,6567373950,1791396156,5374188468,37272135,1088058270,252222860,66572478,73963960]⟩,⟨[fr44,fr1,fr33,fr15,fr39,fr7,fr9,fr40,fr76,fr85,fr47,fr79,fr83,fr105,fr66,fr141],[10,279169570,478261568,162022410,24848090,2926860,28632540,78128863,(-110518402),380621104,1940643750,459138925,1299287912,362686090,257817480,163999032]⟩,⟨[fr44,fr1,fr33,fr15,fr7,fr34,fr76,fr85,fr47,fr79,fr83,fr115,fr105,fr66,fr142,fr143],[12,335003484,1359211150,194426892,3512232,2627846,(-118430147),607267702,2626949580,729872958,2189618874,14908854,435223308,167461622,36986894,33286239]⟩,⟨[fr44,fr1,fr33,fr2,fr15,fr7,fr9,fr40,fr76,fr85,fr47,fr79,fr83,fr105,fr144,fr145],[10,279169570,617410872,785802300,162022410,2926860,28632540,43341537,(-132881683),325955306,1940643750,359746565,1035898158,362686090,161514223,24848090]⟩,⟨[fr44,fr1,fr33,fr15,fr7,fr9,fr76,fr85,fr47,fr79,fr83,fr115,fr105,fr66,fr146,fr147],[20,558339140,2253022952,324044820,5853720,57265080,(-135738755),999783872,4378249300,1216454930,3649364790,24848090,725372180,217457880,36986894,55477065]⟩,⟨[fr44,fr1,fr33,fr2,fr15,fr7,fr9,fr40,fr76,fr85,fr47,fr79,fr83,fr105,fr148,fr149],[10,279169570,617410872,785802300,162022410,2926860,28632540,43341537,(-132881683),325955306,1940643750,359746565,1035898158,362686090,161514223,24848090]⟩,⟨[fr44,fr1,fr33,fr15,fr7,fr9,fr76,fr85,fr47,fr79,fr83,fr115,fr105,fr66,fr150,fr151],[20,558339140,2253022952,324044820,5853720,57265080,(-135738755),999783872,4378249300,1216454930,3649364790,24848090,725372180,217457880,36986894,55477065]⟩,⟨[fr44,fr1,fr33,fr2,fr15,fr7,fr9,fr40,fr76,fr85,fr47,fr79,fr83,fr105,fr152,fr153],[10,279169570,617410872,785802300,162022410,2926860,28632540,43341537,(-132881683),325955306,1940643750,359746565,1035898158,362686090,161514223,24848090]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr44,fr1,fr33,fr15,fr7,fr34,fr76,fr85,fr47,fr79,fr83,fr115,fr105,fr66,fr154,fr155],[12,335003484,1359211150,194426892,3512232,2627846,(-118430147),607267702,2626949580,729872958,2189618874,14908854,435223308,167461622,36986894,33286239]⟩,⟨[fr44,fr1,fr33,fr2,fr15,fr7,fr9,fr40,fr76,fr85,fr47,fr79,fr83,fr105,fr156,fr157],[10,279169570,617410872,785802300,162022410,2926860,28632540,43341537,(-132881683),325955306,1940643750,359746565,1035898158,362686090,161514223,24848090]⟩,⟨[fr44,fr1,fr33,fr15,fr7,fr9,fr76,fr85,fr47,fr79,fr83,fr115,fr105,fr66,fr158,fr159],[20,558339140,2253022952,324044820,5853720,57265080,(-135738755),999783872,4378249300,1216454930,3649364790,24848090,725372180,217457880,36986894,55477065]⟩,⟨[fr44,fr1,fr33,fr2,fr15,fr7,fr9,fr78,fr76,fr85,fr47,fr79,fr83,fr105,fr160,fr87],[6,167501742,628869280,471481380,97213446,1756116,17179524,323028446,986264862,1756116,1164386250,215847939,686144584,217611654,14908854,38600767]⟩,⟨[fr44,fr1,fr33,fr15,fr7,fr9,fr78,fr76,fr85,fr47,fr79,fr83,fr115,fr105,fr66,fr88],[2,55833914,217905790,32404482,585372,5726508,1092,(-19118306),99977732,437824930,121645493,361238008,2484809,72537218,21745788,3698471]⟩,⟨[fr44,fr1,fr67,fr4,fr15,fr7,fr9,fr40,fr61,fr78,fr76,fr85,fr47,fr79,fr83,fr165],[6,167501742,588693128,217611654,97213446,1756116,17179524,60791593,290510050,347876536,1135353402,150844656,285183072,514025019,1481283464,14908854]⟩,⟨[fr44,fr33,fr2,fr26,fr5,fr6,fr15,fr7,fr8,fr40,fr78,fr75,fr76,fr47,fr166,fr167],[12,1439508466,549138162,176205345,251963103,29817708,194426892,3512232,34359048,227806648,291578675,179732775,695003250,601988988,(-113903324),(-335003484)]⟩,⟨[fr44,fr33,fr2,fr3,fr26,fr5,fr6,fr15,fr7,fr8,fr168,fr40,fr75,fr76,fr169,fr170],[2,259356656,33207292,132931442,116841160,71151718,4969618,32404482,585372,5726508,55833914,59433483,59113330,(-59113330),(-174492514),58315735]⟩,⟨[fr44,fr33,fr2,fr4,fr5,fr6,fr171,fr9,fr168,fr40,fr78,fr76,fr47,fr169,fr13,fr172],[24,3238482482,1450687014,7054860,863391756,59635416,428183646,68718096,670006968,13412976,583157350,1390006500,775794330,(-227806648),1034641485,645787701]⟩,⟨[fr44,fr33,fr2,fr4,fr5,fr6,fr7,fr9,fr168,fr40,fr78,fr76,fr47,fr169,fr173,fr174],[6,631210768,255625842,215855538,1756116,14908854,196183008,17179524,167501742,3353244,324199190,989777094,1157361786,513959866,214091823,97213446]⟩,⟨[fr44,fr2,fr4,fr5,fr6,fr15,fr7,fr8,fr168,fr40,fr78,fr47,fr169,fr173,fr175,fr176],[42,2693272500,486840492,1036441086,104361978,680494122,12292812,120256668,1172512194,7735462380,1285331612,4004939406,(-1704006226),474494487,2309451578,3855994836]⟩,⟨[fr44,fr2,fr4,fr5,fr6,fr15,fr7,fr8,fr168,fr78,fr47,fr169,fr173,fr175,fr88,fr183],[42,2693272500,486840492,1036441086,104361978,680494122,12292812,120256668,1172512194,1285331612,4004939406,(-1704006226),474494487,2309451578,7735462380,3855994836]⟩,⟨[fr44,fr2,fr4,fr5,fr6,fr15,fr7,fr8,fr168,fr78,fr47,fr169,fr173,fr175,fr186,fr187],[42,2693272500,486840492,1036441086,104361978,680494122,12292812,120256668,1172512194,1285331612,4004939406,(-1704006226),474494487,2309451578,7735462380,3855994836]⟩,⟨[fr44,fr2,fr4,fr5,fr6,fr15,fr7,fr8,fr168,fr78,fr47,fr169,fr173,fr175,fr190,fr191],[42,2693272500,486840492,1036441086,104361978,680494122,12292812,120256668,1172512194,1285331612,4004939406,(-1704006226),474494487,2309451578,7735462380,3855994836]⟩,⟨[fr44,fr33,fr2,fr26,fr6,fr15,fr7,fr8,fr168,fr78,fr75,fr76,fr47,fr169,fr175,fr194],[6,635766532,22605978,214084224,14908854,97213446,1756116,17179524,167501742,187783188,215847939,347501625,300994494,(-56951662),83987701,3353244]⟩,⟨[fr44,fr33,fr2,fr4,fr6,fr15,fr7,fr8,fr168,fr40,fr76,fr47,fr169,fr173,fr98,fr195],[6,304084718,1231735644,217611654,14908854,97213446,1756116,17179524,167501742,3353244,995045442,1164386250,518642842,215847939,995045442,651325240]⟩,⟨[fr44,fr2,fr4,fr5,fr6,fr15,fr7,fr9,fr168,fr40,fr76,fr47,fr169,fr173,fr99,fr93],[10,113302288,189065829,173620261,24848090,162022410,2926860,28632540,279169570,5588740,341373322,449987741,401417374,186126304,483434183,796174965]⟩,⟨[fr44,fr33,fr5,fr6,fr15,fr7,fr168,fr40,fr78,fr76,fr47,fr169,fr99,fr201,fr202,fr70],[2,270363461,72537218,4969618,32404482,585372,55833914,1117748,48106525,114070160,97979878,(-20551634),30249415,587905,5726508,121184537]⟩,⟨[fr44,fr33,fr2,fr3,fr26,fr5,fr6,fr15,fr7,fr168,fr40,fr169,fr201,fr202,fr203],[18,2570663224,1362905568,487023018,342210480,995045442,44726562,291640338,5268348,502505226,10059732,(-1097525986),347501625,51538572,295566650]⟩,⟨[fr44,fr33,fr67,fr4,fr15,fr7,fr9,fr168,fr40,fr78,fr76,fr85,fr47,fr169,fr115,fr204],[2,217905790,94283006,72537218,32404482,585372,5726508,55833914,122763241,1092,(-19118306),99977732,343541924,305404094,2484809,121645493]⟩,⟨[fr44,fr33,fr2,fr26,fr5,fr6,fr15,fr7,fr8,fr168,fr40,fr78,fr75,fr76,fr47,fr205],[12,1439508466,549138162,176205345,251963103,29817708,194426892,3512232,34359048,221100160,234513136,291578675,179732775,695003250,601988988,113903324]⟩,⟨[fr44,fr1,fr33,fr2,fr26,fr5,fr6,fr15,fr7,fr8,fr40,fr46,fr76,fr54,fr206,fr77],[2,55833914,318469986,92320622,57727830,130265048,4969618,32404482,585372,5726508,2027130,118658600,(-59113330),(-132931442),(-59113330),58315735]⟩,⟨[fr44,fr1,fr33,fr2,fr4,fr15,fr7,fr9,fr40,fr76,fr91,fr54,fr206,fr79,fr83,fr94],[2,55833914,318469986,55977370,72537218,32404482,585372,5726508,3698471,180834974,250239200,(-612828050),150260376,121645493,361238008,2484809]⟩,⟨[fr44,fr33,fr2,fr4,fr5,fr6,fr15,fr7,fr9,fr40,fr76,fr91,fr54,fr206,fr166,fr167],[6,955409958,508461091,1763715,215847939,14908854,97213446,1756116,17179524,113903324,55922950,291578675,(-865320206),38743426,(-56951662),(-167501742)]⟩,⟨[fr44,fr33,fr2,fr4,fr5,fr6,fr15,fr7,fr9,fr168,fr40,fr76,fr91,fr54,fr206,fr169],[6,955409958,508461091,1763715,215847939,14908854,97213446,1756116,17179524,167501742,3353244,55922950,291578675,(-865320206),38743426,(-56951662)]⟩,⟨[fr44,fr33,fr2,fr4,fr5,fr6,fr15,fr7,fr8,fr168,fr40,fr76,fr91,fr54,fr206,fr205],[6,955409958,508461091,1763715,215847939,14908854,97213446,1756116,17179524,110550080,117256568,55922950,291578675,(-865320206),55922950,56951662]⟩,⟨[fr215,fr1,fr38,fr2,fr49,fr4,fr5,fr6,fr15,fr7,fr8,fr40,fr46,fr61,fr17],[2,55043546,53038056,238208767,55043777,19443845,64166961,4844332,33249894,2422180,3350502,72,72,99215992,110086081]⟩,⟨[fr215,fr1,fr38,fr2,fr3,fr216,fr26,fr5,fr6,fr15,fr7,fr8,fr40,fr46,fr76,fr77],[10,275217730,761270240,516965688,604783796,275217412,177996714,596050744,24221660,166249470,12110900,16752510,3306,550435184,(-275217412),275215939]⟩,⟨[fr215,fr1,fr38,fr4,fr39,fr7,fr9,fr40,fr61,fr78,fr76,fr79,fr83,fr80,fr47,fr217],[18,495391914,1680092315,752497254,26974041,188049090,30154518,109878230,1343694963,1301404898,4165466574,1078397046,3125312908,16624947,1859259561,120998586]⟩,⟨[fr215,fr1,fr33,fr4,fr39,fr7,fr9,fr76,fr85,fr79,fr83,fr80,fr47,fr31,fr218,fr87],[120,3302612760,3019357332,5016648360,179826940,1253660600,9158996540,34666046,3414026308,1856823853,13725433004,110832980,21353030160,8957966420,9858322334,8154961445]⟩,⟨[fr215,fr1,fr2,fr4,fr39,fr7,fr9,fr61,fr78,fr76,fr79,fr83,fr80,fr47,fr88,fr219],[18,495391914,1438095143,752497254,26974041,188049090,30154518,2781790106,1301404898,4044467988,1017897753,2883315736,16624947,421164418,170377523,241997172]⟩,⟨[fr215,fr1,fr38,fr2,fr4,fr39,fr7,fr9,fr76,fr79,fr83,fr80,fr47,fr31,fr220,fr221],[6,165130638,493461736,853506577,250832418,8991347,62683030,1311456404,1348155996,339299251,2696311776,5541649,1067651508,1301404898,2522144072,1678414023]⟩]
private theorem frk11:FQ.allOk 15 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr215,fr1,fr38,fr4,fr39,fr7,fr9,fr61,fr78,fr76,fr79,fr83,fr80,fr47,fr31,fr186],[18,495391914,1518760867,752497254,26974041,188049090,151153104,1222696377,1261072036,4044467988,1017897753,3044647184,16624947,1980258147,120998586,9046075]⟩,⟨[fr215,fr1,fr38,fr4,fr39,fr7,fr9,fr40,fr61,fr76,fr85,fr79,fr83,fr80,fr47,fr156],[30,825653190,3728703149,1254162090,44956735,313415150,50257530,314435551,2239491605,(-215282649),1301404898,1696496255,4775053214,27708245,3098765935,449038139]⟩,⟨[fr215,fr1,fr3,fr4,fr39,fr7,fr34,fr61,fr76,fr85,fr79,fr83,fr80,fr35,fr159,fr222],[144,3963135312,2467173590,6019978032,215792328,1504392720,17100013934,28090809782,(-2767481723),9714993526,11108335158,33325005474,132999576,17341250078,7521435735,5930306268]⟩,⟨[fr215,fr1,fr33,fr67,fr4,fr39,fr7,fr78,fr85,fr83,fr80,fr47,fr35,fr159,fr223,fr87],[66,1816437018,17000596636,5037448097,2759156598,98904817,689513330,146872268,2797080728,10600831464,60958139,6706718491,110566566,6620271206,7464583522,10600831464]⟩,⟨[fr215,fr1,fr38,fr4,fr7,fr34,fr61,fr76,fr85,fr79,fr83,fr80,fr47,fr35,fr88,fr224],[18,495391914,1743544542,752497254,457789500,281192704,2005704718,(-63197764),1080483944,1449482409,4195539600,43598988,1197249806,311347222,152907627,485532738]⟩,⟨[fr215,fr1,fr38,fr4,fr39,fr7,fr34,fr61,fr78,fr85,fr79,fr83,fr47,fr35,fr225,fr221],[10,275217730,766788690,418054030,24221660,12110900,133329854,776510504,36369398,360718948,417721445,1297397840,1002908676,150082364,166249470,44233505]⟩,⟨[fr215,fr1,fr38,fr4,fr39,fr7,fr34,fr61,fr76,fr85,fr79,fr83,fr80,fr47,fr35,fr186],[54,1486175742,4556282601,2257491762,80922123,564147270,807612724,4929161167,(-477316396),2522144072,3053693259,9133941552,49874841,4679702405,898076278,27138225]⟩,⟨[fr215,fr1,fr3,fr216,fr4,fr15,fr7,fr8,fr76,fr91,fr79,fr83,fr92,fr94,fr226,fr217],[4,110087092,1493686776,206183486,167221612,66499788,4844360,6701004,238510589,551363612,322014999,966044997,202661881,4844332,489023963,193588874]⟩,⟨[fr215,fr1,fr33,fr4,fr15,fr7,fr8,fr76,fr83,fr92,fr93,fr94,fr47,fr226,fr218,fr87],[2,55043546,392671995,83610806,33249894,2422180,3350502,(-13372930),293635724,49785069,137840903,2422166,218042933,320381656,225220562,293635724]⟩,⟨[fr215,fr1,fr4,fr15,fr7,fr8,fr78,fr76,fr91,fr79,fr83,fr92,fr94,fr47,fr88,fr227],[166,4568614318,6939696898,2759741202,201040940,278091666,2130737947,26124786442,4081102319,15255355103,43726615120,14767823931,496474867,13213949112,2039450189,590870178]⟩,⟨[fr215,fr1,fr38,fr2,fr3,fr4,fr15,fr7,fr8,fr76,fr91,fr79,fr83,fr92,fr228,fr221],[6,165130638,145051996,847897738,69710876,250832418,99749682,7266540,10051506,311710148,284340596,192500883,623420080,311710148,14532996,45917431]⟩,⟨[fr215,fr1,fr38,fr2,fr4,fr15,fr7,fr8,fr76,fr91,fr79,fr83,fr92,fr94,fr47,fr186],[2,55043546,7981232,188975494,83610806,33249894,2422180,3350502,168494476,86706312,112610281,336988880,144272816,2422166,9058588,841963]⟩,⟨[fr215,fr1,fr38,fr2,fr4,fr15,fr7,fr8,fr40,fr76,fr79,fr83,fr92,fr94,fr47,fr229],[2,55043546,94687544,275681806,83610806,33249894,2422180,3350502,44195119,211847632,112610281,293635724,187625972,2422166,355883836,130059468]⟩,⟨[fr215,fr1,fr2,fr4,fr15,fr7,fr9,fr40,fr61,fr76,fr91,fr79,fr83,fr94,fr54,fr206],[2,55043546,196956726,83610806,33249894,2422180,3350502,841963,152254048,168494476,230979128,112610281,336988880,2422166,(-720286724),140922314]⟩,⟨[fr215,fr1,fr2,fr4,fr15,fr7,fr8,fr40,fr78,fr76,fr79,fr83,fr96,fr97,fr47,fr98],[6,165130638,250461586,250832418,99749682,7266540,10051506,2525889,419133672,1343750772,337830843,1010966640,195078632,7266498,1408060100,159014736]⟩,⟨[fr215,fr1,fr2,fr4,fr15,fr7,fr9,fr40,fr76,fr79,fr83,fr96,fr47,fr99,fr93,fr100],[6,165130638,669595258,250832418,99749682,7266540,10051506,2525889,505483428,337830843,1010966640,614212304,988926428,270170442,692937384,7266498]⟩,⟨[fr215,fr1,fr15,fr39,fr7,fr9,fr40,fr76,fr85,fr79,fr83,fr47,fr115,fr20,fr105,fr66],[44,1210958012,731497668,9252006,53287960,73711044,19174,(-403653440),2018257932,2421914146,7265723264,8802677372,48661649,5448890966,1839437732,332906296]⟩,⟨[fr215,fr1,fr2,fr4,fr15,fr39,fr7,fr9,fr40,fr76,fr85,fr79,fr83,fr96,fr47,fr234],[30,825653190,1685735624,1254162090,498748410,72664980,36332700,50257530,159269379,122922510,1057572342,1253164335,3600223626,1782510022,7120767562,875909682]⟩,⟨[fr215,fr1,fr15,fr7,fr9,fr76,fr85,fr79,fr83,fr47,fr115,fr88,fr235,fr20,fr105,fr66],[20,550435460,332498940,24221800,33505020,(-180955562),937576164,1139980819,3388392812,4043271560,24221660,31549645,27756018,2484338444,836108060,126088300]⟩,⟨[fr215,fr1,fr33,fr4,fr15,fr7,fr9,fr76,fr85,fr83,fr96,fr47,fr115,fr236,fr237,fr221],[15,412826595,3779140348,627081045,249374205,18166350,25128765,(-1845687900),703182123,1401313790,360823635,3393277305,18166245,1689154215,1139980819,1401313790]⟩,⟨[fr215,fr1,fr15,fr7,fr9,fr76,fr85,fr79,fr83,fr96,fr47,fr115,fr237,fr186,fr20,fr105],[10,275217730,166249470,12110900,16752510,(-104355790),468788082,563051405,1684944400,31522075,2053157855,12110830,9252006,4209815,1110594973,418054030]⟩,⟨[fr215,fr1,fr15,fr39,fr7,fr9,fr76,fr85,fr79,fr83,fr47,fr115,fr186,fr20,fr105,fr66],[44,1210958012,731497668,9252006,53287960,73711044,(-403653440),2018257932,2421914146,7265723264,8802677372,48661649,19174,5448890966,1839437732,332906296]⟩,⟨[fr215,fr1,fr15,fr7,fr9,fr76,fr85,fr79,fr83,fr47,fr115,fr246,fr186,fr20,fr105,fr66],[10,275217730,166249470,12110900,16752510,(-95103784),468788082,563051405,1684944400,2021635780,12110830,9252006,4209815,1186657186,418054030,63044150]⟩,⟨[fr215,fr1,fr4,fr15,fr39,fr7,fr9,fr76,fr85,fr79,fr83,fr96,fr47,fr247,fr221,fr20],[10,275217730,418054030,166249470,24221660,12110900,16752510,(-56349128),352524114,417721445,1297397840,313214070,2092633250,97323298,44233505,842867812]⟩,⟨[fr215,fr1,fr2,fr4,fr15,fr39,fr7,fr9,fr76,fr85,fr79,fr83,fr96,fr47,fr248,fr186],[30,825653190,1685735624,1254162090,498748410,72664980,36332700,50257530,122922510,1057572342,1253164335,3600223626,1782510022,7120767562,875909682,159269379]⟩,⟨[fr215,fr1,fr15,fr39,fr7,fr9,fr76,fr85,fr79,fr83,fr96,fr47,fr236,fr248,fr249,fr105],[80,2201741840,1329995760,193773280,96887200,134020080,1373023873,2820192912,1871822703,5615468109,833496440,15068849880,2939897714,8411348405,3985128227,3344432240]⟩,⟨[fr215,fr1,fr38,fr2,fr4,fr15,fr7,fr9,fr40,fr61,fr78,fr76,fr85,fr79,fr83,fr165],[6,165130638,586970698,197672760,250832418,99749682,7266540,10051506,50969209,1067651508,311347222,1016758152,152596500,483160803,1398513200,14532996]⟩,⟨[fr215,fr38,fr2,fr3,fr4,fr5,fr6,fr15,fr7,fr8,fr40,fr78,fr76,fr91,fr166,fr167],[6,511804448,416978325,362877348,58331535,192500883,14532996,99749682,7266540,10051506,110092492,55042304,165126912,165131331,(-55046246),(-165130638)]⟩,⟨[fr215,fr38,fr2,fr3,fr4,fr5,fr6,fr15,fr7,fr8,fr168,fr40,fr78,fr76,fr91,fr169],[6,511804448,416978325,362877348,58331535,192500883,14532996,99749682,7266540,10051506,165130638,8100,55042304,165126912,165131331,(-55046246)]⟩,⟨[fr215,fr38,fr2,fr3,fr4,fr5,fr6,fr15,fr7,fr8,fr168,fr40,fr78,fr76,fr91,fr205],[6,511804448,416978325,362877348,58331535,192500883,14532996,99749682,7266540,10051506,110084392,110100592,55042304,165126912,165131331,55046246]⟩]
private theorem frk12:FQ.allOk 15 frc12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem freshE128_0_64 {P:ℤ} (hp0:128≤P):EvenRules53 P ⟨241557883,205289274,-194064375,71949313,87872400,-159235043,-93891594,2863254,27916957,50,2484809,10475733,215970,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos un yn ay erz az d0x0 d1x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 1 ζ h.q.hc h.q.hi h.q.hs h.bi h.so h.pay.pos h.pay.pole.1 un yn ezr hz.hw d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 2 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un ay erz d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 3 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 4 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 3 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 4 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 3 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 4 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 7 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 un ay erz az d0x0 d1x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un ya erz d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pole.1 h.pay.floor un ay hmin ez erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn hmin kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (0) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.so h.pay.pos h.pay.pole.1 un yn hmin hg d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hc h.q.hi h.q.hr h.bi h.pay.pos h.pay.pole.1 re un yn hmin hg d1x0 d2x0 d3x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un uk yn hmin hg d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hmin hg d2x0 d2x2 d3x0 d4x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.he.2 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hmin hg ie d0x0 d1x0 d2x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 1 h.q.hv.1 h.b0 h.so d1x0 d2x0 d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 re un yn hmin hg d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pos un ut yn hmin hg d0x0 d3x0 d4x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un yn hmin hg d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn hmin hg d0x0 d1x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un yn hmin hg ie hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn hmin hg la high.eq d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 r (86) with d5x0|d5x0
       ·rcases splitMultiple53 hgap (by decide) (21) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 11 ζ h.q.hc h.q.he.1 h.bi h.pay.floor un ay hmin hg ie lm d0x0 d1x0 d3x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.floor un yn lm high.eq d0x0 d1x0 d2x0 d3x1 d5x0 d6x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 13 ζ h.q.hc h.q.he.2 h.bi h.pay.floor un ay high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.floor un ay lm high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d6x0
      ·rcases step53 T (39) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ya hmin high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 16 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.floor un ya lm high.w5 d0x0 d1x0 d2x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 17 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.floor un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 18 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.pay.pole.1 un yn hmin high.eq high.w2 d1x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 19 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un yn hmin lm high.eq d0x0 d1x0 d2x0 d3x1 d3x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 20 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay hmin high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2 d4x3
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases splitMultiple53 htri (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 0 h.q.he.2 hmin lm high.w5 d0x0 d1x0 d2x0 d4x3 d6x0 d7x0 d8x0
          ·rcases splitMultiple53 hgap (by decide) (20) with d9x0|d9x0
           ·rcases step53 p (348) with d10x0|d10x0
            ·rcases step53 k (107) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 1 hmin high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x3 d6x0 d10x0 d11x0
             ·rcases splitMultiple53 hkpe (by decide) (30) with d12x0|d12x0
              ·rcases splitMultiple53 h.hd (by decide) (8) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 21 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq high.w5 d0x0 d2x0 d4x3 d5x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 0 h.q.he.1 d1x0 d9x0 d12x0 d13x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 22 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d5x0 d6x0 d12x0 d13x0
               ·rcases splitMultiple53 hgap (by decide) (17) with d14x0|d14x0
                ·rcases step53 p (270) with d15x0|d15x0
                 ·rcases step53 a (17) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 2 hmin high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d6x0 d14x0 d15x0 d16x0
                  ·rcases splitMultiple53 htri (by decide) (14) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.2 high.eq high.w5 d6x0 d16x0 d17x0
                   ·rcases splitMultiple53 hgap (by decide) (16) with d18x0|d18x0
                    ·rcases step53 p (244) with d19x0|d19x0
                     ·rcases splitMultiple53 htri (by decide) (17) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 3 h.q.he.2 hmin high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d6x0 d19x0 d20x0
                      ·rcases splitMultiple53 hgap (by decide) (15) with d21x0|d21x0
                       ·rcases step53 p (218) with d22x0|d22x0
                        ·rcases step53 k (109) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 4 hmin high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x3 d6x0 d22x0 d23x0
                         ·rcases splitMultiple53 hkpe (by decide) (35) with d24x0|d24x0
                          ·rcases splitMultiple53 h.hd (by decide) (8) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 23 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq high.w5 d0x0 d2x0 d4x3 d5x0 d23x0 d24x0 d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 2 h.q.he.1 d1x0 d21x0 d24x0 d25x0
                          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (15) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 24 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d5x0 d6x0 d24x0 d25x0
                           ·rcases splitMultiple53 hgap (by decide) (12) with d26x0|d26x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 25 ζ h.q.hc h.q.he.2 h.pay.pole.1 h.pay.floor un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0 d26x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 26 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d5x0 d6x0 d25x0 d26x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 27 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d21x0 d22x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 28 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d5x0 d6x0 d20x0 d21x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 29 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d18x0 d19x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 30 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d5x0 d6x0 d17x0 d18x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 31 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 0 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d5x0 d6x0 d13x0 d14x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 1 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 2 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d5x0 d6x0 d8x0 d9x0
         ·rcases splitMultiple53 h.hd (by decide) (8) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 3 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 4 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d4x3 d5x0 d6x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 h.q.he.2 d0x0 d3x1 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 0 h.q.he.2 h.bi d0x0 d3x1 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 5 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay hmin ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 5 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay hmin ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 6 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn hmin lm la high.eq d0x0 d2x0 d2x1
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 7 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm hmin la high.eq d2x0 d3x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 8 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pos av ay cm hmin lm high.eq d0x0 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 9 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pos un ay cm hmin lm high.eq d0x0 d2x0 d3x0 d5x0
      ·rcases splitMultiple53 htri (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hgap (by decide) (64) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 10 ζ h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un yn cm hmin lm d0x0 d2x0 d3x0 d5x0 d6x0
        ·rcases splitMultiple53 h.hd (by decide) (8) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq d2x0 d6x0 d7x0
         ·rcases splitMultiple53 hgap (by decide) (72) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 11 ζ h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un yn cm lm d0x0 d2x0 d3x0 d5x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (9) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq d2x0 d8x0 d9x0
           ·rcases splitMultiple53 hgap (by decide) (80) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 12 ζ h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un yn cm lm d0x0 d2x0 d3x0 d5x0 d9x0 d10x0
            ·rcases splitMultiple53 h.hd (by decide) (10) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq d2x0 d10x0 d11x0
             ·rcases splitMultiple53 hgap (by decide) (88) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 13 ζ h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un yn cm lm d0x0 d2x0 d3x0 d5x0 d11x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (11) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 14 ζ h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 un yn cm lm la high.eq d0x0 d2x0 d5x0 d13x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 15 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn cm hmin high.eq d0x0 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 16 ζ h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay cm hmin high.eq d0x0 d2x0 d3x0 d4x1 d4x2
      ·rcases splitMultiple53 hb0 (by omega) (8) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d4x1 d6x0
        ·rcases splitMultiple53 htri (by decide) (1) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 2 h.q.he.2 lm d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 17 ζ h.q.he.2 h.so h.pay.pos h.pay.pole.1 un cm hmin lm high.eq d0x0 d2x0 d4x1 d5x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 18 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un cm hmin d2x0 d5x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 19 ζ h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay cm hmin lm high.eq high.w5 d0x0 d2x0 d4x3 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 20 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm hmin lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 21 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn hmin hg high.eq d0x0 d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x4 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ay hmin high.eq high.w2 d0x0 d0x1 d1x0 d2x0 d3x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 3 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 4 ie high.w2 d0x0 d0x1 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 4 ie high.w2 d0x0 d0x1 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 23 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay hmin high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 24 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay cm hmin high.eq high.w2 d0x0 d0x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 25 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un yn cm hmin high.eq high.w2 d0x0 d0x1 d2x1
theorem freshE128_1_64 {P:ℤ} (hp0:128≤P):EvenRules53 P ⟨230511792,188706389,-177941918,64166961,82564929,-144308410,-87126521,1675251,27521773,220435434,2422166,13274445,36,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 10 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos un yn ay erz az d0x0 d1x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 11 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.pay.pos h.pay.pole.1 un yn erz kz d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 12 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un ay erz d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 13 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 13 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 13 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 17 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 un ay erz az d0x0 d1x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 18 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 2 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 h.pay.floor un ay hmin ez erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.so h.pay.pos h.pay.pole.1 un yn hmin ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 26 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 un yn hmin hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (2) with d0x0|d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 27 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 un yn hmin hg high.eq d0x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hkpe (by decide) (27) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 28 ζ h.q.hc h.q.he.1 h.bi h.pay.floor un ay hmin ie lm high.eq d0x0 d1x0 d2x1 d3x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 29 ζ h.q.hc h.q.he.2 h.bi h.pay.floor un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 r (97) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 30 ζ h.q.hc h.q.hi h.bi h.pay.floor un ay ie lm high.eq d0x0 d1x0 d2x1 d3x0 d6x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay high.eq d0x0 d1x0 d2x1 d3x0 d4x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 0 ζ h.q.hc h.q.he.1 h.bi h.pay.floor un ay ie lm high.eq d0x0 d1x0 d2x1 d3x0 d4x0 d8x0
      ·rcases splitMultiple53 hgap (by decide) (20) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 1 ζ h.q.hc h.q.he.1 h.bi h.pay.floor un ay hmin ie high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d5x0
       ·rcases splitMultiple53 hkpe (by decide) (28) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 2 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ya ie high.eq high.w5 d0x0 d1x0 d2x1 d4x0 d5x0 d6x0
        ·rcases splitMultiple53 h.hd (by decide) (8) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.floor un lm high.w5 d1x0 d2x1 d3x0 d4x0 d5x0 d6x0 d7x0
         ·rcases step53 T (43) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 4 ζ h.q.hc h.q.he.1 h.bi un ya ie high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d4x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (9) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 5 ζ h.q.hc h.q.he.1 h.bi h.pay.floor un ya ie lm high.w5 d0x0 d1x0 d3x0 d4x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 6 ζ h.q.hc h.q.he.1 h.bi h.pay.floor un ya ie high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d4x0 d9x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d2x0 d3x4
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitMultiple53 hrp (by decide) (-22) with d4x0|d4x0
      ·rcases splitMultiple53 hkpe (by decide) (27) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 7 ζ h.q.hc h.q.hv.1 h.q.ha h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d1x0 d2x1 d2x3 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 8 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un yn high.eq d1x0 d2x1 d2x2 d2x3 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 p (454) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 9 ζ h.q.hc h.bi h.pay.pole.1 un yn lm high.eq high.w2 d0x0 d1x0 d2x1 d2x3 d3x0 d6x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 10 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d1x0 d2x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d1x0 d2x1 d2x3 d3x0 d8x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn hmin high.eq d0x0 d1x0 d2x1 d2x3 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay hmin ie high.eq high.w2 d0x0 d1x0 d2x3 d3x0 d3x1
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn hmin lm high.eq d0x0 d1x0 d2x1 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay hmin high.eq d0x0 d1x0 d2x1 d3x0 d4x1 d4x2 d4x3
      ·rcases splitMultiple53 htri (by decide) (29) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 h.q.hi d2x1 d3x0 d6x0
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 16 ζ h.q.hc h.pay.pole.1 h.pay.floor un ay hmin high.eq high.w5 d0x0 d1x0 d3x0 d4x3 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 h.q.he.2 d2x1 d3x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.2 h.bi d2x1 d3x0 d7x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d6x0|d6x0
        ·rcases splitMultiple53 hrp (by decide) (-12) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 2 h.q.he.2 d1x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 h.pay.floor un ay hmin high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d7x0
        ·rcases splitMultiple53 hkpe (by decide) (41) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 h.q.hi d2x1 d3x0 d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 18 ζ h.q.hc h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d3x0 d4x3 d6x0 d7x0 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 h.q.he.2 d2x1 d3x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.2 h.bi d2x1 d3x0 d9x0
         ·rcases splitMultiple53 htri (by decide) (33) with d8x0|d8x0
          ·rcases splitMultiple53 h.hd (by decide) (9) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 19 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x1 d3x0 d4x3 d7x0 d8x0 d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 h.q.hi d2x1 d3x0 d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 20 ζ h.q.hc h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d4x3 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.2 h.bi d2x1 d3x0 d11x0
          ·rcases splitMultiple53 hrp (by decide) (-14) with d9x0|d9x0
           ·rcases splitMultiple53 hgre (by decide) (-35) with d10x0|d10x0
            ·rcases splitMultiple53 h.hd (by decide) (9) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 5 high.eq d1x0 d9x0 d10x0 d11x0
             ·rcases step53 e (0) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 h.q.hi d2x1 d3x0 d12x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 21 ζ h.q.hc h.pay.pole.1 h.pay.floor un ay high.eq high.w5 d0x0 d1x0 d3x0 d4x3 d11x0 d12x0 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 h.q.he.2 d2x1 d3x0 d14x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.2 h.bi d2x1 d3x0 d13x0
            ·rcases splitMultiple53 h.hd (by decide) (9) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 3 h.q.he.2 d1x0 d8x0 d9x0 d11x0
             ·rcases step53 e (0) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 h.q.hi d2x1 d3x0 d12x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 22 ζ h.q.hc h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d3x0 d4x3 d10x0 d11x0 d12x0 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 h.q.he.2 d2x1 d3x0 d14x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.2 h.bi d2x1 d3x0 d13x0
           ·rcases splitMultiple53 hgre (by decide) (-34) with d10x0|d10x0
            ·rcases splitMultiple53 h.hd (by decide) (9) with d11x0|d11x0
             ·rcases step53 e (0) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 h.q.hi d2x1 d3x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 23 ζ h.q.hc h.bi h.pay.pole.1 h.pay.floor un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d10x0 d11x0 d12x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 24 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 h.pay.floor un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d9x0 d11x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 25 ζ h.q.hc h.pay.pole.1 h.pay.floor un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d7x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk3 1 h.q.he.2 h.bi d2x1 d3x0 d11x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 6 h.q.he.2 h.q.hi high.w2 d2x2 d3x0 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay hmin ie lm high.eq high.w5 d0x0 d1x0 d2x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay hmin ie lm high.eq high.w5 d0x0 d1x0 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 27 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un yn hmin lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 28 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un yn cm hmin lm high.eq high.w2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk12 29 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un yn cm hmin lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
