import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsFreshE12864
set_option linter.all false
set_option Elab.async false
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
end ProofsFreshE12864

section ProofsPointE6463
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 48819126 (.sub (.v 0) (.v 1))) (.mul 46734500 (.v 1))) (.mul (-44578460) (.v 2))) (.mul 18874260 (.v 3))) (.mul 18147647 (.sub (.v 4) (.v 5)))) (.mul (-36484871) (.v 6))) (.mul (-21415515) (.sub (.v 7) (.v 5)))) (.mul 1500000 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 5669098 (.v 11))) (.mul 334244 (.v 12))) (.mul 100 (.v 10))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr8:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def Bfr9:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def Bfr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr11:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def Bfr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr13:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr15:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr16:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr17:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr18:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def Bfr19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr20:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr21:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr22:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr23:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr24:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def Bfr25:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def Bfr26:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def Bfr27:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def Bfr28:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr29:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr30:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def Bfr31:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def Bfr32:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def Bfr33:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 4)
private noncomputable def Bfr34:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def Bfr35:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def Bfr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 12))
private noncomputable def Bfr38:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def Bfr39:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr40:FQ.R:=.le (.k 64) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr41:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr42:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def Bfr43:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 48819126 (.sub (.v 0) (.v 1))) (.mul 46734500 (.v 1))) (.mul (-44578460) (.v 2))) (.mul 18874260 (.v 3))) (.mul 18147647 (.sub (.v 4) (.v 5)))) (.mul (-36484871) (.v 6))) (.mul (-21415515) (.sub (.v 7) (.v 5)))) (.mul 1500000 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 5669098 (.v 11))) (.mul 50 (.v 6))) (.mul 334244 (.v 12))) (.mul 100 (.v 10))) (.mul 93800 (.v 13))) (.k 0)
private noncomputable def Bfr44:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr45:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def Bfr46:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr47:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 1)))
private noncomputable def Bfr48:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr49:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr50:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr51:FQ.R:=.le (.mul 64 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr52:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr53:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr54:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr55:FQ.R:=.le (.v 5) (.v 4)
private noncomputable def Bfr56:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr57:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def Bfr58:FQ.R:=.le (.mul 64 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def Bfr59:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr60:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def Bfr61:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 0))
private noncomputable def Bfr62:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr63:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def Bfr64:FQ.R:=.le (.mul 64 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def Bfr65:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr66:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def Bfr67:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr68:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def Bfr69:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 7)
private noncomputable def Bfr70:FQ.R:=.le (.v 4) (.k 3)
private noncomputable def Bfr71:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 4)
private noncomputable def Bfr72:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def Bfr73:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def Bfr74:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def Bfr75:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr76:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr77:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def Bfr78:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr79:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr80:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr81:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 64 (.k 0))
private noncomputable def Bfr82:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr83:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def Bfr84:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def Bfr85:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 12) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def Bfr86:FQ.R:=.le (.mul 64 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr87:FQ.R:=.le (.v 2) (.k 3)
private noncomputable def Bfr88:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def Bfr89:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr90:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def Bfr91:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def Bfr92:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 2))
private noncomputable def Bfr93:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr94:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr95:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr96:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def Bfr97:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr98:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 64 (.k 2))
private noncomputable def Bfr99:FQ.R:=.le (.v 4) (.k 50)
private noncomputable def Bfr100:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr101:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr102:FQ.R:=.le (.k 64) (.v 8)
private noncomputable def Bfr103:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def Bfr104:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr105:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 2))
private noncomputable def Bfr106:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 25))
private noncomputable def Bfr107:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 11)
private noncomputable def Bfr108:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def Bfr109:FQ.R:=.le (.v 7) (.k 77)
private noncomputable def Bfr110:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr111:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr112:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 1))
private noncomputable def Bfr113:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def Bfr114:FQ.R:=.le (.mul 64 (.add (.k 1) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr115:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def Bfr116:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 4)
private noncomputable def Bfr117:FQ.R:=.le (.v 3) (.k 37)
private noncomputable def Bfr118:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 64 (.k 2))
private noncomputable def Bfr119:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 3)
private noncomputable def Bfr120:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 0)
private noncomputable def Bfr121:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 25))
private noncomputable def Bfr122:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 2))
private noncomputable def Bfr123:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr124:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr125:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr126:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def Bfr127:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 12)
private noncomputable def Bfr128:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr129:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def Bfr130:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr131:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def Bfr132:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def Bfr133:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def Bfr134:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def Bfr135:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr136:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr137:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def Bfr138:FQ.R:=.le (.v 5) (.sub (.add (.mul 2 (.v 3)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr139:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr140:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def Bfr141:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr142:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 21))
private noncomputable def Bfr143:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def Bfr144:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def Bfr145:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr146:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def Bfr147:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def Bfr148:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def Bfr149:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 9)) (.v 6)) (.v 3))
private noncomputable def Bfr150:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr151:FQ.R:=.eq (.v 9) (.k 64)
private noncomputable def Bfr152:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def Bfr153:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr154:FQ.R:=.le (.v 8) (.k 147)
private noncomputable def Bfr155:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 1))
private noncomputable def Bfr156:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def Bfr157:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr158:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def Bfr159:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 7))
private noncomputable def Bfr160:FQ.R:=.le (.v 7) (.k 147)
private noncomputable def Bfr161:FQ.R:=.le (.v 6) (.k 4)
private noncomputable def Bfr162:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def Bfr163:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr164:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr165:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr166:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 5)
private noncomputable def Bfr167:FQ.R:=.le (.v 2) (.k 45)
private noncomputable def Bfr168:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr169:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 0)
private noncomputable def Bfr170:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 22))
private noncomputable def Bfr171:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr172:FQ.R:=.le (.v 8) (.k 121)
private noncomputable def Bfr173:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 3))
private noncomputable def Bfr174:FQ.R:=.le (.v 7) (.k 121)
private noncomputable def Bfr175:FQ.R:=.le (.v 2) (.k 54)
private noncomputable def Bfr176:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def Bfr177:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr178:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr179:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 3))
private noncomputable def Bfr180:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def Bfr181:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def Bfr182:FQ.R:=.le (.add (.k 121) (.k 1)) (.v 12)
private noncomputable def Bfr183:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr184:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr185:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def Bfr186:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr187:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def Bfr188:FQ.R:=.le (.v 7) (.k 154)
private noncomputable def Bfr189:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def Bfr190:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr191:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr192:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr193:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def Bfr194:FQ.R:=.le (.v 8) (.k 4)
private noncomputable def Bfr195:FQ.R:=.le (.add (.k 154) (.k 1)) (.v 12)
private noncomputable def Bfr196:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def Bfr197:FQ.R:=.le (.add (.k 147) (.k 1)) (.v 12)
private noncomputable def Bfr198:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr199:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr200:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr201:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 12)
private noncomputable def Bfr202:FQ.R:=.eq (.v 13) (.mul 2 (.k 64))
private noncomputable def Bfr203:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def Bfr204:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def Bfr205:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def Bfr206:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr207:FQ.R:=.eq (.v 13) (.mul 3 (.k 64))
private noncomputable def Bfr208:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def Bfr209:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 7))
private noncomputable def Bfr210:FQ.R:=.le (.v 7) (.k 256)
private noncomputable def Bfr211:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr212:FQ.R:=.le (.mul 64 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr213:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def Bfr214:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr215:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr216:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def Bfr217:FQ.R:=.eq (.v 7) (.mul 3 (.k 64))
private noncomputable def Bfr218:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 4)
private noncomputable def Bfr219:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr220:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def Bfr221:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 7)
private noncomputable def Bfr222:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr223:FQ.R:=.le (.v 7) (.k 257)
private noncomputable def Bfr224:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 4)
private noncomputable def Bfr225:FQ.R:=.le (.v 3) (.k 127)
private noncomputable def Bfr226:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr227:FQ.R:=.eq (.v 6) (.mul 3 (.k 64))
private noncomputable def Bfr228:FQ.R:=.le (.v 2) (.k 129)
private noncomputable def Bfr229:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 0)
private noncomputable def Bfr230:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 64))
private noncomputable def Bfr231:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr232:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 2))
private noncomputable def Bfr233:FQ.R:=.le (.mul 5 (.v 3)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr234:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 3)
private noncomputable def Bfr235:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 64))
private noncomputable def Bfr236:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr237:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def Bfr238:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 64))
private noncomputable def Bfr239:FQ.R:=.le (.v 7) (.k 258)
private noncomputable def Bfr240:FQ.R:=.le (.add (.k 258) (.k 1)) (.v 7)
private noncomputable def Bfr241:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def Bfr242:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def Bfr243:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr244:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr245:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr246:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr247:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr248:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr249:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 64))
private noncomputable def Bfr250:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 32504625 (.sub (.v 0) (.v 1))) (.mul 30918210 (.v 1))) (.mul (-29340872) (.v 2))) (.mul 11730924 (.v 3))) (.mul 12382566 (.sub (.v 4) (.v 5)))) (.mul (-24112891) (.v 6))) (.mul (-14303552) (.sub (.v 7) (.v 5)))) (.mul 960668 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 4494213 (.v 11))) (.mul 283687 (.v 12))) (.mul 100 (.v 10))) (.k 0)
private noncomputable def Bfr251:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr252:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr253:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 32504625 (.sub (.v 0) (.v 1))) (.mul 30918210 (.v 1))) (.mul (-29340872) (.v 2))) (.mul 11730924 (.v 3))) (.mul 12382566 (.sub (.v 4) (.v 5)))) (.mul (-24112891) (.v 6))) (.mul (-14303552) (.sub (.v 7) (.v 5)))) (.mul 960668 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 4494213 (.v 11))) (.mul 30049828 (.v 6))) (.mul 283687 (.v 12))) (.mul 100 (.v 10))) (.mul 50 (.v 13))) (.k 0)
private noncomputable def Bfr254:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr255:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def Bfr256:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 21))
private noncomputable def Bfr257:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr258:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def Bfr259:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def Bfr260:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def Bfr261:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 5))
private noncomputable def Bfr262:FQ.R:=.le (.mul 4 (.add (.k 5) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr263:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def Bfr264:FQ.R:=.eq (.v 5) (.mul 2 (.k 64))
private noncomputable def Bfr265:FQ.R:=.le (.mul 4 (.k 64)) (.v 5)
private noncomputable def Bfr266:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 2)
private noncomputable def Bfr267:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def Bfr268:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def Bfr269:FQ.R:=.le (.v 1) (.k 53)
private noncomputable def Bfr270:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def Bfr271:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 3)
private noncomputable def Bfr272:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def Bfr273:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def Bfr274:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr275:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def Bfr276:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def Bfr277:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 9)) (.v 5)) (.v 1))
private noncomputable def Bfr278:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 4)))
private noncomputable def Bfr279:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 0)) (.mul 4 (.v 4))) (.v 5)) (.v 3))) (.mul 18 (.v 7))) (.mul 10 (.v 2))) (.v 8)
private noncomputable def Bfr280:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 1))
private noncomputable def Bfr281:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 2))) (.mul 4 (.k 5))
private noncomputable def Bfr282:FQ.R:=.le (.v 8) (.k 53)
private noncomputable def Bfr283:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 1)
private noncomputable def Bfr284:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr285:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def Bfr286:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def Bfr287:FQ.R:=.le (.v 10) (.k 20)
private noncomputable def Bfr288:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 1)
private noncomputable def Bfr289:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 5))
private noncomputable def Bfr290:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def Bfr291:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 4))
private noncomputable def Bfr292:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def Bfr293:FQ.R:=.le (.mul 4 (.add (.k 4) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr294:FQ.R:=.le (.v 12) (.k 47)
private noncomputable def Bfr295:FQ.R:=.le (.v 8) (.k 6)
private noncomputable def Bfr296:FQ.R:=.le (.add (.k 6) (.k 1)) (.v 8)
private noncomputable def Bfr297:FQ.R:=.le (.v 7) (.k 88)
private noncomputable def Bfr298:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 7)
private noncomputable def Bfr299:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 10)
private noncomputable def Bfr300:FQ.R:=.le (.v 7) (.k 151)
private noncomputable def Bfr301:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 22))
private noncomputable def Bfr302:FQ.R:=.le (.v 7) (.k 87)
private noncomputable def Bfr303:FQ.R:=.le (.v 12) (.k 154)
private noncomputable def Bfr304:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr305:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr306:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def Bfr307:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 4)
private noncomputable def Bfr308:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr309:FQ.R:=.le (.v 2) (.k 46)
private noncomputable def Bfr310:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def Bfr311:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def Bfr312:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr313:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 23))
private noncomputable def Bfr314:FQ.R:=.le (.mul 2 (.add (.k 23) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr315:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 6))
private noncomputable def Bfr316:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def Bfr317:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr318:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def Bfr319:FQ.R:=.le (.v 2) (.k 50)
private noncomputable def Bfr320:FQ.R:=.le (.v 8) (.k 14)
private noncomputable def Bfr321:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr322:FQ.R:=.le (.v 12) (.k 69)
private noncomputable def Bfr323:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 8)
private noncomputable def Bfr324:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 12)
private noncomputable def Bfr325:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 8))
private noncomputable def Bfr326:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr327:FQ.R:=.le (.v 7) (.k 93)
private noncomputable def Bfr328:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 7)
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr50,Bfr243],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr168,Bfr169,Bfr170],[1,1,1]⟩,⟨[Bfr168,Bfr229,Bfr230],[1,1,1]⟩,⟨[Bfr288,Bfr50,Bfr289],[1,2,1]⟩,⟨[Bfr290,Bfr288,Bfr291],[2,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr23,Bfr145,Bfr198,Bfr52],[3,1,1,2]⟩,⟨[Bfr2,Bfr145,Bfr198,Bfr46],[2,1,1,3]⟩]
private theorem Bfrk2:FQ.allOk 3 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr23,Bfr80,Bfr81,Bfr60,Bfr27],[2,1,1,3,2]⟩,⟨[Bfr23,Bfr118,Bfr119,Bfr120,Bfr121],[2,1,2,2,2]⟩,⟨[Bfr67,Bfr4,Bfr46,Bfr199,Bfr200],[3,2,1,1,2]⟩,⟨[Bfr2,Bfr145,Bfr165,Bfr308,Bfr309],[2,1,1,3,3]⟩]
private theorem Bfrk3:FQ.allOk 4 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr23,Bfr24,Bfr25,Bfr26,Bfr27],[1,2,2,1,1]⟩,⟨[Bfr28,Bfr62,Bfr63,Bfr46,Bfr64],[2,2,2,2,1]⟩,⟨[Bfr28,Bfr62,Bfr63,Bfr66,Bfr64],[2,2,2,2,1]⟩,⟨[Bfr62,Bfr63,Bfr66,Bfr82,Bfr64],[2,2,2,(-2),1]⟩,⟨[Bfr62,Bfr63,Bfr87,Bfr82,Bfr64],[2,2,2,(-2),1]⟩,⟨[Bfr3,Bfr53,Bfr28,Bfr115,Bfr116,Bfr117],[7,3,1,1,1,2]⟩,⟨[Bfr3,Bfr28,Bfr115,Bfr218,Bfr220,Bfr50],[4,1,1,1,2,3]⟩,⟨[Bfr3,Bfr53,Bfr28,Bfr115,Bfr224,Bfr225],[7,3,1,1,1,2]⟩]
private theorem Bfrk4:FQ.allOk 5 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr67,Bfr28,Bfr62,Bfr128,Bfr129,Bfr130,Bfr131],[5,3,3,3,4,1,6]⟩,⟨[Bfr67,Bfr28,Bfr62,Bfr128,Bfr130,Bfr204,Bfr205],[5,3,3,3,1,(-4),6]⟩,⟨[Bfr67,Bfr2,Bfr245,Bfr82,Bfr246,Bfr247],[2,1,1,(-3),1,1]⟩,⟨[Bfr214,Bfr245,Bfr82,Bfr246,Bfr248],[1,1,(-5),1,1]⟩,⟨[Bfr28,Bfr62,Bfr128,Bfr129,Bfr214,Bfr130,Bfr255],[3,2,3,4,1,1,6]⟩,⟨[Bfr67,Bfr28,Bfr62,Bfr128,Bfr130,Bfr263,Bfr264],[5,3,3,3,1,6,(-4)]⟩,⟨[Bfr67,Bfr28,Bfr62,Bfr128,Bfr130,Bfr263,Bfr204],[5,3,3,3,1,6,(-4)]⟩,⟨[Bfr67,Bfr28,Bfr62,Bfr128,Bfr130,Bfr263,Bfr265],[5,3,3,3,1,6,4]⟩,⟨[Bfr28,Bfr129,Bfr214,Bfr130,Bfr191,Bfr275,Bfr193],[3,4,3,1,2,3,8]⟩,⟨[Bfr67,Bfr305,Bfr306,Bfr145,Bfr165,Bfr301,Bfr307],[19,2,8,5,5,8,10]⟩]
private theorem Bfrk5:FQ.allOk 6 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr3,Bfr53,Bfr28,Bfr54,Bfr55,Bfr56,Bfr57,Bfr58],[14,4,2,2,2,2,6,1]⟩,⟨[Bfr162,Bfr163,Bfr164,Bfr145,Bfr165,Bfr50,Bfr166,Bfr167],[18,(-15),3,2,2,11,15,27]⟩,⟨[Bfr189,Bfr162,Bfr190,Bfr145,Bfr165,Bfr191,Bfr192,Bfr193],[6,8,2,3,3,7,6,19]⟩,⟨[Bfr28,Bfr62,Bfr214,Bfr226,Bfr163,Bfr227,Bfr224,Bfr228],[3,2,1,1,3,2,3,3]⟩,⟨[Bfr23,Bfr189,Bfr232,Bfr233,Bfr234,Bfr235,Bfr236,Bfr50],[7,3,1,1,5,10,3,8]⟩,⟨[Bfr67,Bfr62,Bfr163,Bfr245,Bfr82,Bfr246,Bfr227,Bfr249],[3,1,(-1),1,(-5),(-1),(-2),3]⟩,⟨[Bfr226,Bfr163,Bfr263,Bfr266,Bfr267,Bfr268,Bfr50,Bfr269],[2,6,2,2,3,4,6,6]⟩,⟨[Bfr28,Bfr62,Bfr162,Bfr214,Bfr226,Bfr163,Bfr263,Bfr248],[6,4,2,2,2,3,3,3]⟩,⟨[Bfr67,Bfr62,Bfr162,Bfr163,Bfr245,Bfr263,Bfr82,Bfr246],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[Bfr28,Bfr189,Bfr162,Bfr214,Bfr190,Bfr191,Bfr192,Bfr193],[3,3,4,3,1,2,3,8]⟩,⟨[Bfr28,Bfr62,Bfr257,Bfr284,Bfr268,Bfr139,Bfr285,Bfr258],[10,6,4,2,8,5,2,10]⟩,⟨[Bfr28,Bfr62,Bfr257,Bfr284,Bfr268,Bfr139,Bfr171,Bfr143],[10,4,6,2,8,5,2,10]⟩,⟨[Bfr186,Bfr284,Bfr153,Bfr268,Bfr139,Bfr145,Bfr141,Bfr143],[9,2,2,8,5,5,5,10]⟩,⟨[Bfr67,Bfr162,Bfr163,Bfr164,Bfr145,Bfr165,Bfr301,Bfr166],[29,12,(-10),2,5,5,18,10]⟩,⟨[Bfr23,Bfr189,Bfr162,Bfr311,Bfr233,Bfr312,Bfr313,Bfr50],[7,5,6,(-5),1,5,9,5]⟩,⟨[Bfr186,Bfr284,Bfr268,Bfr139,Bfr145,Bfr141,Bfr314,Bfr175],[9,2,8,5,5,5,2,10]⟩]
private theorem Bfrk6:FQ.allOk 7 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr3,Bfr53,Bfr94,Bfr28,Bfr95,Bfr96,Bfr97,Bfr98,Bfr99],[7,3,3,1,1,6,(-3),1,5]⟩,⟨[Bfr136,Bfr137,Bfr138,Bfr139,Bfr140,Bfr141,Bfr50,Bfr142,Bfr143],[13,39,1,20,26,4,32,1,40]⟩,⟨[Bfr28,Bfr62,Bfr213,Bfr214,Bfr215,Bfr216,Bfr217,Bfr218,Bfr219],[3,2,3,1,1,6,8,6,3]⟩,⟨[Bfr28,Bfr62,Bfr257,Bfr136,Bfr137,Bfr139,Bfr140,Bfr258],[6,4,2,2,6,3,4,6]⟩,⟨[Bfr67,Bfr316,Bfr96,Bfr216,Bfr317,Bfr145,Bfr165,Bfr318,Bfr319],[11,10,12,(-10),2,5,5,10,18]⟩]
private theorem Bfrk7:FQ.allOk 8 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr100,Bfr3,Bfr101,Bfr28,Bfr102,Bfr103,Bfr104,Bfr105,Bfr50,Bfr106],[4,4,2,2,6,1,(-3),1,4,5]⟩,⟨[Bfr156,Bfr157,Bfr145,Bfr139,Bfr158,Bfr159,Bfr50,Bfr153,Bfr160,Bfr161],[120,60,140,140,480,7,314,160,14,190]⟩,⟨[Bfr156,Bfr157,Bfr145,Bfr139,Bfr158,Bfr141,Bfr159,Bfr50,Bfr174,Bfr175],[(-30),120,100,255,420,40,3,526,6,390]⟩,⟨[Bfr180,Bfr156,Bfr157,Bfr145,Bfr139,Bfr158,Bfr141,Bfr50,Bfr181,Bfr175],[6,(-6),12,8,27,36,8,44,6,54]⟩,⟨[Bfr180,Bfr184,Bfr157,Bfr145,Bfr139,Bfr158,Bfr141,Bfr50,Bfr185,Bfr143],[9,3,18,13,45,60,13,73,9,90]⟩,⟨[Bfr186,Bfr156,Bfr145,Bfr158,Bfr159,Bfr50,Bfr153,Bfr187,Bfr161,Bfr188],[20,20,20,40,1,2,20,40,30,2]⟩,⟨[Bfr100,Bfr3,Bfr53,Bfr101,Bfr28,Bfr54,Bfr102,Bfr104,Bfr256,Bfr105],[5,7,3,3,1,1,6,(-3),5,1]⟩,⟨[Bfr100,Bfr3,Bfr101,Bfr28,Bfr102,Bfr103,Bfr104,Bfr105,Bfr106,Bfr50],[4,4,2,2,6,1,(-3),1,5,4]⟩,⟨[Bfr28,Bfr148,Bfr257,Bfr184,Bfr156,Bfr153,Bfr158,Bfr139,Bfr155,Bfr143],[3,1,3,1,4,2,4,2,1,4]⟩,⟨[Bfr186,Bfr156,Bfr153,Bfr158,Bfr145,Bfr141,Bfr159,Bfr187,Bfr300,Bfr161],[23,20,20,40,21,1,1,40,2,30]⟩]
private theorem Bfrk8:FQ.allOk 9 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr148,Bfr149,Bfr150,Bfr145,Bfr139,Bfr151,Bfr141,Bfr152,Bfr153,Bfr154,Bfr155],[1460,1170,114,894,580,2796,314,29,1874,58,1460]⟩,⟨[Bfr148,Bfr149,Bfr150,Bfr145,Bfr139,Bfr151,Bfr152,Bfr50,Bfr171,Bfr172,Bfr173],[190,120,60,140,140,480,7,314,160,14,190]⟩,⟨[Bfr276,Bfr23,Bfr213,Bfr277,Bfr151,Bfr278,Bfr279,Bfr280,Bfr281,Bfr282,Bfr283],[5,26,55,60,120,20,1,55,18,1,100]⟩]
private theorem Bfrk9:FQ.allOk 10 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13],[1,5669098,6713243,29465354,1816108,268518,334244,267868,325,1499675,36484871,1499675,(-18337224),3000100]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr10,Bfr12,Bfr15],[1,5669098,9712593,29465354,1816108,268518,334244,3000100,267868,1500000,36484871,(-18337224),2999350]⟩,⟨[Bfr0,Bfr1,Bfr3,Bfr5,Bfr6,Bfr14,Bfr7,Bfr9,Bfr16,Bfr10,Bfr17,Bfr18,Bfr19,Bfr20],[1,5669098,103902212,2084626,334244,3000100,267868,1500000,18337224,44697464,16205008,1500000,28366575,26549817]⟩,⟨[Bfr0,Bfr1,Bfr21,Bfr2,Bfr3,Bfr5,Bfr6,Bfr14,Bfr7,Bfr9,Bfr10,Bfr12,Bfr18,Bfr22],[1,5669098,2132216,10029351,28831838,2084626,334244,3000100,267868,1500000,32535897,(-16205008),1500000,1816758]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr9,Bfr11,Bfr12,Bfr29,Bfr30,Bfr22],[1,5669098,4673421,9059989,11144615,334244,3000100,267868,1500000,5355930,7270900,3855930,25608124,36484871]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr4,Bfr5,Bfr6,Bfr14,Bfr7,Bfr9,Bfr16,Bfr12,Bfr31,Bfr32,Bfr33],[8,45352784,633380612,489830,16187178,2673952,24000800,2142944,273756666,291878968,(-118619724),136878333,261756666,400679233]⟩,⟨[Bfr0,Bfr1,Bfr21,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr34,Bfr11,Bfr12,Bfr29,Bfr35],[1,5669098,36484871,12406652,12161652,14246278,334244,3000100,267868,5489205,3040146,18147647,8529351,6989205]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr4,Bfr5,Bfr6,Bfr14,Bfr7,Bfr9,Bfr16,Bfr11,Bfr12,Bfr32,Bfr33],[8,45352784,359623946,489830,16187178,2673952,24000800,2142944,136878333,291878968,136878333,(-118619724),124878333,263800900]⟩,⟨[Bfr0,Bfr1,Bfr21,Bfr2,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr10,Bfr12,Bfr35],[1,5669098,5998700,8529351,29465354,1183242,3267868,334244,3000100,267868,30486171,(-12338524),1500000]⟩,⟨[Bfr0,Bfr1,Bfr3,Bfr4,Bfr6,Bfr14,Bfr7,Bfr9,Bfr10,Bfr11,Bfr29,Bfr31,Bfr36,Bfr30],[174,986423052,4827286648,362724924,35599172,522017400,46609032,261000000,6291969344,683044346,3735306920,1205445607,11279642,1477647479]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr28,Bfr5,Bfr14,Bfr7,Bfr9,Bfr16,Bfr11,Bfr12,Bfr36,Bfr32,Bfr33],[8,45352784,377494464,1181390,17858398,24000800,2142944,201220303,285194088,94262223,(-168756324),1336976,189220303,367416540]⟩,⟨[Bfr0,Bfr1,Bfr21,Bfr3,Bfr28,Bfr5,Bfr14,Bfr7,Bfr9,Bfr16,Bfr10,Bfr12,Bfr29,Bfr37],[1,5669098,673317,37811227,1525682,3610308,3000100,267868,1500000,2003433,32972511,(-8139984),10198540,167122]⟩,⟨[Bfr0,Bfr1,Bfr3,Bfr4,Bfr5,Bfr14,Bfr38,Bfr7,Bfr9,Bfr16,Bfr10,Bfr11,Bfr39,Bfr40],[1,5669098,24476807,1148270,936356,3000100,334244,267868,1500000,6991411,29159216,1834244,8663931,9837750]⟩,⟨[Bfr0,Bfr1,Bfr21,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr16,Bfr41,Bfr42],[2,11338196,69704330,21547892,22690598,26859850,668488,6000200,535736,3000000,3265412,20324114,18147647]⟩,⟨[Bfr250,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr8,Bfr9,Bfr251,Bfr10,Bfr11,Bfr12,Bfr13],[4,17976852,19536134,75544432,6344462,1198,1134748,949,3841723,700,96450864,3841723,(-46921300),7685744]⟩,⟨[Bfr250,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr14,Bfr59,Bfr8,Bfr10,Bfr12,Bfr15],[2,8988426,13609440,37772216,3172231,599,567374,3842522,350,1921336,48225782,(-23460650),3841373]⟩,⟨[Bfr250,Bfr1,Bfr3,Bfr5,Bfr6,Bfr14,Bfr59,Bfr9,Bfr16,Bfr10,Bfr17,Bfr18,Bfr19,Bfr20],[1,4494213,67686523,1586415,283687,1921261,175,960668,11730325,29956943,9518762,960668,19161142,17574377]⟩,⟨[Bfr250,Bfr1,Bfr21,Bfr2,Bfr3,Bfr5,Bfr6,Bfr14,Bfr59,Bfr9,Bfr10,Bfr12,Bfr18,Bfr22],[1,4494213,2211563,7430817,17633914,1586415,283687,1921261,175,960668,20314563,(-9518762),960668,1586765]⟩,⟨[Bfr250,Bfr1,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr59,Bfr9,Bfr16,Bfr11,Bfr12,Bfr22,Bfr32],[12,53930556,195000484,39645962,58682942,3404244,23055132,2100,68182443,117358696,68182443,(-23405204),171995996,56654427]⟩,⟨[Bfr250,Bfr1,Bfr21,Bfr2,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr59,Bfr12,Bfr22,Bfr35],[3,13482639,52067155,19410447,16115288,21275231,26034476,851061,5763783,525,16876180,20271518,2882004]⟩,⟨[Bfr250,Bfr1,Bfr2,Bfr5,Bfr6,Bfr14,Bfr59,Bfr9,Bfr16,Bfr10,Bfr11,Bfr12,Bfr22,Bfr32],[4,17976852,38569520,6345660,1134748,7685044,700,22727481,12688924,39645962,22727481,(-34232376),44116678,18884809]⟩,⟨[Bfr250,Bfr1,Bfr21,Bfr2,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr59,Bfr10,Bfr12,Bfr35],[1,4494213,3841373,6470149,18886108,334571,1920986,283687,1921261,175,20271518,(-7888952),960668]⟩,⟨[Bfr250,Bfr1,Bfr3,Bfr4,Bfr6,Bfr14,Bfr59,Bfr9,Bfr10,Bfr11,Bfr29,Bfr31,Bfr36,Bfr30],[87,390996531,1594152320,138018105,14913799,167149707,15225,83578116,2073404092,205686904,1215929788,351571100,4883485,449210350]⟩,⟨[Bfr250,Bfr1,Bfr2,Bfr4,Bfr5,Bfr14,Bfr59,Bfr9,Bfr16,Bfr11,Bfr12,Bfr36,Bfr32,Bfr33],[16,71907408,517198242,1633846,23748794,30740176,2800,286127417,374458776,104567737,(-230977036),2269496,270756729,519877932]⟩,⟨[Bfr250,Bfr1,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr59,Bfr9,Bfr16,Bfr10,Bfr12,Bfr29,Bfr37],[47,211228011,1223835669,54799045,129360550,395589,90299267,8225,45151396,116508801,984452826,(-143718224),407668104,6468850]⟩,⟨[Bfr250,Bfr1,Bfr3,Bfr4,Bfr5,Bfr14,Bfr38,Bfr59,Bfr9,Bfr16,Bfr10,Bfr11,Bfr39,Bfr40],[1,4494213,13837849,1019391,567024,1921261,283687,175,960668,6747783,17081421,1244355,8167517,6433186]⟩,⟨[Bfr250,Bfr1,Bfr21,Bfr3,Bfr44,Bfr28,Bfr5,Bfr6,Bfr14,Bfr252,Bfr8,Bfr41,Bfr42],[1,4494213,24112891,4223668,860721,6804720,8391135,283687,1921436,350,960668,6470149,6191283]⟩]
private theorem Bfrk10:FQ.allOk 13 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr44,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr46,Bfr47],[2,11338196,72969642,17058702,60972342,2366484,6535736,668488,6000200,535736,3000000,187600,63013976,18147647]⟩,⟨[Bfr43,Bfr1,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr48,Bfr8,Bfr45,Bfr49,Bfr50,Bfr51],[1,5669098,114432296,37668063,39752689,334244,3000100,36752689,36484821,1500000,93800,78968292,106923762,9168587]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr44,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr46,Bfr52,Bfr47],[2,11338196,72969642,60972342,2366484,6535736,668488,6000200,535736,3000000,187600,63013976,17058702,18147647]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr4,Bfr6,Bfr7,Bfr59,Bfr8,Bfr45,Bfr46,Bfr52,Bfr60,Bfr20,Bfr61],[2,11338196,79505378,4169252,668488,12536136,6000200,3000000,187600,89156920,93469000,80579550,6535736,21415515]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr3,Bfr53,Bfr28,Bfr5,Bfr6,Bfr7,Bfr59,Bfr8,Bfr45,Bfr49,Bfr22],[1,5669098,18337174,56511019,15427419,19330889,21415515,334244,6268068,3000100,1500000,93800,23956770,18147647]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr7,Bfr59,Bfr8,Bfr45,Bfr46,Bfr65,Bfr20,Bfr61],[2,11338196,79505378,93469000,4169252,668488,12536136,6000200,3000000,187600,89156920,80579550,6535736,21415515]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr3,Bfr28,Bfr5,Bfr6,Bfr7,Bfr59,Bfr8,Bfr45,Bfr22,Bfr67,Bfr50],[1,5669098,18337174,41083600,19330889,21415515,334244,6268068,3000100,1500000,93800,18147647,23956770,15427419]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr4,Bfr6,Bfr7,Bfr59,Bfr8,Bfr45,Bfr46,Bfr65,Bfr22,Bfr68,Bfr52],[1,5669098,18337174,2084626,334244,6268068,3000100,1500000,93800,44578460,18874260,18147647,21415515,46734500]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr5,Bfr6,Bfr7,Bfr59,Bfr8,Bfr45,Bfr39,Bfr46,Bfr65,Bfr69,Bfr70],[1,5669098,36484821,2084626,334244,6268068,3000100,1500000,93800,42565248,36239956,14705008,23234359,24417601]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr3,Bfr28,Bfr5,Bfr6,Bfr7,Bfr59,Bfr8,Bfr45,Bfr39,Bfr67,Bfr71],[2,11338196,72969642,20457524,23234359,27403611,668488,12536136,6000200,3000000,187600,15427419,17058702,20867875]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr7,Bfr59,Bfr8,Bfr45,Bfr46,Bfr72,Bfr73,Bfr61],[2,11338196,79505378,93469000,4169252,668488,12536136,6000200,3000000,187600,89156920,80579550,6535736,21415515]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr39,Bfr74,Bfr75],[2,11338196,52101767,20457524,23234359,27403611,668488,6000200,535736,3000000,187600,15427419,17058702,20867875]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr76,Bfr77,Bfr78,Bfr67],[1,5669098,36484821,46734500,2084626,334244,3000100,267868,1500000,93800,44578460,18147647,21415515,23956770]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr76,Bfr77,Bfr79,Bfr72],[1,5669098,36484821,46734500,2084626,334244,3000100,267868,1500000,93800,44578460,18147647,21415515,18874260]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr53,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr74,Bfr76,Bfr22],[1,5669098,18337174,15427419,19330889,21415515,334244,3000100,267868,1500000,93800,23956770,(-56511019),18147647]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr53,Bfr4,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr83,Bfr20,Bfr61],[2,11338196,79505378,182625920,89156920,4169252,668488,6000200,535736,3000000,187600,80579550,6535736,21415515]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr53,Bfr4,Bfr14,Bfr84,Bfr8,Bfr9,Bfr85,Bfr45,Bfr39,Bfr20,Bfr86],[3,17007294,139312707,80137987,132666272,6253878,978444,1069108,3430892,1069108,334244,281400,140923965,29858244,34996270]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr39,Bfr83,Bfr46],[1,5669098,36484821,20867875,1183242,3267868,334244,3000100,267868,1500000,93800,18147647,12338524,31506988]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr83,Bfr76,Bfr78,Bfr61],[2,11338196,72969642,93469000,4169252,668488,6000200,535736,3000000,187600,60972342,89156920,6535736,18147647]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr53,Bfr4,Bfr14,Bfr38,Bfr7,Bfr84,Bfr8,Bfr45,Bfr88,Bfr73,Bfr61],[2,11338196,81510842,161234304,88488432,4169252,6000200,668488,2541200,668488,3000000,187600,88601406,9209688,22752491]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr4,Bfr14,Bfr84,Bfr8,Bfr9,Bfr85,Bfr45,Bfr89,Bfr39,Bfr73,Bfr86],[3,17007294,271978979,80137987,6253878,978444,1069108,3430892,1069108,334244,281400,132666272,140923965,29858244,34996270]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr39,Bfr88,Bfr46],[1,5669098,36484821,20867875,1183242,3267868,334244,3000100,267868,1500000,93800,18147647,12338524,31506988]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr75,Bfr90,Bfr76,Bfr78],[1,5669098,18337174,46734500,2084626,334244,3000100,267868,1500000,93800,18147647,23956770,44578460,21415515]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr53,Bfr4,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr39,Bfr91,Bfr92],[1,5669098,39752689,69897445,44578460,2084626,334244,3000100,267868,1500000,93800,21415515,18874260,3267868]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr53,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr45,Bfr39,Bfr93],[1,5669098,30315559,15359291,6829940,7352504,9437130,334244,3000100,267868,1500000,93800,11978385,6169262]⟩,⟨[Bfr43,Bfr21,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr9,Bfr107,Bfr45,Bfr108,Bfr46,Bfr109,Bfr110],[1,16837174,20507736,7352504,9437130,334244,3000100,267868,1500000,5669098,2762898,1500000,6829940,10478385,19647647]⟩,⟨[Bfr43,Bfr21,Bfr3,Bfr53,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr107,Bfr45,Bfr111,Bfr108,Bfr112],[5,151937934,104680015,18325587,97374723,46825511,1671220,15000500,1339340,7500000,28345490,89786832,30486171,(-30486171),30126032]⟩,⟨[Bfr43,Bfr21,Bfr4,Bfr6,Bfr7,Bfr59,Bfr8,Bfr107,Bfr45,Bfr46,Bfr113,Bfr109,Bfr52,Bfr114],[1,36484821,2084626,334244,6268068,3000100,1500000,5669098,5762898,44578460,37021907,40289775,46734500,9437130]⟩,⟨[Bfr43,Bfr21,Bfr2,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr9,Bfr107,Bfr45,Bfr108,Bfr122,Bfr110],[1,23822764,10029351,7141240,10845299,12929925,334244,3000100,267868,1500000,5669098,2762898,1500000,3492795,12662057]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr53,Bfr4,Bfr38,Bfr7,Bfr9,Bfr123,Bfr108,Bfr124,Bfr46,Bfr125,Bfr126,Bfr127],[27,153065646,489437044,223027071,56284902,4524438,52233936,40500000,346062311,1105712121,61282812,980591349,362903262,1069773646,4500150]⟩,⟨[Bfr43,Bfr1,Bfr4,Bfr14,Bfr7,Bfr8,Bfr123,Bfr108,Bfr46,Bfr125,Bfr126,Bfr132,Bfr133,Bfr134,Bfr135],[14,79367372,29184764,42001400,3750152,21000000,65911740,439388735,444958418,178913980,613817310,39116413,179140022,2339708,125712123]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr14,Bfr7,Bfr8,Bfr123,Bfr108,Bfr46,Bfr126,Bfr144,Bfr145,Bfr146,Bfr147],[1,5669098,44312724,22055707,3000100,267868,1500000,8809725,24757955,47920900,14183210,167122,2084626,9952748,25559140]⟩]
private theorem Bfrk11:FQ.allOk 14 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr14,Bfr7,Bfr9,Bfr108,Bfr124,Bfr46,Bfr125,Bfr126,Bfr144,Bfr145,Bfr176],[2,11338196,58528410,27442284,6000200,535736,3000000,(-342440),13905496,95841800,9834565,54749504,334244,4169252,31449150]⟩,⟨[Bfr43,Bfr1,Bfr2,Bfr14,Bfr7,Bfr9,Bfr108,Bfr46,Bfr125,Bfr126,Bfr177,Bfr144,Bfr145,Bfr178,Bfr179],[3,17007294,247163008,9000300,803604,155964945,150951285,194616881,38338710,301621170,50854181,501366,6253878,282071646,151464945]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr14,Bfr7,Bfr9,Bfr108,Bfr124,Bfr46,Bfr126,Bfr144,Bfr145,Bfr182,Bfr176],[34,192749332,1073659490,863835254,102003400,9107512,51000000,13847650,157716912,1589972340,655373748,3715235,70877284,3933826,790334240]⟩,⟨[Bfr43,Bfr1,Bfr2,Bfr14,Bfr7,Bfr9,Bfr108,Bfr46,Bfr125,Bfr126,Bfr177,Bfr144,Bfr145,Bfr183,Bfr32],[3,17007294,247163008,9000300,803604,155964945,150951285,194616881,38338710,301621170,50854181,501366,6253878,282071646,151464945]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr14,Bfr7,Bfr108,Bfr46,Bfr126,Bfr145,Bfr35,Bfr147,Bfr194,Bfr195,Bfr196],[1,5669098,36484821,48819126,3000100,267868,21415515,44578460,42737230,2084626,1500000,18874260,21415515,334244,39563162]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr14,Bfr7,Bfr9,Bfr108,Bfr124,Bfr46,Bfr125,Bfr126,Bfr145,Bfr197,Bfr178],[1,5669098,13478824,10029351,3000100,267868,1500000,1500000,7757955,44578460,9437130,33938020,2084626,334244,7490087]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr53,Bfr4,Bfr14,Bfr7,Bfr9,Bfr123,Bfr108,Bfr124,Bfr46,Bfr125,Bfr126,Bfr201],[3,17007294,8561680,52373457,6253878,9000300,803604,4500000,39121655,126878625,10830924,81361923,48366030,140312926,1002732]⟩,⟨[Bfr43,Bfr21,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr123,Bfr111,Bfr108,Bfr46,Bfr202,Bfr203],[3,85137554,7080267,31311405,19057497,1002732,9000300,803604,4500000,15063016,9253893,35935155,20489820,(-5670448),(-17007294)]⟩,⟨[Bfr43,Bfr21,Bfr3,Bfr206,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr111,Bfr108,Bfr207,Bfr208,Bfr209],[15,510790563,259063284,54976761,237147408,195453294,5013660,45001500,4018020,22500000,36481752,(-91458513),(-241015006),28345490,90378096]⟩,⟨[Bfr43,Bfr2,Bfr4,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr46,Bfr207,Bfr208,Bfr210,Bfr211,Bfr212],[3,138592242,5448249,805629,1002732,9000300,803604,4500000,130512864,(-11619596),5669098,118452438,109454463,27505761]⟩,⟨[Bfr43,Bfr21,Bfr3,Bfr53,Bfr28,Bfr5,Bfr6,Bfr7,Bfr59,Bfr9,Bfr108,Bfr207,Bfr208,Bfr221,Bfr209],[6,218908926,248574531,53782407,103057965,115565721,2005464,37608408,18000600,9000000,9000000,(-5239192),11338196,113958513,58942941]⟩,⟨[Bfr43,Bfr21,Bfr4,Bfr6,Bfr7,Bfr59,Bfr34,Bfr108,Bfr46,Bfr207,Bfr208,Bfr222,Bfr52,Bfr223,Bfr212],[3,109454463,6253878,1002732,18804204,9000300,111065721,(-111065721),133735380,(-233751038),5669098,115565721,140203500,231935046,28311390]⟩,⟨[Bfr43,Bfr21,Bfr3,Bfr53,Bfr28,Bfr5,Bfr6,Bfr7,Bfr59,Bfr9,Bfr108,Bfr207,Bfr208,Bfr220,Bfr231],[3,50511522,138033057,32782257,53492667,59746545,1002732,18804204,9000300,4500000,4500000,(-2619596),5669098,62870310,58942941]⟩,⟨[Bfr43,Bfr21,Bfr6,Bfr7,Bfr59,Bfr123,Bfr108,Bfr46,Bfr207,Bfr208,Bfr237,Bfr238,Bfr222,Bfr145,Bfr52],[3,97842552,1002732,18804204,9000300,21415515,64246545,133735380,31211434,5669098,56622780,9803604,4500000,6253878,82210833]⟩,⟨[Bfr43,Bfr21,Bfr4,Bfr6,Bfr7,Bfr59,Bfr123,Bfr108,Bfr46,Bfr207,Bfr208,Bfr237,Bfr238,Bfr222,Bfr200],[3,97842552,82210833,1002732,18804204,9000300,21415515,64246545,133735380,31211434,5669098,56622780,9803604,4500000,75956955]⟩,⟨[Bfr43,Bfr21,Bfr2,Bfr4,Bfr6,Bfr14,Bfr7,Bfr9,Bfr108,Bfr46,Bfr207,Bfr208,Bfr237,Bfr231,Bfr239],[3,50511522,140203500,6253878,1002732,9000300,803604,4500000,4500000,133735380,(-2619596),5669098,56622780,58942941,59746545]⟩,⟨[Bfr43,Bfr21,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr9,Bfr108,Bfr124,Bfr46,Bfr207,Bfr208,Bfr237,Bfr240],[12,319931970,72022757,97038269,4010928,36001200,3214416,18000000,18000000,58942941,146788444,225293380,22676392,32414582,152766794]⟩,⟨[Bfr43,Bfr21,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr107,Bfr123,Bfr111,Bfr108,Bfr46,Bfr241],[3,85137554,7080267,31311405,19057497,1002732,9000300,803604,4500000,11336846,15063016,9253893,35935155,20489820,5670448]⟩,⟨[Bfr43,Bfr21,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr107,Bfr45,Bfr108,Bfr76,Bfr242,Bfr122],[5,182424105,12160584,66888552,77311682,1671220,15000500,1339340,7500000,28345490,89786832,(-30486171),(-86354428),(-30486171),30126032]⟩,⟨[Bfr43,Bfr1,Bfr21,Bfr2,Bfr4,Bfr14,Bfr7,Bfr8,Bfr108,Bfr244,Bfr76,Bfr242,Bfr125,Bfr126,Bfr134],[1,5669098,36484821,11716522,2084626,3000100,267868,1500000,18975801,27998854,(-67416956),17304581,12779570,37857802,167122]⟩,⟨[Bfr43,Bfr21,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr108,Bfr244,Bfr76,Bfr242,Bfr202,Bfr203],[3,109454463,31397176,22057512,28311390,1002732,9000300,803604,4500000,5809123,30126032,(-100014308),5809123,(-5670448),(-17007294)]⟩,⟨[Bfr43,Bfr21,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr108,Bfr76,Bfr242,Bfr207,Bfr208,Bfr231],[3,19076367,61523208,22057512,28311390,1002732,9000300,803604,4500000,35935155,20489820,35935155,60250714,5669098,90378096]⟩,⟨[Bfr43,Bfr21,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr7,Bfr8,Bfr107,Bfr108,Bfr244,Bfr76,Bfr242,Bfr241],[3,109454463,31397176,22057512,28311390,1002732,9000300,803604,4500000,11336846,5809123,30126032,(-100014308),5809123,5670448]⟩,⟨[Bfr253,Bfr1,Bfr94,Bfr2,Bfr128,Bfr28,Bfr5,Bfr6,Bfr14,Bfr254,Bfr8,Bfr45,Bfr89,Bfr39],[1,4494213,57913,12348998,3944301,4279047,5865462,283687,1921436,175,960668,50,5879024,8438090]⟩,⟨[Bfr253,Bfr1,Bfr4,Bfr84,Bfr8,Bfr123,Bfr108,Bfr146,Bfr259,Bfr46,Bfr125,Bfr127,Bfr126,Bfr260,Bfr261],[2,8988426,3172830,2355560,1921336,20612140,62317730,35322884,21096052,56326184,11181573,567374,42186800,23793662,6369860]⟩,⟨[Bfr253,Bfr1,Bfr4,Bfr38,Bfr7,Bfr8,Bfr123,Bfr108,Bfr146,Bfr259,Bfr46,Bfr125,Bfr126,Bfr260,Bfr262],[3,13482639,4759245,851061,11527566,2882004,22123913,67222800,40785785,33320705,88022616,10453950,45949798,21093360,5764308]⟩,⟨[Bfr253,Bfr1,Bfr4,Bfr14,Bfr59,Bfr8,Bfr108,Bfr146,Bfr259,Bfr46,Bfr125,Bfr132,Bfr133,Bfr134,Bfr126],[2,8988426,3172830,3842522,350,1921336,33126651,56466442,77240511,33720961,17404664,5328998,24960783,283687,66253202]⟩,⟨[Bfr253,Bfr1,Bfr21,Bfr2,Bfr14,Bfr59,Bfr8,Bfr123,Bfr108,Bfr146,Bfr46,Bfr144,Bfr126,Bfr145,Bfr147],[6,26965278,6871460,81972486,11527566,1050,5764008,37117714,102842532,45568356,193066452,851061,57213908,9518490,104427984]⟩,⟨[Bfr253,Bfr1,Bfr3,Bfr53,Bfr28,Bfr5,Bfr6,Bfr7,Bfr59,Bfr8,Bfr45,Bfr89,Bfr111,Bfr108,Bfr117],[1,4494213,137339895,41616792,37482269,14303552,283687,3842522,1921436,960668,24765182,18319503,12382566,(-12382566),41641312]⟩,⟨[Bfr253,Bfr1,Bfr53,Bfr4,Bfr6,Bfr7,Bfr59,Bfr8,Bfr45,Bfr89,Bfr122,Bfr270,Bfr271,Bfr52],[1,4494213,25324921,1586415,283687,3842522,1921436,960668,50,4015951,7151776,1920986,26034476,60259082]⟩,⟨[Bfr253,Bfr1,Bfr94,Bfr3,Bfr28,Bfr5,Bfr6,Bfr7,Bfr59,Bfr8,Bfr45,Bfr89,Bfr110,Bfr272],[1,4494213,7913472,38279367,12717137,14303552,283687,3842522,1921436,960668,50,10406031,12382566,16876180]⟩,⟨[Bfr253,Bfr1,Bfr94,Bfr2,Bfr4,Bfr6,Bfr14,Bfr59,Bfr8,Bfr9,Bfr108,Bfr126,Bfr122,Bfr273,Bfr46],[2,8988426,11873874,61836420,3172830,567374,3842522,350,350,1920986,1920986,3841872,13343059,50147966,58681744]⟩]
private theorem Bfrk12:FQ.allOk 14 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr253,Bfr1,Bfr2,Bfr28,Bfr5,Bfr6,Bfr14,Bfr8,Bfr89,Bfr108,Bfr126,Bfr110,Bfr76,Bfr242,Bfr274],[1,4494213,41665832,4279047,5865462,283687,1921436,960668,26757593,8438090,16876130,20820656,(-20878569),8438090,350]⟩,⟨[Bfr253,Bfr1,Bfr94,Bfr2,Bfr4,Bfr9,Bfr123,Bfr108,Bfr126,Bfr46,Bfr127,Bfr32,Bfr147,Bfr261,Bfr274],[3,13482639,38246045,44214843,4759245,7136784,16179929,59931876,55143886,88022616,851061,4254780,69235212,9554790,10600020]⟩,⟨[Bfr253,Bfr1,Bfr94,Bfr2,Bfr4,Bfr100,Bfr9,Bfr108,Bfr126,Bfr125,Bfr46,Bfr127,Bfr32,Bfr261,Bfr196],[1,4494213,7355372,30918210,1586415,3533340,41637261,43055696,86111342,11539202,29340872,283687,40676593,3184930,78516666]⟩,⟨[Bfr253,Bfr1,Bfr94,Bfr2,Bfr4,Bfr38,Bfr7,Bfr9,Bfr123,Bfr108,Bfr126,Bfr46,Bfr32,Bfr147,Bfr262],[1,4494213,10857435,8213480,1586415,283687,3842522,1244180,4636811,15438300,12329306,29340872,283512,14000420,1921436]⟩,⟨[Bfr253,Bfr1,Bfr4,Bfr7,Bfr108,Bfr124,Bfr126,Bfr125,Bfr46,Bfr127,Bfr35,Bfr286,Bfr196,Bfr287,Bfr260],[2,8988426,3172830,5673040,2836870,12367284,55142776,12359353,58681744,567374,1921336,39445312,42296884,6369860,21438102]⟩,⟨[Bfr253,Bfr1,Bfr4,Bfr38,Bfr7,Bfr9,Bfr89,Bfr108,Bfr124,Bfr126,Bfr125,Bfr46,Bfr286,Bfr196,Bfr262],[1,4494213,1586415,283687,3842522,960668,6070452,1244355,5638873,25044152,7000210,23270420,11427918,16499767,1921436]⟩,⟨[Bfr253,Bfr1,Bfr4,Bfr38,Bfr9,Bfr89,Bfr108,Bfr124,Bfr126,Bfr125,Bfr46,Bfr286,Bfr196,Bfr292,Bfr293],[1,4494213,1586415,283687,960668,6070452,1244355,5638873,25044152,7000210,23270420,11427918,16499767,3842522,1921436]⟩,⟨[Bfr253,Bfr1,Bfr3,Bfr4,Bfr38,Bfr7,Bfr9,Bfr89,Bfr108,Bfr126,Bfr125,Bfr127,Bfr178,Bfr294,Bfr295],[90,404479170,21977688237,142777350,883903407,96040300,86460120,24618366717,13526374524,27052744548,4255648808,9607180,23152103080,867978757,12507975097]⟩,⟨[Bfr253,Bfr1,Bfr4,Bfr38,Bfr7,Bfr9,Bfr89,Bfr108,Bfr124,Bfr126,Bfr46,Bfr127,Bfr294,Bfr296,Bfr147],[2538,11406312594,4026321270,2250330951,2708336460,2438175384,36928254061,5083776740,9127682312,46678155828,37538879075,270922476,1801255821,959341975,58612631760]⟩,⟨[Bfr253,Bfr1,Bfr94,Bfr2,Bfr4,Bfr38,Bfr7,Bfr9,Bfr108,Bfr126,Bfr46,Bfr127,Bfr178,Bfr147,Bfr297],[9,40447917,186313649,228897475,14277735,1592465,9604030,8646012,15042067,30083684,264067848,960718,126485161,156746756,139274121]⟩,⟨[Bfr253,Bfr1,Bfr94,Bfr2,Bfr4,Bfr7,Bfr9,Bfr108,Bfr124,Bfr126,Bfr46,Bfr127,Bfr147,Bfr298,Bfr287],[4,17976852,58944826,49864495,6345660,11346080,3842672,9516412,14761669,78079300,117363488,1134748,92313616,3415589,12739720]⟩,⟨[Bfr253,Bfr1,Bfr94,Bfr2,Bfr4,Bfr38,Bfr9,Bfr108,Bfr124,Bfr126,Bfr46,Bfr127,Bfr147,Bfr298,Bfr299],[4,17976852,52137178,20364687,6345660,1134608,3842672,4977980,13627061,64464004,117363488,140,56006160,11357845,7683224]⟩,⟨[Bfr253,Bfr1,Bfr94,Bfr2,Bfr4,Bfr14,Bfr59,Bfr9,Bfr108,Bfr183,Bfr126,Bfr125,Bfr46,Bfr132,Bfr134],[2,8988426,6200834,49921566,3172830,3842522,350,1921336,34087319,23656073,68174538,17404664,58681744,29329113,283687]⟩,⟨[Bfr253,Bfr1,Bfr2,Bfr4,Bfr14,Bfr59,Bfr9,Bfr108,Bfr183,Bfr126,Bfr125,Bfr46,Bfr177,Bfr144,Bfr32],[6,26965278,442189190,9518490,11527566,1050,215781126,207270516,385993896,414540732,52213992,322257478,129191026,851061,210017118]⟩,⟨[Bfr253,Bfr1,Bfr21,Bfr4,Bfr14,Bfr59,Bfr45,Bfr108,Bfr46,Bfr144,Bfr35,Bfr286,Bfr147,Bfr302,Bfr303],[1,4494213,754635747,1586415,1921261,175,309182150,(-154591050),338522972,15459105,960668,142208484,630095124,478076702,30634523]⟩,⟨[Bfr253,Bfr1,Bfr2,Bfr4,Bfr14,Bfr59,Bfr45,Bfr183,Bfr46,Bfr35,Bfr147,Bfr304,Bfr302,Bfr195],[1,4494213,30918210,1586415,1921261,175,50,12382566,29340872,960668,11730924,18319503,14303552,283687]⟩,⟨[Bfr253,Bfr1,Bfr2,Bfr4,Bfr14,Bfr59,Bfr9,Bfr108,Bfr126,Bfr125,Bfr46,Bfr177,Bfr144,Bfr310,Bfr179],[6,26965278,184859926,9518490,11527566,1050,215781126,207270516,414540732,52213992,193592846,526394,851061,385993896,210017118]⟩,⟨[Bfr253,Bfr1,Bfr2,Bfr4,Bfr14,Bfr59,Bfr9,Bfr108,Bfr124,Bfr126,Bfr46,Bfr177,Bfr144,Bfr176,Bfr315],[6,26965278,112692622,9518490,11527566,1050,12943182,4432572,19681992,87592812,206714174,13647722,851061,104427984,7179174]⟩,⟨[Bfr253,Bfr1,Bfr2,Bfr4,Bfr14,Bfr59,Bfr108,Bfr126,Bfr125,Bfr46,Bfr144,Bfr270,Bfr320,Bfr321,Bfr113],[2,8988426,61269046,3172830,3842522,350,69090172,138180244,17404664,64355484,283687,526394,71927042,1921336,129191026]⟩,⟨[Bfr253,Bfr1,Bfr21,Bfr4,Bfr14,Bfr59,Bfr9,Bfr108,Bfr124,Bfr126,Bfr46,Bfr144,Bfr176,Bfr270,Bfr322],[80,359537040,1608734138,126913200,153700880,14000,76853440,(-362529710),477116034,1183400716,3226036060,43938315,2696006520,1280388566,65181670]⟩,⟨[Bfr253,Bfr1,Bfr2,Bfr4,Bfr14,Bfr59,Bfr9,Bfr108,Bfr124,Bfr126,Bfr46,Bfr176,Bfr270,Bfr323,Bfr324],[7,31459491,53312195,11104905,13448827,1225,6724676,(-62990411),32623055,4511048,205386104,82116468,106804669,69715087,1985809]⟩,⟨[Bfr253,Bfr1,Bfr2,Bfr4,Bfr14,Bfr59,Bfr9,Bfr108,Bfr126,Bfr125,Bfr46,Bfr177,Bfr144,Bfr110,Bfr325],[6,26965278,442189190,9518490,11527566,1050,215781126,207270516,414540732,52213992,322257478,129191026,851061,385993896,210017118]⟩,⟨[Bfr253,Bfr1,Bfr2,Bfr4,Bfr14,Bfr59,Bfr34,Bfr45,Bfr108,Bfr125,Bfr46,Bfr177,Bfr144,Bfr326,Bfr327],[6,26965278,184859926,9518490,11527566,1050,170212770,357447060,(-178723380),52213992,193592846,526394,851061,175976778,385993896]⟩,⟨[Bfr253,Bfr1,Bfr2,Bfr4,Bfr14,Bfr38,Bfr59,Bfr9,Bfr108,Bfr124,Bfr126,Bfr125,Bfr46,Bfr177,Bfr328],[12,53930556,11351197,19036980,23055132,3404244,2100,11528016,14932260,82882023,361392012,84002520,432227642,80137178,76077735]⟩,⟨[Bfr253,Bfr1,Bfr94,Bfr4,Bfr14,Bfr59,Bfr9,Bfr89,Bfr123,Bfr108,Bfr124,Bfr126,Bfr125,Bfr46,Bfr201],[1,4494213,16072978,1586415,1921261,175,960668,15715810,8831331,28873096,2836520,33766898,11539202,13625062,283687]⟩,⟨[Bfr253,Bfr1,Bfr2,Bfr4,Bfr14,Bfr38,Bfr8,Bfr89,Bfr108,Bfr183,Bfr126,Bfr125,Bfr76,Bfr242,Bfr274],[1,4494213,84166243,1586415,1921436,283687,960668,62042330,29438720,55821706,58877390,7000210,(-32701458),29155033,350]⟩,⟨[Bfr253,Bfr94,Bfr2,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr84,Bfr8,Bfr123,Bfr108,Bfr244,Bfr202,Bfr203],[3,22304775,19410097,29694190,12837141,17596386,851061,5764308,350,2882004,4493964,13481542,11832728,(-4495561),(-13482639)]⟩,⟨[Bfr253,Bfr94,Bfr2,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr84,Bfr8,Bfr123,Bfr108,Bfr244,Bfr207,Bfr208],[3,22304775,19410097,29694190,12837141,17596386,851061,5764308,350,2882004,4493964,13481542,11832728,(-1348),4494213]⟩,⟨[Bfr253,Bfr94,Bfr2,Bfr3,Bfr28,Bfr5,Bfr6,Bfr14,Bfr59,Bfr8,Bfr107,Bfr123,Bfr108,Bfr244,Bfr241],[3,22304425,19410447,29696640,12837141,17596386,851061,5763783,525,2882004,8987078,4493614,13480842,11833428,4495561]⟩]
private theorem Bfrk13:FQ.allOk 14 Bfrc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointE64_0_63:EvenRules53 64 ⟨48819126,46734500,-44578460,18874260,18147647,-36484871,-21415515,1500000,5669098,50,334244,100,93800,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un yn erz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pos h.pay.pole.1 un ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pos h.pay.pole.1 un ay erz d0x0 d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 5 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ya az d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 7 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 5 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 9 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 un ay erz az d1x1 d1x2 d1x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 10 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d1x3 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 h.pay.floor un ay ez erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 1 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ue yn hg d2x0 d3x0 d4x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 2 ζ h.q.hc h.q.he.2 h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg d1x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.hv.1 h.q.hv.2 h.b0 h.so re ie d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 3 ζ h.q.hc h.q.he.2 h.bi h.pay.pos un ut yn hg d1x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.hv.1 h.q.hv.2 hw d2x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ut yn hg d2x0 d5x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos un ut yn hg d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 2 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos un ut yn hg d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 7 ζ h.q.hc h.q.he.2 h.bi h.pay.pos un ut yn hg d1x0 d2x0 d3x0 d5x0 d6x0
       ·rcases step53 r (3) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 8 ζ h.q.hc h.q.he.2 h.so h.pay.pos un ut yn hg hw d1x0 d2x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos un ut yn hg hw d4x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos un ut yn hg d1x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 2 h.q.hv.1 h.q.hv.2 hw d0x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg hw d0x0 d5x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hg d1x0 d1x2 d1x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hg d1x0 d1x2 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg d0x0 d1x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 3 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 un yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.pay.pole.1 av yn ay rb hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hg d0x0 d3x0 d3x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 4 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 19 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.pay.pole.1 h.pay.floor un av yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 av yn ay rb hg ie hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 21 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hg d3x0 d4x0 d5x0 d5x3
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 23 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 un yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg hw d5x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 r (50) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0
    ·rcases step53 w (77) with d3x0|d3x0
     ·rcases step53 i (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 25 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay cm hg high.eq d0x0 d3x0 d5x0
      ·rcases splitMultiple53 hb0 (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 26 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm hg la high.eq d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 27 ζ h.q.he.2 h.bi h.pay.pos un ut yn cm hg d0x0 d2x0 d3x0 d4x0 d5x0
     ·rcases step53 k (37) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 5 h.q.hv.1 h.q.hv.2 h.b0 h.so d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 1 h.q.he.2 d1x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 28 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ay cm hg high.eq d1x0 d5x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 29 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.floor un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 30 ζ h.q.hc h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d3x3 d4x0
     ·rcases step53 b (0) with d4x0|d4x0
      ·rcases step53 i (0) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 lm high.eq high.w2 d1x0 d2x0 d3x1 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk11 31 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d3x3 d4x0 d6x0 d7x0
        ·rcases step53 p (147) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 0 ay high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d3x3 d6x0 d7x0 d8x0
          ·rcases step53 a (4) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 high.eq high.w5 d0x0 d1x0 d2x0 d3x3 d5x0 d6x0 d7x0 d9x0
           ·rcases step53 r (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 hg high.eq high.w5 d0x0 d3x1 d5x0 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 h.q.he.2 d10x0 d11x0
             ·rcases step53 p (121) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 1 ay high.eq high.w5 d0x0 d1x0 d2x0 d3x3 d5x0 d11x0 d12x0 d13x0
               ·rcases step53 k (54) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d3x3 d5x0 d12x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 0 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d3x3 d4x0 d14x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 1 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x3 d4x0 d11x0 d13x0
               ·rcases step53 k (54) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 3 ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d5x0 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 2 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq high.w5 d0x0 d2x0 d3x3 d4x0 d12x0 d14x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 3 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x3 d4x0 d6x0 d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 4 ya lm high.w5 d0x0 d1x0 d2x0 d3x1 d5x0 d8x0 d9x0
           ·rcases step53 a (4) with d10x0|d10x0
            ·rcases step53 p (154) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 5 h.q.he.2 high.eq d0x0 d2x0 d3x3 d5x0 d6x0 d9x0 d10x0 d11x0
             ·rcases step53 r (44) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 2 ya hg lm d0x0 d3x1 d6x0 d8x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 4 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un high.eq d0x0 d2x0 d4x0 d8x0 d9x0 d10x0 d11x0 d12x0
            ·rcases step53 r (45) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 hg high.eq high.w5 d0x0 d3x1 d5x0 d10x0 d11x0
             ·rcases splitGap53 h.q.hp (by decide) (22) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 h.q.he.2 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 5 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d7x0 d12x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.he.2 d0x0 d3x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 2 h.q.he.2 h.bi d0x0 d3x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d3x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d3x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn lm la high.eq d0x0 d2x0 d2x1
    ·rcases step53 w (256) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 8 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 un yn la high.eq d2x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 9 ζ h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un yn d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
     ·rcases step53 k (128) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.hv.1 h.q.hv.2 ay ie lm high.eq d2x0 d3x0 d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 6 h.q.hv.1 h.b0 h.so d3x0 d4x0 d6x0
        ·rcases step53 w (257) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (7) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 10 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ut ay high.eq d2x0 d2x1 d3x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 11 ζ h.q.he.2 h.bi h.pay.pos un ut ya high.eq d0x0 d2x0 d2x1 d5x0 d6x0 d7x0 d8x0
         ·rcases step53 k (127) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 7 h.q.hv.1 h.q.hv.2 h.b0 h.so d7x0 d8x0
          ·rcases step53 r (129) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 3 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d7x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (64) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 12 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ut ay high.eq d2x0 d2x1 d4x0 d10x0
      ·rcases splitGap53 h.q.hp (by decide) (64) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.hv.1 h.q.hv.2 ay ie lm high.eq d2x0 d3x0 d6x0
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 4 h.q.he.2 ya lm high.w5 d3x0 d5x0 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 13 ζ h.q.he.2 h.pay.pos un ut lm high.eq d0x0 d2x0 d2x1 d4x0 d5x0 d6x0 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 14 ζ h.q.he.2 h.bi h.pay.pos un ut lm high.eq d0x0 d2x0 d2x1 d4x0 d5x0 d6x0 d7x0
       ·rcases step53 w (258) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 15 ζ h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 un ay high.eq d0x0 d2x0 d2x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 16 ζ h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 un ay high.eq high.w5 d0x0 d2x0 d2x1 d4x0 d6x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 17 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 18 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm hg high.eq d0x0 d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x4 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn high.eq high.w2 d0x0 d0x1 d1x0 d2x0 d3x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 2 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 ie high.w2 d0x0 d0x1 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 ie high.w2 d0x0 d0x1 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 20 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 5 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 21 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn high.eq d0x0 d0x1 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 22 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm high.eq high.w2 d0x0 d0x1 d2x1
theorem pointE64_1_63:EvenRules53 64 ⟨32504625,30918210,-29340872,11730924,12382566,-24112891,-14303552,960668,4494213,30049828,283687,100,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 14 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos yn ay ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 15 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut yn erz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 16 ζ h.q.hc h.q.hv.1 h.so h.pay.pos h.pay.pole.1 ut ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pos h.pay.pole.1 ut ay erz d0x0 d1x1 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 18 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 19 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 20 ζ h.q.hc h.q.hi h.so h.pay.pos h.pay.pole.1 ut ay ez erz az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 21 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut erz d0x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 20 ζ h.q.hc h.q.hi h.so h.pay.pos h.pay.pole.1 ut ay ez erz az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 21 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut erz d0x0 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 22 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut ay erz az d1x1 d1x2 d1x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 23 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d1x3 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 21 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut erz d0x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 24 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 25 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 h.pay.floor ut ay ez erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hK h.b0 h.so h.pay.pos h.pay.pole.1 uk yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 23 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos h.pay.pole.1 ur yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
  ·rcases step53 r (42) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 4 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.hv.1 h.q.hv.2 ie lm high.eq d3x0 d5x0 d6x0
        ·rcases splitGap53 h.modT (by decide) (5) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 24 ζ h.q.hc h.bi av yn lm high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 25 ζ h.q.hc h.bi h.pay.floor un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 26 ζ h.q.hc h.bi h.pay.pole.1 ut yn high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x2 d4x3 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 6 lm high.eq d0x0 d1x0 d3x0 d5x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 27 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut yn lm high.eq d0x0 d2x0 d4x3 d5x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.he.2 d2x0 d4x1 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 2 h.q.he.2 h.bi d2x0 d4x1 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 5 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 7 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 7 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 8 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d2x0 d2x1
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·rcases step53 k (37) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 28 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ut yn hg ie la high.eq d4x0
      ·rcases step53 i (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 7 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 29 ζ h.q.hc h.q.hv.2 h.bi h.pay.pos un ut yn hg ie d2x0 d3x0 d4x0 d5x0
     ·rcases step53 k (38) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 30 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos un ut yn hg ie d3x0 d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut yn ay high.eq d1x0 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 0 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 yn ie high.eq d1x0 d3x0 d5x0 d5x1 d5x5
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 8 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases splitGap53 h.modT (by decide) (5) with d7x0|d7x0
         ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi ay lm high.eq d1x0 d3x0 d4x1 d5x0 d6x0 d7x0 d8x0
          ·rcases step53 p (53) with d9x0|d9x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 8 h.q.hv.1 hg ie lm d0x0 d8x2 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 2 h.q.he.1 um ay high.eq d1x0 d2x0 d4x1 d5x0 d7x0 d9x0 d10x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 8 h.q.hv.1 hg ie lm d0x0 d8x2 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi um ay high.eq d1x0 d2x0 d3x0 d4x1 d5x0 d7x0 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay lm high.eq d1x0 d3x0 d5x0 d6x0 d7x0
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases step53 r (44) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 9 h.q.hv.1 ya hg ie lm d0x0 d5x0 d7x0
         ·rcases step53 T (20) with d8x0|d8x0
          ·rcases step53 k (52) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 10 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 4 ζ h.q.hc h.bi un high.eq high.w5 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0 d7x0 d8x0 d9x0
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·rcases splitGap53 h.modT (by decide) (5) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 5 ζ h.q.hc h.bi h.pay.floor un ay ie high.eq high.w5 d1x0 d2x0 d3x0 d6x0 d7x0 d10x0
           ·rcases splitGap53 h.modT (by decide) (4) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 3 um d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 6 ζ h.q.hc h.bi h.pay.floor ay ie high.eq high.w5 d1x0 d2x0 d3x0 d6x0 d7x0 d9x0 d10x0
        ·rcases step53 p (47) with d7x0|d7x0
         ·rcases step53 a (6) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 7 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ay ie high.eq d1x0 d2x0 d4x1 d6x0 d7x0 d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 11 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 8 ζ h.q.hc h.bi h.pay.floor un ay ie high.eq high.w5 d1x0 d3x0 d4x1 d7x0 d8x0 d9x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 11 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d6x0 d8x0
          ·rcases step53 w (88) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay high.eq d1x0 d3x0 d4x1 d6x0 d8x0 d9x0
           ·rcases step53 T (20) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay high.eq high.w5 d1x0 d3x0 d4x1 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor ay high.eq high.w5 d1x0 d3x0 d4x1 d8x0 d9x0 d10x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x3 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 12 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x0 d4x1 d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 1 h.q.hi d3x0 d4x1 d8x0
          ·rcases step53 p (151) with d9x0|d9x0
           ·rcases step53 a (4) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 9 h.q.he.2 high.eq d0x0 d1x0 d3x0 d4x1 d4x3 d7x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 13 h.q.he.2 hg high.eq high.w5 d3x0 d4x1 d6x0 d10x0
           ·rcases step53 w (87) with d10x0|d10x0
            ·rcases step53 p (154) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 14 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut hg high.eq d3x0 d4x3 d5x0 d6x0 d7x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut hg d0x0 d3x0 d5x0 d7x0 d8x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 9 h.q.he.2 high.w5 d1x0 d3x0 d4x1 d6x0 d10x0
        ·rcases step53 r (46) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 3 h.q.hi d3x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d1x0 d2x0 d3x0 d4x1 d4x3 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 14 h.q.he.2 ya hg high.eq high.w5 d8x0 d9x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.he.2 d3x0 d4x1 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 2 h.q.he.2 h.bi d3x0 d4x1 d10x0
           ·rcases step53 k (54) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 15 h.q.he.2 high.w5 d1x0 d2x0 d3x0 d4x1 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (25) with d11x0|d11x0
             ·rcases step53 a (14) with d12x0|d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d3x0 d4x1 d4x3 d10x0 d13x0
               ·rcases step53 r (50) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 4 h.q.he.2 ya hg high.eq high.w5 d3x0 d4x1 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut high.eq d1x0 d2x0 d3x0 d4x3 d11x0 d12x0 d13x0 d14x0
              ·rcases step53 p (69) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 19 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d3x0 d4x3 d10x0 d11x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 20 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d3x0 d10x0 d11x0 d12x0 d13x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 21 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d1x0 d2x0 d3x0 d4x1 d4x3 d11x0 d12x0
              ·rcases step53 w (93) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 22 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ya hg high.eq d2x0 d3x0 d4x1 d4x3 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 h.pay.floor ut ay high.eq high.w5 d1x0 d2x0 d3x0 d4x1 d13x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 24 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d1x0 d2x0 d3x0 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 24 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d1x0 d2x0 d3x0 d4x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 h.pay.floor yn ie high.eq d0x0 d1x0 d2x0 d3x0 d3x1 d3x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 26 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 av yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 27 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 av yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 28 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPointE6463
