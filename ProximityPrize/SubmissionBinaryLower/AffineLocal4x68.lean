import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53

set_option Elab.async false

set_option linter.all false

section
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr2:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr3:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr10:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr11:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr14:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr15:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1641972478 (.sub (.v 0) (.v 1))) (.mul 1206391106 (.v 1))) (.mul (-1732595221) (.v 2))) (.mul 335564549 (.v 3))) (.mul 1037468567 (.sub (.v 4) (.v 5)))) (.mul (-1373017116) (.v 6))) (.mul (-256374861) (.sub (.v 7) (.v 5)))) (.mul 31747378 (.v 8))) (.mul 27899254 (.v 9))) (.mul 41765130 (.v 10))) (.mul 386 (.v 11))) (.mul 54988949 (.v 12))) (.mul 5257072 (.v 13))) (.mul 48322500 (.v 14))) (.k 0)
private noncomputable def fr16:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 1024)) (.v 14)
private noncomputable def fr18:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 1024)
private noncomputable def fr19:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr20:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr21:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr24:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr25:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr26:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr27:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr28:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def fr29:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr30:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr32:FQ.R:=.le (.k (-1024)) (.v 12)
private noncomputable def fr33:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr35:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 14)
private noncomputable def fr36:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 13)
private noncomputable def fr37:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr38:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr39:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr40:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr42:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr43:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr44:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr46:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr47:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr48:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr50:FQ.R:=.le (.add (.sub (.v 2) (.mul 2 (.v 1))) (.k 1)) (.v 0)
private noncomputable def fr51:FQ.R:=.le (.v 0) (.sub (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr55:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr58:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr59:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 1024))
private noncomputable def fr60:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 1024))
private noncomputable def fr61:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 14)
private noncomputable def fr62:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 13)
private noncomputable def fr63:FQ.R:=.le (.mul 3 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr65:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 13)
private noncomputable def fr66:FQ.R:=.le (.mul 3 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr67:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr68:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def fr69:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr70:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr71:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-1024))
private noncomputable def fr72:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr73:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr74:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 1024))
private noncomputable def fr75:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr76:FQ.R:=.le (.add (.mul (-12) (.k 1024)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr77:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr78:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr79:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr80:FQ.R:=.le (.k (-1024)) (.v 13)
private noncomputable def fr81:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr82:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def fr83:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1641972478 (.sub (.v 0) (.v 1))) (.mul 1206391106 (.v 1))) (.mul (-1732595221) (.v 2))) (.mul 335564549 (.v 3))) (.mul 1037468567 (.sub (.v 4) (.v 5)))) (.mul (-1373017116) (.v 6))) (.mul (-256374861) (.sub (.v 7) (.v 5)))) (.mul 31747378 (.v 8))) (.mul 2404512491 (.v 6))) (.mul 27899254 (.v 9))) (.mul 41765130 (.v 10))) (.mul (-557198443) (.v 11))) (.mul 386 (.v 12))) (.mul 54988949 (.v 13))) (.mul 5257072 (.v 14))) (.mul 48322500 (.v 15))) (.k 0)
private noncomputable def fr84:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr86:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)
private noncomputable def fr87:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr88:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr90:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr91:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 14)
private noncomputable def fr92:FQ.R:=.eq (.v 0) (.k 1024)
private noncomputable def fr93:FQ.R:=.le (.mul 2 (.k 1024)) (.v 0)
private noncomputable def fr94:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr95:FQ.R:=.le (.mul 2 (.k 1024)) (.v 11)
private noncomputable def fr96:FQ.R:=.eq (.v 11) (.mul 3 (.k 1024))
private noncomputable def fr97:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr98:FQ.R:=.le (.mul 4 (.k 1024)) (.v 11)
private noncomputable def fr99:FQ.R:=.le (.mul 4 (.k 1024)) (.v 8)
private noncomputable def fr100:FQ.R:=.le (.mul 2 (.k 1024)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr101:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 1024)
private noncomputable def fr102:FQ.R:=.le (.mul 2 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr103:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 1024))) (.v 14)
private noncomputable def fr104:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr105:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr106:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 1024))
private noncomputable def fr107:FQ.R:=.le (.mul 3 (.k 1024)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr108:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def fr109:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr110:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 14)
private noncomputable def fr111:FQ.R:=.le (.mul 5 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr112:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr113:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 15)
private noncomputable def fr114:FQ.R:=.le (.mul (-5) (.k 1024)) (.v 14)
private noncomputable def fr115:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr116:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr117:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def fr118:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr119:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def fr120:FQ.R:=.le (.k 1024) (.v 0)
private noncomputable def fr121:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr122:FQ.R:=.le (.v 1) (.k 1024)
private noncomputable def fr123:FQ.R:=.le (.mul 0 (.k 1024)) (.v 15)
private noncomputable def fr124:FQ.R:=.le (.mul 2 (.k 1024)) (.v 13)
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.k 1024)) (.v 14)
private noncomputable def fr126:FQ.R:=.le (.v 17) (.mul 2 (.k 1024))
private noncomputable def fr127:FQ.R:=.le (.v 16) (.mul 2 (.k 1024))
private noncomputable def fr128:FQ.R:=.le (.v 1) (.mul 2 (.k 1024))
private noncomputable def fr129:FQ.R:=.le (.mul 9 (.k 1024)) (.v 14)
private noncomputable def fr130:FQ.R:=.le (.v 17) (.mul 3 (.k 1024))
private noncomputable def fr131:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def fr132:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 1024))
private noncomputable def fr133:FQ.R:=.le (.v 1) (.mul 3 (.k 1024))
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr135:FQ.R:=.le (.mul 6 (.k 1024)) (.v 15)
private noncomputable def fr136:FQ.R:=.le (.sub (.v 17) (.k 1024)) (.v 13)
private noncomputable def fr137:FQ.R:=.le (.mul 4 (.k 1024)) (.v 13)
private noncomputable def fr138:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr139:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr140:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr141:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr142:FQ.R:=.le (.sub (.v 18) (.k 1024)) (.v 13)
private noncomputable def fr143:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr144:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr145:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr146:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 1024))
private noncomputable def fr147:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr148:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr149:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 13)
private noncomputable def fr150:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr151:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 1024))
private noncomputable def fr152:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr153:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr154:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr155:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr156:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def fr157:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 1024))
private noncomputable def fr158:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr159:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr160:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr161:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 14)
private noncomputable def fr162:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 1024))
private noncomputable def fr163:FQ.R:=.le (.v 7) (.k 1126)
private noncomputable def fr164:FQ.R:=.le (.add (.k 1126) (.k 1)) (.v 7)
private noncomputable def fr165:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr166:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr167:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 1024))
private noncomputable def fr169:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 15)
private noncomputable def fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 1024))
private noncomputable def fr171:FQ.R:=.le (.v 4) (.k 716)
private noncomputable def fr172:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 1024))
private noncomputable def fr173:FQ.R:=.le (.add (.k 716) (.k 1)) (.v 4)
private noncomputable def fr174:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 358))
private noncomputable def fr175:FQ.R:=.le (.mul 2 (.add (.k 358) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr176:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 1024))
private noncomputable def fr177:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr178:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr179:FQ.R:=.le (.k 1024) (.v 7)
private noncomputable def fr180:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr181:FQ.R:=.le (.mul 2 (.add (.k 358) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr182:FQ.R:=.le (.v 4) (.k 718)
private noncomputable def fr183:FQ.R:=.le (.add (.k 718) (.k 1)) (.v 4)
private noncomputable def fr184:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr185:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr186:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr187:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr188:FQ.R:=.le (.k 1024) (.v 4)
private noncomputable def fr189:FQ.R:=.le (.v 2) (.k 682)
private noncomputable def fr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 1024))
private noncomputable def fr191:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr192:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 4)
private noncomputable def fr193:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def fr194:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr195:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 343))
private noncomputable def fr196:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 341))
private noncomputable def fr197:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr198:FQ.R:=.le (.v 3) (.k 853)
private noncomputable def fr199:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def fr200:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr201:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 341))
private noncomputable def fr202:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr203:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 344))
private noncomputable def fr204:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr205:FQ.R:=.le (.v 9) (.k 1310)
private noncomputable def fr206:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr207:FQ.R:=.le (.add (.k 1310) (.k 1)) (.v 9)
private noncomputable def fr208:FQ.R:=.le (.mul 4 (.add (.k 343) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr209:FQ.R:=.le (.mul 4 (.add (.k 344) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr210:FQ.R:=.le (.v 1) (.k 1379)
private noncomputable def fr211:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 1024))
private noncomputable def fr212:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr213:FQ.R:=.eq (.v 6) (.k 1024)
private noncomputable def fr214:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr215:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr216:FQ.R:=.le (.v 2) (.k 852)
private noncomputable def fr217:FQ.R:=.le (.add (.k 1379) (.k 1)) (.v 10)
private noncomputable def fr218:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 3)
private noncomputable def fr219:FQ.R:=.le (.mul 4 (.add (.k 343) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr220:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 1024))
private noncomputable def fr221:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def fr222:FQ.R:=.eq (.v 9) (.k 1024)
private noncomputable def fr223:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5))
private noncomputable def fr224:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr225:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr226:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 7)
private noncomputable def fr227:FQ.R:=.le (.v 2) (.k 853)
private noncomputable def fr228:FQ.R:=.le (.v 7) (.k 1328)
private noncomputable def fr229:FQ.R:=.le (.v 8) (.k 1364)
private noncomputable def fr230:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr231:FQ.R:=.le (.v 10) (.k 1364)
private noncomputable def fr232:FQ.R:=.le (.v 9) (.k 1328)
private noncomputable def fr233:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr234:FQ.R:=.le (.add (.k 1328) (.k 1)) (.v 9)
private noncomputable def fr235:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr236:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr237:FQ.R:=.le (.v 10) (.k 1371)
private noncomputable def fr238:FQ.R:=.le (.add (.k 1371) (.k 1)) (.v 10)
private noncomputable def fr239:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr240:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr241:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr242:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr243:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr244:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr245:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr246:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr247:FQ.R:=.le (.v 2) (.k 684)
private noncomputable def fr248:FQ.R:=.le (.add (.k 684) (.k 1)) (.v 4)
private noncomputable def fr249:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 6 (.k 1024))
private noncomputable def fr250:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr251:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 0)
private noncomputable def fr252:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def fr253:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr254:FQ.R:=.le (.v 1) (.k 684)
private noncomputable def fr255:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 342))
private noncomputable def fr256:FQ.R:=.le (.mul 2 (.add (.k 342) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr257:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr258:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr259:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr260:FQ.R:=.le (.k 1024) (.v 5)
private noncomputable def fr261:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr262:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr263:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr264:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr265:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr266:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr267:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr268:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr269:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr270:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr271:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr272:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr273:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr274:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr275:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr276:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr277:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr278:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr279:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr280:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr281:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 14)
private noncomputable def fr282:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr283:FQ.R:=.le (.mul 8 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr284:FQ.R:=.eq (.v 11) (.mul 2 (.k 1024))
private noncomputable def fr285:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 1024))
private noncomputable def fr286:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 1024))
private noncomputable def fr287:FQ.R:=.le (.mul 11 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr288:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 1024))
private noncomputable def fr289:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 1024))
private noncomputable def fr290:FQ.R:=.le (.mul 17 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr291:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1619647147 (.sub (.v 0) (.v 1))) (.mul 1213836835 (.v 1))) (.mul (-1739639154) (.v 2))) (.mul 311990426 (.v 3))) (.mul 1066839082 (.sub (.v 4) (.v 5)))) (.mul (-1378813508) (.v 6))) (.mul (-246957287) (.sub (.v 7) (.v 5)))) (.mul 30936499 (.v 8))) (.mul 28004643 (.v 9))) (.mul 41451442 (.v 10))) (.mul 100 (.v 11))) (.mul 56066504 (.v 12))) (.mul 26389885 (.v 13))) (.mul 18087676 (.v 14))) (.k 0)
private noncomputable def fr292:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr293:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr294:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 514))
private noncomputable def fr295:FQ.R:=.le (.mul 4 (.add (.k 514) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr296:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 6)) (.v 3)) (.v 5)
private noncomputable def fr297:FQ.R:=.le (.neg (.v 0)) (.v 2)
private noncomputable def fr298:FQ.R:=.le (.v 4) (.k (-10246))
private noncomputable def fr299:FQ.R:=.le (.v 5) (.k 40909)
private noncomputable def fr300:FQ.R:=.le (.add (.k (-10246)) (.k 1)) (.v 5)
private noncomputable def fr301:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 1024 (.k (-49)))
private noncomputable def fr302:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1023))
private noncomputable def fr303:FQ.R:=.le (.mul 1024 (.add (.k (-49)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr304:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr305:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1023))
private noncomputable def fr306:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1619647147 (.sub (.v 0) (.v 1))) (.mul 1213836835 (.v 1))) (.mul (-1739639154) (.v 2))) (.mul 311990426 (.v 3))) (.mul 1066839082 (.sub (.v 4) (.v 5)))) (.mul (-1378813508) (.v 6))) (.mul (-246957287) (.sub (.v 7) (.v 5)))) (.mul 30936499 (.v 8))) (.mul 5000 (.v 6))) (.mul 28004643 (.v 9))) (.mul 41451442 (.v 10))) (.mul (-570295036) (.v 11))) (.mul 100 (.v 12))) (.mul 56066504 (.v 13))) (.mul 26389885 (.v 14))) (.mul 18087676 (.v 15))) (.k 0)
private noncomputable def fr307:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 3))) (.k 66)) (.mul 3 (.add (.add (.v 7) (.mul 8 (.v 8))) (.mul 4 (.v 4))))
private noncomputable def fr308:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 1023))
private noncomputable def fr309:FQ.R:=.le (.v 4) (.add (.v 2) (.v 0))
private noncomputable def fr310:FQ.R:=.le (.v 6) (.k (-10246))
private noncomputable def fr311:FQ.R:=.le (.v 7) (.k 40913)
private noncomputable def fr312:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fr313:FQ.R:=.le (.v 6) (.k (-10247))
private noncomputable def fr314:FQ.R:=.le (.v 7) (.k 40920)
private noncomputable def fr315:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr316:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1024 (.k (-49)))
private noncomputable def fr317:FQ.R:=.le (.v 7) (.k (-10248))
private noncomputable def fr318:FQ.R:=.le (.add (.k (-10248)) (.k 1)) (.v 5)
private noncomputable def fr319:FQ.R:=.le (.v 7) (.k (-10247))
private noncomputable def fr320:FQ.R:=.le (.add (.k (-10247)) (.k 1)) (.v 5)
private noncomputable def fr321:FQ.R:=.le (.v 7) (.k (-10246))
private noncomputable def fr322:FQ.R:=.le (.add (.k 40909) (.k 1)) (.v 9)
private noncomputable def fr323:FQ.R:=.le (.mul 2 (.add (.k 1023) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr324:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr325:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr326:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr327:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr328:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr329:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr330:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr331:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def fr332:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr333:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 174))
private noncomputable def fr334:FQ.R:=.le (.mul 4 (.add (.k 174) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr335:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1679267813 (.sub (.v 0) (.v 1))) (.mul 1193952726 (.v 1))) (.mul (-1720828055) (.v 2))) (.mul 373218967 (.v 3))) (.mul 990131050 (.sub (.v 4) (.v 5)))) (.mul (-1363334017) (.v 6))) (.mul (-280940196) (.sub (.v 7) (.v 5)))) (.mul 44767992 (.v 8))) (.mul 27723197 (.v 9))) (.mul 38736239 (.v 10))) (.mul 100 (.v 11))) (.mul 50365977 (.v 12))) (.mul 10554982 (.v 13))) (.mul 38570102 (.v 14))) (.k 0)
private noncomputable def fr336:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr337:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def fr338:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr339:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr340:FQ.R:=.le (.k (-64)) (.v 12)
private noncomputable def fr341:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def fr342:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fr343:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr344:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr345:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr346:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr347:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr348:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr349:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr350:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr351:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def fr352:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr353:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr354:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr355:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr356:FQ.R:=.le (.v 7) (.k (-1))
private noncomputable def fr357:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 34))
private noncomputable def fr358:FQ.R:=.le (.v 3) (.k 15)
private noncomputable def fr359:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 3)
private noncomputable def fr360:FQ.R:=.le (.mul 4 (.add (.k 34) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr361:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr362:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr363:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fr364:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def fr365:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr366:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def fr367:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr368:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr369:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-64))
private noncomputable def fr370:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr371:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr372:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr373:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr374:FQ.R:=.le (.k (-64)) (.v 13)
private noncomputable def fr375:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fr376:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1679267813 (.sub (.v 0) (.v 1))) (.mul 1193952726 (.v 1))) (.mul (-1720828055) (.v 2))) (.mul 373218967 (.v 3))) (.mul 990131050 (.sub (.v 4) (.v 5)))) (.mul (-1363334017) (.v 6))) (.mul (-280940196) (.sub (.v 7) (.v 5)))) (.mul 44767992 (.v 8))) (.mul 1458679026 (.v 6))) (.mul 27723197 (.v 9))) (.mul 38736239 (.v 10))) (.mul (-527873361) (.v 11))) (.mul 100 (.v 12))) (.mul 50365977 (.v 13))) (.mul 10554982 (.v 14))) (.mul 38570102 (.v 15))) (.k 0)
private noncomputable def fr377:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fr378:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def fr379:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr380:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr381:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr382:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def fr383:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr384:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr385:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr386:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fr387:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr388:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr389:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 14)
private noncomputable def fr390:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def fr391:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr392:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr393:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr394:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr395:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def fr396:FQ.R:=.le (.mul (-5) (.k 64)) (.v 14)
private noncomputable def fr397:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr398:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr399:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fr400:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def fr401:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def fr402:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr403:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def fr404:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr405:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr406:FQ.R:=.le (.v 1) (.mul 2 (.k 64))
private noncomputable def fr407:FQ.R:=.le (.mul 9 (.k 64)) (.v 14)
private noncomputable def fr408:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def fr409:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fr410:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr411:FQ.R:=.le (.v 1) (.mul 3 (.k 64))
private noncomputable def fr412:FQ.R:=.le (.mul 6 (.k 64)) (.v 15)
private noncomputable def fr413:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def fr414:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def fr415:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr416:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr417:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr418:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr419:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr420:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr421:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def fr422:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr423:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr424:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr425:FQ.R:=.le (.mul (-9) (.k 64)) (.v 14)
private noncomputable def fr426:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr427:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def fr428:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def fr429:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def fr430:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def fr431:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr432:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fr433:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr434:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr435:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr436:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr437:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fr438:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr439:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 64))
private noncomputable def fr440:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr441:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 22))
private noncomputable def fr442:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr443:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr444:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr445:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr446:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr447:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def fr448:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 23))
private noncomputable def fr449:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr450:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr451:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr452:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr453:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 64))
private noncomputable def fr454:FQ.R:=.eq (.v 9) (.k 64)
private noncomputable def fr455:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 3)
private noncomputable def fr456:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 21))
private noncomputable def fr457:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 24))
private noncomputable def fr458:FQ.R:=.le (.v 7) (.k 27)
private noncomputable def fr459:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr460:FQ.R:=.le (.v 1) (.k 99)
private noncomputable def fr461:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr462:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr463:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def fr464:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fr465:FQ.R:=.le (.add (.k 99) (.k 1)) (.v 10)
private noncomputable def fr466:FQ.R:=.le (.v 9) (.k 27)
private noncomputable def fr467:FQ.R:=.le (.mul 4 (.add (.k 23) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr468:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def fr469:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fr470:FQ.R:=.le (.v 10) (.k 96)
private noncomputable def fr471:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 9)
private noncomputable def fr472:FQ.R:=.le (.add (.k 96) (.k 1)) (.v 10)
private noncomputable def fr473:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr474:FQ.R:=.le (.v 7) (.k 48)
private noncomputable def fr475:FQ.R:=.le (.v 8) (.k 84)
private noncomputable def fr476:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr477:FQ.R:=.le (.v 10) (.k 84)
private noncomputable def fr478:FQ.R:=.le (.v 9) (.k 48)
private noncomputable def fr479:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr480:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr481:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 9)
private noncomputable def fr482:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr483:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr484:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr485:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr486:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr487:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 4))
private noncomputable def fr488:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr489:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr490:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr491:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr492:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr493:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 8))
private noncomputable def fr494:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 6))
private noncomputable def fr495:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 21))
private noncomputable def fr496:FQ.R:=.le (.v 6) (.k 158)
private noncomputable def fr497:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def fr498:FQ.R:=.le (.v 9) (.k 185)
private noncomputable def fr499:FQ.R:=.le (.add (.k 185) (.k 1)) (.v 9)
private noncomputable def fr500:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr501:FQ.R:=.le (.mul (-8) (.k 64)) (.v 14)
private noncomputable def fr502:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr503:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def fr504:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def fr505:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def fr506:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr507:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr508:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr509:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr510:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr511:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr512:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr513:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 852798490 (.sub (.v 0) (.v 1))) (.mul 20939660 (.v 1))) (.mul (-907043819) (.v 2))) (.mul 192647041 (.v 3))) (.mul 260892369 (.sub (.v 4) (.v 5)))) (.mul (-437385501) (.v 6))) (.mul (-273752075) (.sub (.v 7) (.v 5)))) (.mul 2399376 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 93980740 (.v 11))) (.mul 10209092 (.v 12))) (.mul 10122906 (.v 10))) (.k 0)
private noncomputable def fr514:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr515:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr516:FQ.R:=.le (.v 3) (.k (-1))
private noncomputable def fr517:FQ.R:=.le (.add (.k (-1)) (.k 1)) (.v 3)
private noncomputable def fr518:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr519:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr520:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr521:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr522:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr523:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr524:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr525:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr526:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr527:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr528:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr529:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def fr530:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr531:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 12))
private noncomputable def fr532:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def fr533:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def fr534:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def fr535:FQ.R:=.le (.k 64) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr536:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-64))
private noncomputable def fr537:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr538:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 852798490 (.sub (.v 0) (.v 1))) (.mul 20939660 (.v 1))) (.mul (-907043819) (.v 2))) (.mul 192647041 (.v 3))) (.mul 260892369 (.sub (.v 4) (.v 5)))) (.mul (-437385501) (.v 6))) (.mul (-273752075) (.sub (.v 7) (.v 5)))) (.mul 2399376 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 93980740 (.v 11))) (.mul 923095711 (.v 6))) (.mul 10209092 (.v 12))) (.mul 10122906 (.v 10))) (.mul 6000 (.v 13))) (.k 0)
private noncomputable def fr539:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr540:FQ.R:=.le (.k 64) (.v 8)
private noncomputable def fr541:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 2))
private noncomputable def fr542:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 21))
private noncomputable def fr543:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr544:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr545:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr546:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr547:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr548:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr549:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 0)
private noncomputable def fr550:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 64 (.k 2))
private noncomputable def fr551:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 21))
private noncomputable def fr552:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr553:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def fr554:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def fr555:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr556:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr557:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 12)
private noncomputable def fr558:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 1))
private noncomputable def fr559:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def fr560:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 10)) (.v 7)) (.v 3))
private noncomputable def fr561:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 5))
private noncomputable def fr562:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def fr563:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 7)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr564:FQ.R:=.le (.v 8) (.k 99)
private noncomputable def fr565:FQ.R:=.le (.v 9) (.k 15)
private noncomputable def fr566:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr567:FQ.R:=.le (.v 10) (.k 99)
private noncomputable def fr568:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 25))
private noncomputable def fr569:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr570:FQ.R:=.le (.add (.v 0) (.mul 3 (.v 1))) (.v 2)
private noncomputable def fr571:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr572:FQ.R:=.le (.sub (.v 3) (.mul 2 (.v 1))) (.mul 4 (.k 0))
private noncomputable def fr573:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr574:FQ.R:=.le (.v 1) (.k 3)
private noncomputable def fr575:FQ.R:=.le (.v 10) (.k 3)
private noncomputable def fr576:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr577:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fr578:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 2)
private noncomputable def fr579:FQ.R:=.le (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 64 (.k 2))
private noncomputable def fr580:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr581:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr582:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr583:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fr584:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr585:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 21))
private noncomputable def fr586:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr587:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def fr588:FQ.R:=.le (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5))
private noncomputable def fr589:FQ.R:=.eq (.v 5) (.mul 2 (.k 64))
private noncomputable def fr590:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def fr591:FQ.R:=.le (.mul 4 (.k 64)) (.v 5)
private noncomputable def fr592:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr593:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 2))
private noncomputable def fr594:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr595:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr596:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def fr597:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def fr598:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr599:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fr600:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr601:FQ.R:=.le (.v 4) (.k 52)
private noncomputable def fr602:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def fr603:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 26))
private noncomputable def fr604:FQ.R:=.le (.mul 2 (.add (.k 26) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr605:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr606:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr607:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr608:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr609:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 1))
private noncomputable def fr610:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fr611:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr612:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr613:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr614:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr615:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 22))
private noncomputable def fr616:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 0))) (.v 6)) (.v 4)) (.v 7)
private noncomputable def fr617:FQ.R:=.le (.v 6) (.k 4)
private noncomputable def fr618:FQ.R:=.le (.v 7) (.k 23)
private noncomputable def fr619:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 5)) (.v 9)
private noncomputable def fr620:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 5))
private noncomputable def fr621:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 10)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr622:FQ.R:=.le (.v 8) (.k 96)
private noncomputable def fr623:FQ.R:=.le (.v 9) (.k 13)
private noncomputable def fr624:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 7)
private noncomputable def fr625:FQ.R:=.le (.add (.k 96) (.k 1)) (.v 8)
private noncomputable def fr626:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr627:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 8)
private noncomputable def fr628:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr629:FQ.R:=.le (.v 12) (.k 13)
private noncomputable def fr630:FQ.R:=.le (.v 7) (.k 88)
private noncomputable def fr631:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr632:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 4)
private noncomputable def fr633:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr634:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 22))
private noncomputable def fr635:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 22))
private noncomputable def fr636:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 23))
private noncomputable def fr637:FQ.R:=.le (.v 9) (.k 23)
private noncomputable def fr638:FQ.R:=.le (.mul 4 (.add (.k 23) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr639:FQ.R:=.le (.v 1) (.k 95)
private noncomputable def fr640:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 4)
private noncomputable def fr641:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 9)) (.v 6)) (.v 2))
private noncomputable def fr642:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 0))) (.v 6)) (.v 4)) (.v 8)
private noncomputable def fr643:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 2)
private noncomputable def fr644:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 1)
private noncomputable def fr645:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr646:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 2))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr647:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 4 (.v 7))) (.mul 10 (.v 3))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr648:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul 2 (.k 22))
private noncomputable def fr649:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 3))) (.mul 4 (.k 24))
private noncomputable def fr650:FQ.R:=.le (.v 8) (.k 17)
private noncomputable def fr651:FQ.R:=.le (.add (.k 95) (.k 1)) (.v 10)
private noncomputable def fr652:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fr653:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 2)
private noncomputable def fr654:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def fr655:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 12)
private noncomputable def fr656:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 12)
private noncomputable def fr657:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 12)
private noncomputable def fr658:FQ.R:=.le (.v 12) (.k 47)
private noncomputable def fr659:FQ.R:=.le (.v 8) (.k 6)
private noncomputable def fr660:FQ.R:=.le (.add (.k 6) (.k 1)) (.v 7)
private noncomputable def fr661:FQ.R:=.le (.v 8) (.k 83)
private noncomputable def fr662:FQ.R:=.le (.v 9) (.k 47)
private noncomputable def fr663:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr664:FQ.R:=.le (.v 12) (.k 45)
private noncomputable def fr665:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 10)
private noncomputable def fr666:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr667:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr668:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr669:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fr670:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr671:FQ.R:=.le (.v 3) (.k 54)
private noncomputable def fr672:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def fr673:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 24))
private noncomputable def fr674:FQ.R:=.le (.mul 2 (.add (.k 24) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr675:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 6))
private noncomputable def fr676:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr677:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr678:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr679:FQ.R:=.le (.v 2) (.k 50)
private noncomputable def fr680:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def fr681:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr682:FQ.R:=.le (.v 8) (.k 14)
private noncomputable def fr683:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 6)
private noncomputable def fr684:FQ.R:=.le (.v 2) (.k 54)
private noncomputable def fr685:FQ.R:=.le (.v 12) (.k 74)
private noncomputable def fr686:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 8)
private noncomputable def fr687:FQ.R:=.le (.add (.k 74) (.k 1)) (.v 12)
private noncomputable def fr688:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 8))
private noncomputable def fr689:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr690:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr691:FQ.R:=.le (.v 7) (.k 93)
private noncomputable def fr692:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 4)
private noncomputable def fr693:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr694:FQ.R:=.le (.v 5) (.k 18)
private noncomputable def fr695:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr696:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 5)) (.v 3)) (.v 6)
private noncomputable def fr697:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 5)
private noncomputable def fr698:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr699:FQ.R:=.le (.v 6) (.k 52)
private noncomputable def fr700:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 8)
private noncomputable def fr701:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 12)
private noncomputable def fr702:FQ.R:=.le (.v 3) (.k 55)
private noncomputable def fr703:FQ.R:=.le (.add (.k 55) (.k 1)) (.v 3)
private noncomputable def fr704:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 12)
private noncomputable def fr705:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def fr706:FQ.R:=.eq (.v 13) (.mul 2 (.k 64))
private noncomputable def fr707:FQ.R:=.eq (.v 13) (.mul 3 (.k 64))
private noncomputable def fr708:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def fr709:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 11)
@[reducible] private noncomputable def frc1000:List FQ.C:=[⟨[fr26,fr27],[1,1]⟩,⟨[fr379,fr380],[1,1]⟩]
private theorem frk1000:FQ.allOk 1 frc1000=true:=by decide +kernel
@[reducible] private noncomputable def frc2000:List FQ.C:=[⟨[fr5,fr219,fr204],[2,1,1]⟩,⟨[fr26,fr328,fr329],[1,1,1]⟩,⟨[fr399,fr121,fr400],[4,1,1]⟩,⟨[fr399,fr121,fr406],[4,1,1]⟩,⟨[fr399,fr121,fr411],[4,1,1]⟩,⟨[fr5,fr459,fr460],[2,1,1]⟩,⟨[fr327,fr328,fr204],[1,1,1]⟩,⟨[fr5,fr573,fr574],[2,1,1]⟩,⟨[fr26,fr328,fr598],[1,1,1]⟩,⟨[fr5,fr638,fr639],[2,1,1]⟩]
private theorem frk2000:FQ.allOk 2 frc2000=true:=by decide +kernel
@[reducible] private noncomputable def frc3000:List FQ.C:=[⟨[fr50,fr51],[1,1]⟩,⟨[fr385,fr386],[1,1]⟩,⟨[fr390,fr391],[1,1]⟩,⟨[fr5,fr695,fr204,fr197],[2,1,1,3]⟩,⟨[fr327,fr695,fr204,fr552],[2,1,1,3]⟩]
private theorem frk3000:FQ.allOk 3 frc3000=true:=by decide +kernel
@[reducible] private noncomputable def frc4000:List FQ.C:=[⟨[fr206,fr500,fr14,fr197,fr202],[2,1,2,1,3]⟩,⟨[fr570,fr5,fr571,fr572,fr552],[2,2,3,3,2]⟩]
private theorem frk4000:FQ.allOk 4 frc4000=true:=by decide +kernel
@[reducible] private noncomputable def frc5000:List FQ.C:=[⟨[fr486,fr487,fr33,fr488,fr489,fr490],[-1,1,2,2,1,4]⟩,⟨[fr582,fr583,fr549,fr584,fr585,fr202],[1,2,4,1,1,2]⟩]
private theorem frk5000:FQ.allOk 5 frc5000=true:=by decide +kernel
@[reducible] private noncomputable def frc6000:List FQ.C:=[⟨[fr264,fr277,fr5,fr278,fr202,fr266],[-3,1,1,1,2,1]⟩,⟨[fr185,fr186,fr187,fr22,fr11,fr443,fr444],[1,2,1,3,3,4,6]⟩,⟨[fr185,fr186,fr22,fr200,fr443,fr452,fr202],[1,3,3,3,4,6,5]⟩,⟨[fr185,fr186,fr22,fr11,fr443,fr485,fr202],[1,3,3,3,4,6,5]⟩,⟨[fr546,fr186,fr187,fr22,fr33,fr547,fr444],[1,2,1,3,3,4,6]⟩,⟨[fr548,fr549,fr33,fr547,fr550,fr551,fr552],[-2,2,2,4,1,4,4]⟩,⟨[fr546,fr186,fr22,fr355,fr547,fr452,fr202],[1,3,3,3,4,6,5]⟩,⟨[fr589,fr546,fr186,fr22,fr33,fr452,fr202],[-4,1,3,3,3,6,5]⟩,⟨[fr590,fr546,fr186,fr22,fr33,fr452,fr202],[-4,1,3,3,3,6,5]⟩,⟨[fr546,fr186,fr22,fr33,fr591,fr452,fr202],[1,3,3,3,4,6,5]⟩,⟨[fr631,fr632,fr186,fr22,fr633,fr634,fr202],[4,5,5,5,1,4,2]⟩,⟨[fr546,fr640,fr187,fr22,fr547,fr483,fr484],[1,3,3,3,4,2,8]⟩]
private theorem frk6000:FQ.allOk 6 frc6000=true:=by decide +kernel
@[reducible] private noncomputable def frc7000:List FQ.C:=[⟨[fr185,fr187,fr22,fr443,fr244,fr483,fr246,fr484],[1,3,3,4,3,2,3,8]⟩,⟨[fr586,fr186,fr22,fr587,fr423,fr588,fr452,fr202],[-1,2,3,2,2,1,3,1]⟩,⟨[fr264,fr586,fr277,fr186,fr423,fr452,fr202,fr266],[-5,-1,-1,1,2,3,3,1]⟩,⟨[fr611,fr187,fr22,fr423,fr612,fr483,fr613,fr484],[1,3,3,4,3,2,3,8]⟩,⟨[fr586,fr462,fr5,fr667,fr483,fr278,fr204,fr87],[3,6,8,1,9,3,4,6]⟩]
private theorem frk7000:FQ.allOk 7 frc7000=true:=by decide +kernel
@[reducible] private noncomputable def frc8000:List FQ.C:=[⟨[fr18,fr19,fr20,fr21,fr22,fr23,fr11,fr24,fr25],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr19,fr20,fr21,fr22,fr23,fr11,fr365,fr24,fr25],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr422,fr152,fr153,fr21,fr154,fr22,fr23,fr155,fr423],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr424,fr152,fr153,fr21,fr154,fr22,fr23,fr155,fr423],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr433,fr152,fr153,fr21,fr22,fr23,fr155,fr423,fr434],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr566,fr492,fr543,fr186,fr215,fr22,fr545,fr463],[6,4,2,4,2,6,3,6]⟩,⟨[fr566,fr578,fr5,fr440,fr579,fr580,fr204,fr274,fr43],[-2,6,8,4,3,4,4,8,2]⟩]
private theorem frk8000:FQ.allOk 8 frc8000=true:=by decide +kernel
@[reducible] private noncomputable def frc9000:List FQ.C:=[⟨[fr439,fr177,fr20,fr21,fr22,fr23,fr180,fr440,fr441,fr87],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr461,fr212,fr462,fr214,fr215,fr22,fr482,fr242,fr473,fr243],[-1,4,4,1,3,3,2,1,4,1]⟩,⟨[fr539,fr20,fr21,fr22,fr23,fr155,fr540,fr541,fr542,fr87],[-3,1,3,1,7,3,6,1,5,5]⟩,⟨[fr539,fr20,fr178,fr22,fr23,fr599,fr540,fr600,fr541,fr601],[-3,1,3,1,7,3,6,3,1,8]⟩,⟨[fr606,fr607,fr608,fr215,fr22,fr482,fr545,fr609,fr473,fr610],[4,4,1,3,3,2,2,1,4,1]⟩]
private theorem frk9000:FQ.allOk 9 frc9000=true:=by decide +kernel
@[reducible] private noncomputable def frc11000:List FQ.C:=[⟨[fr59,fr19,fr20,fr21,fr22,fr23,fr11,fr24,fr25],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr19,fr20,fr21,fr22,fr23,fr11,fr63,fr24,fr25],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr92,fr93],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr106,fr107],[1,1]⟩,⟨[fr120,fr121,fr122],[4,1,1]⟩,⟨[fr120,fr121,fr128],[4,1,1]⟩,⟨[fr120,fr121,fr133],[4,1,1]⟩,⟨[fr151,fr152,fr153,fr21,fr154,fr22,fr23,fr155,fr156],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr157,fr152,fr153,fr21,fr154,fr22,fr23,fr155,fr156],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr170,fr152,fr153,fr21,fr22,fr23,fr155,fr156,fr171],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr176,fr177,fr20,fr178,fr22,fr23,fr179,fr180,fr181,fr182],[1,-6,2,6,2,14,12,6,6,16]⟩,⟨[fr185,fr186,fr187,fr22,fr11,fr188,fr189],[1,2,1,3,3,4,6]⟩,⟨[fr185,fr186,fr22,fr188,fr200,fr201,fr202],[1,3,3,4,3,6,5]⟩,⟨[fr5,fr209,fr210],[2,1,1]⟩,⟨[fr211,fr212,fr213,fr214,fr186,fr215,fr22,fr216],[-3,12,8,4,8,4,12,12]⟩,⟨[fr220,fr221,fr222,fr223,fr224,fr22,fr33,fr225,fr226,fr227,fr228,fr229],[-139,316,584,92,292,292,80,80,8,236,8,32]⟩,⟨[fr211,fr212,fr213,fr214,fr215,fr22,fr241,fr242,fr227,fr243],[-1,4,4,1,3,3,2,1,4,1]⟩,⟨[fr185,fr187,fr22,fr188,fr244,fr245,fr246,fr247],[1,3,3,4,3,2,3,8]⟩,⟨[fr249,fr250,fr251,fr252,fr253,fr254],[1,-4,4,8,4,8]⟩,⟨[fr257,fr258,fr186,fr259,fr22,fr34,fr260,fr189],[-1,1,3,1,3,5,6,9]⟩,⟨[fr264,fr257,fr265,fr186,fr260,fr201,fr202,fr266],[-5,-1,-1,1,2,3,3,1]⟩,⟨[fr211,fr212,fr213,fr214,fr273,fr204,fr227,fr274],[-3,12,8,4,6,6,12,14]⟩,⟨[fr296,fr186,fr187,fr22,fr34,fr297,fr298,fr299],[1,38,1,39,1,8,4,1]⟩]
private theorem frk11000:FQ.allOk 11 frc11000=true:=by decide +kernel
@[reducible] private noncomputable def frc11001:List FQ.C:=[⟨[fr300,fr186,fr22,fr301,fr297,fr302,fr274],[4,4,4,1,4,4,4]⟩,⟨[fr307,fr186,fr22,fr297,fr308,fr309,fr87,fr310,fr311,fr312],[1,195,195,28,40,12,40,20,3,24]⟩,⟨[fr307,fr186,fr22,fr297,fr308,fr309,fr87,fr313,fr314,fr312],[1,195,195,28,40,12,40,20,3,24]⟩,⟨[fr318,fr186,fr22,fr301,fr297,fr302,fr274],[4,4,4,1,4,4,4]⟩,⟨[fr320,fr186,fr22,fr301,fr297,fr302,fr274],[4,4,4,1,4,4,4]⟩,⟨[fr453,fr221,fr454,fr223,fr455,fr224,fr22,fr33,fr226,fr456,fr457,fr458],[-30,180,140,55,19,21,21,6,3,49,12,3]⟩,⟨[fr461,fr212,fr462,fr214,fr186,fr215,fr22,fr463],[-3,12,8,4,8,4,12,12]⟩,⟨[fr453,fr221,fr454,fr223,fr224,fr22,fr33,fr225,fr226,fr473,fr474,fr475],[-139,316,584,92,292,292,80,80,8,236,8,32]⟩,⟨[fr461,fr491,fr492,fr186,fr493,fr22,fr494,fr495,fr274,fr496],[-10,25,50,42,15,42,1,5,20,2]⟩,⟨[fr461,fr212,fr462,fr214,fr273,fr204,fr473,fr274],[-3,12,8,4,6,6,12,14]⟩,⟨[fr543,fr186,fr22,fr34,fr544,fr545,fr495,fr444,fr274],[2,16,16,6,2,5,10,10,4]⟩,⟨[fr559,fr560,fr561,fr455,fr224,fr22,fr33,fr562,fr563,fr456,fr564,fr565],[140,180,55,19,21,21,30,60,3,49,12,3]⟩,⟨[fr606,fr607,fr616,fr186,fr215,fr22,fr482,fr545,fr617,fr618],[12,24,1,10,21,31,20,4,11,1]⟩,⟨[fr559,fr560,fr619,fr224,fr22,fr33,fr620,fr621,fr562,fr563,fr622,fr623],[1566,145,15,812,812,260,29,319,580,26,104,41]⟩,⟨[fr559,fr560,fr619,fr624,fr625,fr224,fr22,fr621,fr562,fr563,fr457,fr623],[19488,1624,177,203,330,9947,9947,4060,7308,330,1650,507]⟩,⟨[fr462,fr186,fr215,fr22,fr482,fr626,fr545,fr463],[8,4,6,10,2,2,5,10]⟩,⟨[fr559,fr560,fr624,fr224,fr22,fr33,fr621,fr562,fr563,fr635,fr636,fr637],[174,-15,35,63,63,8,51,80,4,59,16,4]⟩,⟨[fr641,fr454,fr642,fr643,fr644,fr645,fr646,fr647,fr648,fr649,fr650],[1015,4466,165,812,8120,340,609,170,2233,680,335]⟩,⟨[fr206,fr624,fr652,fr653,fr33,fr563,fr635,fr457,fr14,fr654,fr637],[48,5,5,40,2,1,5,4,48,20,1]⟩,⟨[fr462,fr652,fr186,fr215,fr22,fr626,fr545,fr463],[8,2,6,4,10,2,5,10]⟩,⟨[fr559,fr560,fr619,fr660,fr224,fr22,fr33,fr621,fr562,fr563,fr661,fr662],[19488,1624,177,203,9947,9947,3300,4060,7308,330,1320,507]⟩,⟨[fr462,fr186,fr215,fr22,fr663,fr626,fr545,fr473],[8,4,6,10,2,2,5,10]⟩,⟨[fr676,fr667,fr440,fr677,fr678,fr246,fr204,fr679,fr202],[-10,5,12,10,2,10,5,18,11]⟩,⟨[fr566,fr492,fr683,fr273,fr544,fr545,fr204,fr684,fr274],[-2,12,2,10,4,9,10,18,22]⟩]
private theorem frk11001:FQ.allOk 11 frc11001=true:=by decide +kernel
@[reducible] private noncomputable def frc11002:List FQ.C:=[⟨[fr586,fr462,fr692,fr667,fr693,fr204,fr202,fr694],[8,24,18,5,2,5,11,8]⟩,⟨[fr676,fr492,fr696,fr526,fr697,fr678,fr698,fr27,fr699],[8,96,9,49,1,20,36,379,9]⟩]
private theorem frk11002:FQ.allOk 11 frc11002=true:=by decide +kernel
@[reducible] private noncomputable def frc13000:List FQ.C:=[⟨[fr0,fr1,fr30,fr84,fr509,fr7,fr8,fr23,fr166,fr510,fr511,fr14,fr512,fr513],[1381142428,1749566000,3499060012,1846453460,78006,1127768880,122509104,3499558030,1977108629,28714506,1798048733,8135852500,28792512,12]⟩,⟨[fr0,fr30,fr84,fr514,fr7,fr8,fr23,fr33,fr11,fr34,fr515,fr516,fr513],[-558106755,1642778000,831858830,2399376,93980740,10209092,4063169501,818999124,37904270,1205392499,14921658,2029177374,1]⟩,⟨[fr0,fr1,fr517,fr514,fr5,fr7,fr8,fr11,fr34,fr515,fr14,fr518,fr513],[547504150,907043819,932798232,4798752,41879320,187961480,20418184,1889896178,32272817,29843316,1663717660,932763231,2]⟩,⟨[fr0,fr84,fr21,fr7,fr8,fr23,fr11,fr330,fr515,fr510,fr14,fr349,fr512,fr513],[115086535,153866788,291592668,93980740,10209092,16001,37904270,145805834,14921658,2399376,677992042,291579667,2399376,1]⟩,⟨[fr0,fr30,fr519,fr84,fr2,fr7,fr8,fr23,fr11,fr515,fr510,fr14,fr512,fr513],[-176525133,437398502,437430503,8060954,437417502,93980740,10209092,437433503,37904270,14921658,2399376,823797876,2399376,1]⟩,⟨[fr0,fr30,fr84,fr6,fr7,fr8,fr23,fr33,fr11,fr34,fr516,fr520,fr512,fr513],[-562905507,1642778000,831858830,14921658,93980740,10209092,4063169501,823797876,8060954,1205392499,2031576750,2399376,2399376,1]⟩,⟨[fr0,fr1,fr517,fr514,fr5,fr6,fr7,fr8,fr11,fr34,fr14,fr518,fr513],[547504150,907043819,932798232,4798752,41879320,29843316,187961480,20418184,1830209546,32272817,1663717660,932763231,2]⟩,⟨[fr0,fr1,fr521,fr84,fr2,fr6,fr7,fr8,fr11,fr522,fr14,fr520,fr512,fr513],[-2455607537,1730328998,1749635009,32272817,19213006,59686632,375922960,40836368,3492901812,1739967503,3295162503,1749565007,1749565007,4]⟩,⟨[fr0,fr84,fr21,fr6,fr7,fr8,fr23,fr11,fr330,fr14,fr520,fr349,fr512,fr513],[114286743,154666580,288393500,14921658,93980740,10209092,16001,8060954,146605626,677192250,2399376,290779875,2399376,1]⟩,⟨[fr0,fr30,fr519,fr84,fr2,fr6,fr7,fr8,fr23,fr11,fr14,fr520,fr512,fr513],[-178924509,434999126,437430503,8060954,439816878,14921658,93980740,10209092,439832879,8060954,823797876,2399376,2399376,1]⟩,⟨[fr0,fr30,fr84,fr523,fr524,fr6,fr7,fr8,fr23,fr11,fr14,fr525,fr512,fr513],[963987991,874771002,458325161,879607754,442203253,29843316,187961480,20418184,893984008,16121908,1205392499,446976003,4798752,2]⟩,⟨[fr0,fr526,fr5,fr6,fr7,fr8,fr11,fr510,fr527,fr14,fr197,fr43,fr512,fr513],[260892369,453539410,8079954,14921658,93980740,10209092,8060954,6429853,4030477,831858830,907043819,437385501,6429853,1]⟩,⟨[fr0,fr30,fr526,fr84,fr6,fr7,fr8,fr11,fr528,fr14,fr197,fr43,fr513],[260892369,4779752,427819998,12859706,14921658,93980740,10209092,8060954,2399376,818999124,850825243,432605749,1]⟩,⟨[fr272,fr354,fr21,fr514,fr6,fr7,fr8,fr11,fr355,fr69,fr14,fr292,fr513],[350042356,437385501,171707381,2399376,14921658,93980740,10209092,8060954,260892369,192647041,831858830,273752075,1]⟩,⟨[fr0,fr30,fr526,fr2,fr6,fr7,fr8,fr11,fr510,fr527,fr14,fr197,fr512,fr513],[76319283,429305547,461613365,445465455,29843316,187961480,20418184,16121908,12859706,8060954,1663717660,493851181,12859706,2]⟩,⟨[fr0,fr30,fr526,fr84,fr2,fr6,fr7,fr8,fr11,fr528,fr14,fr197,fr513],[89178989,442165253,423034247,25719412,432605749,29843316,187961480,20418184,16121908,4798752,1637998248,403833239,2]⟩,⟨[fr0,fr30,fr526,fr523,fr6,fr7,fr11,fr529,fr527,fr14,fr197,fr43,fr512,fr513],[465074209,193451272,511014723,350888367,14921658,93980740,8060954,5104546,55075937,831858830,713592547,218411499,57475313,1]⟩,⟨[fr272,fr354,fr530,fr523,fr21,fr514,fr6,fr7,fr11,fr355,fr69,fr529,fr14,fr513],[-243680617,823725542,580024835,236702525,943857781,4798752,29843316,187961480,16121908,930148418,556955237,10209092,1663717660,2]⟩,⟨[fr0,fr30,fr84,fr523,fr21,fr524,fr6,fr7,fr11,fr531,fr14,fr512,fr532,fr513],[5967204715,2471176626,713592547,6920992907,116716100,3176759461,89529948,563884440,48365724,30627276,4277560433,14396256,1562039079,6]⟩,⟨[fr0,fr30,fr533,fr84,fr523,fr6,fr7,fr8,fr23,fr11,fr14,fr525,fr512,fr513],[1043569476,1749542004,442203253,916650322,432605749,59686632,375922960,40836368,1787968016,32243816,2410784998,451748753,9597504,4]⟩,⟨[fr0,fr30,fr526,fr533,fr84,fr523,fr6,fr7,fr8,fr11,fr531,fr14,fr512,fr513],[174832098764,164264818316,96079354713,4889817699,48731133502,129097425923,5908976568,37216373040,466864400,3192137784,1787968016,280684963178,950152896,396]⟩,⟨[fr534,fr84,fr21,fr2,fr6,fr7,fr23,fr11,fr34,fr535,fr510,fr14,fr512,fr513],[20418184,56958276,1711942548,956507740,29843316,187961480,2038703494,16121908,102154922,217361501,25216936,1606759384,4798752,2]⟩,⟨[fr30,fr84,fr4,fr514,fr6,fr7,fr8,fr23,fr11,fr536,fr14,fr43,fr513],[865199500,310932744,285213332,4798752,29843316,187961480,20418184,294842838,16121908,260892369,1352784916,9571502,2]⟩]
private theorem frk13000:FQ.allOk 13 frc13000=true:=by decide +kernel
@[reducible] private noncomputable def frc14000:List FQ.C:=[⟨[fr84,fr78,fr3,fr514,fr5,fr6,fr7,fr8,fr33,fr11,fr537,fr14,fr40,fr538],[192647041,1043499474,72079054,4798752,273148549,29843316,187961480,20418184,94848575,88200962,12000,1471070619,354857109,2]⟩,⟨[fr553,fr554,fr555,fr446,fr21,fr7,fr11,fr556,fr557,fr558,fr449,fr14,fr197,fr512,fr538],[4743301232,6473667816,2050999600,4610622376,3087142344,563884440,349934724,1803032163,61254552,155488260,5271533620,4991152980,2355120570,14396256,6]⟩,⟨[fr553,fr554,fr555,fr534,fr446,fr464,fr7,fr11,fr557,fr449,fr14,fr567,fr197,fr512,fr538],[74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,19545916764,1792566501,134252970035,167203624830,4171012746,182315807619,482274576,201]⟩,⟨[fr553,fr554,fr555,fr534,fr446,fr464,fr7,fr11,fr557,fr568,fr449,fr14,fr197,fr512,fr538],[74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,11203891272,1792566501,4171012746,134252970035,167203624830,182315807619,482274576,201]⟩,⟨[fr553,fr554,fr555,fr534,fr446,fr464,fr21,fr7,fr11,fr569,fr449,fr14,fr197,fr512,fr538],[679592758,943765329,301979975,30627276,1704300467,822959331,1792566501,281942220,113712810,44764974,1789737881,2495576490,928564956,7198128,3]⟩,⟨[fr553,fr554,fr206,fr446,fr514,fr7,fr11,fr556,fr557,fr449,fr14,fr575,fr197,fr576,fr538],[4315766544,2157889272,1021952152,4955206792,4798752,187961480,220303748,601010721,20418184,1073511340,2685669812,51829420,1814087638,2055798352,2]⟩,⟨[fr553,fr554,fr534,fr446,fr21,fr514,fr7,fr11,fr556,fr557,fr449,fr14,fr197,fr576,fr538],[3071860464,1535936232,12957355,3866788972,1678893,4798752,187961480,90730198,393693041,7460829,1021681920,1663717660,1812408745,1485674732,2]⟩,⟨[fr553,fr554,fr446,fr21,fr514,fr6,fr7,fr11,fr556,fr577,fr449,fr14,fr197,fr576,fr538],[2682311824,1341161912,3219661152,386902544,4798752,29843316,187961480,16121908,396828881,10209092,971420420,1663717660,1427185094,1239070992,2]⟩,⟨[fr553,fr554,fr555,fr446,fr514,fr5,fr6,fr7,fr11,fr556,fr581,fr449,fr204,fr197,fr538],[2682287824,4636031256,1647434672,2034355616,14396256,113232372,89529948,563884440,48365724,1190486643,30627276,3336604892,4991152980,6054808434,6]⟩,⟨[fr554,fr78,fr592,fr514,fr6,fr7,fr8,fr23,fr11,fr12,fr537,fr593,fr594,fr14,fr538],[-1481370492,2727538832,1426588396,14396256,89529948,563884440,61254552,2991629502,48365724,54782096,2962776984,848647273,1613310824,2137976188,6]⟩,⟨[fr554,fr84,fr78,fr509,fr7,fr8,fr23,fr34,fr166,fr537,fr593,fr511,fr14,fr512,fr538],[-855639996,1839877052,3470357504,879633756,939807400,102090920,2639061278,1386744596,1508971984,1711339992,876641847,1359755404,6478711248,23993760,10]⟩,⟨[fr84,fr78,fr514,fr7,fr8,fr23,fr11,fr34,fr537,fr595,fr515,fr14,fr596,fr538],[273752075,526564490,2399376,93980740,10209092,714528971,37904270,220038089,6000,260892369,14921658,558106755,354857109,1]⟩,⟨[fr553,fr554,fr597,fr84,fr5,fr7,fr8,fr11,fr34,fr593,fr515,fr14,fr197,fr512,fr538],[9585504,4798752,879633756,16121908,9635504,187961480,20418184,75808540,971420420,263291745,29843316,1647595752,1749600006,4798752,2]⟩,⟨[fr84,fr78,fr514,fr7,fr8,fr23,fr11,fr34,fr537,fr595,fr44,fr14,fr596,fr538],[273752075,526564490,2399376,93980740,10209092,714528971,37904270,220038089,6000,260892369,14921658,558106755,354857109,1]⟩,⟨[fr553,fr554,fr597,fr78,fr514,fr5,fr6,fr7,fr8,fr11,fr595,fr593,fr14,fr576,fr538],[1736749260,868386630,997209834,3628175276,9597504,3711933916,59686632,375922960,40836368,32243816,1685334436,113310835,3327435320,868386630,4]⟩,⟨[fr553,fr554,fr602,fr84,fr21,fr6,fr7,fr8,fr23,fr11,fr593,fr603,fr14,fr512,fr538],[9585504,4798752,1264631672,309333160,576787000,29843316,187961480,20418184,32002,16121908,116686119,971420420,1354384500,4798752,2]⟩,⟨[fr553,fr554,fr84,fr78,fr6,fr7,fr8,fr23,fr11,fr34,fr604,fr593,fr14,fr512,fr538],[9585504,4798752,309333160,576787000,29843316,187961480,20418184,32002,16121908,687844672,293211252,116686119,1354384500,4798752,2]⟩,⟨[fr554,fr534,fr84,fr21,fr6,fr7,fr23,fr11,fr537,fr593,fr605,fr14,fr43,fr512,fr538],[-956507740,20418184,1038682952,705000936,29843316,187961480,2063920430,16121908,1913027480,764363175,981724676,625034708,971610748,4798752,2]⟩,⟨[fr553,fr554,fr555,fr534,fr476,fr78,fr7,fr11,fr34,fr557,fr527,fr14,fr197,fr512,fr538],[1950595124,2245650450,635167444,38872065,2362158246,1910539011,563884440,272190594,1789674193,22382487,174967362,4991152980,3531723903,189363618,6]⟩,⟨[fr553,fr554,fr436,fr78,fr7,fr11,fr614,fr556,fr557,fr615,fr438,fr14,fr197,fr512,fr538],[1854567024,106889672,1054759904,1029047448,187961480,116644908,410199920,601010721,20418184,51829420,864863732,1663717660,785040190,4798752,2]⟩,⟨[fr554,fr534,fr627,fr464,fr78,fr7,fr11,fr537,fr528,fr628,fr14,fr629,fr197,fr630,fr538],[-260892369,16888329,277780698,327753673,502598539,93980740,37904270,521790738,2399376,14921658,831858830,6679237,404445280,602197760,1]⟩,⟨[fr554,fr534,fr627,fr436,fr464,fr651,fr7,fr11,fr537,fr528,fr614,fr438,fr204,fr197,fr538],[-1108640975,51045460,1159686435,1602784104,1371598885,74608290,469903700,40304770,72045398,11996880,536316638,3552229786,4159294150,4535219095,5]⟩,⟨[fr554,fr534,fr655,fr627,fr464,fr7,fr11,fr537,fr528,fr628,fr438,fr14,fr197,fr630,fr538],[-23165619609,20939660,295542192,23186559269,6139575551,2913402940,1175032370,46331425218,74380656,462571398,15077956170,25787623730,28118358389,31735692574,31]⟩,⟨[fr534,fr656,fr627,fr436,fr464,fr7,fr11,fr537,fr528,fr628,fr438,fr14,fr197,fr630,fr538],[20939660,295542192,20939660,23165619609,6139575551,2913402940,1175032370,186000,74380656,462571398,15077956170,25787623730,28118358389,8570072965,31]⟩]
private theorem frk14000:FQ.allOk 14 frc14000=true:=by decide +kernel
@[reducible] private noncomputable def frc14001:List FQ.C:=[⟨[fr553,fr554,fr436,fr464,fr7,fr11,fr528,fr614,fr556,fr557,fr448,fr438,fr14,fr197,fr538],[5108657808,510454600,7283906896,5169231000,939807400,583224540,23993760,1021952152,420438105,102090920,259147100,7411461004,8318588300,9070438190,10]⟩,⟨[fr553,fr554,fr657,fr436,fr464,fr21,fr7,fr11,fr467,fr614,fr438,fr14,fr197,fr512,fr538],[1109374556,11996880,51045460,3202304377,963235205,1252065195,469903700,189521350,74608290,271352699,2971256448,4159294150,3283153900,11996880,5]⟩,⟨[fr553,fr554,fr534,fr78,fr7,fr23,fr11,fr442,fr556,fr557,fr14,fr658,fr512,fr659,fr538],[123481246536,61740683268,3994683629,119835201379,1879614800,101694324999,907301980,105753272100,19397370726,74608290,16637176600,3865110079,47987520,57324970669,20]⟩,⟨[fr553,fr554,fr534,fr476,fr78,fr7,fr11,fr614,fr556,fr557,fr14,fr664,fr197,fr512,fr538],[18307637284,1768158250,757688722,21990346762,32352882674,4511075520,2177524752,3692902196,240308411,179059896,39929223840,446712202,11185220638,115170048,48]⟩,⟨[fr553,fr554,fr534,fr476,fr665,fr78,fr7,fr11,fr614,fr557,fr14,fr658,fr197,fr512,fr538],[74522322714,7187463269,3171492521,92710468851,205978638,135373869659,19078090220,8694168502,15037153544,705779484,168867342490,1804826329,48756025598,487073328,203]⟩,⟨[fr553,fr554,fr534,fr476,fr78,fr7,fr11,fr34,fr442,fr614,fr557,fr14,fr197,fr512,fr538],[3324502112,275301260,64786775,3936930410,3475843955,939807400,453650990,3129810799,110265358,693489898,37304145,8318588300,5594594235,23993760,10]⟩,⟨[fr553,fr554,fr78,fr666,fr6,fr7,fr11,fr34,fr479,fr556,fr577,fr14,fr197,fr512,fr538],[1448039584,724025792,386902544,617136120,29843316,187961480,16121908,364214128,396832372,396828881,10209092,1663717660,1427185094,4798752,2]⟩,⟨[fr553,fr554,fr5,fr6,fr7,fr11,fr275,fr479,fr556,fr668,fr669,fr14,fr197,fr512,fr538],[1448039584,724025792,113841904,29843316,187961480,16121908,867508344,396832372,396828881,617136120,10209092,1663717660,2064459862,4798752,2]⟩,⟨[fr553,fr554,fr5,fr6,fr7,fr11,fr275,fr614,fr556,fr670,fr204,fr197,fr671,fr512,fr538],[1503346016,-97292168,504102800,29843316,187961480,16121908,470675972,424485588,636724891,10209092,1663717660,2488945450,479792020,4798752,2]⟩,⟨[fr553,fr554,fr672,fr5,fr6,fr7,fr11,fr275,fr614,fr670,fr673,fr204,fr197,fr512,fr538],[1211465476,-243230420,1984144405,3170431673,74608290,469903700,40304770,539965039,424489079,25522730,636724891,4159294150,5585638734,11996880,5]⟩,⟨[fr553,fr554,fr5,fr6,fr7,fr11,fr275,fr674,fr556,fr670,fr675,fr204,fr197,fr512,fr538],[9272026512,4636031256,11903222372,89529948,563884440,48365724,3423842992,8582358756,1190486643,30627276,4927907760,4991152980,9478651426,4942304016,6]⟩,⟨[fr553,fr554,fr680,fr5,fr6,fr7,fr11,fr681,fr556,fr670,fr594,fr204,fr197,fr682,fr538],[3090675504,1545343752,3423842992,1685178796,29843316,187961480,16121908,4798752,396828881,10209092,563056740,1663717660,2018269478,1647434672,2]⟩,⟨[fr553,fr554,fr672,fr6,fr7,fr11,fr614,fr670,fr594,fr204,fr685,fr197,fr43,fr512,fr538],[47128901612,-28688389390,147112684760,2387465280,15036918400,1289752640,26126660098,2907228955,91452250742,133097412800,4181003190,203271590140,77774455146,383900160,160]⟩,⟨[fr554,fr686,fr672,fr687,fr5,fr6,fr7,fr11,fr537,fr614,fr594,fr204,fr197,fr512,fr538],[-3185508745,3202304377,1348529287,71463644,867816160,104451606,657865180,56426678,2289640874,1020354654,5440680778,5823011810,6349306733,16795632,7]⟩,⟨[fr553,fr554,fr5,fr6,fr7,fr11,fr275,fr595,fr556,fr670,fr688,fr204,fr197,fr512,fr538],[9272026512,4636031256,11903222372,89529948,563884440,48365724,3423842992,8582358756,1190486643,30627276,4927907760,4991152980,9478651426,4942304016,6]⟩,⟨[fr554,fr5,fr6,fr7,fr11,fr275,fr537,fr689,fr556,fr670,fr690,fr204,fr197,fr691,fr538],[-1315442500,2060549956,29843316,187961480,16121908,187685580,2630897000,1218150332,396828881,10209092,1213351580,1663717660,2205955058,2860786252,2]⟩,⟨[fr553,fr554,fr519,fr700,fr701,fr6,fr7,fr11,fr614,fr556,fr204,fr197,fr702,fr512,fr538],[1049065600,-157699992,1653659212,162498744,20418184,29843316,187961480,16121908,341119396,500196419,1663717660,1814087638,615098756,4798752,2]⟩,⟨[fr553,fr554,fr534,fr519,fr700,fr703,fr5,fr6,fr7,fr11,fr614,fr204,fr197,fr512,fr538],[2209653102,-46108073,91881828,5614235342,159584285,2468877993,1949445682,134294922,845826660,72548586,575480812,7486729470,8163394371,21594384,9]⟩,⟨[fr553,fr554,fr555,fr78,fr6,fr7,fr23,fr11,fr34,fr614,fr556,fr704,fr14,fr512,fr538],[1727969576,1056370532,316493620,2437902144,29843316,187961480,623814506,16121908,107346752,220303748,601010721,20418184,1663717660,4798752,2]⟩,⟨[fr553,fr272,fr554,fr530,fr534,fr78,fr514,fr5,fr6,fr7,fr11,fr479,fr556,fr14,fr538],[2355620880,-1425991698,1177816440,1157398256,20418184,3240079336,4798752,2648994952,29843316,187961480,16121908,2248240732,274319777,1663717660,2]⟩,⟨[fr705,fr706,fr554,fr555,fr84,fr78,fr514,fr6,fr8,fr23,fr11,fr34,fr14,fr282,fr538],[-187961480,-62687160,187929480,62643160,192647041,698271871,4798752,29843316,20418184,322482913,16121908,335791709,1471070619,166927629,2]⟩,⟨[fr707,fr554,fr555,fr84,fr78,fr514,fr6,fr8,fr23,fr11,fr34,fr708,fr14,fr282,fr538],[-100000,563788440,187929480,577941123,2094815613,14396256,89529948,61254552,967448739,48365724,1007375127,187961480,4413211857,500782887,6]⟩,⟨[fr554,fr555,fr84,fr78,fr514,fr6,fr8,fr23,fr11,fr34,fr383,fr709,fr14,fr282,fr538],[187929480,62643160,192647041,698271871,4798752,29843316,20418184,322482913,16121908,335791709,62687160,125274320,1471070619,166927629,2]⟩]
private theorem frk14001:FQ.allOk 14 frc14001=true:=by decide +kernel
@[reducible] private noncomputable def frc15000:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[-671097098,548716401,1183878820,1013439011,32000,215432381,83530260,772,109977898,10514144,96645000,548684401,63494756,55798508,871162744,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr11,fr12,fr13,fr16,fr17,fr14,fr15],[-671097098,548716401,1183878820,1013439011,32000,215432381,83530260,109977898,10514144,548684401,63494756,55798508,772,96645000,871162744,2]⟩,⟨[fr30,fr67,fr32,fr4,fr5,fr7,fr12,fr13,fr68,fr69,fr44,fr70,fr71,fr14,fr72,fr15],[16476205392,2283304708,659867388,9373124472,14476501272,4632,380968536,334791048,579870000,1015816276,501181560,63084864,2923151109,5226976464,6087456644,12]⟩,⟨[fr30,fr67,fr32,fr4,fr5,fr12,fr13,fr16,fr17,fr69,fr44,fr70,fr71,fr14,fr72,fr15],[16476205392,2283304708,659867388,9373124472,14476501272,380968536,334791048,4632,579870000,1015816276,501181560,63084864,2923151109,5226976464,6087456644,12]⟩,⟨[fr30,fr73,fr67,fr32,fr4,fr5,fr7,fr12,fr13,fr69,fr44,fr70,fr74,fr14,fr72,fr15],[16476205392,579870000,2283304708,659867388,9373124472,14476501272,4632,380968536,334791048,1015816276,501181560,63084864,2343281109,5226976464,6087456644,12]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr291],[-311974426,310871864,558947713,508993931,16000,145879191,41451442,100,56066504,26389885,18087676,310855864,30936499,28004643,405810312,1]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr11,fr12,fr13,fr16,fr17,fr14,fr291],[-311974426,310871864,558947713,508993931,16000,145879191,41451442,56066504,26389885,310855864,30936499,28004643,100,18087676,405810312,1]⟩,⟨[fr30,fr67,fr32,fr4,fr5,fr7,fr12,fr13,fr68,fr69,fr44,fr70,fr71,fr14,fr72,fr291],[8272881048,1433776084,336399024,4919290770,7282925010,600,185618994,168027858,108526056,365588896,248708652,158339310,1125240693,2434861872,2988097382,6]⟩,⟨[fr30,fr67,fr32,fr4,fr5,fr12,fr13,fr16,fr17,fr69,fr44,fr70,fr71,fr14,fr72,fr291],[8272881048,1433776084,336399024,4919290770,7282925010,185618994,168027858,600,108526056,365588896,248708652,158339310,1125240693,2434861872,2988097382,6]⟩,⟨[fr30,fr73,fr67,fr32,fr4,fr5,fr7,fr12,fr13,fr69,fr44,fr70,fr74,fr14,fr72,fr291],[8272881048,108526056,1433776084,336399024,4919290770,7282925010,600,185618994,168027858,365588896,248708652,158339310,1016714637,2434861872,2988097382,6]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr335],[-746405934,412509729,1308318326,1005839979,32000,73715147,77472478,200,100731954,21109964,77140204,412477729,89535984,55446394,970630174,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr11,fr12,fr13,fr336,fr337,fr14,fr335],[-746405934,412509729,1308318326,1005839979,32000,73715147,77472478,100731954,21109964,412477729,89535984,55446394,200,77140204,970630174,2]⟩,⟨[fr30,fr67,fr340,fr4,fr5,fr7,fr12,fr13,fr368,fr69,fr44,fr70,fr369,fr14,fr72,fr335],[8180004102,625224928,302195862,4255145124,7163620356,600,268607952,166339182,231420612,759869650,232417434,63329892,1295206899,2911890522,3165085328,6]⟩,⟨[fr30,fr67,fr340,fr4,fr5,fr12,fr13,fr336,fr337,fr69,fr44,fr70,fr369,fr14,fr72,fr335],[8180004102,625224928,302195862,4255145124,7163620356,268607952,166339182,600,231420612,759869650,232417434,63329892,1295206899,2911890522,3165085328,6]⟩,⟨[fr30,fr370,fr67,fr340,fr4,fr5,fr7,fr12,fr13,fr69,fr44,fr70,fr371,fr14,fr72,fr335],[8180004102,231420612,625224928,302195862,4255145124,7163620356,600,268607952,166339182,759869650,232417434,63329892,1063786287,2911890522,3165085328,6]⟩]
private theorem frk15000:FQ.allOk 15 frc15000=true:=by decide +kernel
@[reducible] private noncomputable def frc16000:List FQ.C:=[⟨[fr28,fr29,fr1,fr30,fr31,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr37,fr14,fr15],[-892879621,69831886,935375458,1046145874,278657536,5711648072,219955796,1544,7688469586,1074369222,2479758476,126989512,193290000,21028288,41765130,1742325488,4]⟩,⟨[fr28,fr29,fr1,fr30,fr31,fr2,fr32,fr23,fr33,fr34,fr12,fr16,fr36,fr17,fr37,fr14,fr15],[-892879621,69831886,935375458,1046145874,278657536,5711648072,219955796,7688469586,1074369222,2479758476,126989512,1544,21028288,193290000,41765130,1742325488,4]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr7,fr23,fr33,fr12,fr35,fr36,fr37,fr38,fr39,fr14,fr40,fr15],[-2957966407,4060085286,4814402886,6626080840,659867388,4632,5395592486,1965128706,380968536,579870000,63084864,125295390,69831886,1673955240,5226976464,8836918160,12]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr23,fr33,fr12,fr16,fr36,fr17,fr37,fr38,fr39,fr14,fr40,fr15],[-2957966407,4060085286,4814402886,6626080840,659867388,5395592486,1965128706,380968536,4632,63084864,579870000,125295390,69831886,1673955240,5226976464,8836918160,12]⟩,⟨[fr28,fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr35,fr36,fr38,fr14,fr41,fr42,fr43,fr15],[-5572437277,6025213992,8740714668,659867388,713746812,501181560,4632,2677303512,380968536,579870000,63084864,111597016,5226976464,12125138640,13799093880,1152291652,12]⟩,⟨[fr28,fr1,fr30,fr32,fr5,fr6,fr11,fr12,fr16,fr36,fr17,fr38,fr14,fr41,fr42,fr43,fr15],[-5572437277,6025213992,8740714668,659867388,713746812,501181560,2677303512,380968536,4632,63084864,579870000,111597016,5226976464,12125138640,13799093880,1152291652,12]⟩,⟨[fr28,fr21,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr44,fr45,fr14,fr46,fr41,fr15],[-893549629,1559685792,5715668120,219955796,1544,4944670988,892434504,502592196,126989512,193290000,21028288,1562187412,55798508,1742325488,1395126892,557985080,4]⟩,⟨[fr28,fr21,fr2,fr32,fr23,fr33,fr34,fr12,fr16,fr36,fr17,fr44,fr45,fr14,fr46,fr41,fr15],[-893549629,1559685792,5715668120,219955796,4944670988,892434504,502592196,126989512,1544,21028288,193290000,1562187412,55798508,1742325488,1395126892,557985080,4]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr6,fr7,fr23,fr11,fr12,fr35,fr36,fr47,fr14,fr41,fr43,fr15],[-893549629,3124374824,443715632,1251787480,219955796,167060520,1544,2265659356,3124374824,126989512,193290000,21028288,55798508,1742325488,1673955240,393197988,4]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr6,fr23,fr11,fr12,fr16,fr36,fr17,fr47,fr14,fr41,fr43,fr15],[-893549629,3124374824,443715632,1251787480,219955796,167060520,2265659356,3124374824,126989512,1544,21028288,193290000,55798508,1742325488,1673955240,393197988,4]⟩,⟨[fr28,fr30,fr21,fr48,fr2,fr32,fr7,fr23,fr33,fr12,fr35,fr36,fr44,fr49,fr14,fr46,fr15],[-893549629,1171363044,388322748,836977620,4041712880,219955796,1544,2712730668,1171427044,126989512,193290000,21028288,1562187412,55798508,1742325488,1395126892,4]⟩,⟨[fr28,fr30,fr21,fr48,fr2,fr32,fr23,fr33,fr12,fr16,fr36,fr17,fr44,fr49,fr14,fr46,fr15],[-893549629,1171363044,388322748,836977620,4041712880,219955796,2712730668,1171427044,126989512,1544,21028288,193290000,1562187412,55798508,1742325488,1395126892,4]⟩,⟨[fr28,fr21,fr2,fr32,fr52,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr44,fr14,fr46,fr41,fr15],[-893549629,1559685792,5715668120,219955796,55798508,1544,4944670988,892434504,3013525056,126989512,193290000,21028288,1562187412,1742325488,1395126892,557985080,4]⟩,⟨[fr28,fr30,fr21,fr2,fr32,fr53,fr7,fr23,fr33,fr12,fr35,fr36,fr44,fr14,fr46,fr41,fr15],[-893549629,334385424,1225300368,3483727800,219955796,55798508,1544,1596760508,2008404664,126989512,193290000,21028288,1562187412,1742325488,1395126892,557985080,4]⟩,⟨[fr28,fr21,fr2,fr32,fr54,fr7,fr23,fr33,fr12,fr35,fr36,fr44,fr55,fr14,fr46,fr40,fr15],[-9829045919,15482588472,37256372284,2419513756,446388064,16984,13761143316,22092451304,1396884632,2126190000,231311168,17184061532,167395524,19165580368,15346395812,5528514156,44]⟩,⟨[fr28,fr30,fr21,fr2,fr32,fr56,fr7,fr23,fr33,fr12,fr35,fr36,fr44,fr14,fr46,fr41,fr15],[-2680648887,445171192,4233886184,10451183400,659867388,27899254,4632,4790281524,6025213992,380968536,579870000,63084864,4686562236,5226976464,4185380676,1115970160,12]⟩,⟨[fr28,fr21,fr2,fr32,fr57,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr44,fr14,fr46,fr41,fr15],[-2680648887,4679057376,11567153560,659867388,13949627,4632,7022221844,6025213992,670798968,380968536,579870000,63084864,4686562236,5226976464,4185380676,557985080,12]⟩,⟨[fr28,fr1,fr30,fr32,fr5,fr6,fr11,fr12,fr16,fr36,fr17,fr38,fr55,fr14,fr41,fr43,fr15],[-12913168015,30126069960,43703573340,3299336940,24267374880,2505907800,13386517560,1904842680,23160,315424320,2899350000,98015284,689954694,26134882320,53726146260,4611533770,60]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr5,fr6,fr7,fr11,fr12,fr35,fr36,fr58,fr14,fr41,fr43,fr15],[-893549629,2008404664,2641936916,135817320,219955796,1082251124,167060520,1544,892434504,126989512,193290000,21028288,55798508,1742325488,3905895560,426917024,4]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr5,fr6,fr11,fr12,fr16,fr36,fr17,fr58,fr14,fr41,fr43,fr15],[-893549629,2008404664,2641936916,135817320,219955796,1082251124,167060520,892434504,126989512,1544,21028288,193290000,55798508,1742325488,3905895560,426917024,4]⟩,⟨[fr60,fr29,fr1,fr30,fr31,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr61,fr62,fr37,fr14,fr15],[-892879621,69831886,935375458,1046145874,278657536,5711648072,219955796,1544,7688469586,1074369222,2479758476,126989512,193290000,21028288,41765130,1742325488,4]⟩,⟨[fr60,fr1,fr30,fr2,fr32,fr7,fr23,fr33,fr12,fr61,fr62,fr37,fr38,fr39,fr14,fr40,fr15],[-2957966407,4060085286,4814402886,6626080840,659867388,4632,5395592486,1965128706,380968536,579870000,63084864,125295390,69831886,1673955240,5226976464,8836918160,12]⟩,⟨[fr60,fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr61,fr62,fr38,fr14,fr41,fr42,fr43,fr15],[-5572437277,6025213992,8740714668,659867388,713746812,501181560,4632,2677303512,380968536,579870000,63084864,111597016,5226976464,12125138640,13799093880,1152291652,12]⟩,⟨[fr60,fr21,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr61,fr62,fr44,fr45,fr14,fr46,fr41,fr15],[-893549629,1559685792,5715668120,219955796,1544,4944670988,892434504,502592196,126989512,193290000,21028288,1562187412,55798508,1742325488,1395126892,557985080,4]⟩]
private theorem frk16000:FQ.allOk 16 frc16000=true:=by decide +kernel
@[reducible] private noncomputable def frc16001:List FQ.C:=[⟨[fr60,fr1,fr30,fr2,fr32,fr6,fr7,fr23,fr11,fr12,fr61,fr62,fr47,fr14,fr41,fr43,fr15],[-893549629,3124374824,443715632,1251787480,219955796,167060520,1544,2265659356,3124374824,126989512,193290000,21028288,55798508,1742325488,1673955240,393197988,4]⟩,⟨[fr60,fr30,fr21,fr48,fr2,fr32,fr7,fr23,fr33,fr12,fr61,fr62,fr44,fr49,fr14,fr46,fr15],[-893549629,1171363044,388322748,836977620,4041712880,219955796,1544,2712730668,1171427044,126989512,193290000,21028288,1562187412,55798508,1742325488,1395126892,4]⟩,⟨[fr60,fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr61,fr62,fr38,fr55,fr14,fr41,fr43,fr15],[-12913168015,30126069960,43703573340,3299336940,24267374880,2505907800,23160,13386517560,1904842680,2899350000,315424320,98015284,689954694,26134882320,53726146260,4611533770,60]⟩,⟨[fr60,fr1,fr30,fr2,fr32,fr5,fr6,fr7,fr11,fr12,fr61,fr62,fr58,fr14,fr41,fr43,fr15],[-893549629,2008404664,2641936916,135817320,219955796,1082251124,167060520,1544,892434504,126989512,193290000,21028288,55798508,1742325488,3905895560,426917024,4]⟩,⟨[fr29,fr1,fr30,fr2,fr32,fr7,fr64,fr23,fr33,fr12,fr65,fr61,fr66,fr37,fr14,fr40,fr15],[69831886,1353361762,1046145874,2813903292,219955796,1544,278657536,2450295098,656382918,126989512,21028288,193290000,892879621,41765130,1742325488,2897744780,4]⟩,⟨[fr1,fr30,fr2,fr32,fr7,fr23,fr33,fr12,fr65,fr61,fr66,fr37,fr38,fr39,fr14,fr40,fr15],[4060085286,4814402886,6626080840,659867388,4632,5395592486,1965128706,380968536,63084864,579870000,2957966407,125295390,69831886,1673955240,5226976464,8836918160,12]⟩,⟨[fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr65,fr61,fr66,fr38,fr14,fr41,fr42,fr43,fr15],[6025213992,8740714668,659867388,713746812,501181560,4632,2677303512,380968536,63084864,579870000,5572437277,111597016,5226976464,12125138640,13799093880,1152291652,12]⟩,⟨[fr21,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr65,fr61,fr44,fr66,fr45,fr14,fr46,fr41,fr15],[1559685792,5715668120,219955796,1544,4944670988,892434504,502592196,126989512,21028288,193290000,1562187412,893549629,55798508,1742325488,1395126892,557985080,4]⟩,⟨[fr1,fr30,fr2,fr32,fr6,fr7,fr23,fr11,fr12,fr65,fr61,fr66,fr47,fr14,fr41,fr43,fr15],[3124374824,443715632,1251787480,219955796,167060520,1544,2265659356,3124374824,126989512,21028288,193290000,893549629,55798508,1742325488,1673955240,393197988,4]⟩,⟨[fr30,fr21,fr48,fr2,fr32,fr7,fr23,fr33,fr12,fr65,fr61,fr44,fr66,fr49,fr14,fr46,fr15],[1171363044,388322748,836977620,4041712880,219955796,1544,2712730668,1171427044,126989512,21028288,193290000,1562187412,893549629,55798508,1742325488,1395126892,4]⟩,⟨[fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr65,fr61,fr66,fr38,fr55,fr14,fr41,fr43,fr15],[30126069960,43703573340,3299336940,24267374880,2505907800,23160,13386517560,1904842680,315424320,2899350000,12913168015,98015284,689954694,26134882320,53726146260,4611533770,60]⟩,⟨[fr1,fr30,fr2,fr32,fr5,fr6,fr7,fr11,fr12,fr65,fr61,fr66,fr58,fr14,fr41,fr43,fr15],[2008404664,2641936916,135817320,219955796,1082251124,167060520,1544,892434504,126989512,21028288,193290000,893549629,55798508,1742325488,3905895560,426917024,4]⟩,⟨[fr76,fr84,fr78,fr80,fr85,fr5,fr8,fr34,fr13,fr16,fr86,fr44,fr81,fr82,fr14,fr87,fr83],[63084864,2367757640,11320112092,659867388,12069419,9320407972,4632,1057832408,334791048,17176351444,579870000,501181560,11740882112,380968536,2859218824,8370761352,12]⟩,⟨[fr28,fr84,fr78,fr80,fr5,fr8,fr34,fr13,fr16,fr91,fr86,fr44,fr81,fr82,fr14,fr87,fr83],[177185173,2367757640,11320112092,659867388,9320407972,4632,1057832408,334791048,17176351444,63084864,579870000,501181560,11740882112,380968536,2859218824,8370761352,12]⟩,⟨[fr28,fr94,fr84,fr78,fr80,fr5,fr8,fr34,fr13,fr91,fr86,fr95,fr44,fr81,fr14,fr87,fr83],[177185173,-380968536,2367757640,11320112092,659867388,9320407972,4632,1057832408,334791048,63084864,579870000,17176351444,501181560,11740882112,2859218824,8370761352,12]⟩,⟨[fr28,fr96,fr84,fr78,fr80,fr5,fr8,fr34,fr13,fr91,fr86,fr97,fr44,fr81,fr14,fr87,fr83],[177185173,-17049361932,2367757640,11320112092,659867388,9320407972,4632,1057832408,334791048,63084864,579870000,126989512,501181560,11740882112,2859218824,8370761352,12]⟩,⟨[fr28,fr84,fr78,fr80,fr5,fr8,fr34,fr13,fr91,fr86,fr44,fr98,fr99,fr81,fr14,fr87,fr83],[177185173,2367757640,11320112092,659867388,9320407972,4632,1057832408,334791048,63084864,579870000,501181560,16795382908,380968536,11740882112,2859218824,8370761352,12]⟩,⟨[fr78,fr5,fr8,fr9,fr34,fr13,fr16,fr86,fr102,fr44,fr103,fr82,fr14,fr104,fr87,fr105,fr83],[2281311622,3806184719,772,109977898,77648833,55798508,807254987,96645000,51339854,83530260,10514144,63494756,575193039,1858157117,1395126892,295969705,2]⟩,⟨[fr131,fr84,fr78,fr5,fr6,fr8,fr33,fr34,fr12,fr13,fr134,fr115,fr137,fr135,fr129,fr14,fr83],[3343190658,1006693647,5660056046,8010178751,250590780,2316,3527159938,528916204,190484268,167395524,2343281118,177185173,329933694,289935000,31542432,1606794585,6]⟩,⟨[fr162,fr131,fr164,fr84,fr78,fr80,fr22,fr6,fr8,fr23,fr34,fr12,fr13,fr113,fr61,fr165,fr83],[1037468567,2228793772,5870441056,2746066232,1670308784,219955796,1003740744,167060520,1544,5724192828,2455672716,126989512,111597016,193290000,21028288,3124374824,4]⟩,⟨[fr172,fr131,fr84,fr78,fr80,fr5,fr6,fr8,fr34,fr12,fr13,fr17,fr123,fr175,fr14,fr165,fr83],[177185173,6686381316,2367757640,11320112092,659867388,21061290084,501181560,4632,12798714520,380968536,334791048,63084864,579870000,11740882112,2859218824,9373124472,12]⟩,⟨[fr172,fr131,fr183,fr84,fr67,fr80,fr5,fr8,fr34,fr12,fr13,fr184,fr166,fr17,fr123,fr14,fr83],[177185173,6686381316,11740882112,2367757640,11320112092,659867388,9741177992,4632,12377944500,380968536,334791048,1946987620,501181560,63084864,579870000,2859218824,12]⟩,⟨[fr28,fr29,fr1,fr2,fr32,fr7,fr64,fr23,fr33,fr12,fr35,fr36,fr134,fr37,fr14,fr292,fr291],[-867639106,70567130,1006250273,4231179419,224266016,400,277824340,3516302768,2074226953,123745996,72350704,105559540,426256107,41451442,1623241248,1338503513,4]⟩,⟨[fr28,fr293,fr2,fr32,fr7,fr64,fr23,fr12,fr35,fr36,fr37,fr39,fr294,fr14,fr165,fr40,fr291],[-716088073,637666812,2477580586,112133008,200,221001959,1475882864,61872998,36175352,52779770,56009286,59044471,141134260,811620624,1361939250,2520449870,2]⟩]
private theorem frk16001:FQ.allOk 16 frc16001=true:=by decide +kernel
@[reducible] private noncomputable def frc16002:List FQ.C:=[⟨[fr28,fr29,fr1,fr21,fr2,fr32,fr7,fr23,fr34,fr12,fr184,fr35,fr36,fr37,fr39,fr14,fr291],[-433819553,35283565,1361939250,456123703,2507017126,112133008,200,4714758147,1250241530,61872998,1291372120,36175352,52779770,20725721,138912170,811620624,2]⟩,⟨[fr28,fr29,fr1,fr30,fr2,fr32,fr7,fr64,fr23,fr33,fr34,fr12,fr35,fr36,fr295,fr14,fr291],[-268013785,56009286,736978911,1098621054,1790006858,112133008,200,56009286,2673314284,678747535,923989093,61872998,36175352,52779770,82902884,811620624,2]⟩,⟨[fr28,fr29,fr1,fr30,fr2,fr32,fr23,fr33,fr12,fr16,fr36,fr17,fr37,fr39,fr14,fr40,fr291],[-433819553,35283565,716253190,456123703,1446337953,112133008,1302027681,645686060,61872998,200,52779770,36175352,20725721,138912170,811620624,1060679173,2]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr7,fr23,fr33,fr12,fr35,fr36,fr37,fr38,fr39,fr14,fr40,fr291],[-1442592919,2148759570,2215176669,3421641169,336399024,600,2918143223,1090252620,185618994,108526056,158339310,62177163,35283565,840139290,2434861872,4099410209,6]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr23,fr33,fr12,fr16,fr36,fr17,fr37,fr38,fr39,fr14,fr40,fr291],[-1442592919,2148759570,2215176669,3421641169,336399024,2918143223,1090252620,185618994,600,158339310,108526056,62177163,35283565,840139290,2434861872,4099410209,6]⟩,⟨[fr28,fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr35,fr36,fr38,fr14,fr41,fr42,fr43,fr291],[-1804426239,2159341460,2639873696,224266016,106575872,165805768,400,1039155740,123745996,72350704,105559540,37339524,1623241248,3916069432,4476162292,529341256,4]⟩,⟨[fr28,fr1,fr30,fr32,fr5,fr6,fr11,fr12,fr16,fr36,fr17,fr38,fr14,fr41,fr42,fr43,fr291],[-1804426239,2159341460,2639873696,224266016,106575872,165805768,1039155740,123745996,400,105559540,72350704,37339524,1623241248,3916069432,4476162292,529341256,4]⟩,⟨[fr28,fr21,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr44,fr45,fr14,fr46,fr41,fr291],[-436041643,706556052,2798174006,112133008,200,2263532896,519577870,180570205,61872998,36175352,52779770,819881795,28004643,811620624,736978911,280046430,2]⟩,⟨[fr28,fr21,fr2,fr32,fr23,fr33,fr34,fr12,fr16,fr36,fr17,fr44,fr45,fr14,fr46,fr41,fr291],[-436041643,706556052,2798174006,112133008,2263532896,519577870,180570205,61872998,200,52779770,36175352,819881795,28004643,811620624,736978911,280046430,2]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr6,fr7,fr23,fr11,fr12,fr35,fr36,fr47,fr14,fr41,fr43,fr291],[-436041643,1639763590,146463192,557802566,112133008,82902884,200,1062317196,1639763590,61872998,36175352,52779770,28004643,811620624,840139290,273574453,2]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr6,fr23,fr11,fr12,fr16,fr36,fr17,fr47,fr14,fr41,fr43,fr291],[-436041643,1639763590,146463192,557802566,112133008,82902884,1062317196,1639763590,61872998,200,52779770,36175352,28004643,811620624,840139290,273574453,2]⟩,⟨[fr28,fr30,fr21,fr48,fr2,fr32,fr7,fr23,fr33,fr12,fr35,fr36,fr44,fr49,fr14,fr46,fr291],[-436041643,659569085,46986967,420069645,1958034716,112133008,200,1143347176,659601085,61872998,36175352,52779770,819881795,28004643,811620624,736978911,2]⟩,⟨[fr28,fr30,fr21,fr48,fr2,fr32,fr23,fr33,fr12,fr16,fr36,fr17,fr44,fr49,fr14,fr46,fr291],[-436041643,659569085,46986967,420069645,1958034716,112133008,1143347176,659601085,61872998,200,52779770,36175352,819881795,28004643,811620624,736978911,2]⟩,⟨[fr28,fr21,fr2,fr32,fr52,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr44,fr14,fr46,fr41,fr291],[-436041643,706556052,2798174006,112133008,28004643,200,2263532896,519577870,1440779140,61872998,36175352,52779770,819881795,811620624,736978911,280046430,2]⟩,⟨[fr28,fr30,fr21,fr2,fr32,fr53,fr7,fr23,fr33,fr12,fr35,fr36,fr44,fr14,fr46,fr41,fr291],[-436041643,239499440,467056612,1677988286,112133008,28004643,200,583254316,1079670730,61872998,36175352,52779770,819881795,811620624,736978911,280046430,2]⟩,⟨[fr28,fr21,fr2,fr32,fr54,fr7,fr23,fr33,fr12,fr35,fr36,fr44,fr55,fr14,fr46,fr40,fr291],[-4796458073,6931977282,18711970331,1233463088,224037144,2200,6083856556,11876378030,680602978,397928872,580577470,9018699745,84013929,8927826864,8106768021,1986272255,22]⟩,⟨[fr28,fr30,fr21,fr2,fr32,fr56,fr7,fr23,fr33,fr12,fr35,fr36,fr44,fr14,fr46,fr41,fr291],[-872083286,292301260,1120810844,3355976572,224266016,9334881,400,1166508632,2159341460,123745996,72350704,105559540,1639763590,1623241248,1473957822,373395240,4]⟩,⟨[fr28,fr21,fr2,fr32,fr57,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr44,fr14,fr46,fr41,fr291],[-1744166572,2826224208,7458743624,448532032,9334881,800,3826598224,4318682920,162187960,247491992,144701408,211119080,3279527180,3246482496,2947915644,373395240,8]⟩,⟨[fr28,fr1,fr30,fr32,fr5,fr6,fr11,fr12,fr16,fr36,fr17,fr38,fr55,fr14,fr41,fr43,fr291],[-62594330680,161950609500,197990527200,16819951200,108706841970,12435432600,77936680500,9280949700,30000,7916965500,5426302800,562383154,3357121719,121743093600,260133990210,34105391335,300]⟩,⟨[fr28,fr30,fr2,fr32,fr52,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr44,fr14,fr46,fr41,fr291],[-436041643,706556052,2798174006,112133008,28004643,200,2263532896,519577870,2147335192,61872998,36175352,52779770,819881795,811620624,736978911,280046430,2]⟩,⟨[fr28,fr21,fr2,fr32,fr54,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr44,fr58,fr14,fr46,fr291],[-4360416430,7065560520,19580347160,1121330080,196032501,2000,11433471760,10796707300,2225771695,618729980,361753520,527797700,8198817950,84013929,8116206240,7369789110,20]⟩,⟨[fr28,fr1,fr30,fr32,fr5,fr6,fr11,fr12,fr16,fr36,fr17,fr38,fr58,fr14,fr41,fr43,fr291],[-52313545690,129560487600,158392421760,13455960960,73536986700,9948346080,62349344400,7424759760,24000,6333572400,4341042240,2290294,3357121719,97394474880,234964165920,26165272495,240]⟩,⟨[fr60,fr29,fr1,fr30,fr2,fr32,fr7,fr23,fr33,fr12,fr61,fr62,fr37,fr39,fr14,fr40,fr291],[-433819553,35283565,716253190,456123703,1446337953,112133008,200,1302027681,645686060,61872998,36175352,52779770,20725721,138912170,811620624,1060679173,2]⟩,⟨[fr60,fr1,fr30,fr2,fr32,fr7,fr23,fr33,fr12,fr61,fr62,fr37,fr38,fr39,fr14,fr40,fr291],[-1442592919,2148759570,2215176669,3421641169,336399024,600,2918143223,1090252620,185618994,108526056,158339310,62177163,35283565,840139290,2434861872,4099410209,6]⟩]
private theorem frk16002:FQ.allOk 16 frc16002=true:=by decide +kernel
@[reducible] private noncomputable def frc16003:List FQ.C:=[⟨[fr60,fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr61,fr62,fr38,fr14,fr41,fr42,fr43,fr291],[-1804426239,2159341460,2639873696,224266016,106575872,165805768,400,1039155740,123745996,72350704,105559540,37339524,1623241248,3916069432,4476162292,529341256,4]⟩,⟨[fr60,fr21,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr61,fr62,fr44,fr45,fr14,fr46,fr41,fr291],[-436041643,706556052,2798174006,112133008,200,2263532896,519577870,180570205,61872998,36175352,52779770,819881795,28004643,811620624,736978911,280046430,2]⟩,⟨[fr60,fr1,fr30,fr2,fr32,fr6,fr7,fr23,fr11,fr12,fr61,fr62,fr47,fr14,fr41,fr43,fr291],[-436041643,1639763590,146463192,557802566,112133008,82902884,200,1062317196,1639763590,61872998,36175352,52779770,28004643,811620624,840139290,273574453,2]⟩,⟨[fr60,fr30,fr21,fr48,fr2,fr32,fr7,fr23,fr33,fr12,fr61,fr62,fr44,fr49,fr14,fr46,fr291],[-436041643,659569085,46986967,420069645,1958034716,112133008,200,1143347176,659601085,61872998,36175352,52779770,819881795,28004643,811620624,736978911,2]⟩,⟨[fr60,fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr61,fr62,fr38,fr55,fr14,fr41,fr43,fr291],[-62594330680,161950609500,197990527200,16819951200,108706841970,12435432600,30000,77936680500,9280949700,5426302800,7916965500,562383154,3357121719,121743093600,260133990210,34105391335,300]⟩,⟨[fr60,fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr61,fr62,fr38,fr58,fr14,fr41,fr43,fr291],[-52313545690,129560487600,158392421760,13455960960,73536986700,9948346080,24000,62349344400,7424759760,4341042240,6333572400,2290294,3357121719,97394474880,234964165920,26165272495,240]⟩,⟨[fr29,fr1,fr30,fr2,fr32,fr7,fr23,fr33,fr12,fr65,fr61,fr66,fr37,fr39,fr14,fr40,fr291],[35283565,716253190,456123703,1446337953,112133008,200,1302027681,645686060,61872998,52779770,36175352,433819553,20725721,138912170,811620624,1060679173,2]⟩,⟨[fr1,fr30,fr2,fr32,fr7,fr23,fr33,fr12,fr65,fr61,fr66,fr37,fr38,fr39,fr14,fr40,fr291],[2148759570,2215176669,3421641169,336399024,600,2918143223,1090252620,185618994,158339310,108526056,1442592919,62177163,35283565,840139290,2434861872,4099410209,6]⟩,⟨[fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr65,fr61,fr66,fr38,fr14,fr41,fr42,fr43,fr291],[2159341460,2639873696,224266016,106575872,165805768,400,1039155740,123745996,105559540,72350704,1804426239,37339524,1623241248,3916069432,4476162292,529341256,4]⟩,⟨[fr21,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr65,fr61,fr44,fr66,fr45,fr14,fr46,fr41,fr291],[706556052,2798174006,112133008,200,2263532896,519577870,180570205,61872998,52779770,36175352,819881795,436041643,28004643,811620624,736978911,280046430,2]⟩,⟨[fr1,fr30,fr2,fr32,fr6,fr7,fr23,fr11,fr12,fr65,fr61,fr66,fr47,fr14,fr41,fr43,fr291],[1639763590,146463192,557802566,112133008,82902884,200,1062317196,1639763590,61872998,52779770,36175352,436041643,28004643,811620624,840139290,273574453,2]⟩,⟨[fr30,fr21,fr48,fr2,fr32,fr7,fr23,fr33,fr12,fr65,fr61,fr44,fr66,fr49,fr14,fr46,fr291],[659569085,46986967,420069645,1958034716,112133008,200,1143347176,659601085,61872998,52779770,36175352,819881795,436041643,28004643,811620624,736978911,2]⟩,⟨[fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr65,fr61,fr66,fr38,fr55,fr14,fr41,fr43,fr291],[161950609500,197990527200,16819951200,108706841970,12435432600,30000,77936680500,9280949700,7916965500,5426302800,62594330680,562383154,3357121719,121743093600,260133990210,34105391335,300]⟩,⟨[fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr65,fr61,fr66,fr38,fr58,fr14,fr41,fr43,fr291],[129560487600,158392421760,13455960960,73536986700,9948346080,24000,62349344400,7424759760,6333572400,4341042240,52313545690,2290294,3357121719,97394474880,234964165920,26165272495,240]⟩,⟨[fr76,fr77,fr315,fr21,fr80,fr8,fr16,fr44,fr316,fr304,fr81,fr82,fr305,fr14,fr46,fr43,fr306],[105559540,72350704,37339524,6958556616,224266016,400,942796740,1863800734,44625583,4476162292,1550115444,123745996,510959704,1623241248,2594143542,6026193736,4]⟩,⟨[fr76,fr77,fr315,fr21,fr80,fr8,fr16,fr303,fr44,fr81,fr82,fr305,fr14,fr46,fr43,fr317,fr306],[52779770,36175352,18669762,3479278308,112133008,200,4947560662,537207495,931900367,3013138868,61872998,255479852,811620624,1297071771,3013096868,2238081146,2]⟩,⟨[fr76,fr77,fr315,fr21,fr80,fr8,fr16,fr303,fr44,fr81,fr82,fr305,fr14,fr46,fr43,fr319,fr306],[52779770,36175352,18669762,3479278308,112133008,200,4947560662,537207495,931900367,3013138868,61872998,255479852,811620624,1297071771,3013096868,2238081146,2]⟩,⟨[fr76,fr77,fr315,fr21,fr80,fr8,fr16,fr303,fr44,fr81,fr82,fr305,fr14,fr46,fr43,fr321,fr306],[52779770,36175352,18669762,3479278308,112133008,200,4947560662,537207495,931900367,3013138868,61872998,255479852,811620624,1297071771,3013096868,2238081146,2]⟩,⟨[fr322,fr76,fr77,fr21,fr80,fr8,fr16,fr303,fr44,fr304,fr81,fr82,fr305,fr14,fr46,fr43,fr306],[112018572,105559540,72350704,6958556616,224266016,400,16998792060,142072037,1639763590,2235790852,9578113104,123745996,6298585924,1623241248,1473957822,11813819956,4]⟩,⟨[fr76,fr84,fr78,fr67,fr80,fr85,fr5,fr6,fr8,fr13,fr16,fr86,fr81,fr82,fr14,fr43,fr306],[79169655,558947713,523481225,2459645385,168199512,192027928,28503206,124354326,300,84013929,4419110585,54263028,3018593098,92809497,658483223,4659906749,3]⟩,⟨[fr28,fr84,fr21,fr67,fr80,fr5,fr6,fr8,fr13,fr16,fr91,fr86,fr81,fr82,fr14,fr43,fr306],[45481037,558947713,523481225,2459645385,168199512,28503206,124354326,300,84013929,4419110585,79169655,54263028,3018593098,92809497,658483223,4136425524,3]⟩,⟨[fr28,fr94,fr84,fr21,fr67,fr80,fr5,fr6,fr8,fr13,fr91,fr86,fr95,fr81,fr14,fr43,fr306],[45481037,-92809497,558947713,523481225,2459645385,168199512,28503206,124354326,300,84013929,79169655,54263028,4419110585,3018593098,658483223,4136425524,3]⟩,⟨[fr28,fr96,fr84,fr21,fr67,fr80,fr5,fr6,fr8,fr13,fr91,fr86,fr97,fr81,fr14,fr43,fr306],[45481037,-4388174086,558947713,523481225,2459645385,168199512,28503206,124354326,300,84013929,79169655,54263028,30936499,3018593098,658483223,4136425524,3]⟩,⟨[fr28,fr84,fr78,fr67,fr80,fr5,fr6,fr8,fr13,fr91,fr86,fr98,fr99,fr81,fr14,fr43,fr306],[45481037,558947713,523481225,2459645385,168199512,28503206,124354326,300,84013929,79169655,54263028,4326301088,92809497,3018593098,658483223,4659906749,3]⟩]
private theorem frk16003:FQ.allOk 16 frc16003=true:=by decide +kernel
@[reducible] private noncomputable def frc16004:List FQ.C:=[⟨[fr108,fr84,fr67,fr5,fr6,fr8,fr9,fr11,fr13,fr86,fr102,fr103,fr82,fr14,fr104,fr43,fr306],[1400517487,558947713,2983126610,2523615079,124354326,300,168199512,523481225,84013929,54263028,192027928,79169655,92809497,658483223,1618075611,2735908037,3]⟩,⟨[fr131,fr143,fr3,fr5,fr6,fr8,fr12,fr13,fr137,fr135,fr129,fr14,fr197,fr72,fr326,fr292,fr306],[570295036,-311969426,819860795,393955040,41451442,100,30936499,28004643,56066504,18087676,26389885,405810312,1739639154,21000,558947713,558926713,1]⟩,⟨[fr131,fr293,fr84,fr6,fr8,fr23,fr12,fr13,fr115,fr137,fr135,fr129,fr27,fr14,fr165,fr43,fr306],[570295036,1509296549,155995213,41451442,100,1018019862,30936499,28004643,533419541,56066504,18087676,26389885,698412214,249815099,819881795,1378808508,1]⟩,⟨[fr131,fr143,fr327,fr84,fr6,fr8,fr12,fr13,fr137,fr135,fr129,fr14,fr197,fr165,fr43,fr326,fr306],[1710885108,181924148,2523615079,558947713,124354326,300,92809497,84013929,168199512,54263028,79169655,658483223,2983126610,2459645385,1117832426,3018593098,3]⟩,⟨[fr131,fr272,fr84,fr5,fr6,fr8,fr12,fr13,fr330,fr115,fr137,fr135,fr129,fr14,fr165,fr43,fr306],[1710885108,2983126610,467985639,2432653005,124354326,300,92809497,84013929,3018593098,90962074,168199512,54263028,79169655,749445297,2459645385,1117832426,3]⟩,⟨[fr338,fr339,fr21,fr2,fr340,fr7,fr23,fr34,fr12,fr13,fr341,fr342,fr44,fr39,fr14,fr46,fr335],[-3209982383,1418381708,58831239192,16800453732,201463908,400,85548834436,12765499372,179071968,110892788,154280408,42219928,1418381708,1418381708,1941260348,1263436752,4]⟩,⟨[fr338,fr1,fr30,fr340,fr5,fr6,fr7,fr11,fr12,fr341,fr342,fr38,fr14,fr41,fr42,fr43,fr335],[-2927227045,2591753304,5141461722,302195862,728620728,232417434,600,928361484,268607952,231420612,63329892,55446394,2911890522,6420042708,7251738618,169557106,6]⟩,⟨[fr338,fr30,fr48,fr2,fr340,fr7,fr23,fr33,fr12,fr341,fr342,fr44,fr45,fr14,fr46,fr343,fr335],[-1855365814,511185982,1022909185,9841022214,402927816,800,4208750210,6524398627,358143936,308560816,84439856,2836763416,110892788,3882520696,2526873504,3154746250,8]⟩,⟨[fr338,fr30,fr2,fr340,fr344,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr335],[-927682907,1832966116,5943420292,201463908,55446394,400,5727566600,618907656,5095370040,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,4]⟩,⟨[fr338,fr21,fr2,fr340,fr345,fr7,fr23,fr33,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr326,fr335],[-927682907,1832966116,3725564532,201463908,55446394,400,2400782960,1663455820,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,64379716,4]⟩,⟨[fr338,fr21,fr48,fr2,fr340,fr346,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr14,fr46,fr335],[-927682907,1832966116,831695910,4280028472,201463908,55446394,400,3509710840,896139626,1599012104,179071968,154280408,42219928,1418381708,1941260348,1263436752,4]⟩,⟨[fr338,fr21,fr2,fr340,fr347,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr335],[-2783048721,5498898348,11176693596,604391724,27723197,1200,7202348880,5183506608,361324792,537215904,462841224,126659784,4255145124,5823781044,3790310256,1108927880,12]⟩,⟨[fr338,fr21,fr2,fr340,fr348,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr335],[-5566097442,10997796696,24571242952,1208783448,27723197,2400,18840409280,10367013216,2940505344,1074431808,925682448,253319568,8510290248,11647562088,7580620512,1108927880,24]⟩,⟨[fr338,fr1,fr2,fr340,fr5,fr6,fr7,fr33,fr11,fr12,fr341,fr342,fr47,fr14,fr343,fr349,fr335],[-927682907,1933947338,1507708772,201463908,939353584,154944956,400,4229599718,1031131260,179071968,154280408,42219928,55446394,1941260348,1663391820,1734447988,4]⟩,⟨[fr338,fr21,fr2,fr340,fr344,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr335],[-927682907,1832966116,5943420292,201463908,55446394,400,5727566600,618907656,3262403924,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,4]⟩,⟨[fr338,fr21,fr2,fr340,fr345,fr350,fr7,fr33,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr349,fr335],[-4638414535,6764047620,13826256740,1007319540,157192822,120039148,2000,11039960640,895359840,771402040,211099640,7091908540,9706301740,6317183760,5173102660,5123464500,20]⟩,⟨[fr338,fr21,fr2,fr340,fr346,fr7,fr23,fr33,fr12,fr341,fr342,fr44,fr47,fr14,fr46,fr349,fr335],[-927682907,1278502176,3725564532,201463908,27723197,400,1846319020,2282299476,179071968,154280408,42219928,1418381708,27723197,1941260348,1263436752,202995701,4]⟩,⟨[fr338,fr1,fr2,fr340,fr5,fr6,fr7,fr23,fr11,fr12,fr341,fr342,fr47,fr14,fr351,fr43,fr335],[-927682907,2836763416,1507708772,201463908,939353584,154944956,400,1805632156,2836763416,179071968,154280408,42219928,55446394,1941260348,1663391820,831631910,4]⟩,⟨[fr338,fr30,fr21,fr48,fr2,fr340,fr7,fr23,fr33,fr12,fr341,fr342,fr44,fr49,fr14,fr46,fr335],[-927682907,896075626,936890490,831695910,4280028472,201463908,400,3509710840,896139626,179071968,154280408,42219928,1418381708,55446394,1941260348,1263436752,4]⟩,⟨[fr338,fr2,fr340,fr52,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr55,fr14,fr46,fr343,fr335],[-4638414535,20128335140,1007319540,197325584,2000,1893597500,21424199440,3127465930,895359840,771402040,211099640,7091908540,79906386,9706301740,6317183760,8365766720,20]⟩,⟨[fr338,fr21,fr2,fr340,fr346,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr55,fr14,fr46,fr335],[-10204511977,18499235456,45416921372,2216102988,443571152,4400,33616643780,19006190896,8440478134,1969791648,1697084488,464419208,15602198788,166339182,21353863828,13897804272,44]⟩,⟨[fr338,fr2,fr340,fr53,fr352,fr7,fr33,fr12,fr341,fr342,fr44,fr14,fr46,fr343,fr197,fr326,fr335],[-4638414535,12235311780,1007319540,117419198,159812772,2000,17058173940,895359840,771402040,211099640,7091908540,9706301740,6317183760,5968575140,9945937540,6714409460,20]⟩,⟨[fr338,fr30,fr2,fr340,fr345,fr350,fr7,fr33,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr197,fr335],[-927682907,1243437316,2546506932,201463908,25969954,29476440,400,2317364336,179071968,154280408,42219928,1418381708,1941260348,1263436752,1143992740,546861040,4]⟩,⟨[fr338,fr30,fr2,fr340,fr346,fr7,fr33,fr12,fr341,fr342,fr44,fr55,fr14,fr46,fr197,fr40,fr335],[-10204511977,18499235456,18477207782,2216102988,443571152,4400,19006190896,1969791648,1697084488,464419208,15602198788,166339182,21353863828,13897804272,20262783400,26939713590,44]⟩]
private theorem frk16004:FQ.allOk 16 frc16004=true:=by decide +kernel
@[reducible] private noncomputable def frc16005:List FQ.C:=[⟨[fr338,fr30,fr2,fr340,fr347,fr7,fr33,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr197,fr40,fr335],[-2783048721,5498898348,5316470456,604391724,27723197,1200,5183506608,537215904,462841224,126659784,4255145124,5823781044,3790310256,1108927880,4518097400,5860223140,12]⟩,⟨[fr338,fr30,fr2,fr340,fr348,fr7,fr33,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr197,fr40,fr335],[-5566097442,10997796696,10632940912,1208783448,27723197,2400,10367013216,1074431808,925682448,253319568,8510290248,11647562088,7580620512,1108927880,9036194800,13938302040,24]⟩,⟨[fr338,fr30,fr2,fr340,fr54,fr7,fr33,fr12,fr341,fr342,fr44,fr55,fr14,fr46,fr197,fr40,fr335],[-10204511977,18499235456,18477207782,2216102988,443571152,4400,19006190896,1969791648,1697084488,464419208,15602198788,166339182,21353863828,13897804272,20262783400,26939713590,44]⟩,⟨[fr338,fr2,fr340,fr56,fr7,fr33,fr12,fr341,fr342,fr44,fr55,fr14,fr46,fr343,fr197,fr326,fr335],[-115960363375,290096747780,25182988500,789302336,50000,407586398970,22383996000,19285051000,5277491000,177297713500,2194985234,242657543500,157929594000,207170912160,280220531940,222734867350,500]⟩,⟨[fr338,fr30,fr2,fr340,fr345,fr7,fr33,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr197,fr40,fr335],[-927682907,1832966116,1956978132,201463908,55446394,400,1727835536,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,1136389840,1768586400,4]⟩,⟨[fr338,fr2,fr340,fr57,fr7,fr33,fr12,fr341,fr342,fr44,fr55,fr14,fr46,fr343,fr197,fr326,fr335],[-60299388955,159059053140,13095154020,197325584,26000,215575718210,11639677920,10028226520,2744295320,92194811020,1236108602,126181922620,82123388880,106781711520,129297188020,110297014670,260]⟩,⟨[fr338,fr353,fr272,fr354,fr340,fr5,fr6,fr7,fr155,fr12,fr355,fr341,fr342,fr55,fr14,fr165,fr335],[-927682907,4435711520,6883312220,5176104098,201463908,2447062356,154944956,400,710146988,179071968,9889111588,154280408,42219928,55446394,1941260348,2836763416,4]⟩,⟨[fr338,fr1,fr340,fr52,fr5,fr6,fr7,fr33,fr11,fr34,fr12,fr341,fr342,fr14,fr41,fr356,fr335],[-927682907,3996120050,201463908,55446394,4110454176,154944956,400,2566207898,5155476684,1315103682,179071968,154280408,42219928,1941260348,554463940,5943420292,4]⟩,⟨[fr338,fr1,fr3,fr340,fr53,fr6,fr7,fr33,fr11,fr34,fr12,fr341,fr342,fr14,fr41,fr356,fr335],[-927682907,3441656110,1892598416,201463908,55446394,154944956,400,119145542,5939147220,1544310278,179071968,154280408,42219928,1941260348,554463940,3725564532,4]⟩,⟨[fr338,fr1,fr340,fr54,fr5,fr6,fr7,fr64,fr33,fr11,fr34,fr12,fr341,fr342,fr14,fr356,fr335],[-927682907,3441656110,201463908,55446394,2447062356,154944956,400,1663391820,902816078,4046548804,760639742,179071968,154280408,42219928,1941260348,5943420292,4]⟩,⟨[fr338,fr1,fr3,fr340,fr56,fr6,fr7,fr33,fr11,fr34,fr12,fr341,fr342,fr14,fr41,fr356,fr335],[-2783048721,10324968330,5677795248,604391724,27723197,464834868,1200,357436626,17817441660,5187394774,537215904,462841224,126659784,5823781044,1108927880,11176693596,12]⟩,⟨[fr338,fr1,fr3,fr340,fr57,fr6,fr7,fr33,fr11,fr34,fr12,fr341,fr342,fr14,fr41,fr356,fr335],[-5566097442,20649936660,13573446256,1208783448,27723197,929669736,2400,714873252,37852739080,12592645308,1074431808,925682448,253319568,11647562088,1108927880,24571242952,24]⟩,⟨[fr338,fr2,fr340,fr52,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr58,fr14,fr46,fr343,fr335],[-4638414535,19062916660,1007319540,170690122,2000,295469780,23555036400,863451660,895359840,771402040,211099640,7091908540,106541848,9706301740,6317183760,9164830580,20]⟩,⟨[fr338,fr30,fr2,fr340,fr345,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr335],[-927682907,1832966116,3725564532,201463908,55446394,400,2400782960,1727835536,1768586400,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,4]⟩,⟨[fr338,fr30,fr2,fr340,fr346,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr58,fr14,fr46,fr335],[-4638414535,9164830580,21400142360,1007319540,194062379,2000,17548554200,8639177680,13417259505,895359840,771402040,211099640,7091908540,83169591,9706301740,6317183760,20]⟩,⟨[fr338,fr30,fr2,fr340,fr347,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr335],[-2783048721,5498898348,11176693596,604391724,27723197,1200,7202348880,5183506608,5860223140,537215904,462841224,126659784,4255145124,5823781044,3790310256,1108927880,12]⟩,⟨[fr338,fr30,fr2,fr340,fr348,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr335],[-5566097442,10997796696,24571242952,1208783448,27723197,2400,18840409280,10367013216,13938302040,1074431808,925682448,253319568,8510290248,11647562088,7580620512,1108927880,24]⟩,⟨[fr338,fr1,fr2,fr340,fr53,fr7,fr33,fr12,fr341,fr342,fr44,fr58,fr14,fr46,fr343,fr326,fr335],[-4638414535,4972968770,12235311780,1007319540,170690122,2000,17590883180,895359840,771402040,211099640,2118939770,106541848,9706301740,1344214990,9164830580,4404986890,20]⟩,⟨[fr338,fr30,fr21,fr2,fr340,fr345,fr7,fr23,fr33,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr335],[-927682907,64379716,1768586400,3725564532,201463908,55446394,400,2400782960,1727835536,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,4]⟩,⟨[fr338,fr21,fr2,fr340,fr346,fr7,fr23,fr33,fr12,fr341,fr342,fr44,fr58,fr14,fr46,fr40,fr335],[-4638414535,9164830580,17147713435,1007319540,194062379,2000,9043696350,8639177680,895359840,771402040,211099640,7091908540,83169591,9706301740,6317183760,4252428925,20]⟩,⟨[fr338,fr21,fr2,fr340,fr347,fr7,fr23,fr33,fr12,fr341,fr342,fr44,fr14,fr46,fr41,fr40,fr335],[-2783048721,5498898348,10815368804,604391724,27723197,1200,6479699296,5183506608,537215904,462841224,126659784,4255145124,5823781044,3790310256,1108927880,361324792,12]⟩,⟨[fr338,fr21,fr2,fr340,fr54,fr7,fr23,fr33,fr12,fr341,fr342,fr44,fr58,fr14,fr46,fr40,fr335],[-4638414535,9164830580,17147713435,1007319540,194062379,2000,9043696350,8639177680,895359840,771402040,211099640,7091908540,83169591,9706301740,6317183760,4252428925,20]⟩,⟨[fr338,fr1,fr2,fr340,fr56,fr7,fr33,fr12,fr341,fr342,fr44,fr58,fr14,fr46,fr343,fr326,fr335],[-88129876165,104727813950,222229516500,19139071260,512070366,38000,329959527370,17011836960,14656638760,4010893160,30018448310,2194985234,184419733060,15298677490,174131781020,77720596640,380]⟩,⟨[fr338,fr1,fr2,fr340,fr57,fr7,fr33,fr12,fr341,fr342,fr44,fr58,fr14,fr46,fr343,fr326,fr335],[-92768290700,99459375400,244706235600,20146390800,256035183,40000,353524564820,17907196800,15428040800,4221992800,42378795400,2472217204,194126034800,26884299800,183296611600,86392836580,400]⟩]
private theorem frk16005:FQ.allOk 16 frc16005=true:=by decide +kernel
@[reducible] private noncomputable def frc16006:List FQ.C:=[⟨[fr338,fr1,fr31,fr2,fr340,fr7,fr23,fr33,fr34,fr12,fr341,fr342,fr37,fr357,fr14,fr358,fr335],[-844631023,160424027,277231970,5049332364,100731954,200,7255088642,149029801,2760320327,89535984,77140204,21109964,55446394,144313098,970630174,414230398,2]⟩,⟨[fr338,fr29,fr1,fr359,fr2,fr3,fr340,fr7,fr64,fr23,fr12,fr341,fr342,fr37,fr14,fr326,fr335],[-613487062,144313098,1465189553,4785207392,6828171768,1968422946,402927816,800,531675488,2820098202,358143936,308560816,84439856,77472478,3882520696,113212381,8]⟩,⟨[fr338,fr29,fr1,fr21,fr2,fr340,fr7,fr64,fr23,fr33,fr11,fr12,fr341,fr342,fr360,fr14,fr335],[-595004543,110892788,1395093172,2609215632,3947350108,201463908,400,110892788,6410789972,998099092,263312840,179071968,154280408,42219928,154944956,1941260348,4]⟩,⟨[fr338,fr29,fr1,fr21,fr2,fr340,fr64,fr23,fr33,fr34,fr12,fr336,fr342,fr337,fr361,fr14,fr335],[-3724972214,549148011,8742707682,18986610346,24613770384,1208783448,549148011,44399693158,3757106430,1185609669,1074431808,2400,253319568,925682448,38736239,11647562088,24]⟩,⟨[fr362,fr1,fr30,fr21,fr340,fr7,fr23,fr12,fr363,fr364,fr44,fr361,fr14,fr46,fr41,fr42,fr335],[-2927227045,928361484,7251642618,1430570714,302195862,600,213967970,268607952,231420612,63329892,1531889442,55446394,2911890522,2630185464,7251738618,7251738618,6]⟩,⟨[fr362,fr21,fr2,fr340,fr7,fr23,fr33,fr34,fr12,fr363,fr364,fr44,fr45,fr14,fr46,fr41,fr335],[-927682907,1832966116,5943420292,201463908,400,5727566600,618907656,767316194,179071968,154280408,42219928,1418381708,55446394,1941260348,1263436752,554463940,4]⟩,⟨[fr362,fr1,fr30,fr2,fr340,fr6,fr7,fr23,fr11,fr12,fr363,fr364,fr47,fr14,fr41,fr43,fr335],[-927682907,2836763416,724038236,1507708772,201463908,154944956,400,2529670392,2836763416,179071968,154280408,42219928,55446394,1941260348,1663391820,107593674,4]⟩,⟨[fr362,fr30,fr21,fr48,fr2,fr340,fr7,fr23,fr33,fr12,fr363,fr364,fr44,fr49,fr14,fr46,fr335],[-927682907,896075626,936890490,831695910,4280028472,201463908,400,3509710840,896139626,179071968,154280408,42219928,1418381708,55446394,1941260348,1263436752,4]⟩,⟨[fr362,fr1,fr30,fr67,fr340,fr5,fr6,fr7,fr11,fr12,fr363,fr364,fr361,fr55,fr14,fr41,fr335],[-67800850555,118935460380,271935398175,6442097565,15109793100,132728768707,3099107844,30000,27294880197,13430397600,11571030600,3166494600,355073494,3625869309,145594526100,290069544720,300]⟩,⟨[fr362,fr1,fr30,fr2,fr340,fr5,fr6,fr7,fr11,fr12,fr363,fr364,fr58,fr14,fr41,fr43,fr335],[-927682907,1727835536,2630079364,398780892,201463908,797113248,154944956,400,618907656,179071968,154280408,42219928,55446394,1941260348,3881247580,419408306,4]⟩,⟨[fr362,fr29,fr1,fr21,fr31,fr2,fr340,fr7,fr23,fr33,fr34,fr12,fr363,fr364,fr37,fr14,fr335],[-904894455,72156549,825943897,1408392223,265837744,5806689580,201463908,400,8056184701,947468543,1445135153,179071968,154280408,42219928,38736239,1941260348,4]⟩,⟨[fr29,fr1,fr30,fr2,fr340,fr7,fr64,fr23,fr33,fr12,fr366,fr363,fr367,fr37,fr14,fr40,fr335],[72156549,1224700513,1408392223,2554405588,201463908,400,265837744,2083292205,548711927,179071968,42219928,154280408,904894455,38736239,1941260348,3252283992,4]⟩,⟨[fr1,fr30,fr31,fr2,fr340,fr6,fr7,fr23,fr33,fr34,fr12,fr366,fr363,fr367,fr38,fr14,fr335],[1760057394,10489073808,1663391820,14503477236,604391724,464834868,1200,24029598228,96665574,10947064174,537215904,126659784,462841224,2228584781,110892788,5823781044,12]⟩,⟨[fr372,fr373,fr84,fr21,fr78,fr67,fr374,fr5,fr6,fr8,fr13,fr336,fr81,fr375,fr14,fr72,fr376],[10554982,38570102,4,1570451327,95345009,55031703,50365977,1496399045,38736239,100,27723197,935276347,709190858,44767992,485315083,654159151,1]⟩,⟨[fr372,fr84,fr21,fr78,fr67,fr374,fr85,fr6,fr8,fr13,fr336,fr377,fr44,fr81,fr375,fr14,fr376],[126659784,2616636652,888627384,1144140108,8150622560,604391724,191317927,285001024,1200,332678364,16456589372,462841224,179833844,11126926900,537215904,3207144392,12]⟩,⟨[fr338,fr84,fr21,fr78,fr67,fr374,fr6,fr8,fr13,fr336,fr378,fr377,fr44,fr81,fr375,fr14,fr376],[188661425,2616636652,888627384,1144140108,8150622560,604391724,285001024,1200,332678364,16456589372,126659784,462841224,179833844,11126926900,537215904,3207144392,12]⟩,⟨[fr338,fr94,fr84,fr21,fr78,fr67,fr374,fr6,fr8,fr13,fr378,fr377,fr381,fr44,fr81,fr14,fr376],[188661425,-537215904,2616636652,888627384,1144140108,8150622560,604391724,285001024,1200,332678364,126659784,462841224,16456589372,179833844,11126926900,3207144392,12]⟩,⟨[fr338,fr382,fr84,fr21,fr78,fr67,fr374,fr6,fr8,fr13,fr378,fr377,fr97,fr44,fr81,fr14,fr376],[188661425,-16277517404,2616636652,888627384,1144140108,8150622560,604391724,285001024,1200,332678364,126659784,462841224,179071968,179833844,11126926900,3207144392,12]⟩,⟨[fr338,fr84,fr21,fr78,fr67,fr374,fr6,fr8,fr13,fr378,fr377,fr44,fr383,fr384,fr81,fr14,fr376],[188661425,2616636652,888627384,1144140108,8150622560,604391724,285001024,1200,332678364,126659784,462841224,179833844,15919373468,537215904,11126926900,3207144392,12]⟩,⟨[fr387,fr78,fr67,fr5,fr8,fr9,fr13,fr336,fr377,fr388,fr44,fr389,fr375,fr14,fr104,fr105,fr376],[1408525730,3479604128,5053747008,9106270958,800,402927816,221785576,1708476476,308560816,345598339,309889912,84439856,358143936,2574202370,5573319428,1308318326,8]⟩,⟨[fr409,fr84,fr5,fr6,fr8,fr11,fr34,fr12,fr13,fr325,fr134,fr115,fr414,fr412,fr407,fr14,fr376],[3167240166,1119656901,1340802342,232417434,600,1780086750,572070054,268607952,166339182,2545847513,3017615937,188661425,302195862,231420612,63329892,1792233621,6]⟩,⟨[fr426,fr409,fr428,fr84,fr78,fr374,fr22,fr6,fr8,fr23,fr12,fr13,fr395,fr363,fr429,fr165,fr376],[-465896117,3167240166,7804370768,3549225644,572070054,302195862,637335122,232417434,600,4444004300,268607952,166339182,231420612,63329892,6722721954,4255145124,6]⟩,⟨[fr426,fr409,fr430,fr428,fr374,fr5,fr6,fr8,fr34,fr12,fr13,fr395,fr363,fr14,fr197,fr165,fr376],[70235049,527873361,654159163,709190854,50365977,1193952726,38736239,100,95345009,44767992,27723197,38570102,10554982,485315087,1720828055,709190854,1]⟩]
private theorem frk16006:FQ.allOk 16 frc16006=true:=by decide +kernel
@[reducible] private noncomputable def frc17000:List FQ.C:=[⟨[fr75,fr76,fr77,fr21,fr78,fr79,fr67,fr80,fr5,fr6,fr8,fr13,fr16,fr81,fr82,fr14,fr72,fr83],[3,21028288,193290000,2047782239,4125981503,3,756617139,219955796,5507195585,167060520,1544,111597013,4146945364,3124374812,126989512,1742325488,2367757676,4]⟩,⟨[fr76,fr77,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr16,fr90,fr82,fr14,fr83],[315424320,2899350000,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,38918228772,2910743961,1904842680,2555212008,60]⟩,⟨[fr76,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr16,fr86,fr90,fr82,fr14,fr83],[315424320,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,38918228772,2899350000,5810093961,1904842680,2555212008,60]⟩,⟨[fr28,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr16,fr91,fr86,fr82,fr14,fr83],[6756366921,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,38918228772,315424320,2899350000,1904842680,2555212008,60]⟩,⟨[fr28,fr94,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr91,fr86,fr95,fr14,fr83],[6756366921,-1904842680,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,315424320,2899350000,38918228772,2555212008,60]⟩,⟨[fr28,fr96,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr91,fr86,fr97,fr14,fr83],[6756366921,-38283281212,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,315424320,2899350000,634947560,2555212008,60]⟩,⟨[fr28,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr91,fr86,fr98,fr99,fr14,fr83],[6756366921,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,315424320,2899350000,37013386092,1904842680,2555212008,60]⟩,⟨[fr75,fr108,fr78,fr79,fr67,fr80,fr5,fr8,fr16,fr86,fr44,fr66,fr103,fr82,fr14,fr104,fr109,fr83],[111597016,125742616,4363321132,111597016,2455462736,219955796,5729378060,1544,450439884,193290000,167060520,621843445,21028288,126989512,1742325488,2552244144,3706921832,4]⟩,⟨[fr75,fr108,fr78,fr79,fr67,fr80,fr5,fr8,fr16,fr110,fr86,fr44,fr111,fr82,fr14,fr104,fr109,fr83],[111597016,125742616,4363321132,111597016,2455462736,219955796,5729378060,1544,450439884,21028288,193290000,167060520,558758581,126989512,1742325488,2552244144,3706921832,4]⟩,⟨[fr75,fr108,fr78,fr79,fr67,fr80,fr5,fr8,fr16,fr91,fr86,fr44,fr112,fr82,fr14,fr104,fr109,fr83],[111597016,125742616,4363321132,111597016,2455462736,219955796,5729378060,1544,450439884,21028288,193290000,167060520,558758581,126989512,1742325488,2552244144,3706921832,4]⟩,⟨[fr84,fr78,fr5,fr8,fr9,fr34,fr12,fr13,fr16,fr113,fr114,fr44,fr115,fr118,fr14,fr119,fr87,fr83],[1006693647,5660056046,4483018813,2316,329933694,528916204,190484268,167395524,8397691454,289935000,31542432,250590780,177185173,2935220528,1606794585,2935220528,4185380676,6]⟩,⟨[fr84,fr78,fr5,fr8,fr34,fr12,fr13,fr16,fr123,fr124,fr125,fr44,fr115,fr118,fr14,fr127,fr87,fr83],[1006693647,5660056046,4483018813,2316,528916204,190484268,167395524,8397691454,289935000,329933694,31542432,250590780,177185173,2935220528,1606794585,2935220528,4185380676,6]⟩,⟨[fr131,fr84,fr78,fr5,fr8,fr34,fr12,fr13,fr123,fr124,fr44,fr115,fr129,fr118,fr14,fr132,fr87,fr83],[3343190658,1006693647,5660056046,4483018813,2316,528916204,190484268,167395524,289935000,329933694,250590780,177185173,31542432,2935220528,1606794585,2935220528,4185380676,6]⟩,⟨[fr60,fr158,fr84,fr78,fr79,fr159,fr160,fr22,fr6,fr8,fr9,fr23,fr12,fr13,fr16,fr86,fr161,fr83],[4340242059,-10033497942,3784748294,19287067618,3124374824,14944843374,6909123118,12376018066,501181560,4632,659867388,44395785438,380968536,334791048,13380614568,579870000,63084864,12]⟩,⟨[fr162,fr158,fr78,fr79,fr80,fr5,fr6,fr8,fr89,fr11,fr12,fr13,fr16,fr113,fr61,fr14,fr163,fr83],[-335564549,-5492132464,4125981500,2804399384,219955796,8951545924,167060520,1544,2687733080,5288823328,126989512,111597016,8755471156,193290000,21028288,1742325488,7859890104,4]⟩,⟨[fr162,fr158,fr84,fr67,fr80,fr5,fr8,fr34,fr12,fr13,fr16,fr166,fr167,fr113,fr61,fr14,fr87,fr83],[2252122307,-11740882112,7859890104,3212344004,1099778980,8408041912,7720,20629907500,634947560,557985080,12337795364,835302600,11740882112,966450000,105141440,851737336,12409530116,20]⟩,⟨[fr168,fr158,fr84,fr79,fr160,fr5,fr22,fr6,fr8,fr9,fr23,fr34,fr12,fr13,fr16,fr169,fr35,fr83],[6756366921,-35222646336,3978898096,15621874120,19600772216,8178565528,17045560208,2505907800,23160,3299336940,5984842108,81490494716,1904842680,1673955240,37013386092,2899350000,315424320,60]⟩,⟨[fr172,fr158,fr173,fr84,fr79,fr160,fr80,fr22,fr8,fr23,fr12,fr13,fr16,fr17,fr123,fr44,fr174,fr83],[4379218169,-23085975900,48595067884,83383672,8370761352,14715214548,1979602164,13832883376,13896,5191726276,1142905608,1004373144,26112807852,189254592,1739610000,1503544680,51849048048,36]⟩,⟨[fr190,fr131,fr158,fr191,fr192,fr8,fr9,fr12,fr193,fr110,fr194,fr195,fr196,fr14,fr197,fr198,fr165,fr83],[-5612074881,30398734180,32220618816,10182221192,30259334924,4632,659867388,380968536,579870000,63084864,334791048,837982632,24234120932,5226976464,20791142652,5029883016,7701179256,12]⟩,⟨[fr190,fr131,fr192,fr199,fr5,fr8,fr9,fr89,fr12,fr193,fr110,fr194,fr195,fr196,fr14,fr197,fr165,fr83],[814359941,2228793772,5576401084,9063578600,10182221192,1544,219955796,557985080,126989512,193290000,21028288,111597016,279327544,4683966580,1742325488,6930380884,2567059752,4]⟩,⟨[fr190,fr131,fr158,fr191,fr192,fr8,fr9,fr12,fr193,fr110,fr194,fr203,fr196,fr204,fr197,fr165,fr205,fr83],[-19007260527,95424542036,115106674200,35368796920,48119582452,4632,659867388,380968536,579870000,63084864,1800056688,6699045192,56747024860,5226976464,20791142652,4770647976,1465265640,12]⟩,⟨[fr190,fr131,fr158,fr191,fr206,fr192,fr8,fr9,fr12,fr193,fr110,fr194,fr203,fr196,fr14,fr197,fr165,fr83],[-1451534709,9015159612,9063578600,2835197840,1676627672,9527569084,1544,219955796,126989512,193290000,21028288,111597016,279327544,7519164420,3418953160,6930380884,2567059752,4]⟩,⟨[fr190,fr131,fr158,fr191,fr75,fr207,fr192,fr8,fr9,fr12,fr193,fr110,fr208,fr196,fr204,fr197,fr165,fr83],[-4820137629,42665954332,32110158888,10403376848,900028344,104344800,74756555420,13896,1979602164,1142905608,1739610000,189254592,1503544680,48437238692,15680929392,62373427956,25112284056,36]⟩,⟨[fr190,fr131,fr158,fr191,fr206,fr207,fr192,fr8,fr9,fr12,fr193,fr110,fr208,fr196,fr14,fr197,fr165,fr83],[-1006693647,11421896596,7103272920,2367757640,7373420352,334791048,24118826612,4632,659867388,380968536,579870000,63084864,501181560,14745702140,12600396816,20791142652,8370761352,12]⟩]
private theorem frk17000:FQ.allOk 17 frc17000=true:=by decide +kernel
@[reducible] private noncomputable def frc17001:List FQ.C:=[⟨[fr190,fr131,fr158,fr191,fr75,fr217,fr192,fr218,fr8,fr9,fr12,fr193,fr110,fr196,fr14,fr197,fr165,fr83],[-4324827,10088077268,4432961832,1366056928,334791048,501181560,22782334852,6687803664,4632,659867388,380968536,579870000,63084864,14078792476,5226976464,20791142652,9373124472,12]⟩,⟨[fr190,fr131,fr158,fr75,fr199,fr78,fr8,fr9,fr12,fr193,fr110,fr230,fr194,fr14,fr231,fr165,fr232,fr83],[1008139848247,7955156428100,1837789253496,666339187636,20097265489896,7034336597260,1567160,223255132940,128894354680,196189350000,21343712320,504338060632,234290013172,1768460370320,767593624888,828340314640,787358229568,4060]⟩,⟨[fr190,fr131,fr158,fr75,fr78,fr8,fr9,fr23,fr12,fr193,fr110,fr233,fr230,fr194,fr14,fr198,fr165,fr83],[-27231530413,104242043264,1114630144,279327544,97710001068,6176,879823184,69988477532,507958048,773160000,84113152,33542640980,23274401972,167060520,6969301952,94640047716,10826894096,16]⟩,⟨[fr190,fr131,fr158,fr75,fr199,fr78,fr8,fr9,fr12,fr193,fr110,fr233,fr194,fr14,fr165,fr43,fr232,fr83],[46246641429,219122280656,40468533396,27521343096,591954841036,429683614808,95728,13637259352,7873349744,11983980000,1303753856,112774172296,2589438060,108024180256,167816858488,20630056116,23191766164,248]⟩,⟨[fr190,fr131,fr158,fr234,fr78,fr8,fr9,fr23,fr12,fr193,fr110,fr233,fr230,fr194,fr14,fr198,fr165,fr83],[-33027576951,121560350992,835302600,279327544,111397050724,6176,879823184,83675527188,507958048,773160000,84113152,38570536772,27743642676,167060520,6969301952,120058854220,10826894096,16]⟩,⟨[fr190,fr131,fr158,fr75,fr199,fr78,fr5,fr8,fr9,fr12,fr193,fr110,fr233,fr194,fr14,fr237,fr165,fr83],[496356441,2868744652,319975440,59502410,5887487480,6930380884,12411911686,1544,219955796,126989512,193290000,21028288,2484423944,52094606,1742325488,41317904,2603428764,4]⟩,⟨[fr190,fr131,fr158,fr75,fr248,fr78,fr8,fr9,fr23,fr12,fr193,fr110,fr230,fr194,fr14,fr198,fr87,fr83],[-19883145007,89277782936,1671945216,418991316,33542640980,62708399152,9264,1319734776,21126113848,761937072,1159740000,126169728,18140282468,250590780,10453952928,58103469124,16240341144,24]⟩,⟨[fr190,fr131,fr158,fr75,fr248,fr199,fr67,fr5,fr8,fr9,fr12,fr184,fr193,fr110,fr194,fr255,fr14,fr83],[465368013,2786108844,278657536,69831886,6971698788,5432990536,6930380884,4665502198,1544,219955796,126989512,4223657360,193290000,21028288,41765130,4404639036,1742325488,4]⟩,⟨[fr190,fr131,fr158,fr75,fr199,fr67,fr5,fr8,fr9,fr34,fr12,fr184,fr193,fr110,fr256,fr194,fr14,fr83],[465368013,2786108844,278657536,69831886,5432990536,6930380884,4665502198,1544,219955796,6971698788,126989512,4223657360,193290000,21028288,2567059752,41765130,1742325488,4]⟩,⟨[fr190,fr131,fr158,fr192,fr261,fr8,fr9,fr12,fr193,fr110,fr44,fr262,fr263,fr196,fr14,fr46,fr197,fr83],[-893549629,7386476812,2578841520,9857426796,779842896,1544,219955796,126989512,193290000,21028288,1562187412,1241013544,55798508,5828165692,1742325488,1395126892,5689367340,4]⟩,⟨[fr190,fr131,fr158,fr5,fr8,fr9,fr34,fr12,fr193,fr110,fr233,fr44,fr263,fr14,fr46,fr267,fr197,fr83],[-893549629,11428189692,4599697960,2482027088,1544,219955796,14217811924,126989512,193290000,21028288,10091830424,1562187412,55798508,1742325488,1395126892,4041712880,6930380884,4]⟩,⟨[fr190,fr131,fr158,fr261,fr5,fr8,fr9,fr34,fr12,fr193,fr110,fr233,fr44,fr268,fr14,fr46,fr197,fr83],[-893549629,7386476812,2578841520,2020856440,2482027088,1544,219955796,6134386164,126989512,193290000,21028288,4029261104,1562187412,55798508,1742325488,1395126892,6930380884,4]⟩,⟨[fr190,fr131,fr158,fr261,fr5,fr8,fr9,fr12,fr193,fr110,fr233,fr44,fr269,fr270,fr14,fr46,fr197,fr83],[-893549629,7386476812,2578841520,4065651828,6571617864,1544,219955796,126989512,193290000,21028288,4029261104,1562187412,928825228,55798508,1742325488,1395126892,8975176272,4]⟩,⟨[fr190,fr131,fr271,fr272,fr158,fr78,fr5,fr6,fr8,fr9,fr12,fr193,fr110,fr233,fr263,fr14,fr165,fr83],[-893549629,11428189692,4041712880,-7287431040,4599697960,14217811924,16699839012,167060520,1544,219955796,126989512,193290000,21028288,10091830424,55798508,1742325488,3124374824,4]⟩,⟨[fr190,fr158,fr199,fr5,fr8,fr9,fr12,fr16,fr275,fr193,fr110,fr44,fr269,fr276,fr14,fr46,fr197,fr83],[1121080923,-1450419584,8058522208,6571617864,1544,219955796,126989512,672045396,36390724,193290000,21028288,1562187412,892434504,55798508,1742325488,1395126892,8975176272,4]⟩,⟨[fr190,fr131,fr158,fr191,fr78,fr8,fr9,fr23,fr34,fr12,fr193,fr110,fr44,fr279,fr280,fr14,fr46,fr83],[-4354604127,23028669508,33215949792,12522402848,30121127280,4632,659867388,9329984628,14196075980,380968536,579870000,63084864,4686562236,6025213992,334791048,5226976464,4185380676,12]⟩,⟨[fr131,fr158,fr191,fr75,fr78,fr79,fr80,fr5,fr8,fr34,fr12,fr86,fr281,fr112,fr194,fr14,fr282,fr83],[14090188100,14847212008,5572654308,209495658,8933490296,2706723524,659867388,3924301758,4632,9853081120,380968536,579870000,63084864,2678638863,125295390,5226976464,2287732208,12]⟩,⟨[fr131,fr158,fr78,fr80,fr261,fr8,fr23,fr34,fr12,fr86,fr281,fr44,fr112,fr263,fr14,fr46,fr282,fr83],[14100908228,3707263456,612440944,659867388,2033308216,4632,12055387124,9732195340,380968536,579870000,63084864,4686562236,2680648887,167395524,5226976464,4185380676,8058522208,12]⟩,⟨[fr131,fr191,fr78,fr80,fr5,fr8,fr12,fr275,fr86,fr281,fr44,fr230,fr112,fr276,fr14,fr46,fr282,fr83],[14100908228,557985080,5603364448,659867388,4564292264,4632,380968536,1819992596,579870000,63084864,4686562236,2411616808,2680648887,167395524,5226976464,4185380676,5088920320,12]⟩,⟨[fr131,fr158,fr191,fr78,fr80,fr8,fr23,fr34,fr12,fr86,fr281,fr44,fr112,fr279,fr280,fr14,fr46,fr83],[23028669508,33215949792,12522402848,30121127280,659867388,4632,9329984628,14196075980,380968536,579870000,63084864,4686562236,4354604127,6025213992,334791048,5226976464,4185380676,12]⟩,⟨[fr131,fr158,fr191,fr75,fr78,fr79,fr80,fr5,fr8,fr34,fr12,fr91,fr86,fr283,fr194,fr14,fr282,fr83],[14090188100,14847212008,5572654308,209495658,8933490296,2706723524,659867388,3924301758,4632,9853081120,380968536,63084864,579870000,2678638863,125295390,5226976464,2287732208,12]⟩,⟨[fr131,fr158,fr78,fr80,fr261,fr8,fr23,fr34,fr12,fr91,fr86,fr44,fr283,fr263,fr14,fr46,fr282,fr83],[14100908228,3707263456,612440944,659867388,2033308216,4632,12055387124,9732195340,380968536,63084864,579870000,4686562236,2680648887,167395524,5226976464,4185380676,8058522208,12]⟩,⟨[fr131,fr191,fr78,fr80,fr5,fr8,fr12,fr275,fr91,fr86,fr44,fr230,fr283,fr276,fr14,fr46,fr282,fr83],[14100908228,557985080,5603364448,659867388,4564292264,4632,380968536,1819992596,63084864,579870000,4686562236,2411616808,2680648887,167395524,5226976464,4185380676,5088920320,12]⟩,⟨[fr131,fr158,fr191,fr78,fr80,fr8,fr23,fr34,fr12,fr91,fr86,fr44,fr283,fr279,fr280,fr14,fr46,fr83],[23028669508,33215949792,12522402848,30121127280,659867388,4632,9329984628,14196075980,380968536,63084864,579870000,4686562236,4354604127,6025213992,334791048,5226976464,4185380676,12]⟩]
private theorem frk17001:FQ.allOk 17 frc17001=true:=by decide +kernel
@[reducible] private noncomputable def frc17002:List FQ.C:=[⟨[fr284,fr158,fr94,fr84,fr79,fr160,fr80,fr5,fr22,fr6,fr8,fr23,fr34,fr13,fr169,fr35,fr285,fr83],[-38918228772,-35222646336,-1904842680,3978898096,15621874120,19600772216,3299336940,8178565528,17045560208,2505907800,23160,5984842108,81490494716,1673955240,2899350000,315424320,6756366921,60]⟩,⟨[fr286,fr284,fr158,fr94,fr84,fr79,fr160,fr5,fr22,fr6,fr8,fr9,fr23,fr34,fr13,fr169,fr35,fr83],[6756366921,-38918228772,-35222646336,-1904842680,3978898096,15621874120,19600772216,8178565528,17045560208,2505907800,23160,3299336940,5984842108,81490494716,1673955240,2899350000,315424320,60]⟩,⟨[fr284,fr158,fr94,fr191,fr75,fr78,fr79,fr80,fr5,fr8,fr34,fr169,fr35,fr287,fr194,fr14,fr282,fr83],[13709219564,14847212008,-380968536,5572654308,209495658,8933490296,2706723524,659867388,3924301758,4632,9853081120,579870000,63084864,2678638863,125295390,5226976464,2287732208,12]⟩,⟨[fr284,fr158,fr94,fr78,fr80,fr261,fr8,fr23,fr34,fr169,fr35,fr287,fr44,fr263,fr14,fr46,fr282,fr83],[13719939692,3707263456,-380968536,612440944,659867388,2033308216,4632,12055387124,9732195340,579870000,63084864,2680648887,4686562236,167395524,5226976464,4185380676,8058522208,12]⟩,⟨[fr284,fr94,fr191,fr78,fr80,fr5,fr8,fr275,fr169,fr35,fr287,fr44,fr230,fr276,fr14,fr46,fr282,fr83],[13719939692,-380968536,557985080,5603364448,659867388,4564292264,4632,1819992596,579870000,63084864,2680648887,4686562236,2411616808,167395524,5226976464,4185380676,5088920320,12]⟩,⟨[fr284,fr158,fr94,fr191,fr78,fr80,fr8,fr23,fr34,fr169,fr35,fr287,fr44,fr279,fr280,fr14,fr46,fr83],[22647700972,33215949792,-380968536,12522402848,30121127280,659867388,4632,9329984628,14196075980,579870000,63084864,4354604127,4686562236,6025213992,334791048,5226976464,4185380676,12]⟩,⟨[fr96,fr158,fr84,fr79,fr160,fr80,fr5,fr22,fr6,fr8,fr23,fr34,fr13,fr169,fr35,fr97,fr288,fr83],[-38283281212,-35222646336,3978898096,15621874120,19600772216,3299336940,8178565528,17045560208,2505907800,23160,5984842108,81490494716,1673955240,2899350000,315424320,634947560,6756366921,60]⟩,⟨[fr289,fr96,fr158,fr191,fr84,fr79,fr160,fr5,fr6,fr8,fr9,fr34,fr13,fr169,fr35,fr97,fr282,fr83],[11078162655,-69880290800,-76477297620,17825837642,15507805596,74984995776,54969814770,117484898268,12028357440,111168,15836817312,369866320412,8034985152,13916880000,1514036736,3047748288,35522986602,288]⟩,⟨[fr96,fr158,fr191,fr75,fr78,fr79,fr80,fr6,fr8,fr89,fr34,fr169,fr35,fr290,fr97,fr14,fr282,fr83],[59431907052,64590972520,28694213508,2343537336,70649830988,21870623768,4619071716,3508270920,32424,1964581572,47033531356,4059090000,441594048,11733930201,888926584,36588835248,13254385952,84]⟩,⟨[fr158,fr191,fr84,fr79,fr160,fr80,fr5,fr6,fr8,fr34,fr13,fr169,fr35,fr98,fr99,fr14,fr282,fr83],[-2680387250,2100939951,1292317133,6248749648,2734457455,1319734776,9790408189,1002363120,9264,29591286406,669582096,1159740000,126169728,391771672,761937072,3692720885,4806609326,24]⟩,⟨[fr75,fr76,fr77,fr21,fr79,fr80,fr8,fr16,fr303,fr44,fr304,fr81,fr82,fr305,fr14,fr46,fr43,fr306],[112018572,105559540,72350704,6846538044,112018572,224266016,400,7141157724,30053465,1471735732,3580013716,4649295936,123745996,1817843044,1623241248,1305929964,7221058504,4]⟩,⟨[fr131,fr75,fr76,fr77,fr315,fr21,fr79,fr67,fr80,fr8,fr11,fr12,fr323,fr304,fr14,fr46,fr43,fr306],[4562360288,133876749,211119080,144701408,30053465,6979082206,133876749,6804154277,448532032,800,286088584,247491992,4220339464,7881310592,3246482496,389671624,6676251851,8]⟩,⟨[fr284,fr94,fr75,fr76,fr77,fr315,fr21,fr79,fr67,fr80,fr8,fr44,fr304,fr81,fr14,fr46,fr43,fr306],[-4125810632,-247491992,133876749,211119080,144701408,30053465,11199421670,133876749,2583814813,448532032,800,1967125440,7881310592,4220339464,3246482496,2356797064,10896591315,8]⟩,⟨[fr96,fr75,fr76,fr77,fr315,fr21,fr79,fr67,fr80,fr8,fr97,fr44,fr304,fr81,fr14,fr46,fr43,fr306],[-12129939904,401630247,633357240,434104224,90160395,33598265010,401630247,7751444439,1345596096,2400,247491992,5901376320,23643931776,12661018392,9739447488,7070391192,32689773945,24]⟩,⟨[fr75,fr76,fr77,fr315,fr21,fr79,fr67,fr80,fr8,fr44,fr98,fr99,fr304,fr81,fr14,fr46,fr43,fr306],[133876749,211119080,144701408,30053465,11199421670,133876749,2583814813,448532032,800,1967125440,3878318640,247491992,7881310592,4220339464,3246482496,2356797064,10896591315,8]⟩,⟨[fr75,fr76,fr77,fr324,fr21,fr80,fr8,fr89,fr13,fr16,fr304,fr81,fr82,fr14,fr197,fr72,fr43,fr306],[864133913,950035860,651156336,82902884,42957074195,2018394144,3600,1278648333,61130351,29385395244,6779181884,24401151288,1113713964,14609171232,19669935349,28686715780,48358457955,36]⟩,⟨[fr76,fr77,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr13,fr16,fr90,fr82,fr14,fr43,fr306],[395848275,271315140,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,10021180533,277841769,464047485,273823017,20682127620,15]⟩,⟨[fr76,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr13,fr16,fr86,fr90,fr82,fr14,fr43,fr306],[395848275,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,10021180533,271315140,549156909,464047485,273823017,20682127620,15]⟩,⟨[fr28,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr13,fr16,fr91,fr86,fr82,fr14,fr43,fr306],[1736701734,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,10021180533,395848275,271315140,464047485,273823017,20682127620,15]⟩,⟨[fr28,fr94,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr13,fr91,fr86,fr95,fr14,fr43,fr306],[1736701734,-464047485,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,395848275,271315140,10021180533,273823017,20682127620,15]⟩,⟨[fr28,fr96,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr13,fr91,fr86,fr97,fr14,fr43,fr306],[1736701734,-9866498038,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,395848275,271315140,154682495,273823017,20682127620,15]⟩,⟨[fr28,fr88,fr84,fr79,fr80,fr5,fr6,fr8,fr89,fr23,fr13,fr91,fr86,fr98,fr99,fr14,fr43,fr306],[1736701734,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,395848275,271315140,9557133048,464047485,273823017,20682127620,15]⟩,⟨[fr75,fr108,fr78,fr79,fr67,fr80,fr22,fr6,fr8,fr86,fr66,fr103,fr82,fr14,fr104,fr43,fr109,fr306],[56009286,337009372,1951533290,56009286,1471735732,112133008,2642919094,82902884,200,36175352,426353095,52779770,61872998,3454539718,1078717074,4316131648,1790006858,2]⟩,⟨[fr75,fr108,fr21,fr79,fr67,fr80,fr5,fr6,fr8,fr110,fr86,fr111,fr82,fr14,fr104,fr43,fr109,fr306],[56009286,337009372,1951533290,56009286,1471735732,112133008,2642919094,82902884,200,52779770,36175352,268013785,61872998,811620624,1078717074,2364598358,1790006858,2]⟩]
private theorem frk17002:FQ.allOk 17 frc17002=true:=by decide +kernel
@[reducible] private noncomputable def frc17003:List FQ.C:=[⟨[fr75,fr108,fr21,fr79,fr67,fr80,fr22,fr6,fr8,fr91,fr86,fr112,fr82,fr14,fr104,fr43,fr109,fr306],[56009286,337009372,1951533290,56009286,1471735732,112133008,2642919094,82902884,200,52779770,36175352,268013785,61872998,3454539718,1078717074,2364598358,1790006858,2]⟩,⟨[fr84,fr78,fr67,fr5,fr8,fr9,fr12,fr13,fr16,fr113,fr114,fr44,fr115,fr118,fr14,fr119,fr43,fr306],[467985639,772189877,2210936733,186249784,300,168199512,92809497,84013929,4326301088,54263028,79169655,124354326,90962074,1509296549,749445297,1509296549,4908615401,3]⟩,⟨[fr84,fr78,fr67,fr5,fr8,fr12,fr13,fr16,fr123,fr124,fr125,fr44,fr115,fr118,fr14,fr127,fr43,fr306],[467985639,772189877,2210936733,186249784,300,92809497,84013929,4326301088,54263028,168199512,79169655,124354326,90962074,1509296549,749445297,1509296549,4908615401,3]⟩,⟨[fr131,fr84,fr78,fr67,fr5,fr8,fr12,fr13,fr123,fr124,fr44,fr115,fr129,fr118,fr14,fr132,fr43,fr306],[1710885108,467985639,772189877,2210936733,186249784,300,92809497,84013929,54263028,168199512,124354326,90962074,79169655,1509296549,749445297,1509296549,4908615401,3]⟩,⟨[fr131,fr143,fr21,fr3,fr8,fr12,fr13,fr184,fr167,fr137,fr135,fr129,fr194,fr14,fr197,fr72,fr43,fr306],[1140590072,908428994,164179578,1225249170,200,61872998,35283565,2154181476,103628605,112133008,36175352,52779770,20725721,811620624,3315098730,2361438686,1428739241,2]⟩,⟨[fr131,fr272,fr84,fr21,fr6,fr8,fr12,fr13,fr115,fr137,fr135,fr129,fr118,fr14,fr132,fr165,fr43,fr306],[1710885108,2397186517,467985639,585940093,124354326,300,92809497,84013929,90962074,168199512,54263028,79169655,1509296549,749445297,1509296549,2459645385,4136425524,3]⟩,⟨[fr60,fr158,fr84,fr79,fr159,fr160,fr22,fr8,fr9,fr23,fr12,fr13,fr16,fr86,fr161,fr44,fr43,fr306],[909382641,-4324952169,305397063,1719617459,494609159,2605334710,2675394299,700,392465528,1185070473,216555493,196032501,4657839086,126613732,184729195,290160094,7046324846,7]⟩,⟨[fr162,fr158,fr84,fr79,fr160,fr80,fr5,fr22,fr8,fr23,fr12,fr13,fr16,fr113,fr61,fr44,fr43,fr306],[578900578,-3018593098,147482308,1228298185,1790294913,280332520,494609159,1699020574,500,281211299,154682495,140023215,3185711016,90438380,131949425,207257210,5103747627,5]⟩,⟨[fr168,fr158,fr84,fr79,fr160,fr5,fr22,fr8,fr9,fr23,fr12,fr13,fr16,fr169,fr35,fr44,fr43,fr306],[578900578,-3018593098,147482308,1228298185,1790294913,494609159,1699020574,500,280332520,281211299,154682495,140023215,3185711016,90438380,131949425,207257210,5103747627,5]⟩,⟨[fr172,fr158,fr84,fr79,fr160,fr80,fr5,fr22,fr8,fr23,fr12,fr13,fr16,fr17,fr123,fr44,fr43,fr306],[578900578,-3018593098,147482308,1228298185,1790294913,280332520,494609159,1699020574,500,281211299,154682495,140023215,3185711016,131949425,90438380,207257210,5103747627,5]⟩,⟨[fr190,fr131,fr158,fr191,fr75,fr21,fr79,fr67,fr8,fr9,fr12,fr193,fr110,fr194,fr14,fr43,fr282,fr306],[-3904375977,20469669984,20242513154,7570166743,317552085,6573100402,3718196605,1737967605,1800,1009197072,556856982,325578168,475017930,186531489,7304585616,15998176871,4821060040,18]⟩,⟨[fr190,fr131,fr158,fr21,fr8,fr9,fr23,fr12,fr193,fr110,fr44,fr262,fr263,fr14,fr46,fr43,fr282,fr306],[-1308124929,6858776768,1718503276,2119668156,600,336399024,9029701922,185618994,108526056,158339310,2459645385,878363986,84013929,2434861872,2210936733,6516123076,4117376176,6]⟩,⟨[fr190,fr131,fr158,fr191,fr78,fr8,fr9,fr12,fr193,fr110,fr44,fr230,fr276,fr14,fr46,fr43,fr282,fr306],[-1308124929,6858776768,1190522046,676887112,2119668156,600,336399024,185618994,108526056,158339310,2459645385,940877727,84013929,2434861872,2210936733,11194433798,2499611337,6]⟩,⟨[fr190,fr131,fr158,fr191,fr78,fr8,fr9,fr23,fr12,fr193,fr110,fr44,fr279,fr280,fr14,fr46,fr43,fr306],[-2148264219,11339519648,16674369948,6357747616,15318806856,600,336399024,4880971932,185618994,108526056,158339310,2459645385,3239012190,168027858,2434861872,2210936733,7273783778,6]⟩,⟨[fr131,fr158,fr191,fr75,fr21,fr79,fr67,fr80,fr8,fr12,fr86,fr281,fr112,fr194,fr14,fr43,fr282,fr306],[20469669984,20242513154,7570166743,317552085,6573100402,3718196605,1737967605,1009197072,1800,556856982,325578168,475017930,3904375977,186531489,7304585616,15998176871,4821060040,18]⟩,⟨[fr131,fr158,fr21,fr80,fr8,fr23,fr12,fr86,fr281,fr44,fr112,fr262,fr263,fr14,fr46,fr43,fr282,fr306],[6858776768,1718503276,2119668156,336399024,600,9029701922,185618994,108526056,158339310,2459645385,1308124929,878363986,84013929,2434861872,2210936733,6516123076,4117376176,6]⟩,⟨[fr131,fr158,fr191,fr78,fr80,fr8,fr12,fr86,fr281,fr44,fr230,fr112,fr276,fr14,fr46,fr43,fr282,fr306],[6858776768,1190522046,676887112,2119668156,336399024,600,185618994,108526056,158339310,2459645385,940877727,1308124929,84013929,2434861872,2210936733,11194433798,2499611337,6]⟩,⟨[fr131,fr158,fr191,fr78,fr80,fr8,fr23,fr12,fr86,fr281,fr44,fr112,fr279,fr280,fr14,fr46,fr43,fr306],[11339519648,16674369948,6357747616,15318806856,336399024,600,4880971932,185618994,108526056,158339310,2459645385,2148264219,3239012190,168027858,2434861872,2210936733,7273783778,6]⟩,⟨[fr131,fr158,fr191,fr75,fr21,fr79,fr67,fr80,fr8,fr12,fr91,fr86,fr283,fr194,fr14,fr43,fr282,fr306],[20469669984,20242513154,7570166743,317552085,6573100402,3718196605,1737967605,1009197072,1800,556856982,475017930,325578168,3904375977,186531489,7304585616,15998176871,4821060040,18]⟩,⟨[fr131,fr158,fr21,fr80,fr8,fr23,fr12,fr91,fr86,fr44,fr283,fr262,fr263,fr14,fr46,fr43,fr282,fr306],[6858776768,1718503276,2119668156,336399024,600,9029701922,185618994,158339310,108526056,2459645385,1308124929,878363986,84013929,2434861872,2210936733,6516123076,4117376176,6]⟩,⟨[fr131,fr158,fr191,fr78,fr80,fr8,fr12,fr91,fr86,fr44,fr230,fr283,fr276,fr14,fr46,fr43,fr282,fr306],[6858776768,1190522046,676887112,2119668156,336399024,600,185618994,158339310,108526056,2459645385,940877727,1308124929,84013929,2434861872,2210936733,11194433798,2499611337,6]⟩,⟨[fr131,fr158,fr191,fr78,fr80,fr8,fr23,fr12,fr91,fr86,fr44,fr283,fr279,fr280,fr14,fr46,fr43,fr306],[11339519648,16674369948,6357747616,15318806856,336399024,600,4880971932,185618994,158339310,108526056,2459645385,2148264219,3239012190,168027858,2434861872,2210936733,7273783778,6]⟩,⟨[fr131,fr158,fr191,fr21,fr78,fr80,fr8,fr23,fr12,fr91,fr86,fr44,fr283,fr279,fr280,fr14,fr46,fr306],[11339519648,16674369948,6357747616,7273783778,8045023078,336399024,600,4880971932,185618994,158339310,108526056,2459645385,2148264219,3239012190,168027858,2434861872,2210936733,6]⟩,⟨[fr284,fr158,fr94,fr84,fr79,fr160,fr80,fr5,fr22,fr8,fr23,fr13,fr169,fr35,fr44,fr285,fr43,fr306],[-3340393511,-3018593098,-154682495,147482308,1228298185,1790294913,280332520,494609159,1699020574,500,281211299,140023215,90438380,131949425,207257210,578900578,5103747627,5]⟩]
private theorem frk17003:FQ.allOk 17 frc17003=true:=by decide +kernel
@[reducible] private noncomputable def frc17004:List FQ.C:=[⟨[fr286,fr284,fr158,fr94,fr84,fr79,fr160,fr5,fr22,fr8,fr9,fr23,fr13,fr169,fr35,fr44,fr43,fr306],[578900578,-3340393511,-3018593098,-154682495,147482308,1228298185,1790294913,494609159,1699020574,500,280332520,281211299,140023215,90438380,131949425,207257210,5103747627,5]⟩,⟨[fr284,fr158,fr94,fr191,fr75,fr79,fr80,fr8,fr89,fr169,fr35,fr287,fr194,fr333,fr14,fr197,fr43,fr306],[29741058250,36120349098,-556856982,13052023403,87202587,4143952808,1009197072,1800,1063375825,325578168,475017930,5747171961,416880987,921397992,7304585616,27169551964,9594922219,18]⟩,⟨[fr284,fr158,fr94,fr191,fr75,fr21,fr79,fr80,fr8,fr23,fr169,fr35,fr287,fr334,fr14,fr43,fr282,fr306],[3984712046,3734701164,-185618994,1680210376,168027858,4601793126,1473957822,336399024,600,2179193664,108526056,158339310,804041355,248708652,2434861872,6424612814,1635319410,6]⟩,⟨[fr284,fr158,fr94,fr21,fr80,fr8,fr23,fr169,fr35,fr287,fr44,fr262,fr263,fr14,fr46,fr43,fr282,fr306],[6673157774,1718503276,-185618994,2119668156,336399024,600,9029701922,108526056,158339310,1308124929,2459645385,878363986,84013929,2434861872,2210936733,6516123076,4117376176,6]⟩,⟨[fr284,fr158,fr94,fr191,fr80,fr8,fr89,fr275,fr169,fr35,fr287,fr44,fr276,fr14,fr46,fr197,fr43,fr306],[13346315548,16789044036,-371237988,6676018742,672798048,1200,1558733610,2899034961,217052112,316678620,2616249858,4919290770,168027858,4869723744,4421873466,27135261969,25287902557,12]⟩,⟨[fr284,fr158,fr94,fr191,fr78,fr80,fr8,fr23,fr169,fr35,fr287,fr44,fr279,fr280,fr14,fr46,fr43,fr306],[11153900654,16674369948,-185618994,6357747616,15318806856,336399024,600,4880971932,108526056,158339310,2148264219,2459645385,3239012190,168027858,2434861872,2210936733,7273783778,6]⟩,⟨[fr96,fr158,fr84,fr79,fr160,fr80,fr5,fr22,fr8,fr23,fr13,fr169,fr35,fr97,fr44,fr288,fr43,fr306],[-9866498038,-9055779294,442446924,3684894555,5370884739,840997560,1483827477,5097061722,1500,843633897,420069645,271315140,395848275,154682495,621771630,1736701734,15311242881,15]⟩,⟨[fr289,fr96,fr158,fr191,fr84,fr79,fr160,fr5,fr22,fr8,fr9,fr13,fr169,fr35,fr97,fr44,fr43,fr306],[2609995995,-14886520704,-13476886194,281211299,539188299,5895831288,8424688803,2711577522,7649118417,2400,1345596096,672111432,434104224,633357240,247491992,994834608,24385504090,24]⟩,⟨[fr96,fr158,fr191,fr75,fr21,fr79,fr80,fr6,fr8,fr89,fr169,fr35,fr290,fr97,fr14,fr43,fr282,fr306],[28326095308,30832907012,14106472064,1176195006,34557551314,11478345130,2354793168,1740960564,4200,1184359056,759682392,1108375170,5628289485,433110986,17044033104,42627290266,6757237006,42]⟩,⟨[fr158,fr191,fr84,fr79,fr160,fr80,fr5,fr8,fr13,fr169,fr35,fr44,fr98,fr99,fr14,fr43,fr282,fr306],[-3036902214,2021208629,539188299,5895831288,3204696813,1345596096,10360695939,2400,672111432,434104224,633357240,994834608,471558080,742475976,2790865563,27865498750,5219991990,24]⟩,⟨[fr372,fr373,fr88,fr84,fr78,fr79,fr374,fr5,fr6,fr8,fr89,fr23,fr13,fr336,fr90,fr375,fr14,fr376],[126659784,462841224,6676156140,4842022032,1144140108,2836763416,604391724,5787528756,464834868,1200,3839392724,2699054992,332678364,7555047852,458533539,537215904,981759012,12]⟩,⟨[fr372,fr88,fr84,fr79,fr374,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr336,fr377,fr90,fr375,fr14,fr376],[126659784,6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,7555047852,462841224,921374763,537215904,981759012,12]⟩,⟨[fr338,fr88,fr84,fr79,fr374,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr336,fr378,fr377,fr375,fr14,fr376],[1301354115,6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,7555047852,126659784,462841224,537215904,981759012,12]⟩,⟨[fr338,fr94,fr88,fr84,fr79,fr374,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr378,fr377,fr381,fr14,fr376],[1301354115,-537215904,6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,126659784,462841224,7555047852,981759012,12]⟩,⟨[fr338,fr382,fr88,fr84,fr79,fr374,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr378,fr377,fr97,fr14,fr376],[1301354115,-7375975884,6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,126659784,462841224,179071968,981759012,12]⟩,⟨[fr338,fr88,fr84,fr79,fr374,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr378,fr377,fr383,fr384,fr14,fr376],[1301354115,6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,126659784,462841224,7017831948,537215904,981759012,12]⟩,⟨[fr75,fr387,fr21,fr78,fr79,fr67,fr374,fr5,fr6,fr8,fr377,fr367,fr389,fr375,fr14,fr104,fr109,fr376],[110892788,460770788,3315290768,953043612,110892788,2504085052,201463908,5606468856,154944956,400,154280408,721664327,42219928,179071968,1941260348,1932421476,3947350108,4]⟩,⟨[fr75,fr387,fr21,fr78,fr79,fr67,fr374,fr5,fr6,fr8,fr392,fr377,fr393,fr375,fr14,fr104,fr109,fr376],[110892788,460770788,3315290768,953043612,110892788,2504085052,201463908,5606468856,154944956,400,42219928,154280408,595004543,179071968,1941260348,1932421476,3947350108,4]⟩,⟨[fr75,fr387,fr21,fr78,fr79,fr67,fr374,fr5,fr6,fr8,fr378,fr377,fr394,fr375,fr14,fr104,fr109,fr376],[110892788,460770788,3315290768,953043612,110892788,2504085052,201463908,5606468856,154944956,400,42219928,154280408,595004543,179071968,1941260348,1932421476,3947350108,4]⟩,⟨[fr84,fr21,fr78,fr67,fr6,fr8,fr9,fr12,fr13,fr336,fr395,fr396,fr44,fr115,fr118,fr14,fr398,fr376],[2239313802,1265950234,1144140108,7773299710,96339599,1200,604391724,537215904,332678364,15919373468,462841224,126659784,368495269,377322850,5563463450,3584467242,5563463450,12]⟩,⟨[fr84,fr21,fr78,fr67,fr6,fr8,fr12,fr13,fr336,fr401,fr402,fr403,fr44,fr115,fr118,fr14,fr405,fr376],[2239313802,1265950234,1144140108,7773299710,96339599,1200,537215904,332678364,15919373468,462841224,604391724,126659784,368495269,377322850,5563463450,3584467242,5563463450,12]⟩,⟨[fr409,fr84,fr21,fr78,fr67,fr6,fr8,fr12,fr13,fr401,fr402,fr44,fr115,fr407,fr118,fr14,fr410,fr376],[6334480332,2239313802,1265950234,1144140108,7773299710,96339599,1200,537215904,332678364,462841224,604391724,368495269,377322850,126659784,5563463450,3584467242,5563463450,12]⟩,⟨[fr362,fr158,fr84,fr78,fr79,fr159,fr22,fr6,fr8,fr9,fr89,fr23,fr12,fr13,fr336,fr377,fr425,fr376],[2429568743,-7804370768,7098451288,1144140108,2836763416,5641073140,1274670244,464834868,1200,604391724,4967607352,11724772016,537215904,332678364,9274261204,462841224,126659784,12]⟩,⟨[fr426,fr158,fr84,fr78,fr79,fr374,fr22,fr6,fr8,fr89,fr23,fr12,fr13,fr336,fr395,fr363,fr427,fr376],[2429568743,-13445443908,7098451288,1144140108,2836763416,604391724,1274670244,464834868,1200,10608680492,11724772016,537215904,332678364,20556407484,462841224,126659784,11282146280,12]⟩]
private theorem frk17004:FQ.allOk 17 frc17004=true:=by decide +kernel
@[reducible] private noncomputable def frc17005:List FQ.C:=[⟨[fr426,fr158,fr84,fr374,fr5,fr8,fr34,fr12,fr13,fr166,fr167,fr336,fr395,fr363,fr14,fr197,fr87,fr376],[433784705,-2225385380,1614007344,201463908,1547796216,400,381380036,179071968,110892788,154944956,2225385380,2339277316,154280408,42219928,327253004,427282844,2836763416,4]⟩,⟨[fr426,fr271,fr272,fr158,fr84,fr78,fr374,fr5,fr6,fr8,fr12,fr13,fr336,fr395,fr363,fr14,fr165,fr376],[433784705,-2225385380,45902808,-2225385380,1614007344,381380036,201463908,1929176252,154944956,400,179071968,110892788,2339277316,154280408,42219928,327253004,2836763416,4]⟩,⟨[fr431,fr158,fr84,fr79,fr5,fr6,fr8,fr9,fr89,fr23,fr34,fr12,fr13,fr336,fr432,fr341,fr14,fr376],[1301354115,-6676156140,4842022032,2836763416,4643388648,464834868,1200,604391724,3839392724,1554914884,1144140108,537215904,332678364,7017831948,462841224,126659784,981759012,12]⟩,⟨[fr435,fr409,fr158,fr84,fr78,fr79,fr374,fr5,fr8,fr34,fr12,fr13,fr337,fr401,fr442,fr44,fr14,fr376],[203269003,426911108,-842291168,1152975940,1429117292,842291168,201463908,3898976316,400,1257419764,179071968,110892788,42219928,154280408,2305157020,154944956,788284408,4]⟩,⟨[fr445,fr409,fr158,fr446,fr5,fr8,fr9,fr12,fr447,fr392,fr194,fr448,fr449,fr14,fr450,fr197,fr165,fr376],[-1482146847,20651901308,9270203932,20095159496,10098664728,400,201463908,179071968,154280408,42219928,110892788,288626196,935843976,1941260348,8715739992,6883312220,2305087928,4]⟩,⟨[fr445,fr409,fr158,fr191,fr451,fr446,fr8,fr9,fr12,fr447,fr392,fr194,fr448,fr449,fr14,fr197,fr165,fr376],[-1482146847,7187015004,9270203932,3366221576,1382924736,3264051616,400,201463908,179071968,154280408,42219928,110892788,288626196,4302065552,1941260348,6883312220,2305087928,4]⟩,⟨[fr445,fr409,fr158,fr75,fr446,fr464,fr465,fr8,fr9,fr12,fr447,fr392,fr449,fr204,fr197,fr165,fr466,fr376],[13746949515,78890439268,6717071252,6717071252,93045375760,155003519984,4803293636,12400,6245381148,5551231008,4782692648,1308817768,18539852368,60179070788,213382678820,87939665896,3279394824,124]⟩,⟨[fr445,fr409,fr158,fr75,fr206,fr446,fr464,fr8,fr9,fr12,fr447,fr392,fr194,fr449,fr14,fr197,fr165,fr376],[480318504,2643168932,265837744,72156549,4398297357,2952305708,5540851836,400,201463908,179071968,154280408,42219928,38736239,647217780,6339557705,6883312220,2449401026,4]⟩,⟨[fr445,fr158,fr75,fr79,fr5,fr8,fr9,fr89,fr12,fr336,fr447,fr392,fr467,fr449,fr14,fr197,fr468,fr376],[-595004543,-6832815196,110892788,842291168,1338134476,400,201463908,6101416816,179071968,11554136948,154280408,42219928,154944956,492272824,1941260348,6041021052,10780165304,4]⟩,⟨[fr409,fr158,fr191,fr464,fr469,fr8,fr9,fr12,fr447,fr392,fr194,fr449,fr204,fr470,fr197,fr165,fr43,fr376],[8435278531,9445791762,3009981269,4446440541,6939579354,300,151097931,134303976,115710306,31664946,83169591,5643702702,1455945261,216469647,5162484165,1295876652,1931838451,3]⟩,⟨[fr445,fr409,fr158,fr206,fr464,fr469,fr78,fr8,fr9,fr12,fr447,fr392,fr194,fr14,fr470,fr197,fr165,fr376],[1128747035,3220421324,554463940,11034508704,10443575528,1727835536,935843976,400,201463908,179071968,154280408,42219928,110892788,12975769052,288626196,5947468244,1727835536,4]⟩,⟨[fr409,fr158,fr191,fr471,fr464,fr469,fr472,fr8,fr9,fr12,fr447,fr392,fr449,fr204,fr197,fr165,fr43,fr376],[4942155709,5037803439,1679267813,83169591,1119656901,4194982851,116208717,300,151097931,134303976,115710306,31664946,2067410289,1455945261,5162484165,2127572562,102107449,3]⟩,⟨[fr445,fr409,fr158,fr206,fr471,fr464,fr469,fr78,fr8,fr9,fr12,fr447,fr392,fr194,fr14,fr197,fr165,fr376],[4154205395,9995423336,774724780,28840846428,288626196,28786123292,9797604104,2300244924,1600,805855632,716287872,617121632,168879712,154944956,36605887820,25233003956,9797604104,16]⟩,⟨[fr445,fr409,fr158,fr75,fr476,fr78,fr8,fr9,fr12,fr447,fr392,fr194,fr14,fr477,fr197,fr165,fr478,fr376],[272979474831,1004496142580,287931486724,100960185224,3698423594320,365351634032,81200,40897173324,36351609504,31318922824,8570645384,37394260300,394075850644,118123215132,1031960746628,201920370448,115843209560,812]⟩,⟨[fr445,fr409,fr158,fr75,fr78,fr8,fr9,fr23,fr12,fr447,fr392,fr479,fr230,fr194,fr14,fr480,fr165,fr376],[-32910467293,138755000496,2126701952,577252392,111825682444,3200,1611711264,56759184684,1432575744,1234243264,337759424,47843115684,29402412260,309889912,15530082784,102685246612,19595208208,32]⟩,⟨[fr445,fr409,fr158,fr75,fr476,fr78,fr8,fr9,fr12,fr447,fr392,fr479,fr194,fr14,fr197,fr165,fr478,fr376],[83532577707,397130447816,63429643492,38638450532,1032655569868,348492718364,51200,25787380224,22921211904,19747892224,5404150784,236246430264,4958238592,248481324544,532571245796,313523331328,29402412260,512]⟩,⟨[fr445,fr409,fr158,fr481,fr78,fr8,fr9,fr23,fr12,fr447,fr392,fr479,fr230,fr194,fr14,fr480,fr165,fr376],[-44888454427,174544648800,1549449560,577252392,140111049652,3200,1611711264,85044551892,1432575744,1234243264,337759424,58233658740,38638450532,309889912,15530082784,155215214284,19595208208,32]⟩,⟨[fr445,fr409,fr158,fr75,fr476,fr5,fr8,fr9,fr34,fr12,fr447,fr392,fr479,fr194,fr14,fr197,fr165,fr376],[480318504,2643168932,265837744,72156549,5540851836,4398297357,400,201463908,2952305708,179071968,154280408,42219928,2305087928,38736239,1941260348,6883312220,2449401026,4]⟩,⟨[fr445,fr409,fr158,fr75,fr436,fr78,fr8,fr9,fr12,fr447,fr392,fr230,fr194,fr14,fr197,fr480,fr87,fr376],[-6487917879,37482089792,1063350976,288626196,15947705228,16043578152,1600,805855632,716287872,617121632,168879712,6727353516,154944956,7765041392,11489670728,11473360236,9797604104,16]⟩,⟨[fr445,fr409,fr158,fr75,fr476,fr5,fr8,fr9,fr34,fr12,fr167,fr447,fr392,fr194,fr14,fr197,fr87,fr376],[768454495,338081004,-886706220,72156549,6693395800,4398297357,400,201463908,647217780,179071968,1152543964,154280408,42219928,38736239,1941260348,6883312220,2449401026,4]⟩,⟨[fr445,fr409,fr158,fr497,fr446,fr8,fr9,fr12,fr447,fr392,fr44,fr262,fr449,fr14,fr46,fr197,fr480,fr376],[-456506265,3443652174,1193952726,55446394,5190929904,200,100731954,89535984,77140204,21109964,709190854,1193952726,2578595470,970630174,631718376,2247703384,1079587126,2]⟩,⟨[fr445,fr409,fr476,fr8,fr9,fr89,fr12,fr447,fr392,fr44,fr263,fr449,fr14,fr46,fr197,fr43,fr498,fr376],[491645343,3695113527,12538798981,700,352561839,1989921210,313375944,269990714,73884874,2482167989,198992121,2995348862,3397205609,2211014316,12045796385,2327933799,203921863,7]⟩,⟨[fr445,fr409,fr158,fr261,fr5,fr8,fr9,fr34,fr12,fr447,fr392,fr479,fr44,fr263,fr14,fr46,fr197,fr376],[-927682907,7500449796,2694478176,2140014236,2447062356,400,201463908,2109215572,179071968,154280408,42219928,3867849772,1418381708,55446394,1941260348,1263436752,6883312220,4]⟩,⟨[fr445,fr409,fr158,fr499,fr446,fr8,fr9,fr12,fr447,fr392,fr44,fr262,fr263,fr449,fr14,fr46,fr197,fr376],[-12115877036,112096019878,37044568943,916483058,142070610815,7200,3626350344,3223295424,2777047344,759958704,25530870744,31646633313,539793563,70158107274,34942686264,22741861536,92252986647,72]⟩]
private theorem frk17005:FQ.allOk 17 frc17005=true:=by decide +kernel
@[reducible] private noncomputable def frc17006:List FQ.C:=[⟨[fr445,fr409,fr158,fr499,fr261,fr5,fr8,fr9,fr34,fr12,fr447,fr392,fr479,fr44,fr14,fr46,fr197,fr376],[-373218967,4728130096,1308318326,110892788,1308318326,4775810904,400,201463908,3218143452,179071968,154280408,42219928,4145081742,1418381708,1941260348,1263436752,6883312220,4]⟩,⟨[fr445,fr409,fr271,fr272,fr158,fr21,fr78,fr6,fr8,fr9,fr12,fr447,fr392,fr263,fr14,fr165,fr282,fr376],[-2783048721,14765649844,2552192936,-23448338672,4215584756,1802565304,1144140108,464834868,1200,604391724,537215904,462841224,126659784,166339182,5823781044,8510290248,10287892480,12]⟩,⟨[fr445,fr409,fr158,fr476,fr5,fr8,fr9,fr89,fr12,fr447,fr392,fr44,fr276,fr204,fr46,fr197,fr43,fr376],[387075804,191828954,-431958884,3403669030,3303089232,200,100731954,154726914,89535984,77140204,21109964,709190854,27723197,970630174,631718376,3996120050,918237862,2]⟩,⟨[fr445,fr409,fr158,fr191,fr78,fr8,fr9,fr23,fr34,fr12,fr447,fr392,fr44,fr279,fr280,fr14,fr46,fr376],[-4446440541,23637072884,32994118404,12171411064,29173046124,1200,604391724,8523109464,2633146216,537215904,462841224,126659784,4255145124,5183506608,332678364,5823781044,3790310256,12]⟩,⟨[fr409,fr158,fr191,fr75,fr78,fr79,fr67,fr374,fr5,fr8,fr12,fr377,fr501,fr394,fr194,fr14,fr282,fr376],[129609311508,133616722208,48658613974,1948226823,66133494034,19536738802,7523611296,5439525516,15747784299,10800,4834943136,4165571016,1139938056,24432150285,1045878453,52414029396,23163896452,108]⟩,⟨[fr409,fr158,fr78,fr374,fr261,fr8,fr23,fr12,fr377,fr501,fr44,fr394,fr262,fr263,fr14,fr46,fr282,fr376],[14765649844,4215584756,3999643084,604391724,749627632,1200,16095069904,537215904,462841224,126659784,4255145124,2783048721,1802565304,166339182,5823781044,3790310256,7735699544,12]⟩,⟨[fr409,fr158,fr191,fr78,fr374,fr8,fr12,fr377,fr501,fr44,fr230,fr394,fr276,fr14,fr46,fr43,fr282,fr376],[14765649844,-602857212,353511536,5498898348,604391724,1200,537215904,462841224,126659784,4255145124,2762732520,2783048721,166339182,5823781044,3790310256,5129348944,4619455488,12]⟩,⟨[fr409,fr158,fr191,fr78,fr374,fr8,fr23,fr34,fr12,fr377,fr501,fr44,fr394,fr279,fr280,fr14,fr46,fr376],[23637072884,32994118404,12171411064,29173046124,604391724,1200,8523109464,2633146216,537215904,462841224,126659784,4255145124,4446440541,5183506608,332678364,5823781044,3790310256,12]⟩,⟨[fr409,fr158,fr191,fr75,fr78,fr79,fr67,fr374,fr5,fr8,fr12,fr378,fr377,fr502,fr194,fr14,fr282,fr376],[129609311508,133616722208,48658613974,1948226823,66133494034,19536738802,7523611296,5439525516,15747784299,10800,4834943136,1139938056,4165571016,24432150285,1045878453,52414029396,23163896452,108]⟩,⟨[fr409,fr158,fr78,fr374,fr261,fr8,fr23,fr12,fr378,fr377,fr44,fr502,fr262,fr263,fr14,fr46,fr282,fr376],[14765649844,4215584756,3999643084,604391724,749627632,1200,16095069904,537215904,126659784,462841224,4255145124,2783048721,1802565304,166339182,5823781044,3790310256,7735699544,12]⟩,⟨[fr409,fr158,fr191,fr21,fr78,fr374,fr8,fr12,fr378,fr377,fr44,fr230,fr502,fr276,fr14,fr46,fr282,fr376],[14765649844,-602857212,353511536,5129348944,369549404,604391724,1200,537215904,126659784,462841224,4255145124,2762732520,2783048721,166339182,5823781044,3790310256,4619455488,12]⟩,⟨[fr409,fr158,fr191,fr78,fr374,fr8,fr23,fr34,fr12,fr378,fr377,fr44,fr502,fr279,fr280,fr14,fr46,fr376],[23637072884,32994118404,12171411064,29173046124,604391724,1200,8523109464,2633146216,537215904,126659784,462841224,4255145124,4446440541,5183506608,332678364,5823781044,3790310256,12]⟩,⟨[fr503,fr158,fr94,fr84,fr79,fr374,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr432,fr341,fr504,fr14,fr376],[-7555047852,-6676156140,-537215904,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,462841224,126659784,1301354115,981759012,12]⟩,⟨[fr505,fr503,fr158,fr94,fr84,fr79,fr5,fr6,fr8,fr9,fr89,fr23,fr34,fr13,fr432,fr341,fr14,fr376],[1301354115,-7555047852,-6676156140,-537215904,4842022032,2836763416,4643388648,464834868,1200,604391724,3839392724,1554914884,1144140108,332678364,462841224,126659784,981759012,12]⟩,⟨[fr503,fr158,fr94,fr191,fr75,fr78,fr79,fr374,fr8,fr34,fr432,fr341,fr506,fr194,fr14,fr197,fr282,fr376],[13863818708,15403607008,-537215904,5685164934,216469647,5877064463,2449401026,604391724,1200,1749753811,462841224,126659784,2714683365,116208717,5823781044,4257624243,2016461732,12]⟩,⟨[fr503,fr158,fr94,fr21,fr374,fr261,fr8,fr23,fr432,fr341,fr506,fr44,fr263,fr14,fr46,fr43,fr282,fr376],[14228433940,4215584756,-537215904,394512476,604391724,2552192936,1200,10687373992,462841224,126659784,2783048721,4255145124,166339182,5823781044,3790310256,1408052828,7735699544,12]⟩,⟨[fr503,fr158,fr94,fr191,fr374,fr8,fr89,fr275,fr432,fr341,fr506,fr44,fr276,fr14,fr46,fr197,fr43,fr376],[14228433940,17830260876,-537215904,6807338060,604391724,1200,928361484,3213629916,462841224,126659784,2783048721,4255145124,166339182,5823781044,3790310256,27190350216,8342978860,12]⟩,⟨[fr503,fr158,fr94,fr191,fr78,fr374,fr8,fr23,fr34,fr432,fr341,fr506,fr44,fr279,fr280,fr14,fr46,fr376],[23099856980,32994118404,-537215904,12171411064,29173046124,604391724,1200,8523109464,2633146216,462841224,126659784,4446440541,4255145124,5183506608,332678364,5823781044,3790310256,12]⟩,⟨[fr503,fr271,fr272,fr158,fr94,fr75,fr21,fr78,fr374,fr6,fr8,fr432,fr341,fr506,fr14,fr165,fr282,fr376],[8905580116,1221479480,-26775122312,1554157844,-537215904,332678364,4796670580,1476818472,604391724,464834868,1200,462841224,126659784,1785013629,5823781044,8510290248,10287892480,12]⟩,⟨[fr382,fr158,fr84,fr79,fr374,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr432,fr341,fr97,fr507,fr14,fr376],[-7375975884,-6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,462841224,126659784,179071968,1301354115,981759012,12]⟩,⟨[fr382,fr158,fr191,fr84,fr79,fr5,fr6,fr8,fr9,fr89,fr34,fr13,fr432,fr341,fr97,fr14,fr282,fr376],[-870841208,-2164021918,2123867541,4478627604,5673526832,8898048575,929669736,2400,1208783448,2862097709,4412147757,665356728,925682448,253319568,358143936,7168934484,4427959018,24]⟩,⟨[fr382,fr158,fr191,fr75,fr78,fr79,fr374,fr6,fr8,fr11,fr432,fr341,fr508,fr97,fr14,fr43,fr282,fr376],[9084652084,10072038788,4258940472,332678364,10532429524,3037460992,604391724,464834868,1200,602092728,462841224,126659784,1785013629,179071968,5823781044,4796670580,1770011536,12]⟩,⟨[fr158,fr84,fr79,fr374,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr432,fr341,fr383,fr384,fr14,fr282,fr376],[-1602939250,1119656901,1418381708,302195862,2755479029,232417434,600,184557542,4247735082,572070054,166339182,231420612,63329892,38638334,268607952,1792233621,2168923525,6]⟩]
private theorem frk17006:FQ.allOk 17 frc17006=true:=by decide +kernel
@[reducible] private noncomputable def frc18000:List FQ.C:=[⟨[fr84,fr79,fr5,fr6,fr8,fr9,fr89,fr23,fr34,fr12,fr13,fr16,fr113,fr114,fr115,fr116,fr14,fr117,fr83],[5033468235,7810937060,5855695947,1252953900,11580,1649668470,9800386108,2992421054,30944861250,952421340,836977620,18506693046,1449675000,157712160,6756366921,4402830792,8033972925,4402830792,30]⟩,⟨[fr84,fr79,fr5,fr6,fr8,fr89,fr23,fr34,fr12,fr13,fr16,fr123,fr124,fr125,fr115,fr116,fr14,fr126,fr83],[5033468235,7810937060,5855695947,1252953900,11580,9800386108,2992421054,30944861250,952421340,836977620,18506693046,1449675000,1649668470,157712160,6756366921,4402830792,8033972925,4402830792,30]⟩,⟨[fr84,fr79,fr5,fr6,fr8,fr89,fr23,fr34,fr12,fr13,fr16,fr123,fr124,fr115,fr116,fr129,fr14,fr130,fr83],[5033468235,7810937060,5855695947,1252953900,11580,9800386108,2992421054,30944861250,952421340,836977620,18506693046,1449675000,1649668470,6756366921,4402830792,157712160,8033972925,4402830792,30]⟩,⟨[fr131,fr84,fr78,fr5,fr6,fr8,fr89,fr33,fr34,fr12,fr13,fr134,fr115,fr116,fr135,fr129,fr136,fr14,fr83],[703721106,1006693647,3900409678,4930797607,250590780,2316,1319734776,1327601978,2288562572,190484268,167395524,2343281118,617096765,329933694,289935000,31542432,329933694,1606794585,6]⟩,⟨[fr147,fr145,fr84,fr78,fr5,fr8,fr34,fr13,fr95,fr44,fr115,fr118,fr148,fr82,fr149,fr14,fr132,fr87,fr83],[289935000,31542432,1006693647,5660056046,4483018813,2316,528916204,167395524,865017570,250590780,177185173,2840593232,94627296,190484268,329933694,1606794585,1930789538,4185380676,6]⟩,⟨[fr147,fr145,fr84,fr78,fr3,fr5,fr6,fr8,fr34,fr13,fr95,fr44,fr115,fr150,fr118,fr148,fr82,fr14,fr83],[289935000,31542432,1006693647,5660056046,4521446464,4483018813,168032894,2316,5050362668,167395524,865017570,82557886,177185173,329933694,579870000,94627296,190484268,1606794585,6]⟩,⟨[fr190,fr131,fr158,fr75,fr78,fr5,fr8,fr9,fr34,fr12,fr193,fr110,fr233,fr194,fr235,fr14,fr236,fr165,fr83],[-892879621,13652089916,5711648072,69831886,6930380884,11595883082,1544,219955796,10907298976,126989512,193290000,21028288,13433040824,41765130,5432990536,1742325488,5432990536,2706723524,4]⟩,⟨[fr190,fr131,fr158,fr75,fr238,fr199,fr78,fr5,fr8,fr9,fr12,fr193,fr110,fr239,fr233,fr240,fr14,fr165,fr83],[183059963,1121804690,3703902,55798508,83530260,1849757014,3465190442,4148218906,772,109977898,63494756,96645000,10514144,52094606,1346401184,52094606,871162744,1562187412,2]⟩,⟨[fr84,fr79,fr5,fr6,fr8,fr9,fr89,fr23,fr12,fr13,fr16,fr113,fr114,fr115,fr116,fr14,fr117,fr43,fr306],[4679856390,8198817950,6214971462,1243543260,3000,1681995120,9912740638,2516296634,928094970,840139290,19114266096,542630280,791696550,6946806936,4527889647,7494452970,4527889647,41364255240,30]⟩,⟨[fr84,fr79,fr5,fr6,fr8,fr89,fr23,fr12,fr13,fr16,fr123,fr124,fr125,fr115,fr116,fr14,fr126,fr43,fr306],[4679856390,8198817950,6214971462,1243543260,3000,9912740638,2516296634,928094970,840139290,19114266096,542630280,1681995120,791696550,6946806936,4527889647,7494452970,4527889647,41364255240,30]⟩,⟨[fr84,fr79,fr5,fr6,fr8,fr89,fr23,fr12,fr13,fr16,fr123,fr124,fr115,fr116,fr129,fr14,fr130,fr43,fr306],[4679856390,8198817950,6214971462,1243543260,3000,9912740638,2516296634,928094970,840139290,19114266096,542630280,1681995120,6946806936,4527889647,791696550,7494452970,4527889647,41364255240,30]⟩,⟨[fr131,fr84,fr79,fr3,fr5,fr6,fr8,fr11,fr12,fr13,fr325,fr115,fr116,fr135,fr129,fr136,fr14,fr43,fr306],[121763004,155995213,224266016,396876923,189741396,41451442,100,249793176,30936499,28004643,235544083,105076030,56066504,18087676,26389885,56066504,249815099,981931585,1]⟩,⟨[fr147,fr145,fr84,fr78,fr67,fr6,fr8,fr13,fr95,fr44,fr115,fr118,fr148,fr82,fr149,fr14,fr132,fr43,fr306],[54263028,79169655,467985639,585940093,2397186517,93124892,300,84013929,438862521,31229434,90962074,1271787584,237508965,92809497,168199512,749445297,995062016,4722365617,3]⟩,⟨[fr147,fr145,fr84,fr67,fr3,fr5,fr8,fr13,fr95,fr325,fr44,fr115,fr150,fr332,fr148,fr82,fr14,fr43,fr306],[54263028,79169655,467985639,772616580,1438320153,519314922,300,84013929,438862521,1105255015,124354326,90962074,168199512,108526056,237508965,92809497,749445297,2698105371,3]⟩,⟨[fr84,fr79,fr5,fr6,fr8,fr9,fr89,fr23,fr34,fr12,fr13,fr336,fr395,fr396,fr115,fr116,fr14,fr397,fr376],[2239313802,2836763416,2040680418,464834868,1200,604391724,3839392724,1554914884,1144140108,537215904,332678364,7017831948,462841224,126659784,2602708230,1669039035,3584467242,1669039035,12]⟩,⟨[fr84,fr79,fr5,fr6,fr8,fr89,fr23,fr34,fr12,fr13,fr336,fr401,fr402,fr403,fr115,fr116,fr14,fr404,fr376],[2239313802,2836763416,2040680418,464834868,1200,3839392724,1554914884,1144140108,537215904,332678364,7017831948,462841224,604391724,126659784,2602708230,1669039035,3584467242,1669039035,12]⟩,⟨[fr84,fr79,fr5,fr6,fr8,fr89,fr23,fr34,fr12,fr13,fr336,fr401,fr402,fr115,fr116,fr407,fr14,fr408,fr376],[2239313802,2836763416,2040680418,464834868,1200,3839392724,1554914884,1144140108,537215904,332678364,7017831948,462841224,604391724,2602708230,1669039035,126659784,3584467242,1669039035,12]⟩,⟨[fr409,fr84,fr79,fr5,fr6,fr8,fr11,fr34,fr12,fr13,fr325,fr134,fr115,fr116,fr412,fr407,fr413,fr14,fr376],[749673270,1119656901,1208783448,736410618,232417434,600,4197653646,572070054,268607952,166339182,1135600157,2413224213,591589241,302195862,231420612,63329892,302195862,1792233621,6]⟩,⟨[fr420,fr418,fr84,fr21,fr78,fr67,fr6,fr8,fr13,fr381,fr44,fr115,fr118,fr148,fr375,fr421,fr14,fr410,fr376],[462841224,126659784,2239313802,1265950234,1144140108,7773299710,96339599,1200,332678364,1842949668,368495269,377322850,5183484098,379979352,537215904,604391724,3584467242,3653409926,12]⟩,⟨[fr420,fr418,fr84,fr5,fr6,fr8,fr34,fr13,fr381,fr325,fr134,fr115,fr150,fr332,fr118,fr148,fr375,fr14,fr376],[462841224,126659784,2239313802,2681604684,464834868,1200,1144140108,332678364,1842949668,5091695026,4255145124,377322850,604391724,415618425,510064023,379979352,537215904,3584467242,12]⟩,⟨[fr435,fr158,fr436,fr79,fr160,fr374,fr437,fr22,fr6,fr8,fr12,fr13,fr336,fr337,fr401,fr240,fr438,fr165,fr376],[932829879,-4842333574,3468691008,332481936,3358535626,402927816,1151316012,2834550556,309889912,800,358143936,221785576,5461680260,84439856,308560816,1151316012,4121295698,4676081024,8]⟩]
private theorem frk18000:FQ.allOk 18 frc18000=true:=by decide +kernel
@[reducible] private noncomputable def frc19000:List FQ.C:=[⟨[fr138,fr139,fr84,fr79,fr5,fr6,fr8,fr9,fr89,fr23,fr34,fr13,fr95,fr115,fr116,fr140,fr82,fr136,fr14,fr83],[1449675000,157712160,5033468235,7810937060,5855695947,1252953900,11580,619324158,9800386108,2992421054,30944861250,836977620,19459114386,6756366921,3929694312,473136480,952421340,1030344312,8033972925,30]⟩,⟨[fr138,fr139,fr84,fr79,fr5,fr6,fr8,fr89,fr23,fr34,fr13,fr95,fr115,fr116,fr141,fr82,fr136,fr142,fr14,fr83],[2029545000,220797024,7046855529,10935311884,7207055673,1754135460,16212,12234162572,2207552170,43322805750,1171768668,29224597446,8963454363,5792368614,1238648316,1333389876,1733278614,576257244,11247562095,42]⟩,⟨[fr143,fr144,fr145,fr84,fr78,fr79,fr5,fr6,fr8,fr11,fr34,fr13,fr95,fr116,fr141,fr82,fr136,fr14,fr146,fr83],[743266493,144967500,15771216,874980070,848743403,849121980,1197939353,125295390,1158,204084822,2245742722,83697762,1281630765,212280495,760008614,95242134,164966847,431764046,470073614,3]⟩,⟨[fr144,fr145,fr84,fr78,fr79,fr3,fr5,fr6,fr8,fr89,fr34,fr13,fr95,fr115,fr116,fr141,fr82,fr136,fr14,fr83],[869805000,94627296,3020080941,7380924518,2806267780,5640883368,7246300739,751772340,6948,2288464100,16826875600,502186572,7689784590,2229799479,1273682970,1739610000,571452804,989801082,4820383755,18]⟩,⟨[fr138,fr139,fr84,fr79,fr5,fr6,fr8,fr9,fr89,fr23,fr13,fr95,fr115,fr116,fr140,fr82,fr136,fr14,fr43,fr306],[542630280,791696550,4679856390,8198817950,6214971462,1243543260,3000,614455683,9912740638,2516296634,840139290,20042361066,6946806936,2152799997,2375089650,928094970,1067539437,7494452970,41364255240,30]⟩,⟨[fr138,fr139,fr84,fr79,fr5,fr6,fr8,fr11,fr13,fr95,fr325,fr115,fr116,fr141,fr82,fr136,fr14,fr43,fr326,fr306],[54263028,79169655,467985639,1106902272,850732803,124354326,300,861061431,84013929,1545764793,200177321,459929498,276725568,237508965,92809497,168199512,749445297,3637864797,498560727,3]⟩,⟨[fr144,fr145,fr84,fr79,fr5,fr6,fr8,fr89,fr23,fr13,fr95,fr115,fr116,fr141,fr82,fr136,fr14,fr146,fr43,fr306],[54263028,79169655,467985639,819881795,495949179,124354326,300,802952113,533729,84013929,2061696429,631906710,405708477,156934959,92809497,168199512,749445297,48408903,4136425524,3]⟩,⟨[fr144,fr145,fr84,fr79,fr3,fr5,fr6,fr8,fr89,fr11,fr13,fr95,fr115,fr116,fr331,fr82,fr136,fr14,fr43,fr306],[18087676,26389885,155995213,273116022,104623306,165316393,41451442,100,267828614,104089577,28004643,687232143,210635570,135236159,36175352,30936499,56066504,249815099,1274185202,1]⟩,⟨[fr143,fr415,fr416,fr84,fr79,fr5,fr6,fr8,fr9,fr89,fr23,fr34,fr13,fr381,fr116,fr140,fr375,fr413,fr14,fr376],[5205416460,462841224,126659784,4842022032,2836763416,4643388648,464834868,1200,241014489,3839392724,1554914884,1144140108,332678364,7555047852,1289059683,379979352,537215904,363377235,981759012,12]⟩,⟨[fr143,fr415,fr416,fr84,fr79,fr5,fr6,fr8,fr89,fr34,fr13,fr381,fr134,fr116,fr141,fr375,fr413,fr14,fr72,fr376],[5413443734,501411326,137214766,4869100226,2894363811,4428156629,503571107,1300,3735957601,1239485117,360401561,8626850219,4649908,1657580353,411644298,581983896,654757701,1439995905,527089853,13]⟩,⟨[fr143,fr417,fr418,fr84,fr78,fr79,fr5,fr6,fr8,fr11,fr34,fr13,fr381,fr116,fr141,fr375,fr413,fr14,fr419,fr376],[1689817618,231420612,63329892,1964565710,497963338,1968742152,1450321744,232417434,600,1651081332,74106716,166339182,2890216986,492185538,1141113265,268607952,302195862,947324812,678272041,6]⟩,⟨[fr417,fr418,fr84,fr79,fr5,fr6,fr8,fr33,fr11,fr34,fr13,fr381,fr325,fr115,fr116,fr141,fr375,fr413,fr14,fr376],[231420612,63329892,1119656901,1968742152,1463993679,232417434,600,1107562413,1651081332,572070054,166339182,2890216986,248981669,844908809,492185538,462841224,268607952,302195862,1792233621,6]⟩]
private theorem frk19000:FQ.allOk 19 frc19000=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
set_option Elab.async true
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashG1024x68p4889f8cd69:MixRules62 .psi 1024 ⟨1641972478,1206391106,-1732595221,335564549,1037468567,-1373017116,-256374861,0,31747378,2404512491,27899254,41765130,-557198443,386,54988949,0,5257072⟩ 48322500:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 0 z0x0 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz z0x1 z0x3 d0x3 un h.q.hc h.pay.pos h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 1 z0x0 ezr erz ue kwz h.q.hi h.pay.pole.1 z0x1 z0x3 un h.q.hc h.pay.pos d0x3 d0x4 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 0 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 0 z0x0 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 1 z0x0 h.pay.floor ezr ez av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 3 z0x0 ezr ez erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d3x2 d2x1 d0x0 az h.bi hz.hw ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 5 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 h.limit ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 9 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc d2x1 z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 10 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 13 z0x0 ez h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 18 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 0 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 20 z0x0 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 21 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 22 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 1 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 3 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 1 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 4 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 z0x0 d1x1 h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 5 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d3x1 z0x0 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 7 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 2 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 3 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos d0x1 d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 4 ez d0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut z0x1 d0x0 h.bi uk ζ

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 0 h.pay.floor z0x1 d1x1 h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg d0x0 cm h.bi uk ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 12 z0x1 h.so ie h.q.hL d1x0 h.q.hi h.cz h.q.he.1 h.pay.pos hg d1x2 ut d0x0 cm h.bi um ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 1 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x0 cm h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 2 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg d1x2 z0x0 cm h.bi ζ
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 13 z0x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos hg z0x1 d2x2 ut d0x0 cm h.bi um ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 14 z0x0 d2x1 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 d1x0 ut d0x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 15 z0x0 d2x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 ut d0x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 z0x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d0x0 h.bi um ζ
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 3 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x1 d2x2 cm h.bi ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 4 z0x0 d2x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d1x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 5 z0x0 d2x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 6 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 3 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 ie h.q.hi h.cz d0x1 h.q.he.1 h.pay.pos hg d1x2 z0x0 ut z0x2 cm h.bi gr um ef ζ
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 4 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 4 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 7 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz hg d1x1 ut d0x0 z0x2 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz hg z0x2 d0x1 ut z0x0 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 9 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz hg z0x1 d0x1 ut z0x0 cm h.bi gr hw ζ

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
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 0 h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x1 wax1 hs d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 10 h.so ie h.q.hi h.cz hL h.q.he.1 h.q.hc h.pay.pos hg d3x1 wax1 ut hs d0x0 h.bi d3x0 um ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 5 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 1 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 11 h.so ie h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 um ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 6 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 2 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 g0x0 h.so ie h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 um ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 7 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 3 g0x0 h.so ie h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr h.q.he.1 h.q.hc h.pay.pos ur hs d0x0 d2x2 wax2 lmu2 h.bi ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 18 g0x0 h.so ie h.q.hi h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.q.hc h.pay.pos ur hs wax0 d2x2 wax2 h.bi ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 0 y2 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 1 y2 y h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 lmu h.bi ζ
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 2 hk y2 y h.so ie av h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos g0x0 d2x0 d0x0 cm lmu h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 4 y2 y h.so ie h.q.hi h.cz h.q.he.1 h.pay.pos g0x0 ut hs d0x0 d2x0 cm lmu2 h.bi d1x0 um ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 3 y2 y h.so ie av ue h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 hs d2x0 d0x0 cm lmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 5 y2 y h.so ie ue h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos g0x0 ut hs d1x0 d0x0 d2x0 cm h.bi ζ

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
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 9 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 13 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 w (1126) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 14 wax0 high.eq ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha un h.q.hc h.pay.pos hg d0x1 wax1 h.bi d1x0 ζ
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 19 wax0 g0x0 d1x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d0x1 wax1 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 15 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos hg d2x1 d2x2 d0x1 wax1 h.bi um ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 16 wax0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d0x3 wax3 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (358) with d1x0|d1x0
    ·rcases step53 r (716) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 10 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 17 wax0 high.eq d2x0 h.so av la h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax2 d0x2 ut d1x0 ζ
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 wax0 g0x0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d1x0 h.bi d2x0 ζ
     ·rcases step53 r (718) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 11 wax0 high.eq h.so ie h.b0 h.q.hv.1 hg d2x2 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 21 wax0 g0x0 d3x0 h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d2x0 d2x1 wax2 d0x2 h.bi ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (343) with d4x0|d4x0
       ·rcases step53 r (682) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 12 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d5x0)
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 k (853) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 18 wax0 g0x0 high.eq lm d5x0 h.cz wax1 h.q.hc d2x2 wax2 d1x1 d4x0 d3x0 h.bi d6x0 d8x0 d7x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 19 d2x0 g0x0 d5x0 d8x0 h.q.hi h.cz wax1 h.q.ha h.q.hc d2x2 wax2 d1x1 d4x0 d3x0 h.bi d6x0 d7x0 ζ
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 13 lm h.q.hv.2 h.q.hv.1 hg d7x2 d3x0 h.q.he.2)
         ·exact False.elim (FQ.f1 frk1000 0 d0x0 d6x4)
       ·rcases step53 r (682) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 12 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d5x0)
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 T (1379) with d8x0|d8x0
           ·rcases splitGap53 h.modT (by decide) (344) with d9x0|d9x0
            ·rcases step53 p (1310) with d10x0|d10x0
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 20 wax0 g0x0 high.eq lm d5x0 h.cz wax1 h.q.hc d2x2 wax2 d1x1 d9x0 d3x0 d11x0 d6x0 d7x0 d10x0 ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 21 wax0 g0x0 high.eq lm d11x0 d5x0 h.cz wax1 h.q.hc d2x2 wax2 d1x1 d9x0 d3x0 h.bi d6x0 d7x0 ζ
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 22 wax0 g0x0 high.eq lm h.pay.floor d10x0 d5x0 h.cz wax1 h.q.hc d2x2 wax2 d4x0 d3x0 d11x0 d6x0 d7x0 ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 23 wax0 g0x0 high.eq lm d11x0 d10x0 d5x0 h.cz wax1 h.q.hc d2x2 wax2 d4x0 d3x0 h.bi d6x0 d7x0 ζ
            ·exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 14 un d9x0 d8x0)
           ·rcases step53 k (852) with d9x0|d9x0
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 15 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d9x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 0 wax0 g0x0 high.eq lm h.pay.floor d8x0 d5x0 d9x0 h.cz wax1 h.q.hc d2x2 wax2 d3x0 h.bi d6x0 d7x0 ζ
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 13 lm h.q.hv.2 h.q.hv.1 hg d7x2 d3x0 h.q.he.2)
         ·exact False.elim (FQ.f2 frk2000 0 un d4x0 d6x4)
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 p (1328) with d5x0|d5x0
        ·rcases step53 T (1364) with d6x0|d6x0
         ·rcases step53 k (853) with d7x0|d7x0
          ·exact False.elim (FQ.f11 frk11000 16 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 d1x1 d7x0 d5x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 1 wax0 g0x0 high.eq h.pay.floor d7x0 ie h.cz wax1 h.q.hc d2x2 wax2 high.w5 d1x1 h.bi d6x0 d4x0 d5x0 ζ
         ·rcases step53 k (853) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 2 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d3x0 high.w5 d1x1 h.bi d7x0 d4x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 3 wax0 g0x0 high.eq h.pay.floor d7x0 ie h.cz wax1 h.q.hc d2x2 wax2 d3x0 d1x1 h.bi d4x0 h.q.he.2 d5x0 ζ
        ·rcases step53 k (853) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 4 wax0 g0x0 high.eq d5x0 ie h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d3x0 high.w5 d1x1 h.bi d6x0 d4x0 ζ
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 6 wax0 g0x0 high.eq h.pay.floor ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc d2x2 wax2 d3x0 d1x1 d7x0 h.bi ay d4x0 ζ
          ·rcases step53 T (1371) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 5 wax0 g0x0 high.eq h.pay.floor d6x0 ie h.q.hi h.cz wax1 h.q.hc d2x2 wax2 d3x0 d1x1 h.bi d8x0 d4x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 7 wax0 g0x0 high.eq h.pay.floor d8x0 d6x0 ie h.q.hi h.cz wax1 h.q.hc d2x2 wax2 d7x0 d3x0 ya h.bi d4x0 ζ
       ·rcases step53 k (853) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 17 wax0 high.eq g0x0 lm ie h.q.hv.1 d3x0 d6x0 d5x0 ay)
         ·rcases step53 r (684) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 18 lm ie h.q.hv.1 hg d6x0 d3x0 ya d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 6 wax0 g0x0 high.eq h.pay.floor d7x0 ie h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 high.w5 d1x1 h.bi d5x0 um ζ
        ·rcases step53 r (684) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 19 wax0 high.eq d5x0 hg d4x2 d6x0)
         ·rcases splitGap53 h.q.hp (by decide) (342) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 7 wax0 g0x0 high.eq h.pay.floor d6x0 d5x0 uv h.q.hi h.cz wax1 h.q.hc d4x0 d2x2 wax2 d1x1 d7x0 h.bi ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 8 wax0 g0x0 high.eq h.pay.floor d5x0 uv h.q.hi h.cz wax1 h.q.he.1 h.q.hc d4x0 d2x2 wax2 d7x0 d1x1 h.bi ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
     ·rcases step53 r (682) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 20 high.eq lm h.q.hv.2 d0x1 h.q.hv.1 h.q.ha hg d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 wax0 g0x0 high.eq d3x0 d0x1 h.cz wax1 h.q.hc d1x2 wax2 ut d0x2 d0x3 d2x0 h.bi d0x0 d4x0 ζ
       ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 21 d4x0 high.eq d4x1 h.q.hv.2 hg d2x0 h.q.he.2 high.w2)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 wax0 g0x0 high.eq h.q.hi h.cz wax1 h.q.he.1 h.q.hc d1x2 wax2 d2x0 ut d0x3 h.bi d0x0 d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 wax0 g0x0 high.eq d0x1 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d1x2 wax2 d2x0 ut d4x3 h.bi d0x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 12 wax0 g0x0 high.eq d0x1 h.q.hi h.cz wax1 h.q.hc d1x2 wax2 d2x0 ut d4x2 d4x3 h.bi d0x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 13 wax0 g0x0 d3x1 d3x0 high.eq ie h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc d1x2 wax2 d2x0 d0x3 h.bi d3x5 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (853) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 22 wax0 high.eq g0x0 lm d0x1 d2x0 d3x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 wax0 high.eq d3x0 h.q.hi h.cz wax1 h.q.hc hg d0x1 d1x2 wax2 ut d0x2 d0x3 h.bi d0x0 d2x0 ζ
     ·exact False.elim (FQ.f6 frk6000 0 d2x0 d2x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 15 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 15 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 16 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc d2x1 y7 wax0 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 17 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 18 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc d0x1 d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 19 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 19 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 20 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 d2x1 ge8 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 21 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 22 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc d0x1 wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 23 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 23 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 0 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 1 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz d0x1 h.q.hv.1 h.q.he.1 h.pay.pos y2 y ζ
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 2 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 y2 y d0x0 d2x1 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 3 g0x0 high.eq g0x1 ie h.q.hL d1x1 h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x3 h.bi d1x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 4 g0x0 g0x1 lm ie h.q.hL h.q.hi h.cz d1x1 y2 y d0x0 ut high.w5 d1x3 h.bi d1x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 5 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 5 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 6 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 7 d0x0 g0x0 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz d0x1 h.q.he.1 h.pay.pos y2 y g0x1 high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 8 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.he.1 y2 y d0x0 g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 9 high.eq lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y2 y g0x0 g0x1 h.bi high.w2 ζ
theorem cashG1024x68p55a5a11f93:MixRules62 .psi 1024 ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 5 z0x0 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz z0x1 z0x3 d0x3 un h.q.hc h.pay.pos h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 6 z0x0 ezr erz ue kwz h.q.hi h.pay.pole.1 z0x1 z0x3 un h.q.hc h.pay.pos d0x3 d0x4 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 0 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (514) with d3x0|d3x0
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 z0x0 h.pay.floor ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ur d1x1 h.bi d4x0 ζ
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 23 z0x0 d4x0 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc d2x1 z0x1 d1x1 az d3x0 h.bi d5x0 hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 0 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d5x0 d2x1 z0x1 d1x1 az h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 z0x0 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d3x0 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 2 z0x0 h.pay.floor ezr ez erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d2x2 d1x1 az h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 3 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 4 z0x0 ezr ez erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d3x2 d2x1 d0x0 az h.bi hz.hw ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 5 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 6 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 8 z0x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 h.limit ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 9 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 10 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc d2x1 z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 11 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 12 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 13 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 14 z0x0 ez h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 15 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 16 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 17 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 18 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 19 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 14 z0x0 ez h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 20 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 16 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 17 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 0 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 22 z0x0 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d1x1 az h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 23 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 1 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 3 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 1 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 z0x0 d1x1 az h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d3x1 z0x0 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 8 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 12 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 7 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 8 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos d0x1 d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 ez d0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut z0x1 d0x0 h.bi uk ζ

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
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (1023) with d3x0|d3x0
      ·rcases step53 p (40909) with d4x0|d4x0
       ·rcases step53 w (-10246) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 23 h.pay.floor h.q.hv.2 ie h.q.hv.1 h.q.ha h.q.hK d5x0 d4x0)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 0 d5x0 h.q.hv.2 h.q.hv.1 d6x0 h.q.hK d3x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 10 h.pay.floor z0x1 d1x1 h.q.hv.2 av h.q.hL h.cz hg d6x0 ut h.q.hK d0x0 cm d3x0 h.bi d2x0 h.q.he.2 ζ
       ·rcases step53 w (-10246) with d5x0|d5x0
        ·rcases step53 p (40913) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 1 lf h.q.hv.2 h.q.hv.1 h.q.hK d3x0 uk h.q.he.2 d5x0 d6x0 d2x0)
         ·rcases step53 w (-10247) with d7x0|d7x0
          ·rcases step53 p (40920) with d8x0|d8x0
           ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 2 lf h.q.hv.2 h.q.hv.1 h.q.hK d3x0 uk h.q.he.2 d7x0 d8x0 d2x0)
           ·rcases step53 w (-10248) with d9x0|d9x0
            ·rcases splitMultiple53 hb0 (by decide) (-49) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 14 z0x1 d1x1 lf h.q.hv.2 h.q.hL h.cz hg ut d10x0 h.q.hK d0x0 cm d3x0 h.bi d2x0 h.q.he.2 ζ
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x1 d1x1 lf h.q.hv.2 h.q.hL h.cz hg d10x0 ut d0x0 cm d3x0 h.bi d2x0 h.q.he.2 d9x0 ζ
            ·rcases splitMultiple53 hb0 (by decide) (-49) with d10x0|d10x0
             ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 3 d9x0 h.q.hv.2 h.q.hv.1 d10x0 h.q.hK d3x0 h.q.he.2)
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 16 z0x1 d1x1 lf h.q.hv.2 h.q.hL h.cz hg d10x0 ut d0x0 cm d3x0 h.bi d2x0 h.q.he.2 d7x0 ζ
          ·rcases splitMultiple53 hb0 (by decide) (-49) with d8x0|d8x0
           ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 4 d7x0 h.q.hv.2 h.q.hv.1 d8x0 h.q.hK d3x0 h.q.he.2)
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 17 z0x1 d1x1 lf h.q.hv.2 h.q.hL h.cz hg d8x0 ut d0x0 cm d3x0 h.bi d2x0 h.q.he.2 d5x0 ζ
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 0 d5x0 h.q.hv.2 h.q.hv.1 d6x0 h.q.hK d3x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 d4x0 z0x1 d1x1 h.q.hv.2 h.q.hL h.cz hg d6x0 ut h.q.hK d0x0 cm d3x0 h.bi d2x0 h.q.he.2 ζ
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 11 d4x0 h.pay.floor z0x1 d1x1 lf h.q.hv.2 av uv h.q.hL h.cz un h.q.hc d3x0 h.q.hK h.bi d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 12 d4x0 d4x1 h.pay.floor z0x1 d1x1 lf h.q.hv.2 av uv h.q.hL h.cz ut h.q.hK d0x0 h.bi d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 13 d4x0 h.pay.floor z0x1 d1x1 lf h.q.hv.2 av uv h.q.hL h.cz d4x1 ut h.q.hK d0x0 h.bi d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 14 h.pay.floor z0x1 d1x1 lf h.q.hv.2 av uv h.q.hL h.cz ut d4x0 d4x1 h.q.hK d0x0 h.bi d2x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 15 h.pay.floor z0x1 d1x1 d2x2 h.q.hv.2 h.q.hL h.cz h.q.ha h.pay.pos hg h.q.hK d0x0 cm h.bi d2x1 uk h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 19 z0x1 h.so ie uv h.q.hL d1x0 h.q.hi h.pay.pole.1 h.cz h.pay.pos hg d1x2 d0x0 cm h.bi h.q.he.2 ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 16 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg z0x0 cm h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 17 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg d1x2 z0x0 cm h.bi h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 z0x0 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg z0x1 d2x2 d0x0 cm h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 21 z0x0 d2x1 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d1x0 d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 22 z0x0 d2x0 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d2x1 d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 z0x0 h.so ie uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d2x0 d2x1 d0x0 h.bi h.q.he.2 ζ
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 18 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg z0x1 d2x2 cm h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 19 z0x0 d2x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d1x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 20 z0x0 d2x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d2x1 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 21 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi h.q.he.2 ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 3 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 0 her h.so uv h.q.hi h.pay.pole.1 h.cz d0x1 un h.pay.pos d1x2 z0x0 z0x2 cm h.bi gr h.q.he.2 ζ
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 4 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 4 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 22 h.pay.floor her ie av uv h.q.hL h.b0 h.pay.pole.1 h.cz d1x1 d0x0 z0x2 cm h.bi gr h.q.he.2 hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 23 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x2 d0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 0 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz z0x1 d0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ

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
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 8 h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x1 wax1 hs d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 1 h.so ie uv h.q.hi h.cz hL h.q.hc h.pay.pos hg d3x1 wax1 ut hs d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 5 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 9 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 2 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 6 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 10 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 3 g0x0 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 7 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 11 g0x0 h.so av ue h.q.hi h.pay.pole.1 h.cz un h.q.hc h.pay.pos rv hs d0x0 d2x2 wax2 lmu2 h.bi h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 1 g0x0 hk ue h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax0 d2x2 wax2 h.bi d3x0 uk re d4x0 ζ
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 2 g0x0 d4x0 h.so h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hs wax0 d2x2 wax2 d6x0 h.bi d5x0 h.q.he.2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 g0x0 hk d6x0 h.so h.pay.pole.1 h.cz h.q.hc h.pay.pos wax0 d2x2 wax2 h.bi d3x0 d5x0 h.q.he.2 re ζ
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d5x1 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 4 g0x0 hk h.q.hv.2 ue h.cz h.q.hc h.pay.pos d5x0 d5x2 wax0 d2x2 wax2 d6x1 h.bi d3x0 uk h.q.he.2 ζ
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 5 g0x0 d3x0 h.so h.q.hv.2 h.pay.pole.1 h.cz h.q.hc h.pay.pos hs wax0 d2x2 wax2 d0x0 h.bi d4x0 d3x5 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 frk2000 1 vr d5x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 4 g0x0 d3x0 h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d5x0 hs wax0 d2x2 wax2 h.bi d3x5 h.q.he.2 ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 4 y2 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 5 y2 y h.so av h.q.hi h.pay.pole.1 h.cz un h.pay.pos g0x0 rv hs d0x0 d1x0 cm lmu2 h.bi h.q.he.2 re ζ
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 6 y2 y h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d2x0 d0x0 cm lmu h.bi d1x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 12 y2 y h.so ie uv h.pay.pole.1 h.cz h.pay.pos g0x0 ut hs d0x0 d2x0 cm lmu2 h.bi d1x0 h.q.he.2 ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 7 y2 y h.so av ue h.q.hi h.pay.pole.1 h.cz h.q.ha un h.pay.pos g0x0 hs d2x0 d1x1 cm lmu h.bi h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 13 y2 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ut hs d1x0 d1x1 d2x0 cm h.bi h.q.he.2 ζ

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
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 9 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 6 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 7 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg d0x1 wax1 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 8 wax0 high.eq h.so av la h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x3 wax3 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 9 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax2 d0x2 ut h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 10 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.cz wax1 h.q.hc d2x2 wax2 d1x1 h.bi h.q.he.2 high.w2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 11 wax0 g0x0 high.eq h.q.hv.2 h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 12 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc d1x2 wax2 ut high.w5 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 13 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 13 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 14 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc d2x1 y7 wax0 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 15 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 16 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 17 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 17 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 18 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 d2x1 ge8 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 19 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 20 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 21 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 22 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 23 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 0 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz d0x1 h.q.hv.1 h.pay.pos y2 y ut h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.modT (by decide) (174) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 1 g0x0 high.eq g0x1 lm h.pay.floor av h.q.hL h.cz h.q.ha y2 y d0x0 d2x1 d4x0 h.bi d3x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 2 g0x0 high.eq g0x1 lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 y2 y d0x0 d4x0 h.bi h.q.he.2 high.w2 ζ
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d3x4)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 3 g0x0 high.eq g0x1 h.q.hv.2 h.q.hL h.cz h.q.hv.1 y2 y d0x0 ut d1x2 d1x3 h.bi d1x0 h.q.he.2 high.w2 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 4 g0x0 high.eq g0x1 lm h.q.hL h.cz h.q.ha d1x1 y2 y d0x0 ut d1x3 h.bi d1x0 d2x0 h.q.he.2 ζ
     ·exact False.elim (FQ.f6 frk6000 0 d2x0 d2x1 h.q.hi d1x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 5 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 5 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 6 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y g0x1 ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 7 d0x0 g0x0 high.eq lm h.so av la h.q.hi h.b0 h.cz d0x1 h.pay.pos y2 y g0x1 ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 8 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha y2 y d0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 9 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos y2 y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
theorem cashG64x68p078beaa947:MixRules62 .psi 64 ⟨1679267813,1193952726,-1720828055,373218967,990131050,-1363334017,-280940196,0,44767992,1458679026,27723197,38736239,-527873361,100,50365977,0,10554982⟩ 38570102:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 10 z0x0 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz z0x1 z0x3 d0x3 un h.q.hc h.pay.pos h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 11 z0x0 ezr erz ue kwz h.q.hi h.pay.pole.1 z0x1 z0x3 un h.q.hc h.pay.pos d0x3 d0x4 h.bi ζ
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 z0x0 d2x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 ut az h.bi d1x0 ζ
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 6 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d0x1 z0x1 d2x0 h.bi h.limit d3x1 h.q.he.2 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 7 z0x0 ez d3x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 z0x0 h.q.hv.2 d3x2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 11 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 13 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.hc d0x1 z0x1 d3x3 h.bi d5x0 d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 15 z0x0 h.q.hv.2 erz h.q.hL d5x1 d5x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 11 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 17 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d0x1 z0x1 d3x3 h.bi d4x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 18 z0x0 ez h.q.hv.2 d3x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d1x0)
         ·exact False.elim (FQ.f3 frk3000 0 d3x1 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 19 z0x0 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d7x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 z0x0 h.q.hv.2 erz h.q.hL d7x1 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 20 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 11 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 z0x0 erz h.q.hL d6x1 d6x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 d7x0 d5x0 re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 22 z0x0 ez erz h.q.hL d7x1 d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 2 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 hz.hw ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 3 z0x0 erz h.q.hL d6x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d7x0 d5x0 re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 4 z0x0 ez erz h.q.hL d7x1 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 hz.hw ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 5 z0x0 erz h.q.hL d6x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d7x0 d5x0 re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 4 z0x0 ez erz h.q.hL d7x1 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 20 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 hz.hw ζ
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 6 d0x0 d5x1 d5x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz d4x0 h.q.hc vr d0x1 z0x1 d3x3 h.bi d5x5 ζ
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 7 z0x0 ezr h.q.hL d5x0 h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 h.bi h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 8 z0x0 ezr ue h.q.hL d5x1 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 h.bi h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 9 z0x0 ezr h.q.hL d5x0 h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 h.bi d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 10 z0x0 ezr ue h.q.hL d5x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 h.bi h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 11 z0x0 ezr ue h.q.hL d5x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 h.bi h.limit d4x0 ζ
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 12 z0x0 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 13 z0x0 ez erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 14 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 15 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 17 z0x0 ezr erz h.q.hL d4x1 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 8 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 18 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 hz.hw ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 22 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 8 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 18 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 23 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 8 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 18 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 14 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 15 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases splitGap53 h.modT (by decide) (34) with d3x0|d3x0
      ·rcases step53 k (15) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 0 z0x0 ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d2x1 d3x0 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 1 z0x0 h.pay.floor ezr d4x0 erz ue h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc d0x1 z0x1 d2x1 h.bi re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 2 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr un h.q.hc d0x1 z0x1 d3x0 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 3 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d0x2 rb h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 4 z0x0 ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 z0x1 ut rb h.bi d0x0 h.limit d2x1 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 5 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 6 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d1x1 z0x1 d2x3 h.bi h.limit h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 7 z0x0 ez h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 8 z0x0 ezr ez uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d1x1 z0x1 rb d2x3 h.bi h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 9 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d1x1 z0x1 d2x3 h.bi h.limit h.q.he.2 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 10 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 1 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 11 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 z0x0 d1x1 h.bi hz.hw ζ
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 ezr ez av erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d1x1 z0x0 d0x0 h.bi ζ
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos d0x1 d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 14 ez d0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut z0x1 d0x0 h.bi uk ζ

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 13 z0x1 d1x1 h.so h.q.hv.2 ie uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg d0x0 cm h.bi uk ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 14 z0x1 h.so h.q.hv.2 ie uv h.q.hL d1x0 h.pay.pole.1 h.cz h.pay.pos hg d1x2 ut d0x0 cm h.bi ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 10 z0x1 d1x1 d0x0 h.so ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg z0x0 cm h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 11 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg d1x2 z0x0 cm h.bi ζ
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg z0x1 d1x2 ut d2x0 cm h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 12 z0x0 d2x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x1 d1x2 cm h.bi ζ
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 d2x1 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d0x0 ut d1x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 d2x0 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d2x1 ut d1x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d1x0 h.bi ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 13 z0x0 d2x1 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d0x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 14 z0x0 d2x0 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 15 z0x0 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 her ie uv h.q.hi h.cz d0x1 h.pay.pos hg d1x2 z0x0 ut z0x2 cm h.bi gr ef ζ
    ·exact False.elim (FQ.f3 frk3000 2 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 frk3000 2 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 16 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz d1x1 d0x0 z0x2 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 17 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x2 d0x1 z0x0 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 18 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x1 d0x1 z0x0 cm h.bi gr hw ζ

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
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 14 h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x1 wax1 hs d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 19 h.so h.q.hv.2 ie uv h.pay.pole.1 h.cz hL h.q.hc h.pay.pos hg d3x1 wax1 ut hs d0x0 h.bi d3x0 ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 15 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 20 h.so h.q.hv.2 ie uv h.pay.pole.1 h.cz h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 3 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 16 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 21 g0x0 h.so h.q.hv.2 ie uv h.pay.pole.1 h.cz h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 4 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 17 g0x0 h.so av h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.pay.pos rv ur hs d0x0 d2x2 wax2 lmu2 h.bi ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 20 g0x0 h.so h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.pay.pos rv ur hs wax0 d2x2 wax2 h.bi ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 8 hk y2 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 d0x0 d1x0 cm lmu2 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 9 hk y2 y h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 ur d0x0 d1x0 cm lmu2 h.bi uk ζ
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 10 hk y2 y h.so ie av h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos g0x0 d2x0 d0x0 cm lmu h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 18 y2 y h.so h.q.hv.2 ie uv h.pay.pole.1 h.cz h.pay.pos g0x0 ut hs d0x0 d2x0 cm lmu2 h.bi d1x0 ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 11 y2 y h.so av h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.pay.pos g0x0 rv hs d2x0 d0x0 cm lmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 19 y2 y h.so h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos g0x0 rv ur hs d1x0 d1x1 d0x0 d2x0 cm h.bi ζ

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
   ·exact False.elim (FQ.f8 frk8000 2 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 3 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 22 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (57) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 23 wax0 high.eq h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d0x1 wax1 d1x0 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (35) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 wax0 g0x0 d1x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos d0x1 wax1 d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 22 wax0 g0x0 d4x0 d1x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos d0x1 wax1 h.bi d2x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 0 wax0 high.eq h.so h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d3x1 d3x2 hg d0x1 wax1 h.bi d2x0 um ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 1 wax0 d2x1 d2x0 high.eq h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg d0x1 wax1 h.bi d2x5 ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 2 wax0 high.eq h.so av h.q.hi h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d0x3 wax3 h.bi ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exact False.elim (FQ.f8 frk8000 4 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 20 wax0 high.eq d2x0 av la h.q.hL yn h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 d0x2 ya d1x0 d3x0 ζ
      ·exact False.elim (FQ.f9 frk9000 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 d3x2 hg d1x0 h.q.he.2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 3 wax0 g0x0 high.eq h.so ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d1x0 ut h.bi ζ
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
       ·rcases splitGap53 h.modT (by decide) (23) with d5x0|d5x0
        ·rcases step53 r (42) with d6x0|d6x0
         ·exact False.elim (FQ.f6 frk6000 1 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d6x0)
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 a (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 4 d0x0 g0x0 high.eq d6x0 h.q.hi h.cz wax1 h.q.hc d0x2 wax2 d2x1 d5x0 d4x0 h.bi d8x0 d3x0 d7x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 5 wax0 g0x0 high.eq lm d8x0 d6x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 d5x0 d4x0 h.bi d3x0 d7x0 ζ
          ·exact False.elim (FQ.f6 frk6000 2 lm h.q.hv.2 h.q.hv.1 d7x2 hg d4x0 h.q.he.2)
        ·rcases step53 p (27) with d6x0|d6x0
         ·rcases step53 r (42) with d7x0|d7x0
          ·exact False.elim (FQ.f6 frk6000 1 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d7x0)
          ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
           ·rcases step53 T (99) with d9x0|d9x0
            ·rcases splitGap53 h.modT (by decide) (24) with d10x0|d10x0
             ·exact False.elim (FQ.f11 frk11001 5 wax0 high.eq g0x0 lm d7x0 ie h.q.hv.1 un d2x1 d4x0 d10x0 d6x0)
             ·exact False.elim (FQ.f2 frk2000 5 un d10x0 d9x0)
            ·rcases step53 k (52) with d10x0|d10x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 6 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d10x0)
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 6 wax0 g0x0 high.eq h.pay.floor d7x0 d10x0 d9x0 h.cz wax1 h.q.hc d0x2 wax2 d4x0 d11x0 d3x0 d8x0 d6x0 ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 7 wax0 g0x0 high.eq h.pay.floor d11x0 d7x0 d10x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 d4x0 h.bi d3x0 d8x0 ζ
           ·exact False.elim (FQ.f6 frk6000 2 lm h.q.hv.2 h.q.hv.1 d8x2 hg d4x0 h.q.he.2)
         ·rcases step53 w (85) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 8 wax0 high.eq h.pay.floor av h.q.hi h.cz wax1 h.q.ha h.q.hc hg d0x2 wax2 d5x0 d4x0 h.bi d3x0 d7x0 ζ
          ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
           ·rcases step53 k (52) with d9x0|d9x0
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 6 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d9x0)
            ·rcases step53 T (96) with d10x0|d10x0
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 9 g0x0 high.eq lm d9x0 d7x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 d4x0 d11x0 d10x0 d3x0 d8x0 h.q.he.2 ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 10 d0x0 g0x0 high.eq d11x0 d9x0 d7x0 ie h.cz wax1 h.q.hc d0x2 wax2 d2x1 h.bi d10x0 d3x0 d8x0 ζ
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 11 g0x0 high.eq lm d6x0 d9x0 d7x0 d10x0 h.cz wax1 h.q.hc d0x2 wax2 d4x0 d11x0 d3x0 d8x0 h.q.he.2 ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 12 d0x0 g0x0 high.eq d11x0 d6x0 d9x0 d7x0 ie h.cz wax1 h.q.hc d0x2 wax2 d2x1 h.bi d3x0 d8x0 ζ
           ·exact False.elim (FQ.f6 frk6000 2 lm h.q.hv.2 h.q.hv.1 d8x2 hg d4x0 h.q.he.2)
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 p (48) with d6x0|d6x0
         ·rcases step53 T (84) with d7x0|d7x0
          ·rcases step53 k (53) with d8x0|d8x0
           ·exact False.elim (FQ.f11 frk11001 7 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 d2x1 d8x0 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 13 wax0 g0x0 high.eq h.pay.floor d8x0 ie h.cz wax1 h.q.hc d0x2 wax2 d2x1 h.bi d7x0 d3x0 d5x0 d6x0 ζ
          ·rcases step53 k (53) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 14 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc d0x2 wax2 d4x0 high.w5 d2x1 h.bi d8x0 d5x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 15 wax0 g0x0 high.eq h.pay.floor d8x0 ie h.cz wax1 h.q.hc d0x2 wax2 d4x0 d2x1 h.bi d3x0 d5x0 d6x0 ζ
         ·rcases step53 k (53) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 16 wax0 g0x0 high.eq d6x0 ie h.cz wax1 h.q.hv.1 h.q.hc d0x2 wax2 d4x0 high.w5 d2x1 h.bi d7x0 d5x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 17 wax0 g0x0 high.eq h.pay.floor d7x0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d4x0 d2x1 h.bi d3x0 d5x0 ζ
        ·rcases step53 k (53) with d6x0|d6x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
          ·exact False.elim (FQ.f9 frk9000 1 wax0 high.eq g0x0 lm ie h.q.hv.1 d4x0 d7x0 d6x0 ay)
          ·rcases step53 r (44) with d8x0|d8x0
           ·exact False.elim (FQ.f7 frk7000 0 lm ie h.q.hv.1 hg d7x0 d4x0 ya d8x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 18 wax0 g0x0 high.eq h.pay.floor d8x0 ie h.cz wax1 h.q.hc d0x2 wax2 high.w5 d2x1 h.bi d3x0 d6x0 um ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 19 wax0 g0x0 high.eq h.pay.floor d6x0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d5x2 d0x2 wax2 d2x1 h.bi d3x0 um ζ
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d3x4)
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·exact False.elim (FQ.f6 frk6000 3 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
     ·rcases step53 r (42) with d3x0|d3x0
      ·exact False.elim (FQ.f5 frk5000 0 high.eq d1x1 h.q.ha hg d2x0 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (185) with d5x0|d5x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
         ·rcases step53 p (158) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 8 wax0 high.eq g0x0 h.q.hv.2 d1x1 h.q.hv.1 d1x3 d6x0 h.q.he.2 d7x0)
          ·rcases step53 k (53) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 20 wax0 g0x0 high.eq d7x0 d3x0 h.cz wax1 h.q.hc d0x2 wax2 ut d1x2 d6x0 h.bi d1x0 d4x0 d8x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 21 d0x0 g0x0 d8x0 h.cz wax1 h.q.ha h.q.hc d0x2 wax2 ut d1x3 d6x0 h.bi d1x0 d4x0 h.q.he.2 d5x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 22 wax0 g0x0 high.eq d1x1 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d6x0 ut d1x3 h.bi d1x0 d4x0 ζ
        ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 23 wax0 g0x0 high.eq d5x0 d3x0 h.cz wax1 h.q.hc d0x2 wax2 ut d1x2 d1x3 d6x0 h.bi d1x0 d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 0 wax0 g0x0 high.eq d5x0 d1x1 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d6x0 ut h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 1 wax0 g0x0 d4x1 d4x0 high.eq h.q.hv.2 ie h.pay.pole.1 h.cz wax1 h.q.hc d0x2 wax2 d1x3 h.bi d4x5 high.w2 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 k (53) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 9 wax0 high.eq g0x0 lm d1x1 d2x0 d4x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 2 wax0 g0x0 high.eq d4x0 h.q.hi h.cz wax1 h.q.ha h.q.hc d0x2 wax2 ut d1x3 d3x0 d1x0 d2x0 h.q.he.2 ζ
      ·exact False.elim (FQ.f4 frk4000 0 d3x0 d1x1 h.bi d2x0 h.q.he.2)
     ·exact False.elim (FQ.f6 frk6000 0 d2x0 d2x1 h.q.hi d1x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d0x2 wax2 ut d1x1 d1x3 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d0x2 wax2 ut d1x1 d1x3 h.bi d1x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 4 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz h.q.hc d2x1 y7 wax0 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 5 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x2 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 6 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 8 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz h.q.hc wax1 d2x1 ge8 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x2 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 10 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hc wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 11 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 11 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 12 g0x0 high.eq g0x1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y d0x0 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 13 d0x0 g0x0 high.eq g0x1 h.so av h.q.hi h.pay.pole.1 h.cz d0x1 h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y h.bi ζ
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d2x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 14 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.cz h.q.he.1 y2 y d0x0 d3x1 h.bi d1x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 15 g0x0 high.eq g0x1 h.q.hv.2 h.q.hL d2x1 h.cz h.q.hv.1 y2 y d0x0 ut d2x3 h.bi d2x0 h.q.he.2 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 g0x0 high.eq g0x1 lm h.q.hL h.cz h.q.ha d2x1 y2 y d0x0 ut d2x3 h.bi d2x0 d1x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d2x1 d2x3 h.bi d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d2x1 d2x3 h.bi d2x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 18 g0x0 d1x1 d1x0 high.eq g0x1 h.pay.floor h.q.hv.2 ie h.q.hL h.pay.pole.1 h.cz y2 y d0x0 h.bi d1x5 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 19 g0x0 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 d0x0 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 g0x0 high.eq lm h.so av h.q.hi h.pay.pole.1 h.cz d0x1 h.q.ha h.q.he.1 h.pay.pos y2 y g0x1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 21 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz un y2 y d0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 22 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x0 g0x1 h.bi high.w2 ζ
theorem cashE64x68p168e2824f5:EvenRules53 64 ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 0 d0x0 ezr ez h.so av h.q.hc h.pay.pos h.q.hv.1 d1x0 az d2x0 h.bi ay ζ
    ·rcases step53 r (0) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 1 d0x0 ez h.so yn h.q.hc h.pay.pos h.q.hv.1 h.q.hr un h.q.he.1 d2x0 d4x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 2 d0x0 ezr d4x0 yn h.q.hi h.q.hc h.pay.pos un h.q.he.1 d2x0 h.bi d3x0 ζ
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 frk2000 6 d3x0 d5x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 3 d0x0 h.so h.q.hv.2 h.q.hc h.pay.pos h.q.hv.1 un d5x0 d2x0 az h.bi d4x0 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 4 d0x0 ez d4x0 h.so erz h.q.hc h.pay.pos h.q.hv.1 un d2x0 az h.bi ay ζ
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 5 d0x0 ez h.so h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 h.q.hr un h.q.he.1 d3x0 d1x1 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 6 d0x0 ezr d3x0 yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un h.q.he.1 h.bi d2x0 ζ
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 7 d0x0 ezr d2x0 h.so erz h.pay.pole.1 h.q.hc h.pay.pos un d3x0 h.bi d1x1 ay ζ
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 frk2000 6 d2x0 d5x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 8 d0x0 h.so h.q.hv.2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d5x0 h.bi d1x1 d4x0 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 9 d0x0 ez d4x0 h.so erz h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d1x1 ay ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 10 d0x0 ez h.so d1x1 d1x2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d2x0 ay ζ
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 11 d0x0 d2x0 h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un az d4x0 h.bi d3x0 h.q.he.2 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 12 d0x0 ez d2x0 h.so h.pay.pole.1 h.q.hc h.pay.pos un d4x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 13 d3x0 ve h.q.hv.2 yn h.pay.pole.1 h.q.hc h.pay.pos un vr kz h.bi vw ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 10 d0x0 ez h.so d1x1 d1x2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d2x0 ay ζ
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 14 d0x0 ez d2x0 erz h.pay.pole.1 h.q.hc h.pay.pos un az d4x0 h.bi d3x0 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 15 d0x0 ez d2x0 h.so erz h.pay.pole.1 h.q.hc h.pay.pos un d4x0 h.bi d3x0 ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 13 d3x0 ve h.q.hv.2 yn h.pay.pole.1 h.q.hc h.pay.pos un vr kz h.bi vw ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 10 d0x0 ez h.so d1x1 d1x2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d2x0 ay ζ
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 11 d0x0 d2x0 h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un az d4x0 h.bi d3x0 h.q.he.2 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 12 d0x0 ez d2x0 h.so h.pay.pole.1 h.q.hc h.pay.pos un d4x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 13 d3x0 ve h.q.hv.2 yn h.pay.pole.1 h.q.hc h.pay.pos un vr kz h.bi vw ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 10 d0x0 ez h.so d1x1 d1x2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d2x0 ay ζ
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 16 d0x0 ez d2x0 d1x1 h.pay.pole.1 h.q.hc un d1x3 d4x0 h.bi d3x0 h.q.he.2 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 12 d0x0 ez d2x0 h.so h.pay.pole.1 h.q.hc h.pay.pos un d4x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 17 d3x0 ve d3x1 d1x1 h.q.hv.2 yn h.pay.pole.1 h.q.hc un vr kz d1x3 h.bi ζ
   ·rcases step53 a (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 18 d0x0 ez h.so d1x1 h.q.hv.2 d1x2 h.pay.pole.1 h.q.hc un d1x3 h.bi ay d2x0 ζ
    ·rcases step53 k (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 19 d0x0 ez d2x0 h.so d1x1 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d3x0 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 20 d0x0 ez d3x0 d2x0 h.so d1x1 h.pay.pole.1 h.q.hc h.pay.pos un d1x3 h.bi ay ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 21 h.pay.floor h.so h.q.hv.2 erz h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 d0x0 az h.bi ay ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 22 ez h.so kwz yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d0x0 h.bi h.q.he.2 ζ
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 0 h.so ie ue yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos h.q.hr un hg h.bi hw ζ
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
  ·rcases step53 k (42) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact False.elim (FQ.f9 frk9000 2 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0 d0x0 h.q.he.2)
    ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 10 lm h.q.hv.2 h.q.hv.1 h.q.ha high.w5 d2x0 d0x0 d1x0 h.q.he.2)
   ·rcases step53 r (42) with d2x0|d2x0
    ·exact False.elim (FQ.f6 frk6000 4 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d2x0)
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d6x0)
        ·rcases splitGap53 h.modT (by decide) (1) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (FQ.f6 frk6000 5 high.eq d1x0 h.q.ha hg d8x0 d0x0 h.q.he.2)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 1 d4x0 high.eq lm d2x0 h.q.hv.2 h.q.hc un d8x0 d6x1 d7x0 d0x0 h.bi d3x0 ay ζ
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (FQ.f6 frk6000 5 high.eq d1x0 h.q.ha hg d8x0 d0x0 h.q.he.2)
          ·rcases step53 T (99) with d9x0|d9x0
           ·rcases step53 p (15) with d10x0|d10x0
            ·exact False.elim (FQ.f11 frk11001 11 d4x0 high.eq lm d2x0 ie h.q.hv.1 un d8x0 d6x1 d0x0 d9x0 d10x0)
            ·rcases step53 k (52) with d11x0|d11x0
             ·exact False.elim (FQ.f8 frk8000 5 high.eq d4x0 lm h.q.hv.2 ie h.q.hv.1 d8x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 2 d4x0 high.eq lm h.pay.floor d2x0 d11x0 h.q.hc un d6x1 d0x0 h.bi d9x0 d3x0 ay ζ
           ·rcases step53 k (52) with d10x0|d10x0
            ·exact False.elim (FQ.f8 frk8000 5 high.eq d4x0 lm h.q.hv.2 ie h.q.hv.1 d8x0 d10x0)
            ·rcases splitGap53 h.modT (by decide) (25) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 3 d4x0 high.eq lm h.pay.floor d2x0 d10x0 h.q.hc un d6x1 d11x0 d0x0 h.bi d3x0 ay ζ
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 4 d4x0 high.eq lm h.pay.floor d2x0 d10x0 h.q.hv.2 h.q.hc un d11x0 d0x0 h.bi d3x0 ay ζ
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d7x0)
         ·rcases step53 T (3) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases splitGap53 h.modT (by decide) (0) with d10x0|d10x0
            ·exact False.elim (FQ.f4 frk4000 1 av h.q.hv.1 d6x0 d10x0 d5x0)
            ·exact False.elim (FQ.f2 frk2000 7 un d10x0 d8x0)
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact False.elim (FQ.f6 frk6000 5 high.eq d1x0 h.q.ha hg d10x0 d0x0 h.q.he.2)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 5 d4x0 high.eq d9x0 d2x0 yn h.q.hc un d10x0 d7x1 d0x0 h.bi d8x0 d3x0 d5x0 ζ
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact False.elim (FQ.f6 frk6000 5 high.eq d1x0 h.q.ha hg d9x0 d0x0 h.q.he.2)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 6 d4x0 high.eq h.pay.floor d2x0 h.q.hv.2 yn h.q.hc un d9x0 d7x1 d0x0 h.bi d3x0 d5x0 ζ
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f6 frk6000 5 high.eq d1x0 h.q.ha hg d7x0 d0x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 7 d4x0 high.eq d2x0 h.q.hv.2 yn h.pay.pole.1 h.q.hc un d7x0 d6x3 d0x0 h.bi d3x0 d5x0 ζ
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (FQ.f8 frk8000 6 high.eq d1x0 h.q.hi hg d8x0 d6x2 d3x0 h.q.he.2 d5x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 8 d4x0 high.eq lm d2x0 yn h.q.hi h.pay.pole.1 h.q.hc un d8x0 d6x3 d0x0 d7x0 d3x0 ζ
         ·exact False.elim (FQ.f4 frk4000 0 d7x0 d6x1 h.bi d3x0 h.q.he.2)
        ·exact False.elim (FQ.f5 frk5000 1 high.eq d4x0 d2x0 d6x1 d0x0 d5x0)
        ·exact False.elim (FQ.f5 frk5000 1 high.eq d4x0 d2x0 d6x1 d0x0 d5x0)
       ·exact False.elim (FQ.f7 frk7000 1 high.eq h.q.hv.2 h.q.hv.1 d5x1 hg d5x2 d0x0 h.q.he.2)
       ·exact False.elim (FQ.f6 frk6000 6 lm h.q.hv.2 h.q.hv.1 d5x1 hg d0x0 h.q.he.2)
      ·exact False.elim (FQ.f6 frk6000 7 d4x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d0x0 h.q.he.2)
      ·exact False.elim (FQ.f6 frk6000 8 d4x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d0x0 h.q.he.2)
      ·exact False.elim (FQ.f6 frk6000 9 lm h.q.hv.2 h.q.hv.1 h.q.ha d4x0 d0x0 h.q.he.2)
     ·exact False.elim (FQ.f7 frk7000 2 d3x0 high.eq d3x1 h.q.hv.2 hg d0x0 h.q.he.2 high.w2)
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 9 high.eq ie la yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.q.ha hg d2x0 d3x0 h.bi ζ
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 10 high.eq h.so ie av h.q.hc h.pay.pos h.q.hv.1 h.q.he.1 d4x0 hg d2x0 d5x0 h.bi ay ζ
       ·rcases step53 k (38) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 11 h.so ie yn h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 hg d3x0 d5x0 h.bi d6x0 ζ
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 12 d1x0 high.eq d6x0 h.so h.q.hi h.q.hc h.pay.pos un h.q.he.1 d2x0 d5x0 h.bi d7x0 ay ζ
         ·exact False.elim (FQ.f1 frk1000 0 d4x0 d7x4)
      ·rcases step53 k (38) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 13 h.so ie yn h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 hg d3x0 ut h.bi d5x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 14 d1x0 high.eq d5x0 ie yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un d3x0 d2x0 h.bi d4x0 ζ
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 frk2000 8 d4x1 d5x0 ay)
       ·rcases step53 r (52) with d6x0|d6x0
        ·exact False.elim (FQ.f9 frk9000 3 high.eq h.so ie h.b0 h.q.hv.1 d4x1 hg d3x0 d2x0 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 15 d1x0 high.eq d6x0 h.so h.q.hv.2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d2x0 d7x0 h.bi ay ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 16 d1x0 high.eq h.so ie h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 d7x0 d2x0 h.bi ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 17 high.eq h.pay.floor h.so h.q.hv.2 h.pay.pole.1 h.q.hc h.q.hv.1 un hg d2x0 d4x2 h.bi h.q.he.2 ay ζ
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d5x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact False.elim (FQ.f9 frk9000 4 high.eq d1x0 lm ie h.q.hv.1 d0x0 d2x0 d6x0 d7x0 ay)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 18 d1x0 high.eq lm h.pay.floor d7x0 ie h.q.hc un h.q.he.1 d5x1 d6x0 h.bi d3x0 ay ζ
        ·rcases splitGap53 h.q.hp (by decide) (22) with d7x0|d7x0
         ·rcases splitGap53 h.modT (by decide) (22) with d8x0|d8x0
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact False.elim (FQ.f7 frk7000 3 lm ie h.q.hv.1 hg d6x0 d0x0 ya d9x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 19 d1x0 high.eq d9x0 ie h.q.hc un high.w5 d2x0 d5x1 d8x0 d7x0 h.bi d3x0 ay ζ
          ·rcases step53 p (23) with d9x0|d9x0
           ·rcases step53 a (4) with d10x0|d10x0
            ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 12 high.eq d1x0 h.pay.floor h.q.hv.2 ie h.q.hv.1 d0x0 d2x0 d10x0 d9x0)
            ·rcases step53 p (13) with d11x0|d11x0
             ·rcases step53 T (96) with d12x0|d12x0
              ·exact False.elim (FQ.f11 frk11001 13 d1x0 high.eq h.pay.floor ie h.q.hv.1 un d0x0 high.w5 d2x0 d5x1 d12x0 d11x0)
              ·rcases splitGap53 h.modT (by decide) (24) with d13x0|d13x0
               ·exact False.elim (FQ.f11 frk11001 14 d1x0 high.eq h.pay.floor d10x0 d12x0 ie h.q.hv.1 high.w5 d2x0 d5x1 d13x0 d11x0)
               ·rcases step53 k (52) with d14x0|d14x0
                ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 15 d1x0 h.q.hv.2 ie h.q.hv.1 d0x0 high.w5 d2x0 d14x0)
                ·rcases step53 w (88) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 20 high.eq h.pay.floor d10x0 d14x0 ie h.q.hc un hg d6x0 d13x0 h.bi d11x0 d3x0 d15x0 ζ
                 ·exact False.elim (FQ.f6 frk6000 10 d1x0 d15x0 h.q.hv.2 h.q.hv.1 high.w5 d7x0 h.q.he.2)
             ·rcases step53 T (95) with d12x0|d12x0
              ·rcases splitGap53 h.modT (by decide) (23) with d13x0|d13x0
               ·exact False.elim (FQ.f11 frk11001 16 d1x0 high.eq d10x0 ie h.q.hv.1 un high.w5 d2x0 d5x1 d7x0 d13x0 d9x0)
               ·exact False.elim (FQ.f2 frk2000 9 un d13x0 d12x0)
              ·rcases step53 k (52) with d13x0|d13x0
               ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 15 d1x0 h.q.hv.2 ie h.q.hv.1 d0x0 high.w5 d2x0 d13x0)
               ·rcases splitGap53 h.modT (by decide) (24) with d14x0|d14x0
                ·rcases step53 r (44) with d15x0|d15x0
                 ·exact False.elim (FQ.f6 frk6000 11 lm d10x0 ie h.q.hv.1 hg d0x0 d15x0)
                 ·rcases step53 p (17) with d16x0|d16x0
                  ·exact False.elim (FQ.f11 (x10:=0) frk11001 17 high.eq d1x0 h.pay.floor d15x0 d13x0 un high.w5 d5x1 d7x0 d14x0 d16x0)
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 21 high.eq h.pay.floor d10x0 d15x0 d13x0 d12x0 h.q.hc un hg d6x0 high.w5 d7x0 d17x0 d3x0 ζ
                   ·rcases step53 w (88) with d18x0|d18x0
                    ·exact False.elim (FQ.f11 (x10:=0) frk11001 18 d17x0 d10x0 d15x0 d13x0 un d5x1 d7x0 d14x0 h.bi d18x0 d9x0)
                    ·exact False.elim (FQ.f6 frk6000 10 d1x0 d18x0 h.q.hv.2 h.q.hv.1 high.w5 d7x0 h.q.he.2)
                ·rcases step53 p (15) with d15x0|d15x0
                 ·rcases step53 w (88) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 22 high.eq h.pay.floor d11x0 d10x0 d13x0 h.q.hc un hg d6x0 d14x0 d7x0 h.bi d3x0 d16x0 ζ
                  ·exact False.elim (FQ.f6 frk6000 10 d1x0 d16x0 h.q.hv.2 h.q.hv.1 high.w5 d7x0 h.q.he.2)
                 ·rcases step53 r (44) with d16x0|d16x0
                  ·exact False.elim (FQ.f6 frk6000 11 lm d10x0 ie h.q.hv.1 hg d0x0 d16x0)
                  ·rcases step53 w (88) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 23 h.pay.floor d15x0 d10x0 d16x0 d13x0 h.q.hc un hg d6x0 d14x0 d7x0 h.bi d3x0 d17x0 ζ
                   ·exact False.elim (FQ.f6 frk6000 10 d1x0 d17x0 h.q.hv.2 h.q.hv.1 high.w5 d7x0 h.q.he.2)
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact False.elim (FQ.f7 frk7000 3 lm ie h.q.hv.1 hg d6x0 d0x0 ya d10x0)
            ·rcases splitGap53 h.modT (by decide) (23) with d11x0|d11x0
             ·rcases step53 k (52) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 19 d1x0 d10x0 h.q.hv.2 ie h.q.hv.1 high.w5 d2x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 0 d1x0 high.eq d10x0 d12x0 h.q.hc un d6x0 high.w5 d2x0 d5x1 d11x0 d7x0 h.bi d3x0 ζ
             ·rcases step53 k (52) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 19 d1x0 d10x0 h.q.hv.2 ie h.q.hv.1 high.w5 d2x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 1 d1x0 high.eq d9x0 d10x0 d12x0 h.q.hv.2 h.q.hc un d11x0 high.w5 d7x0 h.bi d3x0 ay ζ
         ·rcases step53 p (47) with d8x0|d8x0
          ·rcases step53 a (6) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 2 d1x0 high.eq h.pay.floor ie h.q.hc h.q.hv.1 un d7x0 d2x0 d5x1 h.bi d8x0 ay d9x0 ζ
           ·rcases step53 T (83) with d10x0|d10x0
            ·exact False.elim (FQ.f11 frk11001 20 d1x0 high.eq h.pay.floor d9x0 ie h.q.hv.1 un high.w5 d2x0 d5x1 d10x0 d8x0)
            ·rcases step53 p (45) with d11x0|d11x0
             ·rcases step53 k (53) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 21 d1x0 h.q.hv.2 ie h.q.hv.1 d7x0 high.w5 d2x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 3 d1x0 high.eq h.pay.floor d12x0 ie h.q.hc un high.w5 d2x0 d5x1 h.bi d11x0 d3x0 ay ζ
             ·rcases step53 k (53) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 21 d1x0 h.q.hv.2 ie h.q.hv.1 d7x0 high.w5 d2x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 4 d1x0 high.eq h.pay.floor d12x0 d10x0 ie h.q.hc un high.w5 d5x1 h.bi d8x0 d3x0 ay ζ
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 21 d1x0 h.q.hv.2 ie h.q.hv.1 d7x0 high.w5 d2x0 d9x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 5 d1x0 high.eq h.pay.floor d9x0 ie h.q.hc un h.q.he.1 d7x0 high.w5 d5x1 h.bi d3x0 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 6 d1x0 high.eq ie d4x1 h.pay.pole.1 h.q.hc un h.q.he.1 d0x0 d2x0 d4x3 h.bi d3x0 ay ζ
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (FQ.f1 frk1000 0 d5x0 d4x0)
       ·exact False.elim (FQ.f7 frk7000 4 high.eq d1x0 h.q.hi d4x1 d0x0 d4x2 d3x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 7 d1x0 high.eq h.q.hi h.pay.pole.1 h.q.hc un d4x1 d0x0 d2x0 d5x2 d5x3 h.bi d3x0 ay ζ
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 a (18) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (25) with d9x0|d9x0
           ·rcases step53 a (14) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (24) with d12x0|d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 8 d1x0 high.eq h.q.hi h.pay.pole.1 h.q.hc un d4x1 high.w5 d2x0 d5x3 d6x0 d3x0 d13x0 ay ζ
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 9 d1x0 high.eq d13x0 h.q.hi h.pay.pole.1 h.q.hc un d4x1 high.w5 d5x3 d12x0 d6x0 d3x0 ay ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 10 d1x0 high.eq h.q.hi h.pay.pole.1 h.q.hc un d4x1 d12x0 d2x0 d5x3 d11x0 d6x0 d3x0 ay ζ
             ·rcases step53 r (50) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 22 high.eq d4x1 hg d11x0 high.w5 ya d3x0 d12x0 h.q.he.2)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 11 d1x0 high.eq d12x0 h.q.hi h.pay.pole.1 h.q.hc un d11x0 d2x0 d5x3 d9x0 d6x0 d3x0 d10x0 ζ
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 23 high.eq d1x0 d10x0 d4x1 high.w5 d2x0 d3x0 d11x0 h.q.he.2)
             ·rcases step53 p (74) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 12 d1x0 high.eq d11x0 h.pay.pole.1 h.q.hc un high.w5 d5x3 d9x0 d6x0 d12x0 d3x0 h.q.he.2 ay ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 13 high.eq d10x0 d11x0 d12x0 h.q.hi h.pay.pole.1 h.q.hc un hg high.w5 d9x0 d6x0 d3x0 ay ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 14 d1x0 high.eq h.q.hi h.pay.pole.1 h.q.hc un d4x1 d9x0 d2x0 d5x3 d8x0 d6x0 d3x0 ay ζ
          ·rcases step53 w (93) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 15 high.eq h.q.hi h.pay.pole.1 h.q.hc un d4x1 hg d8x0 d2x0 d5x3 ya d6x0 d3x0 d9x0 ζ
           ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11002 0 high.eq d1x0 d9x0 d4x1 high.w5 d3x0 h.q.he.2 d7x0)
         ·rcases step53 p (52) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact False.elim (FQ.f3 frk3000 3 h.q.hi d4x1 d3x0 d9x0)
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11002 1 high.eq d1x0 h.pay.floor d9x0 d7x0 high.w5 d2x0 d10x0 d8x0)
            ·exact False.elim (FQ.f3 frk3000 4 d10x0 d4x1 d3x0 h.q.he.2)
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact False.elim (FQ.f3 frk3000 3 h.q.hi d4x1 d3x0 d9x0)
           ·rcases step53 k (55) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 16 d1x0 high.eq d9x0 d7x0 d8x0 h.pay.pole.1 h.q.hc un high.w5 d2x0 d6x0 d3x0 d10x0 ay ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 17 d1x0 high.eq h.pay.floor d9x0 d7x0 d10x0 h.q.hi h.pay.pole.1 h.q.hc un high.w5 d6x0 d3x0 ay ζ
        ·exact False.elim (FQ.f4 frk4000 0 d6x0 d4x1 h.bi d3x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 18 d1x0 high.eq lm ie h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 high.w5 d2x0 d4x3 h.bi ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 18 d1x0 high.eq lm ie h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 high.w5 d2x0 d4x3 h.bi ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 19 d1x0 d3x0 high.eq d3x1 h.pay.floor ie yn h.q.hi h.pay.pole.1 h.q.hc un d0x0 d2x0 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 20 d1x1 d1x0 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 21 d1x0 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 d1x1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 22 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 d1x1 cm h.bi high.w2 ζ
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
