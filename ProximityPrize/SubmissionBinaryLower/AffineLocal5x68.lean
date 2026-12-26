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
private noncomputable def fr14:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1833653422 (.sub (.v 0) (.v 1))) (.mul 1833653422 (.v 1))) (.mul (-1722762757) (.v 2))) (.mul 437384641 (.v 3))) (.mul 985830724 (.sub (.v 4) (.v 5)))) (.mul (-1423199365) (.v 6))) (.mul (-315404317) (.sub (.v 7) (.v 5)))) (.mul 58134158 (.v 8))) (.mul 25892654 (.v 9))) (.mul 33750900 (.v 10))) (.mul 100 (.v 11))) (.mul 53073984 (.v 12))) (.mul 17371865 (.v 13))) (.mul 27150301 (.v 14))) (.k 0)
private noncomputable def fr15:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def fr16:FQ.R:=.le (.mul 0 (.k 32)) (.v 14)
private noncomputable def fr17:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr18:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr19:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr20:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr21:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr22:FQ.R:=.le (.k (-32)) (.v 12)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr25:FQ.R:=.le (.mul (-3) (.k 32)) (.v 14)
private noncomputable def fr26:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def fr27:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr28:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr29:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr30:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr32:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr33:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr34:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr38:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr39:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr40:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr41:FQ.R:=.le (.add (.sub (.v 2) (.mul 2 (.v 1))) (.k 1)) (.v 0)
private noncomputable def fr42:FQ.R:=.le (.v 0) (.sub (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr46:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr49:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 32)
private noncomputable def fr50:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr51:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr52:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr53:FQ.R:=.le (.add (.v 3) (.mul 2 (.v 5))) (.mul 2 (.v 6))
private noncomputable def fr54:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr55:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr56:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def fr57:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr59:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 16))
private noncomputable def fr60:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr61:FQ.R:=.le (.v 1) (.k 65)
private noncomputable def fr62:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr63:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 10)
private noncomputable def fr64:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr65:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr66:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr67:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr68:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr69:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr70:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def fr71:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def fr72:FQ.R:=.le (.mul (-8) (.k 32)) (.v 13)
private noncomputable def fr73:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr74:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)
private noncomputable def fr75:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr76:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr77:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def fr78:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr79:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr80:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-32))
private noncomputable def fr81:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr82:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr83:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def fr84:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr85:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr86:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr87:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr88:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr89:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr90:FQ.R:=.le (.k (-32)) (.v 13)
private noncomputable def fr91:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr92:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr93:FQ.R:=.le (.sub (.v 11) (.k 32)) (.v 8)
private noncomputable def fr94:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1833653422 (.sub (.v 0) (.v 1))) (.mul 1833653422 (.v 1))) (.mul (-1722762757) (.v 2))) (.mul 437384641 (.v 3))) (.mul 985830724 (.sub (.v 4) (.v 5)))) (.mul (-1423199365) (.v 6))) (.mul (-315404317) (.sub (.v 7) (.v 5)))) (.mul 58134158 (.v 8))) (.mul 1519145907 (.v 6))) (.mul 25892654 (.v 9))) (.mul 33750900 (.v 10))) (.mul (-531538527) (.v 11))) (.mul 100 (.v 12))) (.mul 53073984 (.v 13))) (.mul 17371865 (.v 14))) (.mul 27150301 (.v 15))) (.k 0)
private noncomputable def fr95:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr98:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def fr99:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr101:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr102:FQ.R:=.le (.mul (-12) (.k 32)) (.v 14)
private noncomputable def fr103:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.k 32)) (.v 0)
private noncomputable def fr105:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr106:FQ.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def fr107:FQ.R:=.eq (.v 11) (.mul 3 (.k 32))
private noncomputable def fr108:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr109:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fr110:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def fr111:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr113:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 14)
private noncomputable def fr114:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr115:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr116:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr117:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def fr118:FQ.R:=.le (.mul 5 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr119:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr120:FQ.R:=.le (.mul (-4) (.k 32)) (.v 15)
private noncomputable def fr121:FQ.R:=.le (.mul (-5) (.k 32)) (.v 14)
private noncomputable def fr122:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr123:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr124:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def fr125:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr126:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def fr127:FQ.R:=.le (.mul 0 (.k 32)) (.v 15)
private noncomputable def fr128:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def fr129:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def fr130:FQ.R:=.le (.v 17) (.mul 2 (.k 32))
private noncomputable def fr131:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def fr132:FQ.R:=.le (.mul 9 (.k 32)) (.v 14)
private noncomputable def fr133:FQ.R:=.le (.v 17) (.mul 3 (.k 32))
private noncomputable def fr134:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def fr135:FQ.R:=.eq (.v 11) (.k 32)
private noncomputable def fr136:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr137:FQ.R:=.le (.mul 6 (.k 32)) (.v 15)
private noncomputable def fr138:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 13)
private noncomputable def fr139:FQ.R:=.le (.mul 4 (.k 32)) (.v 13)
private noncomputable def fr140:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr141:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr142:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr143:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr144:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr145:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr146:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr147:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr148:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr149:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr150:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def fr151:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def fr152:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr153:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr154:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr155:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr156:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def fr157:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def fr158:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr159:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr160:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr161:FQ.R:=.le (.mul (-9) (.k 32)) (.v 14)
private noncomputable def fr162:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 32))
private noncomputable def fr163:FQ.R:=.le (.v 4) (.k 28)
private noncomputable def fr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def fr165:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def fr166:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def fr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 32))
private noncomputable def fr168:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr169:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr170:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr171:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fr172:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 14))
private noncomputable def fr173:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr174:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def fr176:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def fr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def fr178:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr179:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr180:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr181:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def fr183:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr184:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr185:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr186:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr187:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr188:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr189:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr190:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def fr192:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr193:FQ.R:=.le (.mul (-3) (.k 32)) (.v 15)
private noncomputable def fr194:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr195:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr196:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 5))) (.mul 6 (.k 32))
private noncomputable def fr197:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 2))
private noncomputable def fr198:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def fr199:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr200:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 2) (.v 4))
private noncomputable def fr201:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 9)) (.v 4))) (.mul 4 (.v 7))) (.mul 10 (.v 3))) (.mul 48 (.v 0))) (.k 28)) (.v 6)
private noncomputable def fr202:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 3))) (.mul 4 (.k 10))
private noncomputable def fr203:FQ.R:=.le (.v 6) (.k 18)
private noncomputable def fr204:FQ.R:=.le (.v 9) (.k 1)
private noncomputable def fr205:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr206:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr207:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr208:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 32))
private noncomputable def fr209:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def fr210:FQ.R:=.eq (.v 9) (.k 32)
private noncomputable def fr211:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5))
private noncomputable def fr212:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr213:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr214:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 7)
private noncomputable def fr215:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 10))
private noncomputable def fr216:FQ.R:=.le (.v 2) (.k 26)
private noncomputable def fr217:FQ.R:=.le (.v 7) (.k 18)
private noncomputable def fr218:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def fr219:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 10))
private noncomputable def fr220:FQ.R:=.le (.v 9) (.k 18)
private noncomputable def fr221:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr222:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr223:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def fr224:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 11))
private noncomputable def fr225:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr226:FQ.R:=.le (.v 1) (.k 46)
private noncomputable def fr227:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 1)
private noncomputable def fr228:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 11))
private noncomputable def fr229:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr230:FQ.R:=.le (.v 10) (.k 49)
private noncomputable def fr231:FQ.R:=.le (.add (.k 49) (.k 1)) (.v 10)
private noncomputable def fr232:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 32))
private noncomputable def fr233:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr234:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr235:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 8))
private noncomputable def fr236:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 6))
private noncomputable def fr237:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 10))
private noncomputable def fr238:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr239:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def fr240:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def fr241:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr242:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr243:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr244:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr245:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr246:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def fr247:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 10))
private noncomputable def fr248:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr249:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr250:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr251:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr252:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr253:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr254:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr255:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr256:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr257:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr258:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.mul (-8) (.k 32)) (.v 14)
private noncomputable def fr260:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr261:FQ.R:=.eq (.v 11) (.mul 2 (.k 32))
private noncomputable def fr262:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 32))
private noncomputable def fr263:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 32))
private noncomputable def fr264:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr265:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 32))
private noncomputable def fr266:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 32))
private noncomputable def fr267:FQ.R:=.le (.mul 17 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr268:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr269:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1731521856 (.sub (.v 0) (.v 1))) (.mul 1176525461 (.v 1))) (.mul (-1704341222) (.v 2))) (.mul 360745012 (.v 3))) (.mul 989038132 (.sub (.v 4) (.v 5)))) (.mul 1349767145 (.v 6))) (.mul (-368606339) (.sub (.v 7) (.v 5)))) (.mul 141251002 (.v 8))) (.mul 27476527 (.v 9))) (.mul 40484075 (.v 10))) (.mul 100 (.v 11))) (.mul 38357282 (.v 12))) (.mul 34910785 (.v 13))) (.k 0)
private noncomputable def fr270:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr271:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr272:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr273:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr274:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr275:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr276:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def fr277:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr278:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr279:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.v 14) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr280:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr282:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr283:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr284:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr285:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr286:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr287:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr288:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr289:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr290:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr291:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr293:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.v 14) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr294:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr295:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr296:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr297:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr298:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr299:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr300:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr301:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr302:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr303:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr304:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1731521856 (.sub (.v 0) (.v 1))) (.mul 1176525461 (.v 1))) (.mul (-1704341222) (.v 2))) (.mul 360745012 (.v 3))) (.mul 989038132 (.sub (.v 4) (.v 5)))) (.mul 1349767145 (.v 6))) (.mul (-368606339) (.sub (.v 7) (.v 5)))) (.mul 141251002 (.v 8))) (.mul 5000 (.v 6))) (.mul 27476527 (.v 9))) (.mul 40484075 (.v 10))) (.mul (-467620194) (.v 11))) (.mul 100 (.v 12))) (.mul 38357282 (.v 13))) (.mul 34910785 (.v 14))) (.k 0)
private noncomputable def fr305:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr306:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 17))
private noncomputable def fr307:FQ.R:=.le (.mul 2 (.add (.k 17) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr308:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr309:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 32)
private noncomputable def fr310:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr311:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr312:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def fr313:FQ.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def fr314:FQ.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def fr315:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 16))) (.v 14)
private noncomputable def fr316:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 15))) (.v 14)
private noncomputable def fr317:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 13)
private noncomputable def fr318:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 15)) (.v 4))
private noncomputable def fr319:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr320:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr321:FQ.R:=.le (.v 4) (.k 30)
private noncomputable def fr322:FQ.R:=.le (.add (.k 30) (.k 1)) (.v 4)
private noncomputable def fr323:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr324:FQ.R:=.le (.v 4) (.k 25)
private noncomputable def fr325:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 4)
private noncomputable def fr326:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 32))
private noncomputable def fr327:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 1))
private noncomputable def fr328:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr329:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def fr330:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr331:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def fr332:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fr333:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fr334:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def fr335:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr336:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr337:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 32))
private noncomputable def fr338:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr339:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 0)
private noncomputable def fr340:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr341:FQ.R:=.le (.k 32) (.v 3)
private noncomputable def fr342:FQ.R:=.le (.v 1) (.k 24)
private noncomputable def fr343:FQ.R:=.le (.add (.k 24) (.k 1)) (.v 4)
private noncomputable def fr344:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr345:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 26))
private noncomputable def fr346:FQ.R:=.le (.v 3) (.k 34)
private noncomputable def fr347:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 32))
private noncomputable def fr348:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 3)
private noncomputable def fr349:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 27))
private noncomputable def fr350:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr351:FQ.R:=.le (.v 1) (.k 110)
private noncomputable def fr352:FQ.R:=.le (.add (.k 110) (.k 1)) (.v 1)
private noncomputable def fr353:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 27))
private noncomputable def fr354:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr355:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr356:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr357:FQ.R:=.le (.v 9) (.k 239)
private noncomputable def fr358:FQ.R:=.le (.add (.k 239) (.k 1)) (.v 9)
private noncomputable def fr359:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr360:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr361:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr362:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr363:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1726137347 (.sub (.v 0) (.v 1))) (.mul 1178321251 (.v 1))) (.mul (-1706040105) (.v 2))) (.mul 308905305 (.v 3))) (.mul 1042275835 (.sub (.v 4) (.v 5)))) (.mul (-1351165141) (.v 6))) (.mul (-411672558) (.sub (.v 7) (.v 5)))) (.mul 124931685 (.v 8))) (.mul 27501945 (.v 9))) (.mul 40816631 (.v 10))) (.mul 100 (.v 11))) (.mul 894040 (.v 12))) (.mul 52558944 (.v 13))) (.mul 25639517 (.v 14))) (.k 0)
private noncomputable def fr364:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 256)
private noncomputable def fr365:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fr366:FQ.R:=.le (.k (-256)) (.v 12)
private noncomputable def fr367:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def fr368:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def fr369:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr370:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr371:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr372:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr373:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr374:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr375:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr376:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr377:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 256))
private noncomputable def fr378:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 256))
private noncomputable def fr379:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def fr380:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr381:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr382:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def fr383:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr384:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr385:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-256))
private noncomputable def fr386:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr387:FQ.R:=.le (.k (-256)) (.v 13)
private noncomputable def fr388:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def fr389:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def fr390:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def fr391:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1726137347 (.sub (.v 0) (.v 1))) (.mul 1178321251 (.v 1))) (.mul (-1706040105) (.v 2))) (.mul 308905305 (.v 3))) (.mul 1042275835 (.sub (.v 4) (.v 5)))) (.mul (-1351165141) (.v 6))) (.mul (-411672558) (.sub (.v 7) (.v 5)))) (.mul 124931685 (.v 8))) (.mul 5000 (.v 6))) (.mul 27501945 (.v 9))) (.mul 40816631 (.v 10))) (.mul (-392002642) (.v 11))) (.mul 100 (.v 12))) (.mul 894040 (.v 13))) (.mul 52558944 (.v 14))) (.mul 25639517 (.v 15))) (.k 0)
private noncomputable def fr392:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fr393:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def fr394:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr395:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 256))) (.v 15)
private noncomputable def fr396:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def fr397:FQ.R:=.le (.mul 5 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr398:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr399:FQ.R:=.le (.k (-256)) (.v 14)
private noncomputable def fr400:FQ.R:=.le (.mul (-5) (.k 256)) (.v 15)
private noncomputable def fr401:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fr402:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def fr403:FQ.R:=.le (.mul 2 (.k 256)) (.v 13)
private noncomputable def fr404:FQ.R:=.le (.mul 2 (.k 256)) (.v 15)
private noncomputable def fr405:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def fr406:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def fr407:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def fr408:FQ.R:=.le (.mul 9 (.k 256)) (.v 15)
private noncomputable def fr409:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def fr410:FQ.R:=.le (.v 16) (.mul 3 (.k 256))
private noncomputable def fr411:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def fr412:FQ.R:=.le (.mul 3 (.k 256)) (.v 14)
private noncomputable def fr413:FQ.R:=.le (.mul 4 (.k 256)) (.v 13)
private noncomputable def fr414:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr415:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr416:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr417:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr418:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr419:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr420:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr421:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr422:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 17))) (.v 15)
private noncomputable def fr423:FQ.R:=.le (.mul 2 (.k 256)) (.v 11)
private noncomputable def fr424:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def fr425:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 256))) (.v 14)
private noncomputable def fr426:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 16))) (.v 15)
private noncomputable def fr427:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def fr428:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 14)
private noncomputable def fr429:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 256))
private noncomputable def fr430:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fr431:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 256))
private noncomputable def fr432:FQ.R:=.le (.mul (-9) (.k 256)) (.v 15)
private noncomputable def fr433:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 256))
private noncomputable def fr434:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def fr435:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 114))
private noncomputable def fr436:FQ.R:=.le (.mul 2 (.add (.k 114) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr437:FQ.R:=.le (.v 4) (.k 230)
private noncomputable def fr438:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 256))
private noncomputable def fr439:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def fr440:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def fr441:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.k 256))
private noncomputable def fr442:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def fr443:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 115))
private noncomputable def fr444:FQ.R:=.le (.mul 2 (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr445:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 256))
private noncomputable def fr446:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def fr447:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 256))
private noncomputable def fr448:FQ.R:=.le (.v 4) (.k 179)
private noncomputable def fr449:FQ.R:=.le (.v 4) (.k 178)
private noncomputable def fr450:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def fr451:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def fr452:FQ.R:=.le (.mul 0 (.k 256)) (.v 15)
private noncomputable def fr453:FQ.R:=.le (.v 7) (.k 333)
private noncomputable def fr454:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 5)
private noncomputable def fr455:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 4)
private noncomputable def fr456:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr457:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr458:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr459:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 256))
private noncomputable def fr460:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr461:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def fr462:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr463:FQ.R:=.le (.v 1) (.k 180)
private noncomputable def fr464:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def fr465:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def fr466:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def fr467:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def fr468:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 3))
private noncomputable def fr469:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 3)) (.v 5)
private noncomputable def fr470:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr471:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr472:FQ.R:=.le (.v 5) (.k 798)
private noncomputable def fr473:FQ.R:=.le (.mul (-8) (.k 256)) (.v 15)
private noncomputable def fr474:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr475:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 216))
private noncomputable def fr476:FQ.R:=.eq (.v 10) (.k 256)
private noncomputable def fr477:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 10)) (.v 11)) (.v 4))
private noncomputable def fr478:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr479:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 11)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr480:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 5))) (.mul 4 (.k 216))
private noncomputable def fr481:FQ.R:=.le (.v 11) (.k 1)
private noncomputable def fr482:FQ.R:=.le (.v 8) (.k 795)
private noncomputable def fr483:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr484:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr485:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr486:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr487:FQ.R:=.le (.v 2) (.k 276)
private noncomputable def fr488:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 256))
private noncomputable def fr489:FQ.R:=.le (.add (.k 276) (.k 1)) (.v 3)
private noncomputable def fr490:FQ.R:=.le (.v 9) (.k 795)
private noncomputable def fr491:FQ.R:=.le (.v 9) (.k 798)
private noncomputable def fr492:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 214))
private noncomputable def fr493:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def fr494:FQ.R:=.le (.v 3) (.k 277)
private noncomputable def fr495:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def fr496:FQ.R:=.le (.mul 4 (.add (.k 216) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr497:FQ.R:=.le (.v 1) (.k 867)
private noncomputable def fr498:FQ.R:=.le (.add (.k 867) (.k 1)) (.v 10)
private noncomputable def fr499:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 217))
private noncomputable def fr500:FQ.R:=.le (.mul 4 (.add (.k 217) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr501:FQ.R:=.le (.v 1) (.k 871)
private noncomputable def fr502:FQ.R:=.le (.add (.k 871) (.k 1)) (.v 10)
private noncomputable def fr503:FQ.R:=.le (.add (.k 795) (.k 1)) (.v 9)
private noncomputable def fr504:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr505:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 85))
private noncomputable def fr506:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr507:FQ.R:=.le (.v 9) (.k 2078)
private noncomputable def fr508:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr509:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr510:FQ.R:=.le (.add (.k 2078) (.k 1)) (.v 9)
private noncomputable def fr511:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr512:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr513:FQ.R:=.le (.v 2) (.k 277)
private noncomputable def fr514:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr515:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr516:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr517:FQ.R:=.eq (.v 11) (.mul 2 (.k 256))
private noncomputable def fr518:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 256))
private noncomputable def fr519:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 256))
private noncomputable def fr520:FQ.R:=.le (.mul 11 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr521:FQ.R:=.eq (.v 11) (.mul 3 (.k 256))
private noncomputable def fr522:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 256))
private noncomputable def fr523:FQ.R:=.eq (.v 4) (.mul 3 (.k 256))
private noncomputable def fr524:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 255))
private noncomputable def fr525:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr526:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr527:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 256))
private noncomputable def fr528:FQ.R:=.le (.mul 2 (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr529:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr530:FQ.R:=.le (.v 4) (.k 512)
private noncomputable def fr531:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 4)
private noncomputable def fr532:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr533:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr534:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr535:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr536:FQ.R:=.le (.v 3) (.k 512)
private noncomputable def fr537:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 3)
private noncomputable def fr538:FQ.R:=.le (.v 7) (.k 1024)
private noncomputable def fr539:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 256))
private noncomputable def fr540:FQ.R:=.eq (.v 7) (.mul 3 (.k 256))
private noncomputable def fr541:FQ.R:=.le (.add (.k 1024) (.k 1)) (.v 6)
private noncomputable def fr542:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr543:FQ.R:=.le (.mul 2 (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr544:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr545:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr546:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr547:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def fr548:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 16 (.k 256))
private noncomputable def fr549:FQ.R:=.eq (.v 6) (.mul 3 (.k 256))
private noncomputable def fr550:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fr551:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 256))
private noncomputable def fr552:FQ.R:=.le (.mul 2 (.add (.k 256) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr553:FQ.R:=.eq (.v 5) (.mul 3 (.k 256))
private noncomputable def fr554:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr555:FQ.R:=.le (.mul 17 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr556:FQ.R:=.le (.mul 4 (.k 256)) (.v 8)
private noncomputable def fr557:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def fr558:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def fr559:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def fr560:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1571799652 (.sub (.v 0) (.v 1))) (.mul 1229824034 (.v 1))) (.mul (-1695153956) (.v 2))) (.mul 485738397 (.v 3))) (.mul 905521193 (.sub (.v 4) (.v 5)))) (.mul (-1391243589) (.v 6))) (.mul 419989068 (.v 7))) (.mul 28230416 (.v 8))) (.mul 42026393 (.v 9))) (.mul 209424966 (.v 10))) (.mul 52461058 (.v 11))) (.mul 32625470 (.v 12))) (.mul 34904144 (.v 13))) (.k 0)
private noncomputable def fr561:FQ.R:=.le (.k 256) (.v 10)
private noncomputable def fr562:FQ.R:=.le (.mul (-6) (.k 256)) (.v 13)
private noncomputable def fr563:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 256)
private noncomputable def fr564:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def fr565:FQ.R:=.le (.k (-256)) (.v 11)
private noncomputable def fr566:FQ.R:=.le (.mul (-2) (.k 256)) (.v 12)
private noncomputable def fr567:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def fr568:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr569:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr570:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def fr571:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr572:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 256)
private noncomputable def fr573:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr574:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 15)))
private noncomputable def fr575:FQ.R:=.le (.add (.sub (.v 1) (.mul 2 (.v 2))) (.k 1)) (.v 0)
private noncomputable def fr576:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul 2 (.v 2)))
private noncomputable def fr577:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 14))) (.mul 2 (.v 15))
private noncomputable def fr578:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr579:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr580:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fr581:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def fr582:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr583:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 15)))))
private noncomputable def fr584:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr585:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 15))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr586:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 15))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr587:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr588:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 14))))) (.mul 2 (.v 8))
private noncomputable def fr589:FQ.R:=.le (.v 15) (.add (.v 4) (.v 0))
private noncomputable def fr590:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.v 14) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 15)))))
private noncomputable def fr591:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 14)))))
private noncomputable def fr592:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr593:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 14))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr594:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 14))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr595:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr596:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 14))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr597:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 14)))))
private noncomputable def fr598:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 14))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def fr599:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def fr600:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def fr601:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-256))
private noncomputable def fr602:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr603:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr604:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 31))
private noncomputable def fr605:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k (-256))
private noncomputable def fr606:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr607:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def fr608:FQ.R:=.le (.v 14) (.k (-1))
private noncomputable def fr609:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def fr610:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr611:FQ.R:=.le (.v 9) (.k 10)
private noncomputable def fr612:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def fr613:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 2))
private noncomputable def fr614:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr615:FQ.R:=.le (.mul 4 (.add (.k 2) (.k 1))) (.sub (.v 9) (.mul 2 (.v 5)))
private noncomputable def fr616:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def fr617:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def fr618:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 256))
private noncomputable def fr619:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def fr620:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def fr621:FQ.R:=.le (.sub (.v 10) (.k 256)) (.v 7)
private noncomputable def fr622:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1571799652 (.sub (.v 0) (.v 1))) (.mul 1229824034 (.v 1))) (.mul (-1695153956) (.v 2))) (.mul 485738397 (.v 3))) (.mul 905521193 (.sub (.v 4) (.v 5)))) (.mul (-1391243589) (.v 6))) (.mul 419989068 (.v 7))) (.mul 2427798556 (.v 6))) (.mul 28230416 (.v 8))) (.mul 42026393 (.v 9))) (.mul (-831276806) (.v 10))) (.mul 209424966 (.v 11))) (.mul 52461058 (.v 12))) (.mul 32625470 (.v 13))) (.mul 34904144 (.v 14))) (.k 0)
private noncomputable def fr623:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def fr624:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def fr625:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 16))
private noncomputable def fr626:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def fr627:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 15))
private noncomputable def fr628:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr629:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def fr630:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 256)
private noncomputable def fr631:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 256))
private noncomputable def fr632:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fr633:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def fr634:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr635:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr636:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def fr637:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def fr638:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def fr639:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr640:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def fr641:FQ.R:=.le (.mul 2 (.k 256)) (.v 12)
private noncomputable def fr642:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def fr643:FQ.R:=.le (.mul 7 (.k 256)) (.v 14)
private noncomputable def fr644:FQ.R:=.le (.mul 15 (.k 256)) (.v 14)
private noncomputable def fr645:FQ.R:=.le (.mul 3 (.k 256)) (.v 13)
private noncomputable def fr646:FQ.R:=.le (.mul 4 (.k 256)) (.v 12)
private noncomputable def fr647:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr648:FQ.R:=.le (.mul 2 (.k 256)) (.v 10)
private noncomputable def fr649:FQ.R:=.le (.mul 3 (.v 16)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr650:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 12)
private noncomputable def fr651:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 256))) (.v 13)
private noncomputable def fr652:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr653:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 12)
private noncomputable def fr654:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 13)
private noncomputable def fr655:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 256))
private noncomputable def fr656:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def fr657:FQ.R:=.le (.mul 2 (.k 256)) (.v 0)
private noncomputable def fr658:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def fr659:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def fr660:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def fr661:FQ.R:=.eq (.v 10) (.mul 3 (.k 256))
private noncomputable def fr662:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 7))
private noncomputable def fr663:FQ.R:=.le (.mul 4 (.k 256)) (.v 7)
private noncomputable def fr664:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 256))
private noncomputable def fr665:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def fr666:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def fr667:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 256))
private noncomputable def fr668:FQ.R:=.eq (.v 15) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def fr669:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 15)
private noncomputable def fr670:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 15)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr671:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 3 (.k 256))
private noncomputable def fr672:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 4 (.k 256))
private noncomputable def fr673:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 5 (.k 256))
private noncomputable def fr674:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def fr675:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr676:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul 2 (.v 5)))
private noncomputable def fr677:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr678:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def fr679:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 256))
private noncomputable def fr680:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fr681:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr682:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def fr683:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 5))) (.mul 4 (.k 87))
private noncomputable def fr684:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 256))
private noncomputable def fr685:FQ.R:=.eq (.v 16) (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.v 4))
private noncomputable def fr686:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr687:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr688:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr689:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 5))) (.mul 4 (.k 88))
private noncomputable def fr690:FQ.R:=.le (.v 8) (.k 286)
private noncomputable def fr691:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr692:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 8)
private noncomputable def fr693:FQ.R:=.le (.mul 4 (.add (.k 87) (.k 1))) (.sub (.v 9) (.mul 2 (.v 5)))
private noncomputable def fr694:FQ.R:=.le (.mul 4 (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr695:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def fr696:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def fr697:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def fr698:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 3))
private noncomputable def fr699:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr700:FQ.R:=.le (.v 2) (.k 212)
private noncomputable def fr701:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def fr702:FQ.R:=.le (.add (.k 355) (.k 1)) (.v 9)
private noncomputable def fr703:FQ.R:=.le (.v 8) (.k 283)
private noncomputable def fr704:FQ.R:=.le (.add (.k 283) (.k 1)) (.v 8)
private noncomputable def fr705:FQ.R:=.le (.mul 4 (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr706:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 10))) (.mul 6 (.k 256))
private noncomputable def fr707:FQ.R:=.eq (.v 10) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 3))
private noncomputable def fr708:FQ.R:=.eq (.v 8) (.k 256)
private noncomputable def fr709:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 9) (.v 0))) (.v 5))
private noncomputable def fr710:FQ.R:=.le (.mul 5 (.v 10)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr711:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 10))) (.v 9)) (.v 5))) (.mul 4 (.v 7))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 6)
private noncomputable def fr712:FQ.R:=.le (.v 2) (.k 213)
private noncomputable def fr713:FQ.R:=.le (.v 6) (.k 304)
private noncomputable def fr714:FQ.R:=.le (.v 7) (.k 340)
private noncomputable def fr715:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fr716:FQ.R:=.le (.mul 5 (.v 15)) (.add (.add (.sub (.add (.mul 4 (.v 10)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr717:FQ.R:=.le (.v 8) (.k 304)
private noncomputable def fr718:FQ.R:=.le (.v 9) (.k 340)
private noncomputable def fr719:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def fr720:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 8)
private noncomputable def fr721:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 17))) (.mul 6 (.k 256))
private noncomputable def fr722:FQ.R:=.eq (.v 17) (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.v 4))
private noncomputable def fr723:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr724:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 17))) (.v 15)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr725:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr726:FQ.R:=.le (.v 9) (.k 347)
private noncomputable def fr727:FQ.R:=.le (.add (.k 347) (.k 1)) (.v 9)
private noncomputable def fr728:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 8))) (.mul 6 (.k 256))
private noncomputable def fr729:FQ.R:=.eq (.v 8) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 3))
private noncomputable def fr730:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr731:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 1))
private noncomputable def fr732:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fr733:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr734:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr735:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr736:FQ.R:=.le (.v 2) (.k 172)
private noncomputable def fr737:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def fr738:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 6 (.k 256))
private noncomputable def fr739:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 2)) (.v 4)) (.v 1))
private noncomputable def fr740:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 0)
private noncomputable def fr741:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def fr742:FQ.R:=.le (.v 1) (.k 172)
private noncomputable def fr743:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 86))
private noncomputable def fr744:FQ.R:=.le (.mul 2 (.add (.k 86) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr745:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 2))
private noncomputable def fr746:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 6)) (.v 3)) (.v 5))
private noncomputable def fr747:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 6)) (.v 8)) (.v 3))
private noncomputable def fr748:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.v 4)) (.v 8))
private noncomputable def fr749:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 7))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 5))
private noncomputable def fr750:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 85))
private noncomputable def fr751:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 8)
private noncomputable def fr752:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr753:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 8))
private noncomputable def fr754:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 4)) (.v 6)) (.v 2))
private noncomputable def fr755:FQ.R:=.le (.v 5) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr756:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def fr757:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def fr758:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def fr759:FQ.R:=.le (.v 8) (.k 829)
private noncomputable def fr760:FQ.R:=.le (.add (.k 829) (.k 1)) (.v 8)
private noncomputable def fr761:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr762:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr763:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr764:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr765:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def fr766:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def fr767:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def fr768:FQ.R:=.le (.v 16) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr769:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def fr770:FQ.R:=.eq (.v 10) (.mul 2 (.k 256))
private noncomputable def fr771:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 16)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr772:FQ.R:=.le (.mul 4 (.k 256)) (.v 10)
private noncomputable def fr773:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1747436726 (.sub (.v 0) (.v 1))) (.mul 1171217687 (.v 1))) (.mul (-1699319872) (.v 2))) (.mul 334145618 (.v 3))) (.mul 1011505502 (.sub (.v 4) (.v 5)))) (.mul (-1345635119) (.v 6))) (.mul (-421231938) (.sub (.v 7) (.v 5)))) (.mul 132257242 (.v 8))) (.mul 27401399 (.v 9))) (.mul 39453846 (.v 10))) (.mul 100 (.v 11))) (.mul 38859892 (.v 12))) (.mul 29408602 (.v 13))) (.k 0)
private noncomputable def fr774:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr775:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fr776:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fr777:FQ.R:=.le (.v 7) (.k (-1))
private noncomputable def fr778:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr779:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def fr780:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr781:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr782:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def fr783:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr784:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-64))
private noncomputable def fr785:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr786:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr787:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fr788:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fr789:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1747436726 (.sub (.v 0) (.v 1))) (.mul 1171217687 (.v 1))) (.mul (-1699319872) (.v 2))) (.mul 334145618 (.v 3))) (.mul 1011505502 (.sub (.v 4) (.v 5)))) (.mul (-1345635119) (.v 6))) (.mul (-421231938) (.sub (.v 7) (.v 5)))) (.mul 132257242 (.v 8))) (.mul 1157177304 (.v 6))) (.mul 27401399 (.v 9))) (.mul 39453846 (.v 10))) (.mul (-381251092) (.v 11))) (.mul 100 (.v 12))) (.mul 38859892 (.v 13))) (.mul 29408602 (.v 14))) (.k 0)
private noncomputable def fr790:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr791:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def fr792:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr793:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr794:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 14)
private noncomputable def fr795:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr796:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr797:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr798:FQ.R:=.le (.k (-64)) (.v 13)
private noncomputable def fr799:FQ.R:=.le (.mul (-5) (.k 64)) (.v 14)
private noncomputable def fr800:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr801:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fr802:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def fr803:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr804:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def fr805:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr806:FQ.R:=.le (.mul 9 (.k 64)) (.v 14)
private noncomputable def fr807:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def fr808:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def fr809:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fr810:FQ.R:=.le (.mul 3 (.k 64)) (.v 13)
private noncomputable def fr811:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 16))) (.v 14)
private noncomputable def fr812:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 13)
private noncomputable def fr813:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 15))) (.v 14)
private noncomputable def fr814:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 64))) (.v 13)
private noncomputable def fr815:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr816:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr817:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr818:FQ.R:=.le (.mul (-9) (.k 64)) (.v 14)
private noncomputable def fr819:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr820:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fr821:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def fr822:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 0)
private noncomputable def fr823:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 28))
private noncomputable def fr824:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def fr825:FQ.R:=.le (.mul 2 (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr826:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 4 (.k 64))
private noncomputable def fr827:FQ.R:=.le (.v 3) (.k 37)
private noncomputable def fr828:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr829:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 3)
private noncomputable def fr830:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def fr831:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr832:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr833:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr834:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr835:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr836:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr837:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr838:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def fr839:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr840:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 64))
private noncomputable def fr841:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr842:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 22))
private noncomputable def fr843:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr844:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr845:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr846:FQ.R:=.le (.mul (-8) (.k 64)) (.v 14)
private noncomputable def fr847:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 55))
private noncomputable def fr848:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def fr849:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fr850:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr851:FQ.R:=.le (.v 10) (.k 213)
private noncomputable def fr852:FQ.R:=.le (.v 10) (.k 212)
private noncomputable def fr853:FQ.R:=.le (.v 9) (.k 176)
private noncomputable def fr854:FQ.R:=.eq (.v 9) (.k 64)
private noncomputable def fr855:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def fr856:FQ.R:=.le (.v 2) (.k 69)
private noncomputable def fr857:FQ.R:=.le (.v 7) (.k 176)
private noncomputable def fr858:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def fr859:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 64))
private noncomputable def fr860:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fr861:FQ.R:=.le (.add (.k 176) (.k 1)) (.v 9)
private noncomputable def fr862:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr863:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fr864:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 1)
private noncomputable def fr865:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 53))
private noncomputable def fr866:FQ.R:=.le (.mul 4 (.add (.k 53) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr867:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr868:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr869:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr870:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr871:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr872:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr873:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr874:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr875:FQ.R:=.le (.mul 4 (.add (.k 55) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr876:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr877:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 2))
private noncomputable def fr878:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr879:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 21))
private noncomputable def fr880:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 56))
private noncomputable def fr881:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def fr882:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 5))) (.mul 4 (.k 56))
private noncomputable def fr883:FQ.R:=.le (.v 8) (.k 155)
private noncomputable def fr884:FQ.R:=.le (.v 2) (.k 68)
private noncomputable def fr885:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 3)
private noncomputable def fr886:FQ.R:=.le (.v 9) (.k 155)
private noncomputable def fr887:FQ.R:=.le (.mul 4 (.add (.k 56) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr888:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 57))
private noncomputable def fr889:FQ.R:=.le (.mul 4 (.add (.k 57) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr890:FQ.R:=.le (.v 1) (.k 231)
private noncomputable def fr891:FQ.R:=.le (.add (.k 231) (.k 1)) (.v 10)
private noncomputable def fr892:FQ.R:=.le (.add (.k 155) (.k 1)) (.v 9)
private noncomputable def fr893:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr894:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr895:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr896:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr897:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr898:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr899:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 4))
private noncomputable def fr900:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr901:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr902:FQ.R:=.le (.v 9) (.k 478)
private noncomputable def fr903:FQ.R:=.le (.add (.k 478) (.k 1)) (.v 9)
private noncomputable def fr904:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr905:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr906:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def fr907:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def fr908:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr909:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def fr910:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr911:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr912:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1626599904 (.sub (.v 0) (.v 1))) (.mul 1211547583 (.v 1))) (.mul (-1677863760) (.v 2))) (.mul 374482787 (.v 3))) (.mul 1002548850 (.sub (.v 4) (.v 5)))) (.mul (-1377015637) (.v 6))) (.mul (-110623549) (.sub (.v 7) (.v 5)))) (.mul 237842541 (.v 8))) (.mul 27971726 (.v 9))) (.mul 83603485 (.v 10))) (.mul 100 (.v 11))) (.mul 54277718 (.v 12))) (.mul 22125057 (.v 13))) (.mul 13827944 (.v 14))) (.k 0)
private noncomputable def fr913:FQ.R:=.le (.k (-128)) (.v 12)
private noncomputable def fr914:FQ.R:=.le (.k 128) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr915:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fr916:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr917:FQ.R:=.le (.k 128) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr918:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-128))
private noncomputable def fr919:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 15))
private noncomputable def fr920:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr921:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k (-2)))
private noncomputable def fr922:FQ.R:=.le (.mul 128 (.add (.k (-2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr923:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr924:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr925:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr926:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-128))
private noncomputable def fr927:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr928:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def fr929:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def fr930:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 3))
private noncomputable def fr931:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr932:FQ.R:=.le (.mul 4 (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr933:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def fr934:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def fr935:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 3))
private noncomputable def fr936:FQ.R:=.le (.mul 4 (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr937:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr938:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr939:FQ.R:=.le (.add (.v 16) (.mul 2 (.v 11))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr940:FQ.R:=.le (.k (-128)) (.v 13)
private noncomputable def fr941:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fr942:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fr943:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 128))) (.v 15)
private noncomputable def fr944:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def fr945:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1626599904 (.sub (.v 0) (.v 1))) (.mul 1211547583 (.v 1))) (.mul (-1677863760) (.v 2))) (.mul 374482787 (.v 3))) (.mul 1002548850 (.sub (.v 4) (.v 5)))) (.mul (-1377015637) (.v 6))) (.mul (-110623549) (.sub (.v 7) (.v 5)))) (.mul 237842541 (.v 8))) (.mul 5000 (.v 6))) (.mul 27971726 (.v 9))) (.mul 83603485 (.v 10))) (.mul (-698319815) (.v 11))) (.mul 100 (.v 12))) (.mul 54277718 (.v 13))) (.mul 22125057 (.v 14))) (.mul 13827944 (.v 15))) (.k 0)
private noncomputable def fr946:FQ.R:=.le (.sub (.add (.mul 2 (.v 11)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr947:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fr948:FQ.R:=.le (.mul (-15) (.k 128)) (.v 15)
private noncomputable def fr949:FQ.R:=.le (.k (-128)) (.v 14)
private noncomputable def fr950:FQ.R:=.le (.mul (-10) (.k 128)) (.v 15)
private noncomputable def fr951:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fr952:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fr953:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fr954:FQ.R:=.le (.mul 2 (.k 128)) (.v 13)
private noncomputable def fr955:FQ.R:=.le (.v 17) (.mul 2 (.k 128))
private noncomputable def fr956:FQ.R:=.le (.v 16) (.mul 2 (.k 128))
private noncomputable def fr957:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fr958:FQ.R:=.le (.mul 6 (.k 128)) (.v 15)
private noncomputable def fr959:FQ.R:=.le (.v 17) (.mul 3 (.k 128))
private noncomputable def fr960:FQ.R:=.le (.v 16) (.mul 3 (.k 128))
private noncomputable def fr961:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def fr962:FQ.R:=.le (.mul 3 (.k 128)) (.v 14)
private noncomputable def fr963:FQ.R:=.le (.mul 30 (.k 128)) (.v 15)
private noncomputable def fr964:FQ.R:=.le (.mul 4 (.k 128)) (.v 13)
private noncomputable def fr965:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 5 (.v 17))) (.v 15)
private noncomputable def fr966:FQ.R:=.le (.mul 2 (.k 128)) (.v 11)
private noncomputable def fr967:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def fr968:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 128))) (.v 14)
private noncomputable def fr969:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 5 (.v 16))) (.v 15)
private noncomputable def fr970:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def fr971:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 128))) (.v 14)
private noncomputable def fr972:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 128))
private noncomputable def fr973:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fr974:FQ.R:=.le (.mul 2 (.k 128)) (.v 0)
private noncomputable def fr975:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr976:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr977:FQ.R:=.eq (.v 11) (.mul 3 (.k 128))
private noncomputable def fr978:FQ.R:=.le (.mul 4 (.k 128)) (.v 8)
private noncomputable def fr979:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 128))
private noncomputable def fr980:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr981:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 128))
private noncomputable def fr982:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 128))
private noncomputable def fr983:FQ.R:=.le (.mul 0 (.k 128)) (.v 15)
private noncomputable def fr984:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 128))
private noncomputable def fr985:FQ.R:=.le (.mul (-13) (.k 128)) (.v 15)
private noncomputable def fr986:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 128))
private noncomputable def fr987:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 128))
private noncomputable def fr988:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def fr989:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def fr990:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr991:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 128))
private noncomputable def fr992:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def fr993:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def fr994:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fr995:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def fr996:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr997:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr998:FQ.R:=.eq (.v 11) (.mul 2 (.k 128))
private noncomputable def fr999:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def fr1000:FQ.R:=.le (.mul 4 (.k 128)) (.v 11)
@[reducible] private noncomputable def frc1000:List FQ.C:=[⟨[fr17,fr18],[1,1]⟩,⟨[fr103,fr104],[1,1]⟩,⟨[fr656,fr657],[1,1]⟩,⟨[fr973,fr974],[1,1]⟩]
private theorem frk1000:FQ.allOk 1 frc1000=true:=by decide +kernel
@[reducible] private noncomputable def frc2000:List FQ.C:=[⟨[fr5,fr60,fr61],[2,1,1]⟩,⟨[fr205,fr206,fr207],[1,1,1]⟩,⟨[fr5,fr225,fr226],[2,1,1]⟩,⟨[fr227,fr228,fr18],[1,1,2]⟩,⟨[fr5,fr350,fr351],[2,1,1]⟩,⟨[fr352,fr353,fr18],[1,1,2]⟩,⟨[fr17,fr206,fr420],[1,1,1]⟩,⟨[fr5,fr496,fr497],[2,1,1]⟩,⟨[fr5,fr500,fr501],[2,1,1]⟩,⟨[fr525,fr526,fr18],[1,1,2]⟩,⟨[fr17,fr206,fr207],[1,1,1]⟩,⟨[fr612,fr613,fr614],[1,1,2]⟩,⟨[fr5,fr694,fr695],[2,1,1]⟩,⟨[fr5,fr705,fr248],[2,1,1]⟩,⟨[fr822,fr823,fr420],[1,1,1]⟩,⟨[fr864,fr865,fr18],[1,1,2]⟩,⟨[fr5,fr889,fr890],[2,1,1]⟩,⟨[fr931,fr932,fr933],[2,1,1]⟩,⟨[fr934,fr935,fr614],[1,1,2]⟩]
private theorem frk2000:FQ.allOk 2 frc2000=true:=by decide +kernel
@[reducible] private noncomputable def frc3000:List FQ.C:=[⟨[fr41,fr42],[1,1]⟩,⟨[fr308,fr309],[1,1]⟩,⟨[fr419,fr514,fr248,fr330],[2,1,1,3]⟩,⟨[fr575,fr576],[1,1]⟩]
private theorem frk3000:FQ.allOk 3 frc3000=true:=by decide +kernel
@[reducible] private noncomputable def frc4000:List FQ.C:=[⟨[fr478,fr515,fr268,fr185,fr249],[2,1,2,1,3]⟩]
private theorem frk4000:FQ.allOk 4 frc4000=true:=by decide +kernel
@[reducible] private noncomputable def frc5000:List FQ.C:=[⟨[fr337,fr338,fr339,fr340,fr341,fr342],[1,-4,4,4,8,8]⟩,⟨[fr414,fr415,fr97,fr23,fr18,fr416],[1,1,1,4,3,2]⟩,⟨[fr877,fr414,fr878,fr879,fr18,fr330],[1,3,4,6,3,5]⟩,⟨[fr898,fr899,fr24,fr878,fr900,fr901],[-1,1,2,2,1,4]⟩]
private theorem frk5000:FQ.allOk 5 frc5000=true:=by decide +kernel
@[reducible] private noncomputable def frc6000:List FQ.C:=[⟨[fr244,fr11,fr245,fr246,fr247,fr248,fr249],[2,6,3,8,12,3,19]⟩,⟨[fr50,fr254,fr5,fr255,fr249,fr256],[-3,1,1,1,2,1]⟩,⟨[fr50,fr254,fr257,fr258,fr256],[-5,1,1,1,1]⟩,⟨[fr326,fr327,fr254,fr246,fr328,fr329,fr330],[1,-6,-6,12,2,10,10]⟩,⟨[fr601,fr602,fr603,fr97,fr604],[1,4,4,4,4]⟩,⟨[fr244,fr52,fr97,fr11,fr844,fr845,fr249],[1,3,3,3,4,6,5]⟩,⟨[fr244,fr52,fr97,fr504,fr844,fr871,fr249],[1,3,3,3,4,6,5]⟩,⟨[fr244,fr257,fr97,fr11,fr844,fr872,fr873],[1,3,3,3,4,2,8]⟩,⟨[fr602,fr603,fr97,fr918,fr919],[4,4,4,1,4]⟩]
private theorem frk6000:FQ.allOk 6 frc6000=true:=by decide +kernel
@[reducible] private noncomputable def frc7000:List FQ.C:=[⟨[fr49,fr50,fr51,fr52,fr53,fr24,fr54,fr55],[-4,-62,2,62,1,2,17,22]⟩,⟨[fr545,fr546,fr257,fr97,fr547,fr67],[2,1,3,3,2,1]⟩,⟨[fr50,fr754,fr554,fr52,fr442,fr505,fr249,fr755],[-5,-1,-1,1,2,3,3,1]⟩,⟨[fr244,fr257,fr97,fr844,fr733,fr896,fr735,fr897],[1,3,3,4,3,2,3,8]⟩]
private theorem frk7000:FQ.allOk 7 frc7000=true:=by decide +kernel
@[reducible] private noncomputable def frc8000:List FQ.C:=[⟨[fr151,fr152,fr153,fr30,fr154,fr97,fr23,fr155,fr156],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr157,fr152,fr153,fr30,fr154,fr97,fr23,fr155,fr156],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr162,fr152,fr153,fr30,fr97,fr23,fr155,fr156,fr163],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr300,fr169,fr30,fr97,fr23,fr11,fr301,fr302,fr303],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr364,fr300,fr169,fr30,fr97,fr23,fr11,fr302,fr303],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr377,fr300,fr169,fr30,fr97,fr23,fr11,fr302,fr303],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr300,fr169,fr30,fr97,fr23,fr11,fr380,fr302,fr303],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr429,fr152,fr153,fr30,fr154,fr97,fr23,fr155,fr430],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr431,fr152,fr153,fr30,fr154,fr97,fr23,fr155,fr430],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr664,fr665,fr95,fr30,fr159,fr97,fr23,fr35,fr666],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr667,fr665,fr95,fr30,fr159,fr97,fr23,fr35,fr666],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr300,fr169,fr30,fr97,fr23,fr11,fr780,fr302,fr303],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr815,fr152,fr153,fr30,fr154,fr97,fr23,fr155,fr816],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr817,fr152,fr153,fr30,fr154,fr97,fr23,fr155,fr816],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr826,fr152,fr153,fr30,fr97,fr23,fr155,fr816,fr827],[-1,-4,8,24,8,56,4,8,20]⟩,⟨[fr833,fr152,fr153,fr30,fr97,fr23,fr155,fr816,fr834],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr300,fr169,fr30,fr97,fr23,fr11,fr917,fr302,fr303],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr979,fr152,fr153,fr30,fr154,fr97,fr23,fr155,fr980],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr981,fr152,fr153,fr30,fr154,fr97,fr23,fr155,fr980],[1,-1,2,6,5,2,14,1,2]⟩]
private theorem frk8000:FQ.allOk 8 frc8000=true:=by decide +kernel
@[reducible] private noncomputable def frc9000:List FQ.C:=[⟨[fr167,fr168,fr169,fr30,fr97,fr23,fr170,fr171,fr172,fr173],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr177,fr168,fr169,fr30,fr97,fr23,fr12,fr171,fr178,fr173],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr177,fr168,fr169,fr179,fr97,fr23,fr12,fr171,fr180,fr181],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr167,fr168,fr169,fr179,fr97,fr23,fr170,fr171,fr320,fr321],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr177,fr168,fr169,fr179,fr97,fr23,fr170,fr171,fr332,fr55],[-1,-4,8,24,8,56,4,8,20,24]⟩,⟨[fr840,fr168,fr169,fr30,fr97,fr23,fr170,fr841,fr842,fr173],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr483,fr868,fr484,fr485,fr97,fr893,fr869,fr894,fr856,fr895],[4,4,1,3,3,2,1,1,4,1]⟩]
private theorem frk9000:FQ.allOk 9 frc9000=true:=by decide +kernel
@[reducible] private noncomputable def frc11000:List FQ.C:=[⟨[fr196,fr197,fr198,fr5,fr199,fr24,fr200,fr201,fr202,fr203,fr204],[-10,60,120,48,2,105,100,1,4,1,55]⟩,⟨[fr208,fr209,fr210,fr211,fr212,fr97,fr24,fr213,fr214,fr215,fr216,fr217],[-139,316,584,92,292,292,16,80,8,32,236,8]⟩,⟨[fr232,fr233,fr234,fr52,fr235,fr97,fr236,fr237,fr238,fr239],[-10,25,50,42,15,42,1,5,20,2]⟩,⟨[fr433,fr168,fr169,fr30,fr97,fr23,fr12,fr434,fr435,fr173],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr433,fr168,fr169,fr179,fr97,fr23,fr12,fr434,fr436,fr437],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr441,fr327,fr254,fr442,fr328,fr443,fr330],[1,-6,-6,12,2,10,10]⟩,⟨[fr447,fr152,fr153,fr97,fr23,fr155,fr430,fr18,fr448],[1,-6,2,2,8,6,12,6,10]⟩,⟨[fr447,fr152,fr153,fr30,fr97,fr23,fr155,fr430,fr449],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr447,fr454,fr153,fr30,fr97,fr23,fr448],[1,6,2,6,2,14,4]⟩,⟨[fr459,fr338,fr460,fr461,fr462,fr463],[1,-6,-6,12,2,10]⟩,⟨[fr244,fr52,fr97,fr11,fr442,fr465,fr249],[1,3,3,3,4,6,5]⟩,⟨[fr466,fr467,fr468,fr469,fr199,fr470,fr471,fr18,fr472],[6,32,1,3,16,6,6,126,3]⟩,⟨[fr483,fr467,fr484,fr52,fr485,fr97,fr486,fr487],[12,8,4,8,4,12,3,12]⟩,⟨[fr244,fr52,fr97,fr442,fr504,fr505,fr249],[1,3,3,4,3,6,5]⟩,⟨[fr483,fr467,fr484,fr512,fr486,fr18,fr248,fr513],[36,24,12,4,9,28,4,36]⟩,⟨[fr523,fr244,fr52,fr97,fr11,fr524,fr249],[-4,1,3,3,3,6,5]⟩,⟨[fr539,fr168,fr540,fr541,fr169,fr97,fr23,fr542,fr543,fr544],[1,13,26,19,2,2,5,3,9,13]⟩,⟨[fr548,fr152,fr549,fr153,fr97,fr23,fr550,fr18,fr536],[-1,-4,-8,8,8,32,4,24,20]⟩,⟨[fr523,fr244,fr52,fr97,fr504,fr551,fr249],[-4,1,3,3,3,6,5]⟩,⟨[fr50,fr545,fr553,fr554,fr52,fr551,fr249,fr256],[-5,-1,-2,-1,1,3,3,1]⟩,⟨[fr244,fr52,fr257,fr97,fr11,fr442,fr678],[1,2,1,3,3,4,6]⟩,⟨[fr696,fr697,fr698,fr699,fr52,fr485,fr97,fr700],[-3,8,12,4,8,4,12,12]⟩,⟨[fr706,fr707,fr708,fr709,fr212,fr97,fr24,fr710,fr711,fr712,fr713,fr714],[-139,316,584,92,292,292,80,80,8,236,8,32]⟩,⟨[fr728,fr697,fr729,fr699,fr485,fr97,fr730,fr731,fr712,fr732],[-1,4,4,1,3,3,2,1,4,1]⟩]
private theorem frk11000:FQ.allOk 11 frc11000=true:=by decide +kernel
@[reducible] private noncomputable def frc11001:List FQ.C:=[⟨[fr244,fr257,fr97,fr442,fr733,fr734,fr735,fr736],[1,3,3,4,3,2,3,8]⟩,⟨[fr738,fr739,fr740,fr741,fr340,fr742],[1,-4,4,8,4,8]⟩,⟨[fr745,fr244,fr52,fr746,fr97,fr11,fr442,fr678],[-1,1,3,1,3,5,6,9]⟩,⟨[fr696,fr467,fr747,fr52,fr748,fr97,fr749,fr750,fr238,fr472],[-10,50,25,42,15,42,1,5,20,2]⟩,⟨[fr696,fr697,fr698,fr699,fr512,fr248,fr712,fr238],[-3,8,12,4,6,6,12,14]⟩,⟨[fr209,fr854,fr211,fr212,fr97,fr24,fr213,fr855,fr214,fr856,fr857,fr858],[316,584,92,292,292,80,80,139,8,236,8,32]⟩,⟨[fr483,fr868,fr484,fr485,fr97,fr869,fr856,fr870],[12,8,4,12,12,3,12,8]⟩,⟨[fr483,fr868,fr484,fr52,fr485,fr97,fr869,fr884],[12,8,4,8,4,12,3,12]⟩,⟨[fr483,fr868,fr484,fr512,fr869,fr18,fr248,fr856],[36,24,12,4,9,28,4,36]⟩]
private theorem frk11001:FQ.allOk 11 frc11001=true:=by decide +kernel
@[reducible] private noncomputable def frc12000:List FQ.C:=[⟨[fr476,fr477,fr478,fr87,fr23,fr11,fr474,fr398,fr479,fr480,fr268,fr481,fr482],[120,60,153,105,105,2,100,10,1,4,153,55,1]⟩,⟨[fr881,fr477,fr478,fr87,fr23,fr11,fr867,fr797,fr479,fr882,fr268,fr481,fr883],[120,60,153,105,105,2,100,10,1,4,153,55,1]⟩]
private theorem frk12000:FQ.allOk 12 frc12000=true:=by decide +kernel
@[reducible] private noncomputable def frc14000:List FQ.C:=[⟨[fr1,fr2,fr4,fr5,fr6,fr7,fr8,fr9,fr24,fr35,fr12,fr13,fr268,fr81,fr269],[247750351,604420260,235813921,211360189,40484075,100,38357282,34910785,136867521,2201937756,141251002,27476527,554996395,124931091,1]⟩,⟨[fr30,fr89,fr22,fr4,fr7,fr35,fr12,fr13,fr78,fr31,fr79,fr80,fr268,fr81,fr269],[519773049,1151308123,115071846,1861295379,300,4049301435,423753006,82429581,1720971247,121452225,104732355,427581534,1664989185,467082806,3]⟩,⟨[fr565,fr366,fr5,fr6,fr155,fr12,fr567,fr606,fr615,fr268,fr185,fr81,fr173,fr67,fr560],[52461058,32625470,744085637,209424966,419989068,28230416,34904144,905521193,42026393,341975618,1695153956,485738397,335730010,485722396,1]⟩,⟨[fr0,fr1,fr2,fr3,fr6,fr7,fr8,fr9,fr23,fr11,fr12,fr13,fr268,fr81,fr773],[-334129617,174433433,755361555,415840131,39453846,100,38859892,29408602,160270104,174449434,132257242,27401399,576219039,16001,1]⟩,⟨[fr29,fr4,fr5,fr6,fr7,fr12,fr13,fr775,fr78,fr31,fr79,fr784,fr268,fr81,fr773],[5382540476,2361094256,4684806744,134338615,400,529028968,109605596,155439568,707369506,23476769,117634408,658602278,2304876156,2314140718,4]⟩]
private theorem frk14000:FQ.allOk 14 frc14000=true:=by decide +kernel
@[reducible] private noncomputable def frc15000:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[-874737282,217184841,1505577916,1123635973,32000,1038060955,67501800,200,106147968,34743730,54300602,217152841,116268316,51785308,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr11,fr12,fr13,fr15,fr16,fr14],[-874737282,217184841,1505577916,1123635973,32000,1038060955,67501800,106147968,34743730,217152841,116268316,51785308,200,54300602,2]⟩,⟨[fr29,fr30,fr2,fr22,fr7,fr23,fr24,fr12,fr74,fr71,fr31,fr75,fr76,fr32,fr14],[1830687924,7466620948,15247704456,636887808,1200,19119564700,1830879924,697609896,208462380,325803612,4643982138,2347860083,103570616,6724666122,12]⟩,⟨[fr29,fr22,fr4,fr5,fr6,fr7,fr12,fr13,fr77,fr78,fr31,fr79,fr80,fr81,fr14],[2846398730,106147968,1340852814,3667274844,82655,200,116268316,51785308,54300602,299563392,67419145,34743730,388684172,1206014524,2]⟩,⟨[fr29,fr22,fr4,fr5,fr6,fr12,fr13,fr15,fr16,fr78,fr31,fr79,fr80,fr81,fr14],[2846398730,106147968,1340852814,3667274844,82655,116268316,51785308,200,54300602,299563392,67419145,34743730,388684172,1206014524,2]⟩,⟨[fr29,fr82,fr22,fr4,fr5,fr7,fr12,fr13,fr78,fr31,fr79,fr83,fr81,fr67,fr14],[1423034055,27150301,53073984,670426407,1833472112,100,58134158,25892654,149864351,33750900,17371865,167191785,602924607,165310,1]⟩,⟨[fr19,fr270,fr1,fr2,fr22,fr7,fr10,fr23,fr24,fr35,fr12,fr13,fr26,fr271,fr268,fr269],[-35525962846,1302887540,44653058073,245531996352,6597452504,17200,10006963665,287223418666,22033355663,532351967030,24295172344,2985147419,6004655020,1740815225,95459379940,172]⟩,⟨[fr19,fr270,fr95,fr30,fr22,fr7,fr23,fr35,fr12,fr13,fr26,fr31,fr32,fr272,fr273,fr269],[-5034698134,1175428188,1109992790,47363642886,76714564,200,48394931602,3874962478,282502004,54953054,69821570,620431793,539463643,11058434400,12233862588,2]⟩,⟨[fr19,fr274,fr2,fr22,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr275,fr268,fr32,fr276,fr269],[-455137776,404598227,2298097868,76714564,200,637982752,1905127727,5135014793,282502004,69821570,620431793,27476527,1109992790,539463643,1083961724,2]⟩,⟨[fr19,fr30,fr2,fr22,fr277,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr268,fr32,fr272,fr269],[-455137776,1083961724,3107294322,76714564,27476527,200,3340337384,141802506,7180654962,282502004,69821570,620431793,1109992790,539463643,274765270,2]⟩,⟨[fr19,fr30,fr2,fr22,fr278,fr279,fr7,fr24,fr35,fr12,fr26,fr31,fr268,fr32,fr272,fr269],[-11378444400,18640314280,33288373410,1917864100,263976734,422936441,5000,25742054970,121384125910,7062550100,1745539250,15510794825,27749819750,13486591075,15327860570,50]⟩,⟨[fr19,fr30,fr274,fr2,fr22,fr280,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr268,fr32,fr269],[-455137776,1083961724,412147905,2282998512,76714564,27476527,200,2241276304,279185141,6356359152,282502004,69821570,620431793,1109992790,539463643,2]⟩,⟨[fr19,fr30,fr2,fr22,fr281,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr268,fr32,fr272,fr269],[-2730826656,6503770344,12049399452,460287384,27476527,1200,10150474584,4147998276,33741910592,1695012024,418929420,3722590758,6659956740,3236781858,1099061080,12]⟩,⟨[fr19,fr30,fr2,fr22,fr282,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr268,fr32,fr272,fr269],[-5461653312,13007540688,26296921064,920574768,27476527,2400,24697193488,8295996552,69681943344,3390024048,837858840,7445181516,13319913480,6473563716,1099061080,24]⟩,⟨[fr19,fr270,fr1,fr2,fr22,fr6,fr7,fr24,fr11,fr35,fr12,fr26,fr283,fr268,fr276,fr269],[-20150653620,289864626,30713894068,42572778478,3298726252,3481630450,8600,92373221286,8070653938,195563964947,12147586172,3002327510,1181490661,47729689970,35154855204,86]⟩,⟨[fr19,fr30,fr2,fr22,fr278,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr268,fr32,fr272,fr269],[-455137776,1083961724,2008233242,76714564,27476527,200,1691745764,691333046,5532063342,282502004,69821570,620431793,1109992790,539463643,274765270,2]⟩,⟨[fr19,fr30,fr2,fr22,fr280,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr283,fr268,fr32,fr269],[-910275552,1618392908,4016466484,153429128,27476527,400,2833960988,1932196632,10926744049,565004008,139643140,1240863586,27476527,2219985580,1078927286,4]⟩,⟨[fr19,fr30,fr274,fr2,fr22,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr284,fr268,fr32,fr269],[-455137776,1083961724,412147905,2282998512,76714564,200,2241276304,279185141,5119915437,282502004,69821570,620431793,27476527,1109992790,539463643,2]⟩,⟨[fr19,fr270,fr2,fr22,fr7,fr24,fr35,fr12,fr26,fr31,fr285,fr268,fr32,fr276,fr185,fr269],[-22348775780,1388925706,8501884998,3298726252,8600,213210123914,131878238479,12147586172,3002327510,26678567099,1181490661,47729689970,23196936649,93130327174,129569575096,86]⟩,⟨[fr19,fr30,fr2,fr22,fr279,fr7,fr24,fr35,fr12,fr26,fr31,fr268,fr32,fr272,fr185,fr269],[-455137776,534431184,909172162,76714564,27476527,200,1240863586,4433002262,282502004,69821570,620431793,1109992790,539463643,824295810,1055906936,2]⟩,⟨[fr19,fr30,fr2,fr22,fr280,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr285,fr268,fr32,fr269],[-5006515536,11099283154,24288687822,843860204,219812216,2200,22181151914,7604663506,65386323717,3107522044,768037270,6824749723,82429581,12209920690,5934100073,22]⟩,⟨[fr19,fr30,fr2,fr22,fr286,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr285,fr268,fr32,fr269],[-5006515536,11099283154,24288687822,843860204,219812216,2200,22181151914,7604663506,65386323717,3107522044,768037270,6824749723,82429581,12209920690,5934100073,22]⟩,⟨[fr19,fr270,fr2,fr22,fr7,fr24,fr35,fr12,fr26,fr31,fr287,fr268,fr32,fr276,fr185,fr269],[-21249714700,839395166,25537331738,3298726252,8600,191778432854,148364154679,12147586172,3002327510,26678567099,1181490661,47729689970,23196936649,81864951104,95498681616,86]⟩,⟨[fr19,fr30,fr2,fr22,fr280,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr287,fr268,fr32,fr269],[-4551377760,10839617240,22829985120,767145640,192335689,2000,22412763040,6913330460,59854260375,2825020040,698215700,6204317930,82429581,11099927900,5394636430,20]⟩]
private theorem frk15000:FQ.allOk 15 frc15000=true:=by decide +kernel
@[reducible] private noncomputable def frc15001:List FQ.C:=[⟨[fr19,fr30,fr2,fr22,fr286,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr287,fr268,fr32,fr269],[-4551377760,10839617240,22829985120,767145640,192335689,2000,22412763040,6913330460,59854260375,2825020040,698215700,6204317930,82429581,11099927900,5394636430,20]⟩,⟨[fr19,fr288,fr1,fr289,fr2,fr22,fr7,fr23,fr24,fr35,fr12,fr13,fr26,fr271,fr268,fr269],[-71051925692,2605775080,59285225151,20013927330,491063992704,13194905008,34400,534418982672,74087602321,1034683043065,48590344688,3364519758,12009310040,3481630450,190918759880,344]⟩,⟨[fr19,fr1,fr30,fr289,fr2,fr22,fr7,fr23,fr24,fr35,fr12,fr26,fr271,fr290,fr268,fr269],[-2990977616,642442203,6712908429,1648591620,20204671692,460287384,1200,29603633175,208372833,37998690925,1695012024,418929420,121452225,69422033,6659956740,12]⟩,⟨[fr19,fr1,fr30,fr89,fr22,fr6,fr7,fr11,fr35,fr12,fr26,fr290,fr268,fr272,fr273,fr269],[-6017941789,4147998276,9800953584,2355144528,460287384,485808900,1200,3205959564,20894734556,1695012024,418929420,109906108,6659956740,13697991072,15346582692,12]⟩,⟨[fr19,fr1,fr30,fr2,fr22,fr279,fr7,fr24,fr35,fr12,fr26,fr31,fr268,fr32,fr272,fr269],[-455137776,527953468,534431184,909172162,76714564,27476527,200,712910118,4960955730,282502004,69821570,92478325,1109992790,11510175,824295810,2]⟩,⟨[fr19,fr1,fr2,fr22,fr5,fr6,fr7,fr24,fr11,fr35,fr12,fr26,fr283,fr268,fr276,fr269],[-455137776,795169060,909172162,76714564,289864626,80968150,200,2094286146,349474534,4541258147,282502004,69821570,27476527,1109992790,824295810,2]⟩,⟨[fr19,fr2,fr22,fr291,fr7,fr23,fr24,fr35,fr12,fr26,fr31,fr285,fr268,fr32,fr276,fr269],[-18205511040,75739985640,3068582560,694462853,8000,1243416460,92389038160,220467491025,11300080160,2792862800,24817271720,404598227,44399711600,21578545720,39312486690,80]⟩,⟨[fr19,fr2,fr22,fr292,fr293,fr7,fr24,fr35,fr12,fr26,fr31,fr268,fr32,fr276,fr185,fr269],[-9102755520,23980735760,1534291280,144932313,404598227,4000,49093165340,94457337760,5650040080,1396431400,12408635860,22199855800,10789272860,13587269940,20212177360,40]⟩,⟨[fr19,fr2,fr22,fr294,fr7,fr24,fr35,fr12,fr26,fr31,fr285,fr268,fr32,fr276,fr185,fr269],[-113784444000,285869939940,19178641000,694462853,50000,660767030860,1113157856200,70625501000,17455392500,155107948250,2702354632,277498197500,134865910750,243966884680,280430731120,500]⟩,⟨[fr19,fr2,fr22,fr295,fr7,fr24,fr35,fr12,fr26,fr31,fr285,fr268,fr32,fr276,fr185,fr269],[-236671643520,623499129760,39891573280,694462853,104000,1367728580800,2334813300780,146901042080,36307216400,322624532360,5954239804,577196250800,280521094360,504117698440,525516611360,1040]⟩,⟨[fr19,fr296,fr190,fr22,fr5,fr6,fr7,fr35,fr12,fr297,fr26,fr290,fr285,fr268,fr55,fr269],[-22440407270,101361106690,170434122200,3835728200,58052950220,4048407500,10000,141687605485,14125100200,237288865680,3491078500,63296306,1278881891,55499639500,62043179300,100]⟩,⟨[fr19,fr2,fr22,fr291,fr7,fr24,fr35,fr12,fr26,fr31,fr287,fr268,fr32,fr276,fr185,fr269],[-13654133280,52759006960,2301436920,419697583,6000,77383743160,156752905945,8475060120,2094647100,18612953790,404598227,33299783700,16183909290,32518851720,5136411060,60]⟩,⟨[fr19,fr2,fr22,fr292,fr7,fr24,fr35,fr12,fr26,fr31,fr287,fr268,fr32,fr276,fr185,fr269],[-13654133280,35971103640,2301436920,419697583,6000,85777694820,131571050965,8475060120,2094647100,18612953790,404598227,33299783700,16183909290,32518851720,30318266040,60]⟩,⟨[fr19,fr2,fr22,fr294,fr7,fr24,fr35,fr12,fr26,fr31,fr287,fr268,fr32,fr276,fr185,fr269],[-86476177440,219423038060,14575767160,419697583,38000,543258733860,829785842920,53675380760,13266098300,117882040670,2702354632,210898630100,102498092170,205952727560,208803588240,380]⟩,⟨[fr19,fr2,fr22,fr295,fr7,fr24,fr35,fr12,fr26,fr31,fr287,fr268,fr32,fr276,fr185,fr269],[-182055110400,479614715200,30685825600,419697583,80000,1143702597600,1757078663420,113000801600,27928628000,248172717200,5954239804,443997116000,215785457200,433584689600,404243547200,800]⟩,⟨[fr19,fr296,fr190,fr22,fr5,fr6,fr7,fr35,fr12,fr297,fr26,fr287,fr268,fr55,fr298,fr269],[-455137776,1923356890,3408682444,76714564,1199036788,80968150,200,2836916925,282502004,4897688448,69821570,27476527,1109992790,1240863586,359641622,2]⟩,⟨[fr70,fr270,fr30,fr2,fr22,fr7,fr23,fr35,fr12,fr13,fr72,fr31,fr299,fr268,fr32,fr269],[-1421236092,620431793,25784218879,7663020632,76714564,200,37701577699,10982986715,282502004,54953054,69821570,620431793,620431793,1109992790,539463643,2]⟩,⟨[fr70,fr1,fr30,fr89,fr22,fr6,fr7,fr11,fr35,fr12,fr72,fr290,fr268,fr272,fr273,fr269],[-6017941789,4147998276,9800953584,2355144528,460287384,485808900,1200,3205959564,20894734556,1695012024,418929420,109906108,6659956740,13697991072,15346582692,12]⟩,⟨[fr70,fr30,fr2,fr22,fr7,fr23,fr24,fr35,fr12,fr72,fr31,fr275,fr268,fr32,fr272,fr269],[-455137776,1083961724,3107294322,76714564,200,3340337384,141802506,5944211247,282502004,69821570,620431793,27476527,1109992790,539463643,274765270,2]⟩,⟨[fr70,fr1,fr30,fr2,fr22,fr7,fr24,fr35,fr12,fr72,fr31,fr283,fr268,fr32,fr272,fr269],[-455137776,527953468,534431184,909172162,76714564,200,712910118,4274042555,282502004,69821570,92478325,27476527,1109992790,11510175,824295810,2]⟩,⟨[fr70,fr30,fr274,fr2,fr22,fr7,fr23,fr24,fr35,fr12,fr72,fr31,fr284,fr268,fr32,fr269],[-455137776,1083961724,412147905,2282998512,76714564,200,2241276304,279185141,5119915437,282502004,69821570,620431793,27476527,1109992790,539463643,2]⟩,⟨[fr70,fr1,fr30,fr2,fr22,fr6,fr7,fr11,fr35,fr12,fr72,fr290,fr285,fr268,fr272,fr269],[-74519772025,119254950435,175509837330,86988991695,13233262290,13967005875,34500,24460932285,693616364525,48731595690,12044220825,798298867,3542252607,191473756275,271405725555,345]⟩,⟨[fr70,fr1,fr30,fr89,fr2,fr22,fr6,fr7,fr11,fr35,fr12,fr72,fr287,fr268,fr272,fr269],[-455137776,691333046,1083961724,222771384,359641622,76714564,80968150,200,364573890,3887891593,282502004,69821570,27476527,1109992790,1923356890,2]⟩,⟨[fr70,fr288,fr1,fr30,fr2,fr22,fr7,fr10,fr23,fr24,fr35,fr12,fr72,fr271,fr268,fr269],[-904429828,69422033,1038443211,1682259879,6179514300,153429128,400,271842408,9300810013,355914329,12888868499,565004008,139643140,40484075,2219985580,4]⟩]
private theorem frk15001:FQ.allOk 15 frc15001=true:=by decide +kernel
@[reducible] private noncomputable def frc15002:List FQ.C:=[⟨[fr30,fr2,fr22,fr7,fr10,fr23,fr24,fr35,fr12,fr74,fr31,fr75,fr290,fr268,fr32,fr269],[5724772602,7673291346,230143692,600,824295810,10845307962,425407518,16046659486,847506012,209464710,1861295379,1090648058,54953054,3329978370,1618390929,6]⟩,⟨[fr288,fr1,fr30,fr2,fr22,fr7,fr10,fr23,fr24,fr35,fr12,fr74,fr75,fr271,fr268,fr269],[69422033,1038443211,1682259879,6179514300,153429128,400,271842408,9300810013,355914329,12888868499,565004008,139643140,904429828,40484075,2219985580,4]⟩,⟨[fr19,fr95,fr87,fr90,fr5,fr8,fr35,fr13,fr15,fr102,fr31,fr92,fr93,fr268,fr173,fr304],[62744611,486234234,1463745508,76714564,1117230142,200,1235798782,54953054,2801457256,69821570,80968150,1727097820,282502004,623758556,1078927286,2]⟩,⟨[fr19,fr95,fr87,fr90,fr5,fr8,fr35,fr13,fr102,fr106,fr31,fr93,fr268,fr114,fr173,fr304],[62744611,486234234,1463745508,76714564,2844327962,200,1235798782,54953054,69821570,1074359436,80968150,282502004,623758556,1727097820,1078927286,2]⟩,⟨[fr87,fr5,fr8,fr9,fr35,fr13,fr15,fr112,fr31,fr113,fr93,fr268,fr114,fr173,fr115,fr304],[7799918968,12836014550,800,306858256,4456960894,219812216,3811203510,829997513,323872600,279286280,1130008016,2981268458,6422157046,4315709144,1458702702,8]⟩,⟨[fr135,fr95,fr87,fr5,fr6,fr8,fr11,fr35,fr12,fr13,fr73,fr122,fr139,fr132,fr268,fr304],[467620194,180372506,731872754,495870460,40484075,100,1106666027,617899391,141251002,27476527,863548910,62744611,38357282,34910785,374623889,1]⟩,⟨[fr164,fr135,fr95,fr87,fr90,fr5,fr6,fr8,fr35,fr12,fr13,fr71,fr174,fr268,fr55,fr304],[62744611,935240388,486234234,1463745508,76714564,2844327962,80968150,200,2962896602,282502004,54953054,69821570,1727097820,623758556,1240863586,2]⟩,⟨[fr164,fr135,fr322,fr95,fr89,fr90,fr5,fr8,fr35,fr12,fr13,fr323,fr187,fr71,fr268,fr304],[62744611,935240388,1727097820,486234234,1463745508,76714564,1380582454,200,2699544290,282502004,54953054,222881922,80968150,69821570,623758556,2]⟩,⟨[fr182,fr135,fr87,fr90,fr5,fr6,fr8,fr35,fr12,fr13,fr16,fr186,fr268,fr55,fr331,fr304],[-90186253,467620194,1704341222,38357282,2880866683,40484075,100,995214067,141251002,27476527,34910785,1349783144,554996395,620431793,729351351,1]⟩,⟨[fr182,fr135,fr95,fr87,fr90,fr97,fr6,fr8,fr23,fr12,fr13,fr16,fr186,fr332,fr55,fr304],[-741128279,935240388,3701725794,7642133670,76714564,2591733004,80968150,200,19040354402,282502004,54953054,69821570,4942589380,9646474680,1240863586,2]⟩,⟨[fr182,fr135,fr333,fr334,fr95,fr87,fr90,fr5,fr6,fr8,fr12,fr13,fr16,fr268,fr55,fr304],[989038132,1870480776,4689994422,2836296249,354569077,5399088580,153429128,9396052270,161936300,400,565004008,109906108,139643140,1865416503,2481727172,4]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr23,fr11,fr12,fr13,fr268,fr363],[-308889306,172859889,720577863,457727389,15999,40816631,100,894040,52558944,25639517,80835399,172843890,124931685,27501945,547816096,1]⟩,⟨[fr29,fr89,fr366,fr4,fr5,fr7,fr12,fr13,fr367,fr78,fr31,fr384,fr385,fr268,fr81,fr363],[16213981692,46637072,10728480,7567239324,14139663024,1200,1499180220,330023340,630707328,2105931248,489799572,307674204,2203804893,6573793152,6541003108,12]⟩,⟨[fr557,fr1,fr558,fr559,fr3,fr5,fr6,fr7,fr8,fr9,fr11,fr155,fr12,fr13,fr268,fr560],[-971444792,723693163,16001,971428791,1087365224,400822051,418849932,104922116,65250940,69808288,723709164,839978136,56460832,84052786,683935235,2]⟩,⟨[fr557,fr1,fr558,fr559,fr3,fr5,fr7,fr8,fr11,fr155,fr12,fr13,fr561,fr562,fr268,fr560],[-971444792,723693163,16001,971428791,1087365224,400822051,104922116,65250940,723709164,839978136,56460832,84052786,418849932,69808288,683935235,2]⟩,⟨[fr605,fr558,fr565,fr366,fr5,fr6,fr155,fr12,fr567,fr606,fr578,fr268,fr185,fr67,fr580,fr560],[-161912799,647651196,209844232,130501880,3623993744,837699864,1679956272,112921664,139616576,4269735968,1811042386,720251276,4190011040,1295238388,1642936814,4]⟩,⟨[fr605,fr190,fr376,fr565,fr366,fr5,fr6,fr10,fr155,fr12,fr13,fr607,fr567,fr268,fr55,fr560],[905521193,6780615824,5564974356,209844232,130501880,4919296136,837699864,6404603952,1679956272,112921664,168105572,2782519180,139616576,1367902472,3622084772,4]⟩,⟨[fr605,fr29,fr565,fr366,fr5,fr6,fr155,fr12,fr567,fr606,fr578,fr268,fr608,fr609,fr580,fr560],[723693163,6780551820,419688464,261003760,16619144092,1675399728,3359912544,225843328,279233152,4349396892,3622084772,2735804944,3885907176,6780679828,3285873628,8]⟩,⟨[fr605,fr558,fr565,fr366,fr5,fr6,fr155,fr12,fr610,fr567,fr606,fr268,fr185,fr55,fr67,fr560],[-161912799,647651196,209844232,130501880,3623993744,837699864,1679956272,112921664,168105572,139616576,4269735968,720251276,4190011040,3622084772,1295238388,4]⟩,⟨[fr605,fr29,fr89,fr565,fr616,fr5,fr155,fr12,fr561,fr566,fr562,fr578,fr268,fr81,fr173,fr560],[905521193,5564974356,1215641468,209844232,3622084772,4919232132,1679956272,112921664,837699864,130501880,139616576,168105572,1367902472,1942953588,127278572,4]⟩,⟨[fr29,fr617,fr89,fr565,fr616,fr5,fr6,fr155,fr12,fr566,fr578,fr618,fr268,fr81,fr173,fr560],[5564974356,139616576,1215641468,209844232,3622084772,4919232132,837699864,1679956272,112921664,130501880,168105572,905521193,1367902472,1942953588,127278572,4]⟩,⟨[fr774,fr270,fr30,fr2,fr7,fr23,fr35,fr12,fr13,fr775,fr776,fr31,fr299,fr268,fr32,fr773],[-1347619937,590273564,24550082990,7413490752,200,35978424750,5312494078,264514484,54802798,77719784,58817204,590273564,590273564,1152438078,511365872,2]⟩,⟨[fr774,fr1,fr29,fr89,fr5,fr6,fr7,fr11,fr12,fr775,fr776,fr290,fr268,fr272,fr273,fr773],[-3004354711,1897557444,5902239280,498565064,834493942,236723076,600,752038568,793543452,233159352,176451612,54802798,3457314234,6998391246,7820433216,6]⟩,⟨[fr774,fr29,fr274,fr2,fr7,fr23,fr24,fr12,fr775,fr776,fr31,fr275,fr268,fr32,fr276,fr773],[-1764347196,533261334,1467782285,9683791638,800,4114173714,6933423447,1058057936,310879136,235268816,2361094256,109605596,4609752312,2045463488,4031620530,8]⟩]
private theorem frk15002:FQ.allOk 15 frc15002=true:=by decide +kernel
@[reducible] private noncomputable def frc15003:List FQ.C:=[⟨[fr774,fr29,fr2,fr277,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr773],[-441086799,1141220466,3154839052,27401399,200,3504230846,84491168,2974859230,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,2]⟩,⟨[fr774,fr30,fr2,fr278,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr773],[-441086799,1141220466,2058783092,27401399,200,1860146906,632519148,189554824,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,2]⟩,⟨[fr774,fr30,fr274,fr2,fr280,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr31,fr268,fr32,fr773],[-441086799,1141220466,411020985,2332797082,27401399,200,2408174886,221498163,1011596794,264514484,77719784,58817204,590273564,1152438078,511365872,2]⟩,⟨[fr774,fr30,fr2,fr281,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr773],[-2646520794,6847322796,12352698552,27401399,1200,11160881436,3795114888,1685356924,1587086904,466318704,352903224,3541641384,6914628468,3068195232,1096055960,12]⟩,⟨[fr774,fr30,fr2,fr282,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr773],[-5293041588,13694645592,26897509024,27401399,2400,26705986712,7590229776,5562825768,3174173808,932637408,705806448,7083282768,13829256936,6136390464,1096055960,24]⟩,⟨[fr774,fr1,fr5,fr6,fr7,fr23,fr24,fr11,fr12,fr775,fr776,fr283,fr268,fr276,fr28,fr773],[-441086799,2554263243,228849484,78907692,200,1709886742,270367825,3927979358,264514484,77719784,58817204,27401399,1152438078,822041970,962727132,2]⟩,⟨[fr774,fr1,fr30,fr2,fr279,fr6,fr7,fr23,fr11,fr35,fr12,fr775,fr776,fr268,fr272,fr773],[-441086799,1180547128,593192486,962727132,27401399,78907692,200,1481101262,1180547128,274045992,264514484,77719784,58817204,1152438078,822041970,2]⟩,⟨[fr774,fr1,fr30,fr2,fr280,fr6,fr7,fr23,fr11,fr35,fr12,fr775,fr776,fr283,fr268,fr773],[-882173598,1813066276,1734412952,4117566184,27401399,157815384,400,6798398384,1265038296,2055168929,529028968,155439568,117634408,27401399,2304876156,4]⟩,⟨[fr774,fr1,fr30,fr2,fr281,fr6,fr7,fr23,fr11,fr35,fr12,fr775,fr776,fr268,fr272,fr773],[-2646520794,3795114888,6847322796,12352698552,27401399,473446152,1200,18751111212,506947008,5480471812,1587086904,466318704,352903224,6914628468,1096055960,12]⟩,⟨[fr774,fr29,fr30,fr274,fr2,fr7,fr23,fr24,fr12,fr775,fr776,fr31,fr284,fr268,fr32,fr773],[-441086799,221466161,919754305,411020985,2332797082,200,2408174886,221498163,264514484,77719784,58817204,590273564,27401399,1152438078,511365872,2]⟩,⟨[fr774,fr2,fr291,fr7,fr24,fr35,fr12,fr775,fr776,fr31,fr285,fr268,fr32,fr276,fr185,fr773],[-8821735980,37080586760,331226361,4000,47338642000,900508145,5290289680,1554395680,1176344080,11805471280,216801619,23048761560,10227317440,20656393130,436148580,40]⟩,⟨[fr774,fr30,fr2,fr277,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr773],[-441086799,1141220466,3154839052,27401399,200,3504230846,84491168,1833638764,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,2]⟩,⟨[fr774,fr30,fr2,fr279,fr7,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr185,fr40,fr773],[-441086799,593192486,962727132,27401399,200,274045992,264514484,77719784,58817204,590273564,1152438078,511365872,822041970,879992994,906501136,2]⟩,⟨[fr774,fr30,fr2,fr280,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr31,fr285,fr268,fr32,fr773],[-4851954789,11731383156,24838725932,219211192,2200,24023797836,6957710628,6606333899,2909659324,854917624,646989244,6493009204,82204197,12676818858,5625024592,22]⟩,⟨[fr774,fr2,fr292,fr293,fr7,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr276,fr185,fr40,fr773],[-4410867990,11915766160,57212371,216801619,2000,18037051900,2645144840,777197840,588172040,5902735640,11524380780,5113658720,7076172280,10154865120,6776516520,20]⟩,⟨[fr774,fr29,fr2,fr278,fr279,fr7,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr185,fr773],[-2646520794,4185772216,7029597392,31330865,133077529,1200,6456665468,1587086904,466318704,352903224,3541641384,6914628468,3068195232,4305634520,2146871464,12]⟩,⟨[fr774,fr29,fr2,fr280,fr7,fr24,fr12,fr775,fr776,fr31,fr285,fr268,fr32,fr185,fr28,fr773],[-4851954789,11731383156,6501008877,219211192,2200,6957710628,2909659324,854917624,646989244,6493009204,82204197,12676818858,5625024592,12651636274,18337717055,22]⟩,⟨[fr774,fr29,fr2,fr281,fr7,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr185,fr28,fr773],[-2646520794,6847322796,3820018832,27401399,1200,3795114888,1587086904,466318704,352903224,3541641384,6914628468,3068195232,1096055960,5904478004,8532679720,12]⟩,⟨[fr774,fr29,fr2,fr282,fr7,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr185,fr28,fr773],[-5293041588,13694645592,7640037664,27401399,2400,7590229776,3174173808,932637408,705806448,7083282768,13829256936,6136390464,1096055960,11808956008,19257471360,24]⟩,⟨[fr774,fr29,fr2,fr286,fr7,fr24,fr12,fr775,fr776,fr31,fr285,fr268,fr32,fr185,fr28,fr773],[-4851954789,11731383156,6501008877,219211192,2200,6957710628,2909659324,854917624,646989244,6493009204,82204197,12676818858,5625024592,12651636274,18337717055,22]⟩,⟨[fr774,fr2,fr294,fr7,fr24,fr12,fr775,fr776,fr31,fr285,fr268,fr32,fr276,fr185,fr40,fr773],[-55135849875,142322549780,331226361,25000,214961801595,33064310500,9714973000,7352150500,73784195500,1437816709,144054759750,63920734000,128274391160,140184868440,120651874225,250]⟩,⟨[fr774,fr29,fr2,fr278,fr7,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr185,fr28,fr773],[-441086799,1141220466,728007802,27401399,200,632519148,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,801403674,1330775290,2]⟩,⟨[fr774,fr2,fr295,fr7,fr24,fr12,fr775,fr776,fr31,fr285,fr268,fr32,fr276,fr185,fr40,fr773],[-114682567740,309809920160,331226361,52000,453215112360,68773765840,20207143840,15292473040,153471126640,3149647408,299633900280,132955126720,265220847080,264026493120,241681560280,520]⟩,⟨[fr774,fr291,fr5,fr7,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr185,fr40,fr777,fr773],[-441086799,27401399,2013618586,200,1918129932,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,3946667724,1321200288,3154839052,2]⟩]
private theorem frk15003:FQ.allOk 15 frc15003=true:=by decide +kernel
@[reducible] private noncomputable def frc15004:List FQ.C:=[⟨[fr774,fr3,fr292,fr7,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr185,fr40,fr777,fr773],[-441086799,917562626,27401399,200,822073972,264514484,77719784,58817204,131492251,1152438078,52584559,274013990,3398639744,951665642,2058783092,2]⟩,⟨[fr774,fr3,fr286,fr6,fr7,fr10,fr24,fr11,fr12,fr775,fr776,fr268,fr185,fr40,fr777,fr773],[-441086799,1191576616,27401399,78907692,200,822041970,822073972,11029488,264514484,77719784,58817204,1152438078,3398639744,129623672,3154839052,2]⟩,⟨[fr774,fr3,fr294,fr7,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr185,fr40,fr777,fr773],[-2646520794,5505375756,27401399,1200,5480471812,1587086904,466318704,352903224,788953506,6914628468,315507354,1096055960,20391838464,5161965872,12352698552,12]⟩,⟨[fr774,fr3,fr295,fr6,fr7,fr24,fr12,fr775,fr776,fr31,fr268,fr272,fr185,fr40,fr777,fr773],[-5293041588,13202863432,27401399,465041252,2400,13153055544,3174173808,932637408,705806448,481851052,13829256936,1096055960,40783676928,8131819824,26897509024,24]⟩,⟨[fr774,fr296,fr190,fr376,fr5,fr6,fr7,fr12,fr297,fr775,fr776,fr290,fr285,fr268,fr55,fr773],[-32748187855,155408698110,254897980800,191736404260,87368313780,5918076900,15000,19838586300,358256332320,5828983800,4411290300,66664414,1955108304,86432855850,88541034600,150]⟩,⟨[fr774,fr1,fr2,fr291,fr7,fr24,fr12,fr775,fr776,fr31,fr287,fr268,fr32,fr276,fr40,fr773],[-6616301985,1789567860,25642423880,194219366,3000,35908360585,3967717260,1165796760,882258060,7064535600,216801619,17286571170,5880920220,17118306990,2142085435,30]⟩,⟨[fr774,fr29,fr2,fr278,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr773],[-441086799,1141220466,2058783092,27401399,200,1860146906,632519148,1330775290,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,2]⟩,⟨[fr774,fr29,fr2,fr280,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr31,fr287,fr268,fr32,fr773],[-4410867990,11412204660,23327970820,191809793,2000,24081748860,6325191480,17828983735,2645144840,777197840,588172040,5902735640,82204197,11524380780,5113658720,20]⟩,⟨[fr774,fr29,fr2,fr281,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr773],[-2646520794,6847322796,12352698552,27401399,1200,11160881436,3795114888,8532679720,1587086904,466318704,352903224,3541641384,6914628468,3068195232,1096055960,12]⟩,⟨[fr774,fr29,fr2,fr282,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr773],[-5293041588,13694645592,26897509024,27401399,2400,26705986712,7590229776,19257471360,3174173808,932637408,705806448,7083282768,13829256936,6136390464,1096055960,24]⟩,⟨[fr774,fr1,fr2,fr292,fr7,fr24,fr12,fr775,fr776,fr31,fr287,fr268,fr32,fr276,fr40,fr773],[-6616301985,7616148840,17873649240,194219366,3000,28139585945,3967717260,1165796760,882258060,1237954620,216801619,17286571170,54339240,17118306990,7968666415,30]⟩,⟨[fr774,fr30,fr2,fr278,fr7,fr23,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr28,fr773],[-441086799,1141220466,1869228268,27401399,200,1481037258,632519148,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,189554824,2]⟩,⟨[fr774,fr30,fr2,fr280,fr7,fr23,fr24,fr12,fr775,fr776,fr31,fr287,fr268,fr32,fr28,fr773],[-4410867990,11412204660,16911191745,191809793,2000,11248190710,6325191480,2645144840,777197840,588172040,5902735640,82204197,11524380780,5113658720,6416779075,20]⟩,⟨[fr774,fr30,fr2,fr281,fr7,fr23,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr28,fr773],[-2646520794,6847322796,10667341628,27401399,1200,7790167588,3795114888,1587086904,466318704,352903224,3541641384,6914628468,3068195232,1096055960,1685356924,12]⟩,⟨[fr774,fr30,fr2,fr282,fr7,fr23,fr24,fr12,fr775,fr776,fr31,fr268,fr32,fr272,fr28,fr773],[-5293041588,13694645592,21334683256,27401399,2400,15580335176,7590229776,3174173808,932637408,705806448,7083282768,13829256936,6136390464,1096055960,5562825768,24]⟩,⟨[fr774,fr30,fr2,fr286,fr7,fr23,fr24,fr12,fr775,fr776,fr31,fr287,fr268,fr32,fr28,fr773],[-4410867990,11412204660,16911191745,191809793,2000,11248190710,6325191480,2645144840,777197840,588172040,5902735640,82204197,11524380780,5113658720,6416779075,20]⟩,⟨[fr774,fr1,fr2,fr294,fr6,fr7,fr24,fr12,fr775,fr776,fr31,fr287,fr268,fr276,fr40,fr773],[-41903245905,52119996640,109315391200,194219366,3540238800,19000,176598882935,25128875980,7383379480,5587634380,3955991940,1437816709,109481617410,108415944270,48202328025,190]⟩,⟨[fr774,fr1,fr2,fr295,fr7,fr24,fr12,fr775,fr776,fr31,fr287,fr268,fr32,fr276,fr40,fr773],[-44108679900,50774325600,119157661600,97109683,20000,188244637520,26451448400,7771978400,5881720400,8253030800,1574823704,115243807800,362261600,114122046600,52477044880,200]⟩,⟨[fr774,fr288,fr1,fr30,fr289,fr2,fr7,fr23,fr24,fr35,fr12,fr775,fr776,fr271,fr268,fr773],[-434493789,35075875,291073214,913305439,133710490,3115280992,200,4461084597,354631954,848794458,264514484,77719784,58817204,19726923,1152438078,2]⟩,⟨[fr778,fr1,fr29,fr30,fr89,fr7,fr12,fr775,fr779,fr31,fr76,fr268,fr32,fr272,fr273,fr773],[-3004354711,253473504,7820337210,1467223574,401411440,600,793543452,233159352,176451612,1645458256,54802798,3457314234,2724002332,7820433216,7820433216,6]⟩,⟨[fr778,fr30,fr2,fr7,fr23,fr24,fr35,fr12,fr775,fr779,fr31,fr275,fr268,fr32,fr272,fr773],[-441086799,1141220466,3154839052,200,3504230846,84491168,600575809,264514484,77719784,58817204,590273564,27401399,1152438078,511365872,274013990,2]⟩,⟨[fr778,fr1,fr29,fr30,fr2,fr6,fr7,fr23,fr11,fr12,fr775,fr779,fr283,fr268,fr272,fr773],[-441086799,1180547128,410988983,182203503,962727132,78907692,200,1481101262,1180547128,264514484,77719784,58817204,27401399,1152438078,822041970,2]⟩,⟨[fr778,fr29,fr30,fr274,fr2,fr7,fr23,fr24,fr12,fr775,fr779,fr31,fr284,fr268,fr32,fr773],[-441086799,221466161,919754305,411020985,2332797082,200,2408174886,221498163,264514484,77719784,58817204,590273564,27401399,1152438078,511365872,2]⟩,⟨[fr778,fr1,fr29,fr89,fr5,fr6,fr7,fr11,fr12,fr775,fr779,fr76,fr285,fr268,fr272,fr773],[-32748187855,45439003680,146630722650,17389250790,73457178442,4318130964,15000,18926250582,19838586300,5828983800,4411290300,66664414,1955108304,86432855850,156408664320,150]⟩]
private theorem frk15004:FQ.allOk 15 frc15004=true:=by decide +kernel
@[reducible] private noncomputable def frc15005:List FQ.C:=[⟨[fr778,fr1,fr29,fr2,fr5,fr6,fr7,fr11,fr12,fr775,fr779,fr287,fr268,fr272,fr67,fr773],[-441086799,632519148,1304203144,414699152,162982678,78907692,200,84491168,264514484,77719784,58817204,27401399,1152438078,1918097930,202841799,2]⟩,⟨[fr778,fr288,fr1,fr30,fr289,fr2,fr7,fr23,fr24,fr35,fr12,fr775,fr779,fr271,fr268,fr773],[-434493789,35075875,291073214,913305439,133710490,3115280992,200,4461084597,354631954,848794458,264514484,77719784,58817204,19726923,1152438078,2]⟩,⟨[fr288,fr1,fr29,fr781,fr2,fr7,fr23,fr24,fr12,fr782,fr775,fr783,fr299,fr268,fr28,fr773],[151257112,1705064282,4798091950,13151282,1353640960,600,719583202,1402550058,793543452,176451612,233159352,935245471,217013522,3457314234,5348759596,6]⟩,⟨[fr1,fr29,fr289,fr2,fr7,fr23,fr35,fr12,fr782,fr775,fr31,fr783,fr290,fr299,fr268,fr773],[443718132,5889787308,726919656,7630188588,600,12568601172,6163897304,793543452,176451612,233159352,236723076,1049246407,54802798,95122314,3457314234,6]⟩,⟨[fr785,fr95,fr30,fr89,fr5,fr6,fr8,fr13,fr786,fr787,fr92,fr788,fr268,fr81,fr67,fr789],[29408602,68328714,1386122866,39882150,1211689433,39453846,100,27401399,1068210706,38859892,658602278,132257242,507890325,550391414,188457815,1]⟩,⟨[fr774,fr790,fr95,fr87,fr89,fr5,fr8,fr9,fr13,fr791,fr31,fr788,fr268,fr114,fr173,fr789],[254159129,3558433396,1510755112,2427686506,1725212278,6433482404,600,233159352,164408394,176451612,236723076,793543452,1946559122,1493963100,1342982954,6]⟩,⟨[fr774,fr95,fr87,fr89,fr5,fr6,fr8,fr13,fr791,fr787,fr792,fr788,fr268,fr114,fr67,fr789],[254159129,1510755112,611257400,3541641384,4617053298,236723076,600,164408394,176451612,233159352,3558433396,793543452,1946559122,5052396496,1742004290,6]⟩,⟨[fr790,fr87,fr89,fr5,fr8,fr13,fr786,fr787,fr793,fr31,fr794,fr788,fr268,fr114,fr115,fr789],[432189870,432576444,511365872,1037260964,100,27401399,97934233,38859892,77340016,39453846,29408602,132257242,387374650,346928083,188844389,1]⟩,⟨[fr809,fr95,fr3,fr5,fr6,fr8,fr11,fr12,fr13,fr136,fr73,fr810,fr122,fr806,fr268,fr789],[1143753276,501218427,565373445,260765268,118361538,300,639752967,396771726,82204197,1038224696,922600107,116579676,254159129,88225806,1227438690,3]⟩,⟨[fr819,fr809,fr824,fr95,fr5,fr6,fr8,fr12,fr13,fr787,fr820,fr825,fr268,fr185,fr55,fr789],[254159129,2287506552,3921649606,1510755112,4005795898,236723076,600,793543452,164408394,233159352,176451612,1130746890,1946559122,4152898784,3541641384,6]⟩,⟨[fr0,fr1,fr95,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr268,fr912],[-374466787,353833544,8000,485082336,538099757,188349490,83603485,100,54277718,22125057,13827944,353841544,237842541,27971726,415044321,1]⟩,⟨[fr29,fr95,fr913,fr4,fr7,fr12,fr13,fr915,fr920,fr31,fr921,fr268,fr32,fr185,fr67,fr912],[330968108,323404224,108555436,2107254826,200,475685082,55943452,44250114,27655888,891925301,197059657,506700418,724718331,1731142516,2423063166,2]⟩,⟨[fr913,fr4,fr5,fr7,fr12,fr13,fr915,fr920,fr922,fr923,fr31,fr268,fr32,fr185,fr298,fr912],[217110872,64000,4846126332,400,951370164,111886904,88500228,55311776,982896323,5508062548,1783850602,1660209284,1449436662,6711455040,1940425344,4]⟩,⟨[fr29,fr418,fr95,fr913,fr97,fr7,fr23,fr12,fr13,fr915,fr920,fr31,fr926,fr32,fr67,fr912],[877895103,3160882239,1377031637,108555436,546926995,200,3030294131,475685082,55943452,44250114,27655888,891925301,197059657,724718331,1876136171,2]⟩,⟨[fr29,fr95,fr913,fr4,fr7,fr12,fr13,fr915,fr920,fr529,fr921,fr268,fr185,fr55,fr67,fr912],[330968108,323404224,108555436,2107254826,200,475685082,55943452,44250114,27655888,167206970,197059657,506700418,1731142516,1449436662,2423063166,2]⟩,⟨[fr95,fr913,fr5,fr7,fr12,fr13,fr915,fr920,fr922,fr923,fr529,fr268,fr185,fr55,fr67,fr912],[646808448,217110872,3552573436,400,951370164,111886904,88500228,55311776,659508099,4214509652,334413940,1013400836,4124221248,2898873324,1293552896,4]⟩,⟨[fr929,fr913,fr5,fr7,fr155,fr12,fr13,fr323,fr915,fr920,fr923,fr268,fr185,fr81,fr67,fr912],[83603485,54277718,228635260,100,497805987,237842541,27971726,90987022,22125057,13827944,394119314,415052321,1677863760,982912323,982896323,1]⟩,⟨[fr913,fr4,fr5,fr7,fr12,fr13,fr915,fr920,fr923,fr936,fr268,fr185,fr81,fr173,fr67,fr912],[54277718,497805987,228635260,100,237842541,27971726,22125057,13827944,394119314,83603485,415052321,1677863760,485106336,239611995,982896323,1]⟩,⟨[fr190,fr376,fr913,fr5,fr6,fr7,fr155,fr12,fr13,fr937,fr915,fr920,fr926,fr268,fr55,fr912],[3355727520,2754031274,108555436,2423095166,167206970,200,3160882239,475685082,55943452,1377031637,44250114,27655888,197059657,830104642,1783850602,2]⟩,⟨[fr190,fr376,fr913,fr5,fr6,fr7,fr12,fr13,fr915,fr920,fr78,fr926,fr268,fr938,fr55,fr912],[-368548426,2754031274,108555436,1452882494,167206970,200,475685082,55943452,44250114,27655888,970212672,197059657,830104642,1783850602,1783850602,2]⟩]
private theorem frk15005:FQ.allOk 15 frc15005=true:=by decide +kernel
@[reducible] private noncomputable def frc16000:List FQ.C:=[⟨[fr19,fr20,fr1,fr21,fr2,fr22,fr7,fr23,fr24,fr12,fr13,fr25,fr26,fr27,fr28,fr14],[-41157320675,3918447056,33637891668,11174890556,199977508556,9128725248,17200,182090496800,36975888112,9999075176,3002247788,4669851772,2987960780,1451288700,63600878892,172]⟩,⟨[fr19,fr20,fr29,fr30,fr22,fr7,fr23,fr12,fr13,fr25,fr26,fr31,fr32,fr33,fr34,fr14],[-7894437669,1340852814,4351944646,47640415686,212295936,400,45101309304,232536632,103570616,108601204,69487460,1340852814,1205849214,17760536786,19101389600,4]⟩,⟨[fr19,fr20,fr2,fr22,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr36,fr32,fr33,fr14],[-20654907821,297457840,132053254632,4458214656,8400,97644608316,12221243788,18239423152,4883269272,2280625284,1459236660,28157909094,1087491468,25322833494,10577456840,84]⟩,⟨[fr19,fr20,fr1,fr29,fr2,fr22,fr6,fr7,fr23,fr11,fr12,fr25,fr26,fr37,fr33,fr14],[-55442274133,2407337460,137315723364,14685215800,133586882136,11251684608,7155190800,21200,191264722316,132501048444,12324441496,5755863812,3682835380,2744621324,79931302260,212]⟩,⟨[fr19,fr20,fr38,fr2,fr22,fr7,fr23,fr24,fr12,fr25,fr26,fr31,fr39,fr32,fr40,fr14],[-20654907821,297457840,16461100940,99131052752,4458214656,8400,53550033916,2827193480,4883269272,2280625284,1459236660,28157909094,1087491468,25322833494,14682778728,84]⟩,⟨[fr19,fr20,fr2,fr22,fr43,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr32,fr33,fr14],[-20654907821,297457840,132053254632,4458214656,1087491468,8400,97644608316,12221243788,67176539212,4883269272,2280625284,1459236660,28157909094,25322833494,10577456840,84]⟩,⟨[fr19,fr20,fr2,fr22,fr44,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr32,fr33,fr14],[-20654907821,297457840,88553595912,4458214656,1087491468,8400,32395120236,33971073148,1927051132,4883269272,2280625284,1459236660,28157909094,25322833494,10577456840,84]⟩,⟨[fr19,fr20,fr2,fr22,fr45,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr46,fr32,fr14],[-456559852821,8097631720,2127563193352,97868426496,17288586612,184400,1078351862796,742610491308,408632728492,107199387352,50065155044,32033719060,618133147254,6584440376,555896487654,1844]⟩,⟨[fr19,fr20,fr2,fr22,fr47,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr32,fr33,fr14],[-20654907821,297457840,88553595912,4458214656,181248578,8400,32395120236,33971073148,5552022692,4883269272,2280625284,1459236660,28157909094,25322833494,6952485280,84]⟩,⟨[fr19,fr20,fr2,fr22,fr48,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr32,fr33,fr14],[-20654907821,297457840,95803539032,4458214656,90624289,8400,46895006476,33971073148,12801965812,4883269272,2280625284,1459236660,28157909094,25322833494,3327513720,84]⟩,⟨[fr19,fr20,fr29,fr30,fr38,fr2,fr22,fr7,fr12,fr25,fr26,fr31,fr46,fr32,fr56,fr14],[-119892913023,22214566532,319277136772,49547695688,85604824908,87784099376,16771378944,31600,18370393928,8579495116,5489509340,105927372306,4091039332,95262087906,476278229844,316]⟩,⟨[fr19,fr20,fr2,fr22,fr45,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr57,fr32,fr14],[-103274539105,1487289200,495655263760,22291073280,3791347246,42000,267750169580,169855365740,97196732430,24416346360,11403126420,7296183300,140789545470,1646110094,126614167470,420]⟩,⟨[fr19,fr20,fr29,fr30,fr38,fr2,fr22,fr7,fr12,fr25,fr26,fr31,fr57,fr32,fr56,fr14],[-113678676063,19107448052,290277364292,14333686248,91819061868,119890990336,16771378944,31600,18370393928,8579495116,5489509340,105927372306,4091039332,95262087906,450903428924,316]⟩,⟨[fr19,fr1,fr21,fr2,fr22,fr5,fr7,fr58,fr23,fr35,fr12,fr25,fr26,fr27,fr59,fr14],[-4419272403,1830879924,983970580,27676178376,636887808,9241831392,1200,569588660,39324934096,13982225160,697609896,325803612,208462380,310711848,837836592,12]⟩,⟨[fr19,fr62,fr1,fr63,fr2,fr22,fr7,fr23,fr35,fr12,fr25,fr26,fr27,fr64,fr59,fr14],[-21020931119,3080610464,75670867220,38419620218,130655867032,6581174016,12400,199030886636,33581016616,7208635592,3366637324,2154111260,130078632,3731003624,34754823146,124]⟩,⟨[fr19,fr62,fr1,fr2,fr22,fr7,fr58,fr23,fr24,fr35,fr12,fr25,fr26,fr65,fr27,fr14],[-21020931119,3080610464,37251247002,138117874280,6581174016,12400,3731003624,137115660696,30957612970,2623403646,7208635592,3366637324,2154111260,3664797072,130078632,124]⟩,⟨[fr19,fr1,fr2,fr3,fr22,fr7,fr23,fr11,fr12,fr25,fr26,fr27,fr66,fr64,fr28,fr14],[-3022878083,3865073784,11285031896,1072924620,636887808,1200,9627058276,1770482304,697609896,325803612,208462380,101252700,69819716,1553559240,4905662080,12]⟩,⟨[fr19,fr1,fr29,fr22,fr5,fr6,fr7,fr11,fr12,fr25,fr26,fr66,fr33,fr34,fr67,fr14],[-6159786197,4937998404,10797156276,636887808,9474784836,405010800,1200,1830879924,697609896,325803612,208462380,103570616,13694145216,15247704456,825384620,12]⟩,⟨[fr19,fr2,fr22,fr5,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr36,fr32,fr33,fr14],[-955237721,6118274312,212295936,594915680,400,4309791436,610293308,684403392,232536632,108601204,69487460,1340852814,51785308,1205849214,517853080,4]⟩,⟨[fr19,fr2,fr22,fr43,fr5,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr32,fr33,fr14],[-955237721,6118274312,212295936,51785308,594915680,400,4309791436,610293308,3014742252,232536632,108601204,69487460,1340852814,1205849214,517853080,4]⟩,⟨[fr19,fr2,fr22,fr44,fr5,fr7,fr23,fr24,fr12,fr25,fr26,fr31,fr32,fr33,fr68,fr14],[-955237721,4046861992,212295936,51785308,594915680,400,1202672956,1645999468,232536632,108601204,69487460,1340852814,1205849214,517853080,92376228,4]⟩,⟨[fr19,fr2,fr22,fr45,fr7,fr58,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr37,fr32,fr14],[-1910475442,10319261504,424591872,79604527,800,1669153140,6856420952,433014436,3033723379,465073264,217202408,138974920,2681705628,23966089,2411698428,8]⟩,⟨[fr19,fr2,fr22,fr47,fr5,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr32,fr33,fr14],[-2865713163,12140585976,636887808,25892654,1784747040,1200,3608018868,4937998404,240724396,697609896,325803612,208462380,4022558442,3617547642,1035706160,12]⟩,⟨[fr19,fr2,fr22,fr48,fr5,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr32,fr33,fr14],[-2865713163,13176292136,636887808,12946327,1784747040,1200,5679431188,4937998404,1276430556,697609896,325803612,208462380,4022558442,3617547642,517853080,12]⟩]
private theorem frk16000:FQ.allOk 16 frc16000=true:=by decide +kernel
@[reducible] private noncomputable def frc16001:List FQ.C:=[⟨[fr19,fr1,fr2,fr22,fr43,fr5,fr6,fr7,fr23,fr11,fr12,fr25,fr26,fr37,fr56,fr14],[-16239041257,39375270716,46010094344,3609030912,155343124,47917353400,2295061200,6800,50516000164,33161545756,3953122744,1846220468,1181286820,725007112,23303644600,68]⟩,⟨[fr19,fr1,fr2,fr22,fr69,fr5,fr6,fr7,fr23,fr24,fr11,fr12,fr25,fr26,fr56,fr14],[-955237721,2163788548,1975449672,212295936,51785308,3184181080,135003600,400,1387425412,517917080,1645871468,232536632,108601204,69487460,1553559240,4]⟩,⟨[fr19,fr2,fr22,fr45,fr5,fr7,fr58,fr23,fr24,fr12,fr25,fr26,fr31,fr37,fr32,fr14],[-119404715125,523604908840,26536992000,3458421248,121348935160,50000,13310369880,185828439180,239424038780,29067079000,13575150500,8685932500,167606601750,3014742252,150731151750,500]⟩,⟨[fr19,fr1,fr2,fr22,fr47,fr5,fr6,fr7,fr23,fr11,fr35,fr12,fr25,fr26,fr56,fr14],[-2865713163,4937998404,12140585976,636887808,25892654,2820453200,405010800,1200,13484015676,1830879924,5178722800,697609896,325803612,208462380,1035706160,12]⟩,⟨[fr19,fr2,fr22,fr48,fr5,fr7,fr23,fr24,fr35,fr12,fr25,fr26,fr31,fr32,fr56,fr14],[-2865713163,13176292136,636887808,12946327,2302600120,1200,5679431188,4937998404,1276430556,697609896,325803612,208462380,4022558442,3617547642,517853080,12]⟩,⟨[fr19,fr38,fr2,fr22,fr5,fr7,fr58,fr23,fr12,fr25,fr26,fr31,fr39,fr32,fr40,fr14],[-955237721,776715620,4564843072,212295936,594787680,400,128000,2238635116,232536632,108601204,69487460,1340852814,51785308,1205849214,869027848,4]⟩,⟨[fr19,fr2,fr3,fr22,fr44,fr5,fr7,fr23,fr24,fr12,fr25,fr26,fr31,fr32,fr33,fr14],[-955237721,4046861992,92376228,212295936,51785308,502539452,400,1202672956,1553623240,232536632,108601204,69487460,1294664700,1159661100,517853080,4]⟩,⟨[fr19,fr2,fr22,fr45,fr5,fr7,fr23,fr24,fr12,fr25,fr26,fr31,fr46,fr32,fr28,fr14],[-10507614931,41129869240,2335255296,414282464,8097631720,4400,6458177172,18105994148,2557902952,1194613244,764362060,14749380954,155355924,13264341354,7528437312,44]⟩,⟨[fr19,fr2,fr22,fr47,fr5,fr7,fr23,fr24,fr12,fr25,fr26,fr31,fr32,fr33,fr28,fr14],[-2865713163,11899861580,636887808,25892654,1784747040,1200,3126570076,4937998404,697609896,325803612,208462380,4022558442,3617547642,1035706160,240724396,12]⟩,⟨[fr19,fr2,fr22,fr48,fr5,fr7,fr23,fr24,fr12,fr25,fr26,fr31,fr32,fr33,fr28,fr14],[-2865713163,11899861580,636887808,12946327,1784747040,1200,3126570076,4937998404,697609896,325803612,208462380,4022558442,3617547642,517853080,1276430556,12]⟩,⟨[fr19,fr2,fr22,fr45,fr5,fr7,fr23,fr24,fr12,fr25,fr26,fr31,fr57,fr32,fr28,fr14],[-4776188605,19013168590,1061479680,181248578,2974578400,2000,3571082040,8229997340,1162683160,543006020,347437300,6704264070,77677962,6029246070,3810406770,20]⟩,⟨[fr19,fr62,fr1,fr2,fr22,fr6,fr58,fr23,fr24,fr11,fr12,fr13,fr15,fr26,fr16,fr14],[-27454455275,4323457856,59105637876,181361195048,9128725248,5805154800,4323457856,184618471644,38913872704,2897933748,9999075176,130078632,17200,2987960780,4669851772,172]⟩,⟨[fr70,fr20,fr30,fr2,fr22,fr7,fr23,fr35,fr12,fr13,fr71,fr72,fr31,fr64,fr32,fr14],[-3119090269,1340852814,53333213146,16419683972,212295936,400,79281530062,12067739326,232536632,103570616,108601204,69487460,1340852814,1340852814,1205849214,4]⟩,⟨[fr70,fr30,fr2,fr22,fr7,fr58,fr23,fr24,fr12,fr71,fr72,fr31,fr66,fr32,fr40,fr14],[-2347860083,2875930680,15247704456,636887808,1200,1553559240,12698186508,518045080,697609896,325803612,208462380,4022558442,103570616,3617547642,1312834844,12]⟩,⟨[fr70,fr62,fr1,fr2,fr22,fr7,fr58,fr23,fr24,fr35,fr12,fr71,fr72,fr73,fr27,fr14],[-914533073,69819716,255899046,5874046424,212295936,400,238574216,5368839912,555310450,675722226,232536632,108601204,69487460,916199268,33750900,4]⟩,⟨[fr62,fr1,fr2,fr3,fr22,fr7,fr23,fr11,fr12,fr74,fr71,fr75,fr27,fr64,fr28,fr14],[69819716,1288357928,3249666048,916199268,212295936,400,2184996924,1148718496,232536632,69487460,108601204,914533073,33750900,238574216,2147231944,4]⟩,⟨[fr85,fr95,fr87,fr89,fr90,fr96,fr5,fr97,fr6,fr8,fr13,fr15,fr98,fr31,fr92,fr93,fr94],[208462380,3011155832,1151358504,7477171252,636887808,431963147,3065459356,3011155832,121037984,1200,310711848,16431693004,325803612,283972816,11056272716,697609896,12]⟩,⟨[fr19,fr95,fr87,fr89,fr90,fr5,fr97,fr6,fr8,fr13,fr15,fr102,fr98,fr31,fr92,fr93,fr94],[193423993,3011155832,1151358504,7477171252,636887808,3065459356,3011155832,121037984,1200,310711848,16431693004,208462380,325803612,283972816,11056272716,697609896,12]⟩,⟨[fr19,fr105,fr95,fr87,fr89,fr90,fr5,fr97,fr6,fr8,fr13,fr102,fr98,fr106,fr31,fr92,fr94],[193423993,-697609896,3011155832,1151358504,7477171252,636887808,3065459356,3011155832,121037984,1200,310711848,208462380,325803612,16431693004,283972816,11056272716,12]⟩,⟨[fr19,fr107,fr95,fr87,fr89,fr90,fr5,fr97,fr6,fr8,fr13,fr102,fr98,fr108,fr31,fr92,fr94],[193423993,-16199156372,3011155832,1151358504,7477171252,636887808,3065459356,3011155832,121037984,1200,310711848,208462380,325803612,232536632,283972816,11056272716,12]⟩,⟨[fr19,fr95,fr87,fr89,fr90,fr5,fr97,fr6,fr8,fr13,fr102,fr98,fr31,fr109,fr110,fr92,fr94],[193423993,3011155832,1151358504,7477171252,636887808,3065459356,3011155832,121037984,1200,310711848,208462380,325803612,283972816,15734083108,697609896,11056272716,12]⟩,⟨[fr111,fr87,fr89,fr5,fr97,fr8,fr9,fr13,fr15,fr98,fr112,fr31,fr113,fr93,fr114,fr115,fr94],[165810821,734098384,1205849214,2895827312,376394479,200,106147968,51785308,604627734,54300602,134726271,67501800,34743730,116268316,1551436472,376394479,2]⟩,⟨[fr135,fr5,fr6,fr8,fr35,fr12,fr13,fr136,fr73,fr122,fr139,fr137,fr132,fr140,fr81,fr94],[9567693486,17263042908,607516200,1800,1727037756,1046414844,466067772,11783440709,2192517444,1860712052,955331712,488705418,312693570,47570775,7682640438,18]⟩,⟨[fr182,fr135,fr183,fr95,fr90,fr5,fr97,fr6,fr8,fr12,fr13,fr16,fr127,fr184,fr185,fr55,fr94],[193423993,6378462324,12207631220,3011155832,636887808,12970373568,3011155832,405010800,1200,697609896,310711848,208462380,325803612,1151358504,8628529756,8045116884,12]⟩]
private theorem frk16001:FQ.allOk 16 frc16001=true:=by decide +kernel
@[reducible] private noncomputable def frc16002:List FQ.C:=[⟨[fr182,fr135,fr95,fr90,fr5,fr97,fr6,fr8,fr35,fr12,fr13,fr16,fr127,fr186,fr185,fr55,fr94],[193423993,6378462324,3011155832,636887808,12970373568,3011155832,405010800,1200,12207631220,697609896,310711848,208462380,325803612,11056272716,8628529756,8045116884,12]⟩,⟨[fr191,fr135,fr231,fr87,fr8,fr9,fr23,fr12,fr13,fr193,fr117,fr221,fr222,fr223,fr173,fr94],[-12369323221,45852730152,270007200,37331300044,800,424591872,23549197988,465073264,207141232,217202408,138974920,15763516740,10400105484,45978215756,5363411256,8]⟩,⟨[fr62,fr85,fr87,fr21,fr90,fr5,fr6,fr8,fr13,fr15,fr91,fr92,fr93,fr268,fr81,fr67,fr304],[50323081,139643140,6767041807,50323081,153429128,4111410916,161936300,400,59583027,3255392928,1190524447,2280434848,565004008,2219985580,2330757929,1317630146,4]⟩,⟨[fr85,fr305,fr95,fr21,fr90,fr5,fr6,fr8,fr58,fr23,fr35,fr13,fr15,fr101,fr93,fr268,fr304],[209464710,3108776076,2494961394,1240863586,230143692,2069229978,242904450,600,1867912490,994661830,8098632870,164859162,4259337000,77969049,847506012,835016976,6]⟩,⟨[fr19,fr305,fr95,fr87,fr21,fr90,fr97,fr6,fr8,fr58,fr23,fr13,fr15,fr102,fr93,fr306,fr304],[697021584,3617428005,1935160686,610916490,620431793,115071846,270171501,121452225,300,2996996212,3858967361,82429581,6255748434,104732355,423753006,3438399945,3]⟩,⟨[fr19,fr305,fr95,fr87,fr21,fr90,fr5,fr8,fr35,fr13,fr15,fr102,fr307,fr31,fr93,fr268,fr304],[552082571,1618390929,2727517696,2810609285,1618390929,345215538,7944303042,900,14411961995,247288743,299459130,314197065,5074621975,364356675,1271259018,2267449859,9]⟩,⟨[fr62,fr111,fr87,fr21,fr89,fr90,fr5,fr8,fr31,fr75,fr113,fr93,fr268,fr114,fr173,fr116,fr304],[27476527,184156493,1561405165,27476527,115459530,38357282,1886158289,100,40484075,249871662,34910785,141251002,554996395,326369192,341574532,1059069675,1]⟩,⟨[fr62,fr87,fr21,fr89,fr90,fr5,fr8,fr15,fr117,fr31,fr118,fr93,fr268,fr114,fr173,fr116,fr304],[27476527,1377248672,27476527,299616023,38357282,1702001796,100,184156493,34910785,40484075,145139307,141251002,554996395,510525685,157418039,1059069675,1]⟩,⟨[fr62,fr111,fr87,fr21,fr89,fr90,fr97,fr8,fr102,fr31,fr119,fr93,fr268,fr114,fr173,fr116,fr304],[27476527,184156493,1561405165,27476527,115459530,38357282,1886158289,100,34910785,40484075,145139307,141251002,2441154684,326369192,341574532,1059069675,1]⟩,⟨[fr95,fr87,fr5,fr8,fr9,fr35,fr12,fr13,fr15,fr121,fr31,fr122,fr311,fr268,fr312,fr173,fr304],[180372506,731872754,495870460,100,38357282,617899391,141251002,27476527,1259477626,34910785,40484075,62744611,431774455,374623889,431774455,539463643,1]⟩,⟨[fr95,fr87,fr5,fr8,fr35,fr12,fr13,fr15,fr128,fr129,fr31,fr122,fr311,fr268,fr313,fr173,fr304],[180372506,731872754,495870460,100,617899391,141251002,27476527,1259477626,38357282,34910785,40484075,62744611,431774455,374623889,431774455,539463643,1]⟩,⟨[fr95,fr87,fr5,fr8,fr35,fr12,fr13,fr15,fr128,fr31,fr122,fr132,fr311,fr268,fr314,fr173,fr304],[180372506,731872754,495870460,100,617899391,141251002,27476527,1259477626,38357282,40484075,62744611,34910785,431774455,374623889,431774455,539463643,1]⟩,⟨[fr316,fr95,fr87,fr5,fr6,fr8,fr11,fr35,fr13,fr106,fr73,fr122,fr311,fr93,fr317,fr268,fr304],[34910785,180372506,731872754,495870460,40484075,100,534307479,617899391,27476527,245989356,577369636,62744611,143089637,141251002,38357282,374623889,1]⟩,⟨[fr70,fr318,fr95,fr87,fr21,fr159,fr319,fr97,fr6,fr8,fr9,fr23,fr12,fr13,fr15,fr161,fr304],[2540176483,-4942589380,2460862208,11800358664,1240863586,9169066520,3701725794,6534335426,242904450,600,230143692,27465526926,847506012,164859162,7079457596,209464710,6]⟩,⟨[fr164,fr318,fr165,fr95,fr21,fr319,fr90,fr97,fr8,fr23,fr12,fr13,fr15,fr71,fr31,fr166,fr304],[1168844539,-5318962737,14755523408,260469824,1618390929,3700571808,345215538,2666645885,900,2123486459,1271259018,247288743,6429343728,314197065,364356675,15848521113,9]⟩,⟨[fr175,fr318,fr95,fr87,fr21,fr97,fr6,fr8,fr9,fr23,fr11,fr12,fr13,fr15,fr25,fr324,fr304],[2540176483,-14111655900,6162588002,8098632870,14111655900,2832609632,242904450,600,230143692,36634593446,38612376942,847506012,164859162,25417590636,209464710,18338133040,6]⟩,⟨[fr175,fr135,fr318,fr325,fr95,fr87,fr21,fr5,fr8,fr9,fr35,fr12,fr13,fr25,fr31,fr268,fr304],[552082571,971799888,-1618390929,5074621975,2727517696,2810609285,1618390929,7944303042,900,345215538,9337340020,1271259018,247288743,314197065,364356675,2267449859,9]⟩,⟨[fr182,fr318,fr183,fr319,fr90,fr5,fr97,fr6,fr8,fr12,fr13,fr15,fr16,fr184,fr185,fr55,fr304],[368606339,-1458702702,7880815752,1458702702,153429128,1091276616,697419824,161936300,400,565004008,109906108,1046924628,139643140,6857791282,982554080,2481727172,4]⟩,⟨[fr182,fr318,fr335,fr95,fr90,fr97,fr8,fr23,fr12,fr13,fr187,fr336,fr15,fr16,fr332,fr173,fr304],[780470519,-4790422980,10798177160,4617391616,306858256,177420456,800,4834836688,1130008016,219812216,323872600,4790422980,5839884408,279286280,3226941060,4963454344,8]⟩,⟨[fr182,fr135,fr318,fr333,fr343,fr90,fr5,fr8,fr35,fr12,fr13,fr16,fr27,fr268,fr185,fr173,fr304],[2081686481,9101286104,809681500,20576118116,8307545688,613716512,26597349776,1600,22406035820,2260016032,277688132,558572560,161936300,8879942320,27269459552,8307545688,16]⟩,⟨[fr135,fr318,fr344,fr62,fr87,fr21,fr90,fr8,fr58,fr12,fr259,fr119,fr27,fr195,fr268,fr241,fr304],[63524260842,159812524367,77118562405,1943816924,118646439460,19384273272,4296015584,11200,59770477000,15820112224,3910007920,25324035184,1133554100,117258190609,62159596240,13213876033,112]⟩,⟨[fr135,fr318,fr87,fr90,fr8,fr23,fr12,fr259,fr221,fr222,fr119,fr27,fr345,fr268,fr346,fr55,fr304],[18797651168,274765270,16650302786,76714564,200,13241620342,282502004,69821570,5019553106,4328220060,5019897953,54953054,138844066,1109992790,17159979628,969021178,2]⟩,⟨[fr347,fr135,fr318,fr348,fr87,fr90,fr5,fr8,fr35,fr12,fr259,fr221,fr27,fr345,fr268,fr55,fr304],[195188561,742385464,137382635,2240560336,1704341222,38357282,4199739979,100,128480081,141251002,34910785,345666523,27476527,69422033,554996395,484510589,1]⟩,⟨[fr135,fr318,fr62,fr87,fr90,fr8,fr23,fr12,fr259,fr221,fr222,fr119,fr27,fr268,fr346,fr55,fr304],[213012968976,2174739264,555376264,206146519932,1227433024,3200,151607600828,4520032064,1117145120,63929249908,48424911060,55951233665,323872600,17759884640,194863180164,16615091376,32]⟩]
private theorem frk16002:FQ.allOk 16 frc16002=true:=by decide +kernel
@[reducible] private noncomputable def frc16003:List FQ.C:=[⟨[fr347,fr135,fr318,fr348,fr87,fr90,fr5,fr8,fr35,fr12,fr259,fr221,fr27,fr349,fr268,fr55,fr304],[195188561,742385464,137382635,2240560336,1704341222,38357282,4199739979,100,128480081,141251002,34910785,345666523,27476527,69422033,554996395,484510589,1]⟩,⟨[fr347,fr135,fr318,fr62,fr348,fr87,fr90,fr5,fr8,fr35,fr12,fr259,fr221,fr354,fr268,fr55,fr304],[112758980,522573248,27476527,27476527,1031593148,1704341222,38357282,2029094346,100,238386189,141251002,34910785,565478739,40484075,554996395,539463643,1]⟩,⟨[fr135,fr318,fr344,fr62,fr87,fr89,fr90,fr8,fr12,fr323,fr336,fr259,fr119,fr27,fr184,fr268,fr304],[18149788812,49436114400,23921571549,555376264,35786679279,18752239825,1227433024,3200,4520032064,2137148449,24503339511,1117145120,7235438624,323872600,33502340174,17759884640,32]⟩,⟨[fr135,fr318,fr62,fr87,fr89,fr90,fr8,fr35,fr12,fr323,fr259,fr186,fr222,fr119,fr27,fr268,fr304],[35701515528,1359212040,347110165,7052087355,27034737085,767145640,2000,48715795041,2825020040,16650304975,698215700,15597883672,5907671892,4522149140,202420375,11099927900,20]⟩,⟨[fr135,fr318,fr87,fr90,fr8,fr58,fr23,fr12,fr259,fr31,fr119,fr355,fr195,fr268,fr32,fr241,fr304],[1472812378,268785995,1089940999,76714564,200,5979275,6837169703,282502004,69821570,620431793,455137776,27476527,1609603291,1109992790,539463643,2288977787,2]⟩,⟨[fr135,fr318,fr87,fr90,fr356,fr8,fr12,fr259,fr221,fr31,fr119,fr355,fr268,fr32,fr185,fr357,fr304],[231548705740,101278126856,59218056176,2378151484,69810832866,6200,8757562124,2164468670,45343016052,19233385583,37058841676,3146729399,34409776490,16723372933,46451099588,4589914124,62]⟩,⟨[fr135,fr318,fr358,fr90,fr356,fr5,fr8,fr35,fr12,fr259,fr221,fr31,fr119,fr268,fr32,fr185,fr304],[2393943090,729351351,54953054,76714564,729351351,2353050922,200,3940407876,282502004,69821570,1970214937,620431793,180372506,1109992790,539463643,3408682444,2]⟩,⟨[fr135,fr359,fr190,fr318,fr87,fr90,fr5,fr6,fr8,fr12,fr259,fr221,fr119,fr355,fr268,fr55,fr304],[6050767952,2282998512,-4548191916,2557763782,7956874360,76714564,9155911148,80968150,200,282502004,69821570,5257330070,455137776,27476527,1109992790,1240863586,2]⟩,⟨[fr135,fr318,fr344,fr90,fr5,fr8,fr58,fr12,fr250,fr259,fr31,fr119,fr360,fr268,fr32,fr185,fr304],[22912931148,27965648898,10358882535,690431076,6115054157,1800,638111277,2542518036,8254410475,628394130,5583886137,4096239984,247288743,9989935110,4855172787,43878327331,18]⟩,⟨[fr135,fr318,fr344,fr87,fr90,fr8,fr23,fr35,fr12,fr259,fr31,fr119,fr361,fr362,fr268,fr32,fr304],[4011296012,5447218988,1954595588,4664749976,76714564,200,1256067532,2878845108,282502004,69821570,620431793,729903046,691333046,54953054,1109992790,539463643,2]⟩,⟨[fr135,fr318,fr344,fr62,fr87,fr21,fr90,fr5,fr8,fr35,fr12,fr102,fr260,fr27,fr268,fr241,fr304],[15181755848,16878188676,6046515958,208266099,11733791346,2076886422,460287384,5425652511,1200,11325517576,1695012024,418929420,2713289484,121452225,6659956740,1660354224,12]⟩,⟨[fr135,fr318,fr87,fr90,fr356,fr8,fr23,fr35,fr12,fr102,fr31,fr260,fr355,fr268,fr32,fr241,fr304],[7637643716,2415961276,68554240,230143692,1591665466,600,4505165324,6438413164,847506012,209464710,1861295379,1365413328,82429581,3329978370,1618390929,3665664604,6]⟩,⟨[fr135,fr344,fr87,fr90,fr5,fr8,fr12,fr250,fr102,fr31,fr222,fr260,fr360,fr268,fr32,fr241,fr304],[7637643716,274765270,5191945615,230143692,3839901177,600,847506012,949920367,209464710,1861295379,1482745908,1365413328,82429581,3329978370,1618390929,1908153426,6]⟩,⟨[fr135,fr318,fr344,fr87,fr90,fr8,fr23,fr35,fr12,fr102,fr31,fr260,fr361,fr362,fr268,fr32,fr304],[4011296012,5447218988,1954595588,4664749976,76714564,200,1256067532,2878845108,282502004,69821570,620431793,729903046,691333046,54953054,1109992790,539463643,2]⟩,⟨[fr261,fr318,fr105,fr344,fr95,fr21,fr319,fr90,fr5,fr6,fr8,fr35,fr13,fr25,fr268,fr241,fr304],[-1968266848,-138631610,-3390024048,2380966059,2010864701,4963454344,2318075443,920574768,7779588997,971617800,2400,37093572982,659436648,837858840,6672897893,4656243602,24]⟩,⟨[fr107,fr318,fr95,fr21,fr319,fr90,fr5,fr97,fr6,fr8,fr23,fr35,fr13,fr25,fr108,fr265,fr304],[-3976834996,-3108776076,627048904,1240863586,1867912490,230143692,1036334464,1032895514,242904450,600,994661830,9966545360,164859162,209464710,282502004,706363179,6]⟩,⟨[fr107,fr318,fr344,fr95,fr21,fr319,fr5,fr6,fr8,fr9,fr35,fr13,fr25,fr108,fr268,fr241,fr304],[-838258832,-138631610,2380966059,2010864701,4963454344,2318075443,7779588997,971617800,2400,920574768,37093572982,659436648,837858840,1130008016,6672897893,4656243602,24]⟩,⟨[fr107,fr318,fr344,fr62,fr87,fr21,fr90,fr6,fr8,fr11,fr35,fr25,fr267,fr108,fr268,fr241,fr304],[2217446558,2745186566,1098321288,82429581,2752726951,632206879,115071846,121452225,300,35325258,2477340353,104732355,435417921,141251002,1664989185,432022459,3]⟩,⟨[fr318,fr344,fr95,fr21,fr319,fr90,fr5,fr6,fr8,fr35,fr13,fr25,fr110,fr93,fr268,fr241,fr304],[-138631610,2380966059,2010864701,4963454344,2318075443,920574768,7779588997,971617800,2400,37093572982,659436648,837858840,1968266848,1421757200,6672897893,4656243602,24]⟩,⟨[fr365,fr62,fr1,fr30,fr21,fr2,fr366,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr27,fr268,fr363],[-855453913,69191149,647211943,1634045427,273274304,6161603100,3576160,400,8700789397,782103949,1677428783,499726740,210235776,102558068,40816631,2191264384,4]⟩,⟨[fr365,fr1,fr29,fr21,fr2,fr366,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr27,fr66,fr268,fr363],[-2843126335,696195147,6562723857,1650116700,20145396876,10728480,1200,29423543343,270577377,12148539398,1499180220,630707328,307674204,122449893,69191149,6573793152,12]⟩,⟨[fr365,fr1,fr29,fr89,fr366,fr5,fr6,fr7,fr11,fr12,fr367,fr368,fr66,fr268,fr33,fr34,fr363],[-486553667,355583827,949744739,45127712,894040,142398657,40816631,100,125692089,124931685,52558944,25639517,9167315,547816096,1133107038,1270616763,1]⟩,⟨[fr365,fr29,fr38,fr2,fr366,fr7,fr23,fr24,fr12,fr367,fr368,fr31,fr36,fr268,fr32,fr369,fr363],[-1717888410,526363890,1316085683,9732918338,7152320,800,4143724126,6792927665,999453480,420471552,205116136,2522413108,110007780,4382528768,2195880060,3732249166,8]⟩,⟨[fr365,fr29,fr2,fr366,fr370,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr363],[-858944205,2129306528,6182544852,3576160,55003890,400,6570158012,322257508,5657385316,499726740,210235776,102558068,1261206554,2191264384,1097940030,550038900,4]⟩]
private theorem frk16003:FQ.allOk 16 frc16003=true:=by decide +kernel
@[reducible] private noncomputable def frc16004:List FQ.C:=[⟨[fr365,fr30,fr2,fr366,fr371,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr363],[-858944205,2129306528,3982389252,3576160,55003890,400,3269924612,1422335308,227845388,499726740,210235776,102558068,1261206554,2191264384,1097940030,550038900,4]⟩,⟨[fr365,fr30,fr38,fr2,fr366,fr372,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr268,fr32,fr363],[-858944205,2129306528,825058350,4532428152,3576160,55003890,400,4370002412,597276958,1877962088,499726740,210235776,102558068,1261206554,2191264384,1097940030,4]⟩,⟨[fr365,fr30,fr2,fr366,fr373,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr363],[-858944205,2129306528,3982389252,3576160,9167315,400,3269924612,1422335308,411191688,499726740,210235776,102558068,1261206554,2191264384,1097940030,366692600,4]⟩,⟨[fr365,fr30,fr2,fr366,fr374,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr363],[-1717888410,4258613056,8698163704,7152320,9167315,800,8006619624,2844670616,1555768576,999453480,420471552,205116136,2522413108,4382528768,2195880060,366692600,8]⟩,⟨[fr365,fr1,fr366,fr5,fr6,fr7,fr23,fr24,fr11,fr12,fr367,fr368,fr37,fr268,fr369,fr28,fr363],[-858944205,5129641114,3576160,620887972,163266524,400,3435121808,693005394,7736869120,499726740,210235776,102558068,55003890,2191264384,1650116700,1782233652,4]⟩,⟨[fr365,fr1,fr30,fr2,fr366,fr375,fr6,fr7,fr23,fr11,fr35,fr12,fr367,fr368,fr268,fr33,fr363],[-858944205,2522413108,1029228728,1782233652,3576160,55003890,163266524,400,2814361828,2522413108,550102896,499726740,210235776,102558068,2191264384,1650116700,4]⟩,⟨[fr365,fr1,fr30,fr2,fr366,fr372,fr6,fr7,fr23,fr11,fr35,fr12,fr367,fr368,fr37,fr268,fr363],[-858944205,1972374208,1579267628,3982389252,3576160,27501945,163266524,400,6664634128,1422335308,2062709871,499726740,210235776,102558068,27501945,2191264384,4]⟩,⟨[fr365,fr1,fr30,fr2,fr366,fr373,fr6,fr7,fr23,fr11,fr35,fr12,fr367,fr368,fr268,fr33,fr363],[-858944205,1422335308,2129306528,3982389252,3576160,9167315,163266524,400,6114595228,322257508,1833526996,499726740,210235776,102558068,2191264384,366692600,4]⟩,⟨[fr365,fr29,fr30,fr38,fr2,fr366,fr7,fr23,fr24,fr12,fr367,fr368,fr31,fr39,fr268,fr32,fr363],[-858944205,597212962,1532093566,825058350,4532428152,3576160,400,4370002412,597276958,499726740,210235776,102558068,1261206554,55003890,2191264384,1097940030,4]⟩,⟨[fr365,fr2,fr366,fr43,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr46,fr268,fr32,fr369,fr363],[-17178884100,76272868200,71523200,705260893,8000,1957310140,91617411280,5416786105,9994534800,4204715520,2051161360,25224131080,394816907,43825287680,21958800600,38637961490,80]⟩,⟨[fr365,fr30,fr2,fr366,fr370,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr363],[-858944205,2129306528,6182544852,3576160,55003890,400,6570158012,322257508,3528078788,499726740,210235776,102558068,1261206554,2191264384,1097940030,550038900,4]⟩,⟨[fr365,fr30,fr2,fr366,fr375,fr7,fr24,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr185,fr40,fr363],[-858944205,1029228728,1782233652,3576160,55003890,400,550102896,499726740,210235776,102558068,1261206554,2191264384,1097940030,1650116700,2230464388,1972310212,4]⟩,⟨[fr365,fr30,fr2,fr366,fr372,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr46,fr268,fr32,fr363],[-9448386255,21772255108,48206592972,39337760,440031120,4400,43119676432,15645688388,11581941118,5496994140,2312593536,1128138748,13873272094,165011670,24103908224,12077340330,44]⟩,⟨[fr365,fr2,fr366,fr44,fr69,fr7,fr24,fr12,fr367,fr368,fr31,fr268,fr32,fr369,fr185,fr40,fr363],[-8589442050,24031216240,35761600,155221993,394816907,4000,35398923100,4997267400,2102357760,1025580680,12612065540,21912643840,10979400300,13396727140,20179171720,13514222400,40]⟩,⟨[fr365,fr29,fr2,fr366,fr371,fr375,fr7,fr24,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr185,fr363],[-12884163075,20153838340,36164319620,53642400,235770371,589287979,6000,33120789200,7495901100,3153536640,1538371020,18918098310,32868965760,16469100450,20036343080,9879928720,60]⟩,⟨[fr365,fr29,fr2,fr366,fr372,fr7,fr24,fr12,fr367,fr368,fr31,fr46,fr268,fr32,fr185,fr28,fr363],[-9448386255,21772255108,14852396746,39337760,440031120,4400,15645688388,5496994140,2312593536,1128138748,13873272094,165011670,24103908224,12077340330,23588716020,33354196226,44]⟩,⟨[fr365,fr29,fr2,fr366,fr373,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr363],[-858944205,2129306528,3982389252,3576160,9167315,400,3269924612,1422335308,2540498216,499726740,210235776,102558068,1261206554,2191264384,1097940030,366692600,4]⟩,⟨[fr365,fr29,fr2,fr366,fr374,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr363],[-1717888410,4258613056,8698163704,7152320,9167315,800,8006619624,2844670616,5814381632,999453480,420471552,205116136,2522413108,4382528768,2195880060,366692600,8]⟩,⟨[fr365,fr29,fr2,fr366,fr45,fr7,fr24,fr12,fr367,fr368,fr31,fr46,fr268,fr32,fr185,fr28,fr363],[-9448386255,21772255108,14852396746,39337760,440031120,4400,15645688388,5496994140,2312593536,1128138748,13873272094,165011670,24103908224,12077340330,23588716020,33354196226,44]⟩,⟨[fr365,fr2,fr366,fr47,fr7,fr24,fr12,fr367,fr368,fr31,fr46,fr268,fr32,fr369,fr185,fr40,fr363],[-107368025625,286284985140,447020000,705260893,50000,422214325360,62465842500,26279472000,12819758500,157650819250,2643920892,273908048000,137242503750,239724107080,280450082220,235025802300,500]⟩,⟨[fr365,fr29,fr2,fr366,fr373,fr7,fr24,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr185,fr28,fr363],[-858944205,2129306528,1441891036,3576160,9167315,400,1422335308,499726740,210235776,102558068,1261206554,2191264384,1097940030,366692600,1811071820,2540498216,4]⟩,⟨[fr365,fr29,fr2,fr366,fr374,fr7,fr24,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr185,fr28,fr363],[-1717888410,4258613056,2883782072,7152320,9167315,800,2844670616,999453480,420471552,205116136,2522413108,4382528768,2195880060,366692600,3622143640,5814381632,8]⟩,⟨[fr365,fr2,fr366,fr48,fr7,fr24,fr12,fr367,fr368,fr31,fr46,fr268,fr32,fr369,fr185,fr40,fr363],[-223325493300,624811622240,929801600,705260893,104000,891182597180,129928952400,54661301760,26665097680,327913704040,5837880684,569728739840,285464407800,495240890440,524658464720,469106363780,1040]⟩,⟨[fr365,fr359,fr190,fr376,fr366,fr5,fr6,fr7,fr12,fr297,fr367,fr368,fr66,fr46,fr268,fr55,fr363],[-21125336835,100604536170,170604010500,128415161995,89404000,57988430860,4081663100,10000,12493168500,236767455040,5255894400,2563951700,69653658,1270616763,54781609600,63060327700,100]⟩]
private theorem frk16004:FQ.allOk 16 frc16004=true:=by decide +kernel
@[reducible] private noncomputable def frc16005:List FQ.C:=[⟨[fr365,fr1,fr2,fr366,fr43,fr7,fr24,fr12,fr367,fr368,fr31,fr57,fr268,fr32,fr369,fr40,fr363],[-12884163075,2227135500,53256482080,53642400,430241443,6000,72282126905,7495901100,3153536640,1538371020,16690962810,394816907,32868965760,14241964950,31939597920,2100134195,60]⟩,⟨[fr365,fr29,fr2,fr366,fr371,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr363],[-858944205,2129306528,3982389252,3576160,55003890,400,3269924612,1422335308,2357151916,499726740,210235776,102558068,1261206554,2191264384,1097940030,550038900,4]⟩,⟨[fr365,fr29,fr2,fr366,fr372,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr57,fr268,fr32,fr363],[-858944205,2129306528,4532428152,3576160,38502723,400,4370002412,1422335308,3264716101,499726740,210235776,102558068,1261206554,16501167,2191264384,1097940030,4]⟩,⟨[fr365,fr1,fr2,fr366,fr44,fr7,fr24,fr12,fr367,fr368,fr31,fr57,fr268,fr32,fr369,fr40,fr363],[-12884163075,15134378790,36046824360,53642400,430241443,6000,55072469185,7495901100,3153536640,1538371020,3783719520,394816907,32868965760,1334721660,31939597920,15007377485,60]⟩,⟨[fr365,fr30,fr2,fr366,fr371,fr7,fr23,fr24,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr28,fr363],[-858944205,2129306528,3754543864,3576160,55003890,400,2814233836,1422335308,499726740,210235776,102558068,1261206554,2191264384,1097940030,550038900,227845388,4]⟩,⟨[fr365,fr30,fr2,fr366,fr372,fr7,fr23,fr24,fr12,fr367,fr368,fr31,fr57,fr268,fr32,fr28,fr363],[-858944205,2129306528,3397018579,3576160,38502723,400,2099183266,1422335308,499726740,210235776,102558068,1261206554,16501167,2191264384,1097940030,1135409573,4]⟩,⟨[fr365,fr30,fr2,fr366,fr373,fr7,fr23,fr24,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr28,fr363],[-858944205,2129306528,3571197564,3576160,9167315,400,2447541236,1422335308,499726740,210235776,102558068,1261206554,2191264384,1097940030,366692600,411191688,4]⟩,⟨[fr365,fr30,fr2,fr366,fr374,fr7,fr23,fr24,fr12,fr367,fr368,fr31,fr268,fr32,fr33,fr28,fr363],[-1717888410,4258613056,7142395128,7152320,9167315,800,4895082472,2844670616,999453480,420471552,205116136,2522413108,4382528768,2195880060,366692600,1555768576,8]⟩,⟨[fr365,fr30,fr2,fr366,fr45,fr7,fr23,fr24,fr12,fr367,fr368,fr31,fr57,fr268,fr32,fr28,fr363],[-858944205,2129306528,3397018579,3576160,38502723,400,2099183266,1422335308,499726740,210235776,102558068,1261206554,16501167,2191264384,1097940030,1135409573,4]⟩,⟨[fr365,fr1,fr2,fr366,fr47,fr6,fr7,fr24,fr12,fr367,fr368,fr31,fr57,fr268,fr369,fr40,fr363],[-81599699475,104455894530,219691725420,339735200,430241443,151591680,38000,345206959480,47474040300,19972398720,9743016460,15358728100,2643920892,208170116480,202284120160,90027240570,380]⟩,⟨[fr365,fr1,fr2,fr366,fr48,fr7,fr24,fr12,fr367,fr368,fr31,fr57,fr268,fr32,fr369,fr40,fr363],[-171788841000,201791717200,480624324800,715232000,430241443,80000,737167865420,99945348000,42047155200,20511613600,50449593600,5837880684,438252876800,17796288800,425861305600,197230090180,800]⟩,⟨[fr365,fr30,fr2,fr366,fr372,fr7,fr23,fr24,fr35,fr12,fr367,fr368,fr31,fr57,fr268,fr32,fr363],[-858944205,2129306528,4532428152,3576160,38502723,400,4370002412,1422335308,1135409573,499726740,210235776,102558068,1261206554,16501167,2191264384,1097940030,4]⟩,⟨[fr378,fr62,fr1,fr30,fr21,fr2,fr366,fr7,fr23,fr24,fr35,fr12,fr367,fr379,fr27,fr268,fr363],[-855453913,69191149,647211943,1634045427,273274304,6161603100,3576160,400,8700789397,782103949,1677428783,499726740,210235776,102558068,40816631,2191264384,4]⟩,⟨[fr378,fr1,fr29,fr21,fr2,fr366,fr6,fr7,fr23,fr35,fr12,fr367,fr379,fr31,fr66,fr268,fr363],[-675597905,322257508,3779423228,550038900,5082467052,3576160,49375828,400,8314750828,3962833524,499726740,210235776,102558068,113890696,36669260,2191264384,4]⟩,⟨[fr62,fr1,fr29,fr381,fr2,fr366,fr7,fr23,fr24,fr35,fr12,fr382,fr367,fr383,fr64,fr268,fr363],[908436758,10942692676,27482014346,81633262,39106833748,32185440,3600,66163623414,9125819160,30206198762,4497540660,923022612,1892121984,5413353881,1316603068,19721379456,36]⟩,⟨[fr1,fr29,fr21,fr2,fr366,fr6,fr7,fr23,fr35,fr12,fr382,fr367,fr31,fr383,fr66,fr268,fr363],[322257508,3779423228,550038900,5082467052,3576160,49375828,400,8314750828,3962833524,499726740,102558068,210235776,113890696,675597905,36669260,2191264384,4]⟩,⟨[fr386,fr95,fr30,fr89,fr387,fr5,fr6,fr8,fr13,fr388,fr389,fr92,fr390,fr268,fr81,fr67,fr391],[25639517,103998354,1068026213,222020476,894040,895166324,40816631,100,27501945,1202132305,52558944,734601631,124931685,443817742,408582801,1351160141,1]⟩,⟨[fr365,fr392,fr95,fr30,fr89,fr387,fr5,fr6,fr8,fr13,fr393,fr389,fr390,fr268,fr114,fr67,fr391],[171479937,2414899764,960770484,458665376,2522413108,3576160,3250409412,163266524,400,110007780,102558068,210235776,499726740,1230493900,1068283828,2989740800,4]⟩,⟨[fr392,fr95,fr30,fr89,fr387,fr5,fr6,fr8,fr13,fr389,fr394,fr395,fr390,fr268,fr114,fr67,fr391],[2414899764,960770484,458665376,2522413108,3576160,3250409412,163266524,400,110007780,210235776,136194267,102558068,499726740,1230493900,1068283828,2989740800,4]⟩,⟨[fr411,fr141,fr3,fr6,fr8,fr11,fr12,fr13,fr412,fr413,fr408,fr268,fr185,fr81,fr40,fr298,fr391],[392002642,-308884306,1178300252,40816631,100,547717974,124931685,27501945,52558944,894040,25639517,547816096,1706040105,20999,172859889,720556864,1]⟩,⟨[fr411,fr141,fr417,fr418,fr5,fr6,fr8,fr12,fr13,fr412,fr413,fr408,fr268,fr185,fr55,fr67,fr391],[392002642,1042275835,1351181140,630603277,1178321251,40816631,100,124931685,27501945,52558944,894040,25639517,547816096,1706040105,630603277,1351160141,1]⟩,⟨[fr411,fr141,fr419,fr95,fr6,fr8,fr12,fr13,fr412,fr413,fr408,fr268,fr185,fr55,fr67,fr40,fr391],[392002642,171479937,697936009,240192621,40816631,100,124931685,27501945,52558944,894040,25639517,307623475,745269621,630603277,480364243,870795898,1]⟩,⟨[fr411,fr190,fr95,fr5,fr6,fr8,fr12,fr13,fr421,fr412,fr122,fr413,fr408,fr268,fr55,fr67,fr391],[784005284,1490539242,308905305,1224392081,81633262,200,249863370,55003890,1741591796,105117888,171479937,1788080,51279034,786726887,1261206554,960728486,2]⟩,⟨[fr450,fr411,fr419,fr451,fr30,fr387,fr6,fr8,fr10,fr12,fr13,fr452,fr268,fr55,fr67,fr453,fr391],[-308905305,1568010568,11537445424,5404724560,6824160420,3576160,163266524,400,210235776,499726740,110007780,102558068,2191264384,2522413108,5404640564,2882311452,4]⟩]
private theorem frk16005:FQ.allOk 16 frc16005=true:=by decide +kernel
@[reducible] private noncomputable def frc16006:List FQ.C:=[⟨[fr450,fr411,fr455,fr95,fr387,fr5,fr8,fr10,fr12,fr13,fr187,fr452,fr268,fr185,fr55,fr67,fr391],[171479937,1568010568,3483183592,960770484,3576160,2791744036,400,210235776,499726740,110007780,163266524,102558068,1230493900,2981078484,2522413108,5404640564,4]⟩,⟨[fr527,fr521,fr399,fr5,fr8,fr9,fr23,fr13,fr446,fr528,fr108,fr529,fr268,fr530,fr55,fr241,fr391],[-308905305,1234859408,210235776,1830973552,400,3576160,4705085388,110007780,102558068,5404640564,166575580,163266524,2191264384,5764538908,2195880060,2882311452,4]⟩,⟨[fr527,fr521,fr399,fr5,fr6,fr8,fr9,fr23,fr13,fr446,fr528,fr108,fr268,fr530,fr55,fr241,fr391],[-308905305,1234859408,210235776,1830973552,163266524,400,3576160,4705085388,110007780,102558068,5404640564,166575580,2191264384,5764538908,2522413108,2882311452,4]⟩,⟨[fr527,fr521,fr419,fr95,fr399,fr6,fr8,fr9,fr13,fr446,fr528,fr108,fr268,fr185,fr55,fr67,fr391],[171479937,1234859408,2791744036,960770484,210235776,163266524,400,3576160,110007780,102558068,3483183592,166575580,1230493900,2981078484,2522413108,1921456972,4]⟩,⟨[fr527,fr521,fr95,fr399,fr5,fr8,fr9,fr13,fr187,fr446,fr552,fr108,fr268,fr185,fr173,fr67,fr391],[171479937,1234859408,960770484,210235776,2791744036,400,3576160,110007780,163266524,102558068,3483183592,166575580,1230493900,2981078484,2522413108,1921456972,4]⟩,⟨[fr563,fr564,fr1,fr29,fr559,fr565,fr6,fr23,fr24,fr155,fr566,fr567,fr568,fr569,fr268,fr570,fr560],[-1047792869,70895271,1600910421,576470821,3106565878,209844232,837699864,3210807595,1459119879,1679956272,130501880,139616576,42026393,281027236,1367902472,1646660070,4]⟩,⟨[fr563,fr1,fr29,fr559,fr565,fr6,fr23,fr24,fr155,fr566,fr567,fr568,fr571,fr569,fr268,fr570,fr560],[-1142319897,1600910421,1143632989,2492140196,209844232,837699864,2549118399,891957711,1679956272,130501880,139616576,42026393,23631757,564608320,1367902472,2261085752,4]⟩,⟨[fr572,fr1,fr29,fr565,fr6,fr23,fr11,fr155,fr13,fr566,fr567,fr573,fr268,fr272,fr574,fr67,fr560],[-2868735991,3739302198,3327080994,314766348,1256549796,634761654,2045477238,2519934408,252158358,195752820,209424864,56460832,2051853708,5455167822,6302080302,998774182,6]⟩,⟨[fr563,fr29,fr577,fr559,fr565,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr579,fr268,fr369,fr580,fr560],[-1050346717,238147862,143040587,5044522334,209844232,837699864,2417360066,2921989893,1679956272,130501880,139616576,1811042386,56460832,1367902472,850689494,1642936814,4]⟩,⟨[fr572,fr30,fr581,fr565,fr582,fr6,fr23,fr24,fr35,fr155,fr566,fr567,fr578,fr268,fr272,fr580,fr560],[-1050346717,1088837356,5330603508,209844232,56460832,837699864,3840211908,1363651492,2588670752,1679956272,130501880,139616576,1811042386,1367902472,564608320,1642936814,4]⟩,⟨[fr572,fr1,fr30,fr581,fr565,fr583,fr6,fr23,fr11,fr35,fr155,fr13,fr566,fr567,fr268,fr272,fr560],[-1050346717,2492868132,1088837356,3072170228,209844232,56460832,837699864,5438298252,1363651492,1693888964,1679956272,168105572,130501880,139616576,1367902472,564608320,4]⟩,⟨[fr563,fr30,fr577,fr559,fr565,fr584,fr6,fr23,fr24,fr35,fr155,fr566,fr567,fr578,fr268,fr580,fr560],[-1050346717,1088837356,846912480,3636778548,209844232,56460832,837699864,1581778628,1645955652,894845792,1679956272,130501880,139616576,1811042386,1367902472,1642936814,4]⟩,⟨[fr572,fr1,fr30,fr581,fr565,fr585,fr6,fr23,fr11,fr35,fr155,fr13,fr566,fr567,fr268,fr272,fr560],[-3151040151,7478604396,3266512068,9216510684,629532696,28230416,2513099592,16314894756,4090954476,5646275212,5039868816,504316716,391505640,418849728,4103707416,1129216640,12]⟩,⟨[fr572,fr1,fr30,fr581,fr565,fr586,fr6,fr23,fr11,fr35,fr155,fr13,fr566,fr567,fr268,fr272,fr560],[-3151040151,7478604396,3266512068,10345727324,629532696,14115208,2513099592,18573328036,4090954476,6775491852,5039868816,504316716,391505640,418849728,4103707416,564608320,12]⟩,⟨[fr563,fr559,fr565,fr587,fr6,fr24,fr35,fr155,fr566,fr567,fr578,fr588,fr268,fr570,fr369,fr580,fr560],[-10503467170,38238589730,2098442320,433551061,8376998640,35413262040,4921685515,16799562720,1305018800,1396165760,18110423860,131057259,13679024720,4582864630,8267228380,16429368140,40]⟩,⟨[fr572,fr30,fr581,fr565,fr582,fr6,fr24,fr35,fr155,fr566,fr567,fr578,fr268,fr272,fr589,fr580,fr560],[-1050346717,1088837356,3410497554,209844232,56460832,837699864,1363651492,668564798,1679956272,130501880,139616576,1811042386,1367902472,564608320,1920105954,1642936814,4]⟩,⟨[fr572,fr1,fr581,fr565,fr583,fr590,fr6,fr24,fr11,fr155,fr13,fr566,fr567,fr268,fr272,fr68,fr560],[-5251733585,12479061980,4472477580,1049221160,10094821,272209339,4188499320,5429465460,6847700100,8399781360,840527860,652509400,698082880,6839512360,8267228380,2404207420,20]⟩,⟨[fr563,fr1,fr30,fr559,fr565,fr584,fr6,fr24,fr155,fr566,fr567,fr578,fr588,fr268,fr68,fr580,fr560],[-1050346717,56023166,524229036,3072170228,209844232,28230416,837699864,3001453286,1679956272,130501880,139616576,1755019220,28230416,1367902472,884108082,1586913648,4]⟩,⟨[fr572,fr30,fr581,fr565,fr585,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr268,fr272,fr68,fr580,fr560],[-3151040151,3266512068,9216510684,629532696,28230416,2513099592,1357685964,7478604396,5039868816,391505640,418849728,5433127158,4103707416,1129216640,1832329184,4928810442,12]⟩,⟨[fr572,fr30,fr581,fr565,fr586,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr268,fr272,fr68,fr580,fr560],[-3151040151,3266512068,10345727324,629532696,14115208,2513099592,3616119244,7478604396,5039868816,391505640,418849728,5433127158,4103707416,564608320,703112544,4928810442,12]⟩,⟨[fr563,fr1,fr559,fr565,fr591,fr6,fr24,fr155,fr566,fr567,fr578,fr588,fr268,fr369,fr68,fr580,fr560],[-10503467170,8423667200,25479411920,2098442320,433551061,8376998640,35660616060,16799562720,1305018800,1396165760,9686756660,131057259,13679024720,8267228380,8084846315,8005700940,40]⟩,⟨[fr572,fr30,fr581,fr565,fr583,fr590,fr6,fr24,fr155,fr566,fr567,fr578,fr268,fr272,fr68,fr580,fr560],[-26258667925,24958123960,72278635820,5246105800,1298380303,113140497,20942496600,64584513240,41998906800,3262547000,3490414400,45276059650,34197561800,16378017940,24500099080,41073420350,100]⟩,⟨[fr572,fr30,fr581,fr565,fr586,fr6,fr24,fr155,fr566,fr567,fr578,fr268,fr272,fr589,fr68,fr580,fr560],[-3151040151,3266512068,8537667702,629532696,14115208,2513099592,7478604396,5039868816,391505640,418849728,5433127158,4103707416,564608320,1808059622,2511172166,4928810442,12]⟩,⟨[fr563,fr1,fr30,fr559,fr565,fr592,fr6,fr24,fr155,fr566,fr567,fr578,fr588,fr268,fr68,fr580,fr560],[-1050346717,56023166,524229036,3072170228,209844232,28230416,837699864,3001453286,1679956272,130501880,139616576,1755019220,28230416,1367902472,884108082,1586913648,4]⟩]
private theorem frk16006:FQ.allOk 16 frc16006=true:=by decide +kernel
@[reducible] private noncomputable def frc16007:List FQ.C:=[⟨[fr563,fr1,fr559,fr565,fr593,fr6,fr24,fr155,fr566,fr567,fr578,fr588,fr268,fr369,fr68,fr580,fr560],[-68272536605,63424858020,156945156260,13639875080,433551061,54450491160,218787472560,109197157680,8482622200,9075077440,54292897070,1068647714,88913660680,49401473860,49299868090,43366034890,260]⟩,⟨[fr572,fr30,fr581,fr565,fr583,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr268,fr272,fr68,fr580,fr560],[-1050346717,1088837356,3072170228,209844232,56460832,837699864,452561988,2492868132,1679956272,130501880,139616576,1811042386,1367902472,564608320,798979168,1642936814,4]⟩,⟨[fr563,fr1,fr559,fr565,fr594,fr6,fr24,fr155,fr566,fr567,fr578,fr588,fr268,fr369,fr68,fr580,fr560],[-147048540380,117931340800,356711766880,29378192480,433551061,117277980960,481906582400,235193878080,18270263200,19546320640,135614593240,2701903748,191506346080,98399154880,117523359020,112079813160,560]⟩,⟨[fr572,fr30,fr581,fr565,fr583,fr6,fr24,fr155,fr566,fr567,fr578,fr268,fr272,fr589,fr68,fr580,fr560],[-1050346717,1088837356,2845889234,209844232,56460832,837699864,2492868132,1679956272,130501880,139616576,1811042386,1367902472,564608320,226280994,1025260162,1642936814,4]⟩,⟨[fr563,fr1,fr559,fr565,fr5,fr6,fr23,fr11,fr155,fr13,fr566,fr567,fr588,fr268,fr56,fr67,fr560],[-1050346717,3622084772,813736948,209844232,1734204244,837699864,2091027616,3622084772,1679956272,168105572,130501880,139616576,56460832,1367902472,1693824960,846848476,4]⟩,⟨[fr563,fr1,fr29,fr577,fr559,fr565,fr6,fr23,fr155,fr13,fr566,fr567,fr578,fr595,fr268,fr570,fr560],[-1050346717,1645955652,1088837356,846912480,2547877188,209844232,837699864,2695887212,1679956272,3018838,130501880,139616576,165086734,56460832,1367902472,1088901360,4]⟩,⟨[fr563,fr559,fr565,fr587,fr6,fr23,fr24,fr35,fr155,fr566,fr567,fr578,fr596,fr268,fr369,fr580,fr560],[-21006934340,90885199080,4196884640,998159381,16753997280,26194894060,70826524080,30148967305,33599125440,2610037600,2792331520,36220847720,131057259,27358049440,20466174530,32858736280,80]⟩,⟨[fr572,fr29,fr581,fr565,fr582,fr6,fr23,fr24,fr35,fr155,fr566,fr567,fr578,fr268,fr272,fr580,fr560],[-1050346717,1088837356,5330603508,209844232,56460832,837699864,3840211908,1363651492,3677508108,1679956272,130501880,139616576,1811042386,1367902472,564608320,1642936814,4]⟩,⟨[fr572,fr1,fr581,fr565,fr583,fr590,fr6,fr23,fr24,fr11,fr155,fr13,fr566,fr567,fr268,fr272,fr560],[-5251733585,14883269400,4472477580,1049221160,10094821,272209339,4188499320,4808414840,3025258040,11656114940,8399781360,840527860,652509400,698082880,6839512360,8267228380,20]⟩,⟨[fr563,fr29,fr559,fr565,fr584,fr6,fr23,fr24,fr35,fr155,fr566,fr567,fr578,fr596,fr268,fr580,fr560],[-11553813887,10283385956,38310739068,2308286552,451686656,9214698504,12318090028,27421549452,10810652388,18479518992,1435520680,1535782336,19921466246,169382496,15046927192,18072304954,44]⟩,⟨[fr572,fr29,fr581,fr565,fr585,fr6,fr23,fr24,fr35,fr155,fr566,fr567,fr578,fr268,fr272,fr580,fr560],[-3151040151,3266512068,9216510684,629532696,28230416,2513099592,1357685964,7478604396,1434182884,5039868816,391505640,418849728,5433127158,4103707416,1129216640,4928810442,12]⟩,⟨[fr572,fr29,fr581,fr565,fr586,fr6,fr23,fr24,fr35,fr155,fr566,fr567,fr578,fr268,fr272,fr580,fr560],[-3151040151,3266512068,10345727324,629532696,14115208,2513099592,3616119244,7478604396,2563399524,5039868816,391505640,418849728,5433127158,4103707416,564608320,4928810442,12]⟩,⟨[fr563,fr1,fr559,fr565,fr591,fr597,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr268,fr369,fr580,fr560],[-10503467170,13232082040,25479411920,2098442320,433551061,131057259,8376998640,9616829680,30852201220,16799562720,1305018800,1396165760,4878341820,13679024720,8267228380,3197286100,40]⟩,⟨[fr572,fr29,fr581,fr565,fr583,fr590,fr6,fr24,fr35,fr155,fr566,fr567,fr578,fr268,fr272,fr580,fr560],[-26258667925,24958123960,72278635820,5246105800,1298380303,113140497,20942496600,64584513240,458024880,41998906800,3262547000,3490414400,45276059650,34197561800,16378017940,41073420350,100]⟩,⟨[fr563,fr29,fr30,fr559,fr565,fr584,fr6,fr24,fr155,fr566,fr567,fr578,fr596,fr268,fr570,fr580,fr560],[-11553813887,5631778582,4651607374,32151694054,2308286552,451686656,9214698504,27421549452,18479518992,1435520680,1535782336,19921466246,169382496,15046927192,6159045014,18072304954,44]⟩,⟨[fr572,fr29,fr30,fr581,fr565,fr585,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr268,fr272,fr580,fr560],[-3151040151,1832329184,1434182884,9216510684,629532696,28230416,2513099592,1357685964,7478604396,5039868816,391505640,418849728,5433127158,4103707416,1129216640,4928810442,12]⟩,⟨[fr572,fr29,fr30,fr581,fr565,fr586,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr268,fr272,fr580,fr560],[-3151040151,703112544,2563399524,10345727324,629532696,14115208,2513099592,3616119244,7478604396,5039868816,391505640,418849728,5433127158,4103707416,564608320,4928810442,12]⟩,⟨[fr563,fr30,fr559,fr565,fr592,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr596,fr268,fr570,fr580,fr560],[-11553813887,10283385956,37783472636,2308286552,451686656,9214698504,11263557164,27421549452,18479518992,1435520680,1535782336,19921466246,169382496,15046927192,527266432,18072304954,44]⟩,⟨[fr563,fr1,fr559,fr565,fr593,fr6,fr24,fr155,fr566,fr567,fr578,fr596,fr268,fr369,fr40,fr580,fr560],[-131293339625,125259027620,298529461380,26230529000,998159381,104712483000,370327682870,209994534000,16312735000,17452072000,101121270630,1068647714,170987809000,125418192360,66858190730,80108074130,500]⟩,⟨[fr572,fr29,fr30,fr581,fr565,fr583,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr268,fr272,fr580,fr560],[-1050346717,798979168,289858188,3072170228,209844232,56460832,837699864,452561988,2492868132,1679956272,130501880,139616576,1811042386,1367902472,564608320,1642936814,4]⟩,⟨[fr563,fr30,fr559,fr565,fr584,fr6,fr23,fr24,fr35,fr155,fr566,fr567,fr578,fr596,fr268,fr580,fr560],[-11553813887,10283385956,38310739068,2308286552,451686656,9214698504,12318090028,27421549452,527266432,18479518992,1435520680,1535782336,19921466246,169382496,15046927192,18072304954,44]⟩,⟨[fr563,fr1,fr559,fr565,fr594,fr6,fr24,fr155,fr566,fr567,fr578,fr596,fr268,fr369,fr40,fr580,fr560],[-273090146420,219015347200,662464709920,54559500320,998159381,217801964640,788647712980,436788630720,33930488800,36300309760,251855673160,2701903748,355654642720,256078675080,152640004300,208148224440,1040]⟩,⟨[fr563,fr559,fr565,fr587,fr6,fr23,fr24,fr35,fr155,fr566,fr567,fr578,fr598,fr268,fr369,fr580,fr560],[-5251733585,22284442240,1049221160,238618407,4188499320,5893437220,18580346080,6608919575,8399781360,652509400,698082880,9055211930,43685753,6839512360,5444186780,8214684070,20]⟩,⟨[fr563,fr29,fr559,fr565,fr584,fr6,fr23,fr24,fr35,fr155,fr566,fr567,fr578,fr598,fr268,fr580,fr560],[-5251733585,5444186780,18183892740,1049221160,197612912,4188499320,7908893140,12464340660,6107309580,8399781360,652509400,698082880,9055211930,84691248,6839512360,8214684070,20]⟩]
private theorem frk16007:FQ.allOk 16 frc16007=true:=by decide +kernel
@[reducible] private noncomputable def frc16008:List FQ.C:=[⟨[fr563,fr1,fr559,fr565,fr591,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr598,fr268,fr369,fr580,fr560],[-5251733585,7708184845,12739705960,1049221160,238618407,4188499320,6992702490,15644529375,8399781360,652509400,698082880,1347027085,43685753,6839512360,5444186780,506499225,20]⟩,⟨[fr563,fr30,fr559,fr565,fr584,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr598,fr268,fr570,fr580,fr560],[-5251733585,5444186780,17520769940,1049221160,197612912,4188499320,6582647540,12464340660,8399781360,652509400,698082880,9055211930,84691248,6839512360,663122800,8214684070,20]⟩,⟨[fr563,fr30,fr559,fr565,fr592,fr6,fr23,fr24,fr155,fr566,fr567,fr578,fr598,fr268,fr570,fr580,fr560],[-5251733585,5444186780,17520769940,1049221160,197612912,4188499320,6582647540,12464340660,8399781360,652509400,698082880,9055211930,84691248,6839512360,663122800,8214684070,20]⟩,⟨[fr563,fr1,fr559,fr565,fr593,fr6,fr24,fr155,fr566,fr567,fr578,fr598,fr268,fr369,fr40,fr580,fr560],[-99782938115,94341942820,227737308820,19935202040,715855221,79581487080,291280597950,159595845840,12397678600,13263574720,77707083850,1068647714,129950734840,103439548820,58079029410,61737054510,380]⟩,⟨[fr563,fr1,fr559,fr565,fr594,fr6,fr24,fr155,fr566,fr567,fr578,fr598,fr268,fr369,fr40,fr580,fr560],[-210069343400,168473344000,509588238400,41968846400,715855221,167539972800,630553543140,335991254400,26100376000,27923315200,193735133200,2701903748,273580494400,217767471200,135081681660,160114018800,800]⟩,⟨[fr563,fr30,fr559,fr565,fr584,fr6,fr23,fr24,fr35,fr155,fr566,fr567,fr578,fr598,fr268,fr580,fr560],[-5251733585,5444186780,18183892740,1049221160,197612912,4188499320,7908893140,12464340660,663122800,8399781360,652509400,698082880,9055211930,84691248,6839512360,8214684070,20]⟩,⟨[fr563,fr564,fr1,fr29,fr559,fr565,fr24,fr155,fr561,fr566,fr562,fr569,fr599,fr268,fr570,fr40,fr560],[-4437595922,551450805,11118412674,14890003822,1778432887,1259065392,1938064820,10079737632,5026199184,783011280,837699456,551450805,42026393,8207414832,17915380271,5051545948,24]⟩,⟨[fr564,fr1,fr29,fr559,fr565,fr6,fr24,fr155,fr566,fr562,fr600,fr569,fr599,fr268,fr570,fr40,fr560],[551450805,11118412674,14890003822,1778432887,1259065392,5026199184,1938064820,10079737632,783011280,837699456,4437595922,551450805,42026393,8207414832,17915380271,5051545948,24]⟩,⟨[fr605,fr565,fr366,fr5,fr6,fr155,fr323,fr336,fr567,fr606,fr568,fr268,fr185,fr81,fr67,fr611,fr560],[141152080,52461058,32625470,405320645,209424966,419989068,1556346324,141152080,34904144,340912873,28230416,341975618,1695153956,2179563357,909178636,70895271,1]⟩,⟨[fr619,fr30,fr87,fr89,fr366,fr5,fr7,fr12,fr13,fr561,fr367,fr620,fr621,fr268,fr81,fr622],[34904144,238816193,1036554967,419782796,52461058,1113935604,209424966,28230416,42026393,1399754648,32625470,905521193,419989068,341975618,485738397,1]⟩,⟨[fr627,fr87,fr89,fr366,fr628,fr5,fr7,fr12,fr561,fr367,fr629,fr578,fr620,fr621,fr268,fr173,fr622],[647651196,4146219868,43791172,209844232,161912799,3500477644,837699864,112921664,6894320984,130501880,139616576,168105572,4269735968,1679956272,720251276,3242082456,4]⟩,⟨[fr631,fr392,fr627,fr87,fr5,fr7,fr8,fr12,fr561,fr367,fr629,fr578,fr621,fr268,fr632,fr173,fr622],[-161912799,43791172,647651196,4190011040,7814004784,837699864,209844232,112921664,2580793844,130501880,139616576,168105572,1679956272,720251276,4225944796,3285873628,4]⟩,⟨[fr476,fr638,fr627,fr87,fr5,fr7,fr11,fr155,fr12,fr13,fr644,fr136,fr73,fr645,fr646,fr268,fr622],[1662553612,-323825598,323825598,2073109934,1761186615,418849932,2436797996,839978136,56460832,84052786,69808288,10947793,2123920191,65250940,104922116,360125638,2]⟩,⟨[fr673,fr476,fr627,fr87,fr366,fr5,fr7,fr9,fr35,fr155,fr12,fr389,fr675,fr676,fr268,fr55,fr622],[-161912799,3325107224,647651196,4190011040,209844232,7814004784,837699864,130501880,4225944796,1679956272,112921664,139616576,4269735968,168105572,720251276,3285873628,4]⟩,⟨[fr785,fr305,fr95,fr21,fr5,fr6,fr8,fr58,fr23,fr13,fr786,fr787,fr101,fr788,fr268,fr67,fr789],[882258060,15157189488,12606172056,5902735640,9924186498,1183615380,3000,9254453848,5347827704,822041970,22844563476,1165796760,1150219713,3967717260,4680399114,5653734450,30]⟩,⟨[fr62,fr790,fr87,fr21,fr89,fr5,fr6,fr8,fr787,fr795,fr796,fr788,fr268,fr114,fr67,fr116,fr789],[54802798,463348236,2327698212,54802798,1016138734,2971246848,78907692,200,77719784,58817204,276678405,264514484,1152438078,497987700,2186462808,2168388688,2]⟩,⟨[fr62,fr790,fr87,fr21,fr89,fr5,fr6,fr8,fr791,fr787,fr797,fr788,fr268,fr114,fr67,fr116,fr789],[54802798,463348236,2327698212,54802798,1016138734,2971246848,78907692,200,58817204,77719784,276678405,264514484,1152438078,497987700,2186462808,2168388688,2]⟩,⟨[fr141,fr95,fr30,fr89,fr798,fr8,fr12,fr13,fr786,fr799,fr31,fr122,fr311,fr268,fr801,fr67,fr789],[470215304,736326079,542351776,1534097616,116579676,300,396771726,82204197,3908643220,88225806,118361538,19051477,1263099124,992331038,1263099124,565373445,3]⟩,⟨[fr141,fr95,fr30,fr89,fr8,fr9,fr12,fr13,fr786,fr802,fr31,fr122,fr311,fr268,fr804,fr67,fr789],[470215304,736326079,542351776,1534097616,300,116579676,396771726,82204197,3908643220,88225806,118361538,19051477,1263099124,992331038,1263099124,565373445,3]⟩,⟨[fr141,fr95,fr30,fr89,fr8,fr12,fr13,fr786,fr805,fr31,fr122,fr806,fr311,fr268,fr808,fr67,fr789],[470215304,736326079,542351776,1534097616,300,396771726,82204197,3908643220,116579676,118361538,19051477,88225806,1263099124,992331038,1263099124,565373445,3]⟩,⟨[fr813,fr95,fr87,fr89,fr3,fr5,fr8,fr13,fr792,fr136,fr31,fr122,fr311,fr788,fr814,fr268,fr789],[176451612,1002436854,1288896009,648552333,2419642899,841702374,600,164408394,1556093652,1107725221,236723076,508318258,762514188,793543452,233159352,2454877380,6]⟩,⟨[fr778,fr318,fr95,fr21,fr159,fr319,fr97,fr6,fr8,fr58,fr23,fr12,fr13,fr786,fr787,fr818,fr789],[1057760484,-3329799603,1987210932,1180547128,1491808527,1130746890,791390478,236723076,600,1018505585,3456459184,793543452,164408394,4372092654,233159352,176451612,6]⟩,⟨[fr819,fr318,fr95,fr21,fr97,fr6,fr8,fr58,fr23,fr12,fr13,fr786,fr787,fr820,fr821,fr67,fr789],[1246218299,-5952355020,3494873452,1180547128,37559218,236723076,600,4771807892,4964121704,793543452,164408394,9617203488,233159352,176451612,4868195204,1130746890,6]⟩,⟨[fr819,fr318,fr95,fr5,fr8,fr12,fr13,fr187,fr336,fr786,fr787,fr820,fr268,fr185,fr173,fr67,fr789],[1265664631,-5052396496,4202057352,3308062166,1000,1322572420,274013990,394538460,5052396496,6292282072,388598920,294086020,1560133038,184969312,5902735640,1884578150,10]⟩]
private theorem frk16008:FQ.allOk 16 frc16008=true:=by decide +kernel
@[reducible] private noncomputable def frc16009:List FQ.C:=[⟨[fr819,fr359,fr190,fr318,fr95,fr5,fr6,fr8,fr12,fr13,fr786,fr787,fr820,fr268,fr55,fr67,fr789],[1265664631,-5052396496,184969312,-5052396496,4202057352,3308062166,394538460,1000,1322572420,274013990,6292282072,388598920,294086020,1560133038,5902735640,1884578150,10]⟩,⟨[fr828,fr318,fr829,fr21,fr319,fr798,fr97,fr6,fr8,fr58,fr23,fr12,fr13,fr786,fr830,fr831,fr789],[3732838875,-15306409344,1981609620,4722188512,10484620356,932637408,7139983776,946892304,2400,99600476,5876993008,3174173808,657633576,21462792480,705806448,5961632796,24]⟩,⟨[fr828,fr809,fr318,fr95,fr87,fr21,fr798,fr5,fr8,fr35,fr12,fr13,fr830,fr832,fr31,fr268,fr789],[1273843259,726129192,-3068195232,5554997080,5299574144,3068195232,699478056,15271498350,1800,1351715954,2380630356,493225182,529354836,10043530768,710169228,4816945622,18]⟩,⟨[fr835,fr809,fr318,fr95,fr87,fr21,fr5,fr8,fr9,fr23,fr12,fr13,fr838,fr843,fr31,fr268,fr789],[1273843259,726129192,-3068195232,5554997080,6651290098,3068195232,16623214304,1800,699478056,1351715954,2380630356,493225182,529354836,10043530768,710169228,4816945622,18]⟩,⟨[fr318,fr21,fr5,fr8,fr58,fr12,fr786,fr787,fr846,fr797,fr27,fr847,fr268,fr185,fr67,fr848,fr789],[-14650242480,913126148,14918909034,600,14559158302,793543452,27012978408,233159352,176451612,2145302367,164408394,420910500,3457314234,9282793084,308704920,29047011456,6]⟩,⟨[fr809,fr318,fr344,fr849,fr87,fr8,fr12,fr787,fr846,fr797,fr27,fr850,fr248,fr851,fr185,fr55,fr789],[28912519352,34909872748,11179934266,10915257788,2912764018,1000,1322572420,388598920,294086020,3575503945,274013990,7752662048,5762190390,701517500,14080434702,3162595740,10]⟩,⟨[fr809,fr318,fr344,fr62,fr87,fr8,fr12,fr787,fr846,fr797,fr27,fr248,fr852,fr185,fr55,fr853,fr789],[4432845343304,5233769068920,1624764156148,60585220846,1754699137954,121800,161089320756,47331348456,35819677236,820700541633,59778275926,701834789502,191058319276,315072466142,121170441692,86988592790,1218]⟩,⟨[fr859,fr809,fr318,fr62,fr860,fr87,fr8,fr12,fr787,fr846,fr27,fr248,fr851,fr185,fr55,fr853,fr789],[66312095913,197219505168,59912766746,23437144001,812382078074,21655830301,20300,26848220126,7888558076,5969946206,7295124549,116972464917,21171367458,323306103715,46874288002,25169784553,203]⟩,⟨[fr809,fr318,fr861,fr87,fr8,fr23,fr12,fr787,fr846,fr862,fr222,fr797,fr27,fr248,fr863,fr55,fr789],[90026373536,789076920,280607000,67401126732,1600,40212008780,2116115872,621758272,470537632,28453273740,20587050556,23457077753,157815384,9219504624,82169365764,7866223184,16]⟩,⟨[fr859,fr809,fr318,fr860,fr5,fr8,fr35,fr12,fr787,fr846,fr862,fr27,fr248,fr851,fr185,fr55,fr789],[832252923,2621060328,548027980,9049818004,12250815512,400,1059235016,529028968,155439568,117634408,1265038296,109605596,2304876156,280607000,6797279488,1265038296,4]⟩,⟨[fr809,fr318,fr344,fr849,fr87,fr8,fr12,fr787,fr846,fr797,fr27,fr847,fr850,fr248,fr185,fr55,fr789],[28912519352,34909872748,11179934266,10915257788,2912764018,1000,1322572420,388598920,294086020,3575503945,274013990,701517500,7752662048,5762190390,14080434702,4565630740,10]⟩,⟨[fr809,fr318,fr344,fr62,fr87,fr8,fr35,fr12,fr787,fr846,fr862,fr866,fr797,fr248,fr185,fr55,fr789],[2281165040,2168388688,704528630,54802798,317599176,200,1135758154,264514484,77719784,58817204,1070941532,78907692,276678405,1152438078,3081040568,1022731744,2]⟩,⟨[fr809,fr318,fr344,fr478,fr87,fr8,fr12,fr787,fr846,fr867,fr797,fr27,fr847,fr268,fr185,fr55,fr789],[12981408496,14396768976,4524909002,7457943554,6113761526,600,793543452,233159352,176451612,1897557444,2145302367,164408394,420910500,10915257788,4082157706,2739378444,6]⟩,⟨[fr809,fr318,fr344,fr335,fr8,fr12,fr336,fr787,fr846,fr797,fr27,fr847,fr248,fr185,fr863,fr173,fr789],[7142424280,9124743258,3062703878,2908351418,300,396771726,474389361,116579676,88225806,1554240876,82204197,210455250,1728657117,5097959616,1926358770,1369689222,3]⟩,⟨[fr859,fr809,fr318,fr62,fr860,fr5,fr8,fr12,fr336,fr787,fr846,fr27,fr248,fr185,fr173,fr67,fr789],[425039605,116797016,-322852584,35075875,3438133576,3354413631,200,264514484,456563074,77719784,58817204,19726923,1152438078,3398639744,983277898,243205140,2]⟩,⟨[fr809,fr318,fr478,fr87,fr8,fr12,fr787,fr846,fr862,fr222,fr797,fr27,fr847,fr268,fr185,fr173,fr789],[24652286828,1370069950,18463117926,16222814546,1000,1322572420,388598920,294086020,7687504742,4524909002,3575503945,274013990,701517500,24225308316,770384174,4565630740,10]⟩,⟨[fr809,fr318,fr62,fr874,fr5,fr8,fr12,fr787,fr846,fr875,fr797,fr268,fr876,fr185,fr55,fr67,fr789],[5099279560,2168388688,54802798,5298113312,643548636,200,264514484,77719784,58817204,78907692,276678405,1152438078,2113585890,3398639744,1022731744,322112832,2]⟩,⟨[fr809,fr318,fr344,fr62,fr8,fr35,fr12,fr787,fr846,fr862,fr875,fr797,fr18,fr248,fr185,fr55,fr789],[2281165040,2168388688,704528630,54802798,200,1453357330,264514484,77719784,58817204,1070941532,78907692,276678405,317599176,1152438078,3398639744,1022731744,2]⟩,⟨[fr809,fr318,fr344,fr419,fr87,fr8,fr12,fr787,fr846,fr867,fr797,fr27,fr880,fr248,fr185,fr55,fr789],[12981408496,14396768976,4524909002,10915257788,6113761526,600,793543452,233159352,176451612,1897557444,2145302367,164408394,420910500,3457314234,4082157706,2739378444,6]⟩,⟨[fr859,fr809,fr318,fr478,fr885,fr87,fr8,fr12,fr787,fr846,fr27,fr880,fr268,fr185,fr55,fr886,fr789],[1633302855,4857623280,1475683910,20556048806,20009410790,533394835,500,661286210,194299460,147043010,295136782,983277898,23437144001,7963204525,1966555796,158129787,5]⟩,⟨[fr859,fr809,fr478,fr687,fr885,fr8,fr12,fr787,fr846,fr867,fr27,fr880,fr268,fr185,fr55,fr67,fr789],[484629959,762502184,4972969678,274013990,4798922992,200,264514484,77719784,58817204,84491168,54802798,140303500,6125407756,3398639744,913126148,18410472,2]⟩,⟨[fr859,fr809,fr318,fr62,fr687,fr885,fr8,fr12,fr787,fr846,fr887,fr248,fr185,fr55,fr67,fr886,fr789],[6425575943,510050272,-5654366790,1747436726,7401803516,50040311738,3100,4099974502,1204656652,911666662,1223069226,17862790209,52678916032,15852342032,4094755539,897993357,31]⟩,⟨[fr859,fr809,fr318,fr478,fr885,fr87,fr8,fr12,fr787,fr846,fr27,fr888,fr268,fr185,fr55,fr886,fr789],[1633302855,4857623280,1475683910,20556048806,20009410790,533394835,500,661286210,194299460,147043010,295136782,983277898,23437144001,7963204525,1966555796,158129787,5]⟩,⟨[fr859,fr809,fr62,fr478,fr687,fr891,fr885,fr87,fr8,fr12,fr787,fr846,fr867,fr268,fr185,fr55,fr789],[265418767,762502184,54802798,1282771740,54802798,78907692,2168388688,639223104,200,264514484,77719784,58817204,961335936,2435209818,2759416640,1180547128,2]⟩]
private theorem frk16009:FQ.allOk 16 frc16009=true:=by decide +kernel
@[reducible] private noncomputable def frc16010:List FQ.C:=[⟨[fr809,fr318,fr344,fr62,fr687,fr885,fr87,fr8,fr12,fr787,fr846,fr887,fr797,fr248,fr185,fr55,fr789],[5100160520,6920571420,2947747764,219211192,2141883064,1752983332,1659296436,800,1058057936,310879136,235268816,315630768,668467787,4609752312,11935262540,4090926976,8]⟩,⟨[fr859,fr809,fr478,fr687,fr892,fr885,fr87,fr8,fr12,fr787,fr846,fr867,fr27,fr268,fr185,fr55,fr789],[309250584,762502184,3797055331,98634615,35075875,2694370492,507727653,200,264514484,77719784,58817204,786008668,19726923,4949493409,2890912091,983277898,2]⟩,⟨[fr859,fr809,fr318,fr62,fr860,fr5,fr8,fr12,fr336,fr787,fr846,fr862,fr875,fr268,fr185,fr173,fr789],[345321655,123279080,-319611552,54802798,2488000240,643548636,200,264514484,374414350,77719784,58817204,322112832,78907692,1152438078,3398639744,1022731744,2]⟩,⟨[fr809,fr318,fr62,fr836,fr87,fr8,fr12,fr787,fr846,fr875,fr222,fr797,fr27,fr268,fr185,fr173,fr789],[929812944916,34443506434,10775613184,426492277850,250345290132,56600,74857598972,21994698872,16645268732,3396562236,161284453494,116168617815,4733578650,326139976074,711469757420,279965926252,566]⟩,⟨[fr809,fr318,fr874,fr356,fr5,fr8,fr12,fr787,fr846,fr31,fr797,fr355,fr268,fr32,fr185,fr68,fr789],[3643327246,1440412531,1798917689,1166398541,1191576616,200,264514484,77719784,58817204,590273564,441086799,27401399,1152438078,511365872,3398639744,1543314171,2]⟩,⟨[fr809,fr318,fr30,fr356,fr8,fr23,fr12,fr787,fr846,fr31,fr797,fr355,fr268,fr32,fr67,fr902,fr789],[108162520680,52175004880,69596659858,32815758040,1000,52603461138,1322572420,388598920,294086020,2951367820,20194610885,1935924684,5762190390,2556829360,34700336190,3597835378,10]⟩,⟨[fr809,fr318,fr335,fr874,fr903,fr8,fr12,fr787,fr846,fr31,fr797,fr904,fr268,fr32,fr185,fr863,fr789],[6209875116,2342435374,3931039488,4703529630,109605596,400,529028968,155439568,117634408,1180547128,749985749,2342435374,2304876156,1022731744,4454844114,1663360524,4]⟩,⟨[fr809,fr318,fr335,fr874,fr860,fr5,fr8,fr12,fr787,fr846,fr31,fr904,fr355,fr268,fr32,fr185,fr789],[1878980050,558238933,191534256,916744091,1764347196,623126730,200,264514484,77719784,58817204,590273564,284224943,27401399,1152438078,511365872,3114414801,2]⟩,⟨[fr809,fr359,fr190,fr318,fr30,fr6,fr8,fr12,fr787,fr846,fr797,fr355,fr268,fr55,fr67,fr241,fr789],[7332146360,1700277934,-12719917480,2522319904,1723383464,236723076,600,793543452,233159352,176451612,1323260397,82204197,3457314234,3541641384,1130746890,5298113312,6]⟩,⟨[fr859,fr809,fr318,fr860,fr5,fr8,fr58,fr12,fr787,fr846,fr31,fr360,fr248,fr32,fr185,fr67,fr789],[853375715,259966072,-632519148,6942197252,6880141308,400,84491168,529028968,155439568,117634408,1180547128,54802798,2304876156,1022731744,7893335448,2945943180,4]⟩,⟨[fr809,fr318,fr344,fr30,fr87,fr8,fr23,fr12,fr787,fr846,fr31,fr797,fr361,fr362,fr268,fr32,fr789],[11716370200,16294326420,5789947298,662018434,13133093612,600,3599192814,793543452,233159352,176451612,1770820692,2145302367,1897557444,164408394,3457314234,1534097616,6]⟩,⟨[fr809,fr318,fr344,fr87,fr8,fr23,fr12,fr787,fr846,fr31,fr797,fr361,fr362,fr268,fr32,fr67,fr789],[11716370200,16294326420,5789947298,13795112046,600,3599192814,793543452,233159352,176451612,1770820692,2145302367,1897557444,164408394,3457314234,1534097616,662018434,6]⟩,⟨[fr809,fr318,fr344,fr62,fr30,fr87,fr21,fr89,fr8,fr12,fr791,fr787,fr905,fr27,fr268,fr241,fr789],[21679974600,23852868986,8222070757,315682875,2999867739,6033224497,2016737695,2799287997,1800,2380630356,529354836,699478056,3910444101,177542307,10371942702,4184659942,18]⟩,⟨[fr809,fr318,fr30,fr87,fr8,fr23,fr12,fr791,fr787,fr31,fr905,fr904,fr355,fr268,fr32,fr241,fr789],[7332146360,2522319904,1153852420,2269808978,600,9319361612,793543452,176451612,233159352,1770820692,1323260397,1700277934,82204197,3457314234,1534097616,3597835378,6]⟩,⟨[fr809,fr318,fr30,fr89,fr8,fr12,fr791,fr787,fr31,fr222,fr905,fr360,fr268,fr32,fr67,fr241,fr789],[7332146360,-822041970,3423661398,713724010,600,793543452,176451612,233159352,1413958687,1672180937,1323260397,82204197,3457314234,1177235611,1074552896,1925654441,6]⟩,⟨[fr809,fr318,fr344,fr30,fr87,fr8,fr23,fr12,fr791,fr787,fr31,fr905,fr361,fr362,fr268,fr32,fr789],[11716370200,16294326420,5789947298,662018434,13133093612,600,3599192814,793543452,176451612,233159352,1770820692,2145302367,1897557444,164408394,3457314234,1534097616,6]⟩,⟨[fr809,fr318,fr344,fr87,fr8,fr23,fr12,fr791,fr787,fr31,fr905,fr361,fr362,fr268,fr32,fr67,fr789],[11716370200,16294326420,5789947298,13795112046,600,3599192814,793543452,176451612,233159352,1770820692,2145302367,1897557444,164408394,3457314234,1534097616,662018434,6]⟩,⟨[fr906,fr318,fr105,fr344,fr95,fr21,fr319,fr5,fr6,fr8,fr13,fr787,fr830,fr31,fr268,fr241,fr789],[-1556357628,795649366,-2380630356,1907386415,1522456307,3441655624,1484854255,5565923041,560190588,1800,493225182,699478056,529354836,149978640,5879777885,3779214956,18]⟩,⟨[fr907,fr318,fr95,fr21,fr319,fr5,fr97,fr6,fr8,fr58,fr23,fr13,fr787,fr830,fr108,fr908,fr789],[-21521991056,-15157189488,6952437606,5902735640,5653734450,8950851162,973335336,1183615380,3000,3600719398,5347827704,822041970,1165796760,882258060,1322572420,3796993893,30]⟩,⟨[fr909,fr907,fr344,fr95,fr21,fr319,fr798,fr5,fr6,fr8,fr23,fr13,fr830,fr108,fr268,fr241,fr789],[447817563,-4422531472,4622588036,4491742874,9444377024,4423387084,1865274816,15007692138,1893784608,4800,1588474256,1315267152,1411612896,2116115872,14319996830,9512732814,48]⟩,⟨[fr907,fr318,fr344,fr62,fr87,fr21,fr6,fr8,fr787,fr830,fr910,fr108,fr31,fr268,fr67,fr241,fr789],[8345166176,11295010212,4440452354,328816788,11175387162,2355163638,464550225,1200,466318704,352903224,1660070430,529028968,8895927,6914628468,8667611800,1715321916,12]⟩,⟨[fr318,fr344,fr95,fr21,fr319,fr5,fr6,fr8,fr13,fr787,fr830,fr31,fr911,fr788,fr268,fr241,fr789],[795649366,1907386415,1522456307,3441655624,1484854255,5565923041,560190588,1800,493225182,699478056,529354836,149978640,1556357628,824272728,5879777885,3779214956,18]⟩,⟨[fr1,fr29,fr30,fr913,fr7,fr23,fr12,fr914,fr915,fr916,fr31,fr76,fr268,fr32,fr33,fr34,fr912],[3989889372,12534298272,2804091124,651332616,1200,3183803020,2854110492,3882522017,265500684,165935328,2032983858,111886904,4980627852,3715027734,12534490272,12534490272,12]⟩,⟨[fr1,fr38,fr2,fr913,fr6,fr7,fr23,fr11,fr12,fr914,fr915,fr916,fr36,fr268,fr369,fr28,fr912],[3292925718,281364518,1935419570,217110872,334413940,400,2626366496,3018150232,951370164,436111323,88500228,55311776,55943452,1660209284,1122163556,2798883858,4]⟩]
private theorem frk16010:FQ.allOk 16 frc16010=true:=by decide +kernel
@[reducible] private noncomputable def frc16011:List FQ.C:=[⟨[fr29,fr2,fr913,fr370,fr7,fr23,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr912],[1122163556,5297032464,217110872,55943452,400,3885904404,1329963124,3708306072,951370164,436111323,88500228,55311776,1783850602,1660209284,1449436662,559434520,4]⟩,⟨[fr1,fr30,fr2,fr913,fr375,fr6,fr7,fr23,fr24,fr11,fr12,fr914,fr915,fr916,fr268,fr33,fr912],[3008202684,3294516,821556304,217110872,55943452,334413940,400,951357452,559498520,2448704164,951370164,436111323,88500228,55311776,1660209284,1678303560,4]⟩,⟨[fr1,fr30,fr38,fr2,fr913,fr372,fr6,fr7,fr35,fr12,fr914,fr915,fr916,fr31,fr268,fr28,fr912],[1609680384,1122163556,839151780,1184965358,217110872,55943452,160243722,400,83755794,951370164,436111323,88500228,55311776,174170218,1660209284,2433763546,4]⟩,⟨[fr1,fr30,fr2,fr913,fr373,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr912],[1751959292,3366490668,9177883152,651332616,27971726,1200,5091810436,5594537200,2854110492,1308333969,265500684,165935328,3599592514,4980627852,2596350694,1118869040,12]⟩,⟨[fr1,fr30,fr2,fr913,fr374,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr912],[633090252,3366490668,10296752192,651332616,13985863,1200,5091810436,6713406240,2854110492,1308333969,265500684,165935328,4718461554,4980627852,3715219734,559434520,12]⟩,⟨[fr2,fr913,fr43,fr7,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr37,fr268,fr32,fr369,fr28,fr912],[37744797810,2171108720,418752261,4000,35742902360,4305196675,9513701640,4361113230,885002280,553117760,17838506020,140682259,16602092840,14494366620,8407990380,3970946110,40]⟩,⟨[fr1,fr2,fr913,fr44,fr7,fr24,fr12,fr914,fr915,fr916,fr31,fr37,fr268,fr32,fr369,fr68,fr912],[8591621720,24965653480,2171108720,418752261,4000,35526325860,9513701640,4361113230,885002280,553117760,9246884300,140682259,16602092840,5902744900,8407990380,8257371155,40]⟩,⟨[fr1,fr2,fr913,fr45,fr7,fr24,fr12,fr914,fr915,fr916,fr31,fr37,fr268,fr32,fr369,fr68,fr912],[17183243440,49931306960,4342217440,418752261,8000,62677606500,19027403280,8722226460,1770004560,1106235520,18493768600,700116779,33204185680,11805489800,8440935540,18608503615,80]⟩,⟨[fr1,fr2,fr913,fr47,fr7,fr24,fr12,fr914,fr915,fr916,fr31,fr37,fr268,fr32,fr369,fr68,fr912],[64220586400,153901702400,14112206680,418752261,26000,218358550260,61839060660,28347235995,5752514820,3595265440,51729702730,1123810814,107913603460,29992796630,50464414860,50532270550,260]⟩,⟨[fr1,fr2,fr913,fr48,fr7,fr24,fr12,fr914,fr915,fr916,fr31,fr37,fr268,fr32,fr369,fr68,fr912],[120282704080,349519148720,30395522080,418752261,56000,480618471600,133191822960,61055585220,12390031920,7743648640,129456380200,2807056148,232429299760,82638428600,100961774880,119790718780,560]⟩,⟨[fr30,fr2,fr913,fr370,fr7,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr28,fr912],[1122163556,3354080262,217110872,55943452,400,1329963124,643190314,951370164,436111323,88500228,55311776,1783850602,1660209284,1449436662,559434520,1942952202,4]⟩,⟨[fr30,fr2,fr913,fr371,fr375,fr7,fr24,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr68,fr912],[25407602480,71189386760,5427771800,1266261979,132324321,10000,63867290520,23784254100,10902783075,2212505700,1382794400,44596265050,41505232100,36235916550,16632349420,24554587940,100]⟩,⟨[fr1,fr30,fr2,fr913,fr372,fr7,fr24,fr12,fr914,fr915,fr916,fr31,fr37,fr268,fr32,fr68,fr912],[15068618,562729036,3059294384,217110872,27971726,400,2993198066,951370164,436111323,88500228,55311776,1768781984,27971726,1660209284,1434368044,895254616,4]⟩,⟨[fr30,fr2,fr913,fr373,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr68,fr912],[3366490668,9177883152,651332616,27971726,1200,1587891852,7346496492,2854110492,1308333969,265500684,165935328,5351551806,4980627852,4348309986,1118869040,1751959292,12]⟩,⟨[fr30,fr2,fr913,fr374,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr68,fr912],[3366490668,10296752192,651332616,13985863,1200,3825629932,7346496492,2854110492,1308333969,265500684,165935328,5351551806,4980627852,4348309986,559434520,633090252,12]⟩,⟨[fr1,fr2,fr913,fr5,fr6,fr7,fr23,fr11,fr12,fr914,fr915,fr916,fr37,fr268,fr56,fr67,fr912],[3567701204,821556304,217110872,1675009044,334413940,400,2067059976,3567701204,951370164,436111323,88500228,55311776,55943452,1660209284,1678303560,839087780,4]⟩,⟨[fr29,fr38,fr2,fr913,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr39,fr268,fr32,fr40,fr912],[1122163556,839151780,3618728904,217110872,400,1648166324,1122227556,951370164,436111323,88500228,55311776,1783850602,55943452,1660209284,1449436662,487452828,4]⟩,⟨[fr2,fr913,fr43,fr7,fr23,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr46,fr268,fr32,fr369,fr912],[89058778200,4342217440,978186781,8000,24324719980,71485804720,28510277585,19027403280,8722226460,1770004560,1106235520,35677012040,140682259,33204185680,28988733240,21036448530,80]⟩,⟨[fr29,fr2,fr913,fr371,fr7,fr23,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr912],[1122163556,3059294384,217110872,55943452,400,529297284,2448832164,351698952,951370164,436111323,88500228,55311776,1783850602,1660209284,1449436662,559434520,4]⟩,⟨[fr1,fr29,fr2,fr913,fr372,fr6,fr7,fr11,fr35,fr12,fr914,fr915,fr916,fr46,fr268,fr28,fr912],[26937153804,10665495556,4643101138,2388219592,447547616,3678553340,4400,14629594364,4873595050,10465071804,4797224553,973502508,608429536,167830356,18262302124,33484613246,44]⟩,⟨[fr1,fr29,fr2,fr913,fr373,fr6,fr7,fr23,fr11,fr35,fr12,fr914,fr915,fr916,fr268,fr33,fr912],[7346496492,3366490668,9177883152,651332616,27971726,1003241820,1200,16280884836,3989889372,8961027868,2854110492,1308333969,265500684,165935328,4980627852,1118869040,12]⟩,⟨[fr1,fr29,fr2,fr913,fr374,fr6,fr7,fr11,fr35,fr12,fr914,fr915,fr916,fr268,fr33,fr28,fr912],[7346496492,3366490668,1037440734,651332616,13985863,1003241820,1200,3989889372,820585450,2854110492,1308333969,265500684,165935328,4980627852,559434520,9259311458,12]⟩,⟨[fr1,fr2,fr913,fr44,fr69,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr369,fr912],[13331936400,24965653480,2171108720,418752261,140682259,4000,9480629360,30786011180,9513701640,4361113230,885002280,553117760,4506569620,16602092840,1162430220,8407990380,40]⟩,⟨[fr29,fr30,fr2,fr913,fr371,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr912],[770464604,351698952,3059294384,217110872,55943452,400,529297284,2448832164,951370164,436111323,88500228,55311776,1783850602,1660209284,1449436662,559434520,4]⟩]
private theorem frk16011:FQ.allOk 16 frc16011=true:=by decide +kernel
@[reducible] private noncomputable def frc16012:List FQ.C:=[⟨[fr30,fr2,fr913,fr372,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr46,fr268,fr32,fr28,fr912],[10665495556,37372155448,2388219592,447547616,4400,11583801012,26937153804,10465071804,4797224553,973502508,608429536,19622356622,167830356,18262302124,15943803282,755558936,44]⟩,⟨[fr29,fr30,fr2,fr913,fr373,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr912],[1751959292,1614531376,9177883152,651332616,27971726,1200,1587891852,7346496492,2854110492,1308333969,265500684,165935328,5351551806,4980627852,4348309986,1118869040,12]⟩,⟨[fr29,fr30,fr2,fr913,fr374,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr912],[633090252,2733400416,10296752192,651332616,13985863,1200,3825629932,7346496492,2854110492,1308333969,265500684,165935328,5351551806,4980627852,4348309986,559434520,12]⟩,⟨[fr30,fr2,fr913,fr45,fr7,fr23,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr46,fr268,fr32,fr912],[10665495556,38127714384,2388219592,447547616,4400,13094918884,26937153804,755558936,10465071804,4797224553,973502508,608429536,19622356622,167830356,18262302124,15943803282,44]⟩,⟨[fr1,fr2,fr913,fr47,fr7,fr24,fr12,fr914,fr915,fr916,fr31,fr46,fr268,fr32,fr369,fr40,fr912],[126959007120,292506932880,27138859000,978186781,50000,369424217870,118921270500,54513915375,11062528500,6913972000,96022318130,1123810814,207526160500,54220575630,129032336360,67785468230,500]⟩,⟨[fr1,fr29,fr2,fr913,fr370,fr7,fr23,fr35,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr912],[1329963124,1122163556,5297032464,217110872,55943452,400,6545830652,5038269196,951370164,436111323,88500228,55311776,453887478,1660209284,119473538,559434520,4]⟩,⟨[fr30,fr2,fr913,fr372,fr7,fr23,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr46,fr268,fr32,fr912],[10665495556,38127714384,2388219592,447547616,4400,13094918884,26937153804,755558936,10465071804,4797224553,973502508,608429536,19622356622,167830356,18262302124,15943803282,44]⟩,⟨[fr1,fr2,fr913,fr48,fr7,fr24,fr12,fr914,fr915,fr916,fr31,fr46,fr268,fr32,fr369,fr40,fr912],[17183243440,49931306960,4342217440,75245137,8000,60492385380,19027403280,8722226460,1770004560,1106235520,18493768600,215927396,33204185680,11805489800,20283997160,11869008780,80]⟩,⟨[fr1,fr29,fr2,fr913,fr370,fr7,fr35,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr28,fr912],[1329963124,1122163556,2024117138,217110872,55943452,400,1765353870,951370164,436111323,88500228,55311776,453887478,1660209284,119473538,559434520,3272915326,4]⟩,⟨[fr2,fr913,fr43,fr7,fr23,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr57,fr268,fr32,fr369,fr912],[65387261060,3256663080,698469521,6000,16133306100,56427998720,18393210185,14270552460,6541669845,1327503420,829676640,26757759030,140682259,24903139260,21741549930,16832453340,60]⟩,⟨[fr1,fr29,fr2,fr913,fr375,fr6,fr7,fr23,fr24,fr11,fr12,fr914,fr915,fr916,fr268,fr33,fr912],[3004908168,3294516,821556304,217110872,55943452,334413940,400,944768420,562793036,2442115132,951370164,436111323,88500228,55311776,1660209284,1678303560,4]⟩,⟨[fr29,fr2,fr913,fr372,fr7,fr23,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr57,fr268,fr32,fr912],[5610817780,18093644520,1085554360,195802082,2000,8240831620,12244160820,6373829550,4756850820,2180556615,442501140,276558880,8919253010,83915178,8301046420,7247183310,20]⟩,⟨[fr29,fr2,fr913,fr373,fr7,fr23,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr268,fr32,fr33,fr912],[3366490668,9177883152,651332616,27971726,1200,1587891852,7346496492,1614531376,2854110492,1308333969,265500684,165935328,5351551806,4980627852,4348309986,1118869040,12]⟩,⟨[fr1,fr2,fr913,fr44,fr6,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr57,fr268,fr369,fr912],[23514961075,37448480220,3256663080,698469521,1773411145,6000,21255056990,46882428065,14270552460,6541669845,1327503420,829676640,3242797955,140682259,24903139260,16832453340,60]⟩,⟨[fr30,fr2,fr913,fr372,fr7,fr23,fr24,fr12,fr914,fr915,fr916,fr31,fr57,fr268,fr32,fr28,fr912],[5610817780,17330632750,1085554360,195802082,2000,6714808080,12244160820,4756850820,2180556615,442501140,276558880,8919253010,83915178,8301046420,7247183310,763011770,20]⟩,⟨[fr30,fr2,fr913,fr45,fr7,fr23,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr57,fr268,fr32,fr912],[5610817780,18093644520,1085554360,195802082,2000,8240831620,12244160820,763011770,4756850820,2180556615,442501140,276558880,8919253010,83915178,8301046420,7247183310,20]⟩,⟨[fr1,fr2,fr913,fr47,fr7,fr24,fr12,fr914,fr915,fr916,fr31,fr57,fr268,fr32,fr369,fr40,fr912],[95589796760,223204317640,20625532840,698469521,38000,291101465070,90380165580,41430575685,8407521660,5254618720,73876010430,1123810814,157719881980,42106686130,106605537820,59158869390,380]⟩,⟨[fr30,fr2,fr913,fr372,fr7,fr23,fr24,fr35,fr12,fr914,fr915,fr916,fr31,fr57,fr268,fr32,fr912],[5610817780,18093644520,1085554360,195802082,2000,8240831620,12244160820,763011770,4756850820,2180556615,442501140,276558880,8919253010,83915178,8301046420,7247183310,20]⟩,⟨[fr1,fr2,fr913,fr48,fr7,fr24,fr12,fr914,fr915,fr916,fr31,fr57,fr268,fr32,fr369,fr40,fr912],[171832434400,499313069600,43422174400,698469521,80000,629755504340,190274032800,87222264600,17700045600,11062355200,184937686000,2807056148,332041856800,118054898000,224432711200,137043916460,800]⟩,⟨[fr62,fr1,fr21,fr2,fr913,fr7,fr23,fr24,fr35,fr12,fr914,fr915,fr916,fr73,fr27,fr268,fr912],[28283419,10045760,446300844,7296035472,217110872,400,8347008268,1086115917,2244319528,951370164,769278491,88500228,55311776,686336151,83603485,1660209284,4]⟩,⟨[fr62,fr29,fr95,fr927,fr38,fr913,fr7,fr12,fr915,fr920,fr31,fr926,fr268,fr32,fr185,fr67,fr912],[335660712,2209273652,3171181288,26070266240,13202963476,651332616,1200,2854110492,265500684,165935328,5351551806,4483098811,1809446564,4348309986,5240366316,13979253280,12]⟩,⟨[fr95,fr927,fr38,fr913,fr5,fr7,fr12,fr915,fr920,fr31,fr926,fr37,fr268,fr32,fr185,fr67,fr912],[2499859864,31440837632,13202963476,651332616,2489976316,1200,2854110492,265500684,165935328,5351551806,4483098811,167830356,2480767988,4348309986,10134925664,15685035864,12]⟩,⟨[fr95,fr927,fr38,fr913,fr5,fr7,fr12,fr915,fr920,fr31,fr926,fr46,fr268,fr32,fr185,fr67,fr912],[3059294384,34238010232,10405790876,651332616,1371107276,1200,2854110492,265500684,165935328,5351551806,5462109221,167830356,1921333468,4348309986,7897187584,15685035864,12]⟩,⟨[fr95,fr927,fr38,fr913,fr5,fr7,fr12,fr915,fr920,fr31,fr926,fr57,fr268,fr32,fr185,fr67,fr912],[1206242968,11226191904,3655075132,217110872,84079412,400,951370164,88500228,55311776,1783850602,1867322617,55943452,453966316,1449436662,1886483168,5228345288,4]⟩]
private theorem frk16012:FQ.allOk 16 frc16012=true:=by decide +kernel
@[reducible] private noncomputable def frc16013:List FQ.C:=[⟨[fr913,fr5,fr7,fr12,fr323,fr336,fr915,fr920,fr923,fr926,fr27,fr268,fr928,fr185,fr81,fr67,fr912],[217110872,1563122140,400,951370164,6204807420,559434520,88500228,55311776,1329963124,61628533,111886904,1660209284,113133676,6711455040,8653639584,3618664904,4]⟩,⟨[fr913,fr4,fr5,fr7,fr12,fr336,fr915,fr920,fr921,fr27,fr930,fr268,fr185,fr173,fr67,fr777,fr912],[108555436,4991801354,116579508,200,475685082,279717260,44250114,27655888,197059657,55943452,56566838,830104642,3355727520,1337549758,2474314014,4326819792,2]⟩,⟨[fr913,fr4,fr5,fr7,fr12,fr336,fr915,fr920,fr922,fr923,fr27,fr930,fr268,fr185,fr173,fr777,fr912],[217110872,5034974680,5181787044,400,951370164,559434520,88500228,55311776,843037693,4948628028,111886904,113133676,1660209284,6711455040,2675099516,8653639584,4]⟩,⟨[fr95,fr30,fr89,fr940,fr6,fr8,fr13,fr941,fr942,fr31,fr926,fr946,fr943,fr944,fr268,fr67,fr945],[646808448,661936216,3462285032,217110872,281705854,400,111886904,6587110208,88500228,52708086,1447746727,4214509652,55311776,951370164,1013400836,5508042548,4]⟩,⟨[fr947,fr95,fr30,fr89,fr940,fr96,fr5,fr6,fr8,fr13,fr948,fr942,fr944,fr268,fr114,fr67,fr945],[2372600556,646808448,556520044,3567701204,217110872,51078563,4109093480,334413940,400,111886904,55311776,88500228,951370164,1013400836,1841909096,3135441992,4]⟩,⟨[fr961,fr141,fr95,fr3,fr5,fr6,fr8,fr12,fr13,fr962,fr963,fr964,fr268,fr185,fr40,fr298,fr945],[698319815,-374461787,10500,891925301,319601282,83603485,100,237842541,27971726,22125057,13827944,54277718,415041821,1677821760,485085336,485074836,1]⟩,⟨[fr961,fr141,fr418,fr95,fr6,fr8,fr23,fr12,fr13,fr962,fr122,fr963,fr964,fr55,fr67,fr40,fr945],[698319815,455621855,1141493568,415052321,83603485,100,490936112,237842541,27971726,22125057,127147647,13827944,54277718,891925301,1084378936,292631701,1]⟩,⟨[fr961,fr141,fr30,fr8,fr12,fr13,fr323,fr187,fr73,fr962,fr963,fr964,fr268,fr185,fr81,fr67,fr945],[698319815,110623549,165484054,100,237842541,27971726,1377031637,83603485,891925301,22125057,13827944,54277718,415052321,1512379706,485106336,1377010637,1]⟩,⟨[fr961,fr190,fr141,fr95,fr5,fr6,fr8,fr12,fr13,fr421,fr962,fr963,fr964,fr268,fr55,fr67,fr945],[698319815,1031055312,-51078563,161702112,888143359,83603485,100,237842541,27971726,1053627413,22125057,13827944,54277718,253350209,891925301,323383224,1]⟩]
private theorem frk16013:FQ.allOk 16 frc16013=true:=by decide +kernel
@[reducible] private noncomputable def frc17000:List FQ.C:=[⟨[fr84,fr85,fr86,fr30,fr87,fr88,fr89,fr90,fr5,fr6,fr8,fr13,fr15,fr91,fr92,fr93,fr94],[1659267,69487460,108601204,3827218499,385445435,1659267,2676727827,212295936,5789704749,135003600,400,101911349,3456519644,3031067036,2675068560,232536632,4]⟩,⟨[fr85,fr86,fr99,fr95,fr88,fr90,fr5,fr97,fr6,fr8,fr100,fr23,fr35,fr13,fr15,fr101,fr93,fr94],[347437300,543006020,11056272716,8704017292,4469509380,1061479680,10561016564,8704017292,675018000,2000,6586763336,4830323408,1918930840,517853080,12644458052,579767521,1162683160,20]⟩,⟨[fr85,fr99,fr95,fr88,fr90,fr5,fr97,fr6,fr8,fr100,fr23,fr35,fr13,fr15,fr98,fr101,fr93,fr94],[347437300,11056272716,8704017292,4469509380,1061479680,10561016564,8704017292,675018000,2000,6586763336,4830323408,1918930840,517853080,12644458052,543006020,1122773541,1162683160,20]⟩,⟨[fr19,fr99,fr95,fr88,fr90,fr5,fr97,fr6,fr8,fr100,fr23,fr35,fr13,fr15,fr102,fr98,fr93,fr94],[2165085441,11056272716,8704017292,4469509380,1061479680,10561016564,8704017292,675018000,2000,6586763336,4830323408,1918930840,517853080,12644458052,347437300,543006020,1162683160,20]⟩,⟨[fr19,fr105,fr99,fr95,fr88,fr90,fr5,fr97,fr6,fr8,fr100,fr23,fr35,fr13,fr102,fr98,fr106,fr94],[2165085441,-1162683160,11056272716,8704017292,4469509380,1061479680,10561016564,8704017292,675018000,2000,6586763336,4830323408,1918930840,517853080,347437300,543006020,12644458052,20]⟩,⟨[fr19,fr107,fr99,fr95,fr88,fr90,fr5,fr97,fr6,fr8,fr100,fr23,fr35,fr13,fr102,fr98,fr108,fr94],[6495256323,-36770690996,33168818148,26112051876,13408528140,3184439040,31683049692,26112051876,2025054000,6000,19760290008,14490970224,5756792520,1553559240,1042311900,1629018060,1162683160,60]⟩,⟨[fr19,fr99,fr95,fr88,fr90,fr5,fr97,fr6,fr8,fr100,fr23,fr35,fr13,fr102,fr98,fr109,fr110,fr94],[2165085441,11056272716,8704017292,4469509380,1061479680,10561016564,8704017292,675018000,2000,6586763336,4830323408,1918930840,517853080,347437300,543006020,11481774892,1162683160,20]⟩,⟨[fr84,fr111,fr30,fr87,fr88,fr89,fr90,fr5,fr6,fr8,fr98,fr75,fr113,fr93,fr114,fr116,fr94],[103570616,373805688,3555324160,861162472,103570616,2370993780,212295936,8540411224,135003600,400,108601204,852988253,69487460,232536632,1893617476,4254003224,4]⟩,⟨[fr84,fr111,fr30,fr87,fr88,fr89,fr90,fr5,fr6,fr8,fr117,fr98,fr118,fr93,fr114,fr116,fr94],[103570616,373805688,3555324160,861162472,103570616,2370993780,212295936,8540411224,135003600,400,69487460,108601204,644525873,232536632,1893617476,4254003224,4]⟩,⟨[fr84,fr111,fr30,fr87,fr88,fr89,fr90,fr5,fr6,fr8,fr102,fr98,fr119,fr93,fr114,fr116,fr94],[103570616,373805688,3555324160,861162472,103570616,2370993780,212295936,8540411224,135003600,400,69487460,108601204,644525873,232536632,1893617476,4254003224,4]⟩,⟨[fr95,fr87,fr89,fr5,fr97,fr6,fr8,fr9,fr12,fr13,fr15,fr120,fr121,fr31,fr122,fr125,fr126,fr94],[1312153923,575679252,3738585626,1532729678,1312153923,60518992,600,318443904,348804948,155355924,7867041554,162901806,104231190,141986408,193423993,2764068179,2764068179,6]⟩,⟨[fr95,fr87,fr89,fr5,fr97,fr6,fr8,fr12,fr13,fr15,fr127,fr128,fr129,fr31,fr122,fr125,fr131,fr94],[1312153923,575679252,3738585626,1532729678,1312153923,60518992,600,348804948,155355924,7867041554,162901806,318443904,104231190,141986408,193423993,2764068179,2764068179,6]⟩,⟨[fr95,fr87,fr89,fr5,fr97,fr6,fr8,fr12,fr13,fr15,fr127,fr128,fr31,fr122,fr132,fr125,fr134,fr94],[1312153923,575679252,3738585626,1532729678,1312153923,60518992,600,348804948,155355924,7867041554,162901806,318443904,141986408,193423993,104231190,2764068179,2764068179,6]⟩,⟨[fr70,fr158,fr95,fr87,fr88,fr159,fr160,fr97,fr6,fr8,fr9,fr23,fr12,fr13,fr15,fr98,fr161,fr94],[849015335,-2627252790,839449038,2117137082,893901876,2079991234,1733350914,4306150866,135003600,400,212295936,6411187738,232536632,103570616,3128351472,108601204,69487460,4]⟩,⟨[fr164,fr158,fr165,fr160,fr90,fr5,fr97,fr6,fr8,fr100,fr12,fr13,fr15,fr120,fr71,fr166,fr55,fr94],[847993475,-4314264878,4393504864,3445525514,424591872,887125320,6891051028,270007200,800,868739364,465073264,207141232,4376221540,217202408,138974920,4213097850,5363411256,8]⟩,⟨[fr164,fr135,fr158,fr95,fr87,fr88,fr90,fr5,fr97,fr8,fr35,fr12,fr13,fr120,fr71,fr174,fr31,fr94],[595373731,1555065468,-2411698428,3815055308,3001233424,2411698428,636887808,13559908564,3815055308,1200,5186900416,697609896,310711848,325803612,208462380,7036775336,405010800,12]⟩,⟨[fr175,fr158,fr95,fr88,fr160,fr5,fr97,fr6,fr8,fr9,fr23,fr35,fr12,fr13,fr15,fr176,fr25,fr94],[2165085441,-11056272716,2117253956,4469509380,6586763336,3974253228,15290780628,675018000,2000,1061479680,4830323408,8505694176,1162683160,517853080,11481774892,543006020,347437300,20]⟩,⟨[fr182,fr158,fr95,fr90,fr5,fr97,fr8,fr23,fr35,fr12,fr13,fr187,fr188,fr15,fr16,fr127,fr173,fr94],[2165085441,-11056272716,8704017292,1061479680,10561016564,8704017292,2000,360814028,1918930840,1162683160,517853080,675018000,11056272716,11481774892,347437300,543006020,13408528140,20]⟩,⟨[fr182,fr189,fr190,fr158,fr95,fr87,fr90,fr5,fr97,fr6,fr8,fr12,fr13,fr15,fr16,fr127,fr55,fr94],[2165085441,-11056272716,-2279744868,-11056272716,8704017292,1918930840,1061479680,12479947404,8704017292,675018000,2000,1162683160,517853080,11481774892,347437300,543006020,13408528140,20]⟩,⟨[fr191,fr135,fr158,fr192,fr88,fr8,fr9,fr100,fr12,fr13,fr193,fr117,fr194,fr195,fr185,fr67,fr94],[-2324680923,777093764,15108629496,8954656888,2344196628,1200,636887808,9917408040,697609896,209459148,325803612,208462380,101252700,17490619452,18328956456,6878340560,12]⟩,⟨[fr191,fr135,fr158,fr218,fr5,fr8,fr9,fr35,fr12,fr193,fr117,fr194,fr219,fr185,fr55,fr220,fr94],[13210439275,48078597360,13408528140,177605367860,202068007024,4000,2122959360,17246389820,2325366320,1086012040,694874600,2681705628,9376786512,68910510280,18753573024,1645999468,40]⟩,⟨[fr191,fr135,fr158,fr87,fr8,fr9,fr23,fr12,fr193,fr117,fr221,fr222,fr194,fr219,fr223,fr55,fr94],[-17159464211,65738288424,1035706160,49656203348,800,424591872,35874101292,465073264,217202408,138974920,18145640908,14853641972,207141232,558557728,56853130436,4409114392,8]⟩,⟨[fr191,fr135,fr158,fr218,fr5,fr8,fr9,fr35,fr12,fr193,fr117,fr221,fr194,fr219,fr185,fr55,fr94],[703794127,3161860268,517853080,8707539712,12306003256,400,212295936,2547638716,232536632,108601204,69487460,1645999468,103570616,279278864,6891051028,2204557196,4]⟩,⟨[fr191,fr135,fr158,fr87,fr8,fr9,fr23,fr12,fr13,fr193,fr117,fr221,fr222,fr194,fr223,fr55,fr94],[-6965151173,26166451476,168754500,20673828572,400,212295936,13782777544,232536632,69819716,108601204,69487460,8269893720,5925697092,33750900,24761030128,2344196628,4]⟩]
private theorem frk17000:FQ.allOk 17 frc17000=true:=by decide +kernel
@[reducible] private noncomputable def frc17001:List FQ.C:=[⟨[fr191,fr135,fr158,fr218,fr5,fr8,fr9,fr35,fr12,fr193,fr117,fr221,fr194,fr224,fr185,fr55,fr94],[703794127,3161860268,517853080,8707539712,12306003256,400,212295936,2547638716,232536632,108601204,69487460,1645999468,103570616,279278864,6891051028,2204557196,4]⟩,⟨[fr191,fr135,fr158,fr84,fr218,fr5,fr8,fr9,fr35,fr12,fr193,fr117,fr221,fr229,fr185,fr55,fr94],[393082279,2333295340,103570616,103570616,4150432608,4123924592,400,212295936,2961921180,232536632,108601204,69487460,2474564396,135003600,6891051028,2411698428,4]⟩,⟨[fr191,fr135,fr158,fr192,fr84,fr8,fr9,fr12,fr188,fr193,fr117,fr194,fr184,fr230,fr185,fr173,fr94],[-197517089663,611481799172,1240421799976,543350459556,1641861860,57200,30358318848,33252738376,457115121692,15529972172,9936706780,13168736228,665717424580,33369430112,985420297004,251796542524,572]⟩,⟨[fr135,fr192,fr84,fr218,fr231,fr5,fr8,fr9,fr12,fr188,fr193,fr117,fr222,fr184,fr185,fr173,fr94],[2866362899,4700399734,647316350,16113146825,843772500,1198956173,2500,1326849600,1453353950,14748515552,678757525,434296625,2094874665,11936128964,43069068925,16760660175,25]⟩,⟨[fr191,fr135,fr158,fr84,fr5,fr8,fr9,fr35,fr12,fr193,fr117,fr186,fr222,fr194,fr185,fr173,fr94],[-4572665365,35558401532,1192871080,349098580,5773867420,2000,1061479680,31041004524,1162683160,543006020,347437300,16658258188,5635472208,168754500,34455255140,11720983140,20]⟩,⟨[fr191,fr158,fr240,fr8,fr9,fr100,fr23,fr12,fr15,fr193,fr117,fr31,fr195,fr32,fr67,fr241,fr94],[-437384641,-4323457856,103570616,400,212295936,4323457856,22447403724,232536632,6520761604,108601204,69487460,1340852814,13299823772,1205849214,12916037604,7334613688,4]⟩,⟨[fr191,fr135,fr158,fr242,fr5,fr8,fr9,fr35,fr12,fr193,fr117,fr221,fr31,fr243,fr32,fr185,fr94],[-955237721,7726575340,2800210616,2282357536,5159630752,400,212295936,2029785636,232536632,108601204,69487460,3928357004,1340852814,51785308,1205849214,6891051028,4]⟩,⟨[fr191,fr135,fr158,fr192,fr5,fr8,fr9,fr12,fr250,fr193,fr117,fr221,fr31,fr251,fr32,fr185,fr94],[-955237721,5514532876,6118274312,2212042464,1351388760,400,212295936,232536632,378236540,108601204,69487460,610293308,1340852814,51785308,1205849214,8304993728,4]⟩,⟨[fr191,fr135,fr158,fr192,fr87,fr8,fr9,fr35,fr12,fr193,fr117,fr31,fr252,fr253,fr32,fr185,fr94],[-1473090801,7869553764,10871392260,3999846216,6839907896,400,212295936,3332548596,232536632,108601204,69487460,1340852814,1645999468,103570616,1205849214,51143132,4]⟩,⟨[fr191,fr135,fr189,fr190,fr158,fr87,fr5,fr6,fr8,fr9,fr12,fr193,fr117,fr243,fr55,fr241,fr94],[-2865713163,15323012012,2918715604,-23579923868,4472274844,1151358504,5854821148,405010800,1200,636887808,697609896,325803612,208462380,155355924,8045116884,10775429612,12]⟩,⟨[fr135,fr192,fr84,fr88,fr90,fr8,fr100,fr23,fr12,fr98,fr259,fr119,fr194,fr195,fr67,fr241,fr94],[904555084,305399756,69819716,781398876,212295936,400,373374608,17386533544,232536632,108601204,69487460,914533073,33750900,5979036196,5051276056,5874046424,4]⟩,⟨[fr135,fr158,fr192,fr84,fr88,fr90,fr5,fr8,fr35,fr12,fr98,fr259,fr221,fr119,fr194,fr185,fr94],[5318418844,5874046424,2138957028,69819716,781398876,212295936,373374608,400,3403076856,232536632,108601204,69487460,641759444,914533073,33750900,6109652152,4]⟩,⟨[fr135,fr158,fr192,fr90,fr242,fr5,fr8,fr23,fr12,fr98,fr259,fr31,fr119,fr243,fr32,fr241,fr94],[15323012012,6239631944,883678550,636887808,2035037054,5854821148,1200,7218988748,697609896,325803612,208462380,4022558442,2865713163,155355924,3617547642,6973035458,12]⟩,⟨[fr135,fr158,fr87,fr89,fr90,fr5,fr8,fr12,fr98,fr259,fr31,fr222,fr119,fr251,fr32,fr241,fr94],[15323012012,-1553559240,962955628,3442128072,636887808,2747702668,1200,697609896,325803612,208462380,2301494406,3012917042,2865713163,155355924,1896483606,4843796966,12]⟩,⟨[fr135,fr158,fr192,fr87,fr90,fr5,fr8,fr35,fr12,fr98,fr259,fr31,fr119,fr252,fr253,fr32,fr94],[7869553764,10871392260,3999846216,6891051028,212295936,51143132,400,3281405464,232536632,108601204,69487460,1340852814,1473090801,1645999468,103570616,1205849214,4]⟩,⟨[fr135,fr158,fr192,fr84,fr87,fr88,fr89,fr90,fr5,fr8,fr12,fr102,fr98,fr260,fr194,fr241,fr94],[132045638796,135300447788,48990354424,1885132332,65794084792,18112119316,8956951008,5731990272,78860849544,10800,6278489064,1876161420,2932232508,24692392971,911274300,23298805660,108]⟩,⟨[fr135,fr158,fr192,fr90,fr242,fr5,fr8,fr23,fr12,fr102,fr98,fr31,fr260,fr243,fr32,fr241,fr94],[15323012012,6239631944,883678550,636887808,2035037054,5854821148,1200,7218988748,697609896,208462380,325803612,4022558442,2865713163,155355924,3617547642,6973035458,12]⟩,⟨[fr135,fr158,fr192,fr90,fr5,fr8,fr100,fr12,fr250,fr102,fr98,fr31,fr260,fr251,fr32,fr185,fr94],[45969036036,55064468808,20823822138,1910663424,6364712414,3600,2746319886,2092829688,1878395590,625387140,977410836,12067675326,8597139489,466067772,10852642926,73219210282,36]⟩,⟨[fr135,fr158,fr192,fr87,fr90,fr5,fr8,fr35,fr12,fr102,fr98,fr31,fr260,fr252,fr253,fr32,fr94],[7869553764,10871392260,3999846216,6891051028,212295936,51143132,400,3281405464,232536632,69487460,108601204,1340852814,1473090801,1645999468,103570616,1205849214,4]⟩,⟨[fr261,fr158,fr105,fr95,fr88,fr160,fr90,fr5,fr97,fr6,fr8,fr23,fr35,fr13,fr176,fr25,fr262,fr94],[-12644458052,-11056272716,-1162683160,2117253956,4469509380,6586763336,1061479680,3974253228,15290780628,675018000,2000,4830323408,8505694176,517853080,543006020,347437300,2165085441,20]⟩,⟨[fr263,fr261,fr158,fr105,fr95,fr88,fr160,fr5,fr97,fr6,fr8,fr9,fr23,fr35,fr13,fr176,fr25,fr94],[2165085441,-12644458052,-11056272716,-1162683160,2117253956,4469509380,6586763336,3974253228,15290780628,675018000,2000,1061479680,4830323408,8505694176,517853080,543006020,347437300,20]⟩,⟨[fr261,fr158,fr105,fr192,fr88,fr90,fr5,fr8,fr35,fr13,fr176,fr25,fr264,fr194,fr185,fr241,fr94],[11739896836,12764432868,-697609896,4867455332,2344196628,636887808,9917408040,1200,6525077336,209459148,325803612,208462380,2324680923,101252700,8952169944,2344196628,12]⟩,⟨[fr261,fr158,fr105,fr192,fr90,fr242,fr5,fr8,fr23,fr176,fr25,fr264,fr31,fr243,fr32,fr241,fr94],[14625402116,6239631944,-697609896,883678550,636887808,2035037054,5854821148,1200,7218988748,325803612,208462380,2865713163,4022558442,155355924,3617547642,6973035458,12]⟩,⟨[fr261,fr158,fr105,fr192,fr90,fr5,fr8,fr100,fr250,fr176,fr25,fr264,fr31,fr251,fr32,fr185,fr94],[43876206348,55064468808,-2092829688,20823822138,1910663424,6364712414,3600,2746319886,1878395590,977410836,625387140,8597139489,12067675326,466067772,10852642926,73219210282,36]⟩]
private theorem frk17001:FQ.allOk 17 frc17001=true:=by decide +kernel
@[reducible] private noncomputable def frc17002:List FQ.C:=[⟨[fr261,fr158,fr105,fr192,fr87,fr90,fr8,fr35,fr176,fr25,fr264,fr31,fr252,fr253,fr32,fr185,fr94],[7637017132,10871392260,-232536632,3999846216,6839907896,212295936,400,3332548596,108601204,69487460,1473090801,1340852814,1645999468,103570616,1205849214,51143132,4]⟩,⟨[fr261,fr189,fr190,fr158,fr105,fr84,fr87,fr90,fr5,fr6,fr8,fr176,fr25,fr264,fr55,fr241,fr94],[9654012548,1675868212,-23890635716,1986580060,-697609896,310711848,1462070352,636887808,3058414516,405010800,1200,325803612,208462380,1933577619,8045116884,10775429612,12]⟩,⟨[fr107,fr158,fr95,fr88,fr160,fr90,fr5,fr97,fr6,fr8,fr23,fr35,fr13,fr176,fr25,fr108,fr265,fr94],[-36770690996,-33168818148,6351761868,13408528140,19760290008,3184439040,11922759684,45872341884,2025054000,6000,14490970224,25517082528,1553559240,1629018060,1042311900,1162683160,6495256323,60]⟩,⟨[fr266,fr107,fr192,fr95,fr88,fr5,fr97,fr6,fr8,fr9,fr11,fr35,fr13,fr176,fr25,fr108,fr241,fr94],[-129884247,-159013592,2996447928,4988847198,8989343784,16951403352,4988847198,810021600,2400,1273775616,10877797584,5299164936,621423696,651607224,416924760,465073264,3100393398,24]⟩,⟨[fr107,fr158,fr192,fr84,fr87,fr88,fr89,fr90,fr5,fr8,fr176,fr25,fr267,fr108,fr31,fr241,fr94],[88978942620,86834155388,34477467424,2796406632,47636100592,19394653516,6931897008,5731990272,27525730644,10800,2932232508,1876161420,17402198571,2092829688,3645097200,28023931660,108]⟩,⟨[fr158,fr95,fr88,fr90,fr5,fr97,fr6,fr8,fr100,fr23,fr35,fr13,fr176,fr25,fr110,fr93,fr241,fr94],[-528271154,437384641,446950938,106147968,1633457774,437384641,67501800,200,81320216,1637744576,191893084,51785308,54300602,34743730,109733570,6534746,721695147,2]⟩,⟨[fr95,fr21,fr5,fr6,fr8,fr9,fr58,fr23,fr35,fr12,fr13,fr15,fr121,fr122,fr310,fr268,fr126,fr304],[1082235036,1240863586,656503620,242904450,600,230143692,1867912490,994661830,8098632870,847506012,164859162,3411830988,209464710,1412726358,777194019,2247743334,777194019,6]⟩,⟨[fr95,fr21,fr5,fr6,fr8,fr58,fr23,fr35,fr12,fr13,fr15,fr128,fr129,fr122,fr310,fr268,fr131,fr304],[1082235036,1240863586,656503620,242904450,600,1867912490,994661830,8098632870,847506012,164859162,3411830988,230143692,209464710,1412726358,777194019,2247743334,777194019,6]⟩,⟨[fr95,fr21,fr5,fr6,fr8,fr58,fr23,fr35,fr12,fr13,fr15,fr128,fr122,fr310,fr132,fr268,fr134,fr304],[1082235036,1240863586,656503620,242904450,600,1867912490,994661830,8098632870,847506012,164859162,3411830988,230143692,1412726358,777194019,209464710,2247743334,777194019,6]⟩,⟨[fr315,fr95,fr21,fr5,fr6,fr8,fr9,fr58,fr23,fr35,fr13,fr106,fr122,fr310,fr93,fr150,fr268,fr304],[209464710,1082235036,1240863586,656503620,242904450,600,81343803,1867912490,994661830,8098632870,164859162,4259337000,1412726358,777194019,847506012,148799889,2247743334,6]⟩,⟨[fr386,fr99,fr95,fr88,fr387,fr5,fr6,fr8,fr100,fr23,fr13,fr388,fr389,fr101,fr390,fr268,fr67,fr391],[1538371020,31348652328,24861108036,12612065540,53642400,20977058988,2448997860,6000,18736586788,9694091384,1650116700,46673047236,3153536640,3181861383,7495901100,8007857724,81069608460,60]⟩,⟨[fr84,fr392,fr30,fr88,fr89,fr387,fr5,fr6,fr8,fr389,fr396,fr397,fr390,fr268,fr114,fr67,fr116,fr391],[110007780,1014098160,4521762872,110007780,2192389768,3576160,5824806696,163266524,400,210235776,102558068,528920865,499726740,2191264384,1068283828,4280534624,4202404812,4]⟩,⟨[fr84,fr392,fr30,fr88,fr89,fr387,fr5,fr6,fr8,fr393,fr389,fr398,fr390,fr268,fr114,fr67,fr116,fr391],[110007780,1014098160,4521762872,110007780,2192389768,3576160,5824806696,163266524,400,102558068,210235776,528920865,499726740,2191264384,1068283828,4280534624,4202404812,4]⟩,⟨[fr141,fr95,fr87,fr89,fr399,fr8,fr9,fr12,fr13,fr388,fr400,fr31,fr122,fr125,fr268,fr402,fr67,fr391],[124600503,216752904,196299606,548970015,52558944,100,894040,124931685,27501945,1349589154,25639517,40816631,23439717,435397949,331063192,435397949,1547459747,1]⟩,⟨[fr141,fr95,fr87,fr89,fr8,fr10,fr12,fr13,fr388,fr403,fr404,fr31,fr122,fr125,fr268,fr406,fr67,fr391],[124600503,216752904,196299606,548970015,100,52558944,124931685,27501945,1349589154,894040,25639517,40816631,23439717,435397949,331063192,435397949,1547459747,1]⟩,⟨[fr141,fr95,fr87,fr89,fr8,fr12,fr13,fr388,fr407,fr403,fr31,fr122,fr408,fr125,fr268,fr410,fr67,fr391],[124600503,216752904,196299606,548970015,100,124931685,27501945,1349589154,52558944,894040,40816631,23439717,25639517,435397949,331063192,435397949,1547459747,1]⟩,⟨[fr411,fr141,fr30,fr3,fr8,fr12,fr13,fr323,fr188,fr412,fr413,fr408,fr194,fr268,fr185,fr81,fr67,fr391],[1568010568,2463022852,364906508,1706080488,400,499726740,69191149,4923143002,204083155,210235776,3576160,102558068,40816631,2191264384,6459253912,5331309312,3494476921,4]⟩,⟨[fr141,fr426,fr95,fr89,fr3,fr5,fr8,fr13,fr423,fr136,fr31,fr125,fr390,fr427,fr428,fr268,fr67,fr391],[514439811,76918551,720577863,623103995,1023806050,287772767,300,82505835,763245549,806352434,122449893,391114605,374795055,2682120,157676832,922870425,3029674373,3]⟩,⟨[fr378,fr158,fr95,fr88,fr159,fr160,fr97,fr8,fr9,fr23,fr12,fr13,fr388,fr389,fr432,fr31,fr67,fr391],[4212965719,-15203748732,2670577116,5123720140,2871888228,10080028592,7491783612,2800,25033120,8357020032,3498087180,770054460,19431423488,1471650432,717906476,1142865668,27752455356,28]⟩,⟨[fr438,fr158,fr439,fr95,fr160,fr387,fr5,fr6,fr8,fr12,fr13,fr388,fr389,fr440,fr185,fr55,fr67,fr391],[650583349,-1845740850,3890132434,691047068,1845740850,7152320,4352994172,326533048,800,999453480,220015560,555460564,420471552,205116136,3501169168,5044826216,8963540278,8]⟩,⟨[fr438,fr411,fr189,fr190,fr158,fr84,fr87,fr387,fr5,fr6,fr8,fr12,fr389,fr440,fr444,fr268,fr55,fr391],[-528920865,9972820192,4092397032,1631601592,4202404812,110007780,5192558828,3576160,6495602652,163266524,400,499726740,210235776,102558068,10487191612,2191264384,2522413108,4]⟩,⟨[fr438,fr158,fr95,fr89,fr387,fr5,fr8,fr12,fr13,fr187,fr388,fr188,fr389,fr440,fr268,fr173,fr67,fr391],[2598991481,-10449550776,8287036012,972658052,17880800,6992352996,2000,2498633700,550038900,816332620,13059048712,10449550776,1051178880,512790340,2669285908,11639407488,27023202820,20]⟩,⟨[fr445,fr158,fr88,fr160,fr399,fr5,fr97,fr6,fr8,fr9,fr100,fr12,fr13,fr388,fr446,fr55,fr67,fr391],[2598991481,-10449550776,972658052,8287036012,1051178880,1374602892,5617750104,816332620,2000,17880800,1189856712,2498633700,550038900,13059048712,512790340,9694091384,18736166808,20]⟩,⟨[fr445,fr158,fr95,fr89,fr399,fr5,fr8,fr9,fr12,fr13,fr187,fr388,fr188,fr446,fr268,fr173,fr67,fr391],[2598991481,-10449550776,8287036012,972658052,1051178880,6992352996,2000,17880800,2498633700,550038900,816332620,13059048712,10449550776,512790340,2669285908,11639407488,27023202820,20]⟩]
private theorem frk17002:FQ.allOk 17 frc17002=true:=by decide +kernel
@[reducible] private noncomputable def frc17003:List FQ.C:=[⟨[fr450,fr411,fr158,fr455,fr387,fr5,fr6,fr8,fr10,fr12,fr13,fr452,fr268,fr456,fr185,fr55,fr67,fr391],[-308905305,7332633472,2882311452,8287036012,3576160,4713285004,163266524,400,210235776,499726740,110007780,102558068,2191264384,2882311452,6824160420,2522413108,5404640564,4]⟩,⟨[fr450,fr158,fr95,fr387,fr5,fr6,fr8,fr10,fr12,fr13,fr457,fr388,fr452,fr268,fr185,fr55,fr67,fr391],[2598991481,-10449550776,8287036012,17880800,6992352996,816332620,2000,1051178880,2498633700,550038900,10449550776,13059048712,512790340,2669285908,972658052,12612065540,27023202820,20]⟩,⟨[fr450,fr158,fr84,fr95,fr30,fr387,fr97,fr6,fr8,fr10,fr23,fr12,fr388,fr452,fr458,fr55,fr67,fr391],[3819675199,-10889581896,110007780,8697192128,598088824,3576160,6505927744,163266524,400,210235776,17563107240,499726740,20211153224,102558068,10999589676,2522413108,27293812136,4]⟩,⟨[fr450,fr411,fr189,fr190,fr158,fr464,fr387,fr5,fr6,fr8,fr10,fr12,fr13,fr452,fr268,fr55,fr67,fr391],[-308905305,7332633472,2882311452,6824160420,2882311452,8287036012,3576160,4713285004,163266524,400,210235776,499726740,110007780,102558068,2191264384,2522413108,5404640564,4]⟩,⟨[fr450,fr158,fr95,fr89,fr387,fr5,fr8,fr10,fr12,fr13,fr187,fr388,fr188,fr452,fr268,fr173,fr67,fr391],[2598991481,-10449550776,8287036012,972658052,17880800,6992352996,2000,1051178880,2498633700,550038900,816332620,13059048712,10449550776,512790340,2669285908,11639407488,27023202820,20]⟩,⟨[fr411,fr158,fr192,fr419,fr387,fr8,fr12,fr389,fr473,fr474,fr398,fr194,fr475,fr248,fr185,fr55,fr67,fr391],[8623247936,9482778252,2977579784,3252183476,3576160,400,499726740,210235776,102558068,1422335308,1408983105,110007780,276764596,2191264384,6824160420,1975864500,454686572,4]⟩,⟨[fr488,fr411,fr158,fr478,fr489,fr387,fr8,fr12,fr389,fr473,fr194,fr475,fr268,fr185,fr55,fr67,fr490,fr391],[13575774735,40904236760,12612065540,168208679224,167555835460,35761600,4000,4997267400,2102357760,1025580680,2522413108,8456987192,190121323064,68241604200,16913974384,41434340100,1422335308,40]⟩,⟨[fr488,fr411,fr158,fr478,fr489,fr387,fr8,fr12,fr389,fr473,fr194,fr475,fr268,fr185,fr55,fr67,fr491,fr391],[13575774735,40904236760,12612065540,168208679224,167555835460,35761600,4000,4997267400,2102357760,1025580680,2522413108,8456987192,190121323064,68241604200,16913974384,41434340100,1422335308,40]⟩,⟨[fr411,fr158,fr192,fr387,fr5,fr8,fr12,fr389,fr473,fr474,fr398,fr194,fr492,fr248,fr185,fr55,fr67,fr391],[8623247936,9482778252,2977579784,3576160,3252183476,400,499726740,210235776,102558068,1422335308,1408983105,110007780,276764596,2191264384,6824160420,1975864500,454686572,4]⟩,⟨[fr411,fr158,fr192,fr493,fr387,fr8,fr12,fr389,fr473,fr474,fr398,fr194,fr248,fr185,fr494,fr55,fr67,fr391],[94624103944,108813969972,35454990704,830293788,42913920,4800,5996720880,2522829312,1230696816,25370961576,19814423937,489799572,26295172608,81889925040,44838258228,25370961576,1580736628,48]⟩,⟨[fr488,fr411,fr158,fr84,fr495,fr387,fr5,fr8,fr100,fr12,fr389,fr473,fr194,fr248,fr185,fr55,fr67,fr391],[1727222697,277389352,-1429315892,138382298,13752522092,7152320,13437644114,800,1975864500,999453480,420471552,205116136,81633262,4382528768,13648320840,4228493596,10262732520,8]⟩,⟨[fr488,fr411,fr158,fr478,fr489,fr387,fr8,fr12,fr389,fr473,fr474,fr194,fr475,fr268,fr185,fr55,fr67,fr391],[824201733,2668088368,550038900,9993658444,8932739352,3576160,400,499726740,210235776,102558068,1422335308,110007780,276764596,12184922828,6824160420,1975864500,3432266356,4]⟩,⟨[fr488,fr411,fr158,fr84,fr489,fr498,fr387,fr8,fr12,fr389,fr473,fr474,fr248,fr185,fr55,fr67,fr490,fr391],[17940261339,62417426384,6904549388,6904549388,165301698280,5061262244,110860960,12400,15491528940,6517309056,3179300108,64385707572,67929195904,211548973020,78194806348,96253600524,3494308208,124]⟩,⟨[fr488,fr411,fr158,fr478,fr489,fr387,fr8,fr12,fr389,fr473,fr194,fr499,fr268,fr185,fr55,fr67,fr490,fr391],[13575774735,40904236760,12612065540,168208679224,167555835460,35761600,4000,4997267400,2102357760,1025580680,2522413108,8456987192,190121323064,68241604200,16913974384,41434340100,1422335308,40]⟩,⟨[fr488,fr411,fr158,fr84,fr478,fr489,fr502,fr387,fr8,fr12,fr389,fr473,fr474,fr268,fr185,fr55,fr67,fr391],[494178393,1788026128,110007780,110007780,1303043824,4092397032,163266524,3576160,400,499726740,210235776,102558068,2302397548,3494308208,6824160420,2522413108,2992235236,4]⟩,⟨[fr411,fr158,fr192,fr84,fr503,fr498,fr387,fr8,fr12,fr389,fr473,fr474,fr398,fr248,fr185,fr55,fr67,fr391],[276153077872,253985904324,82650849140,6033356904,897133236,10285791012,225298080,25200,31482784620,13244853888,6461158284,146845311996,31527748023,138049656192,429922106460,158912025804,104962837492,252]⟩,⟨[fr488,fr411,fr158,fr478,fr489,fr503,fr387,fr8,fr12,fr389,fr473,fr474,fr194,fr268,fr185,fr55,fr67,fr391],[2258939697,7904707512,816332620,26689933168,20508904628,276764596,14304640,1600,1998906960,840943104,410232272,8456987192,163266524,35454990704,27296641680,8456987192,12345242444,16]⟩,⟨[fr411,fr158,fr84,fr30,fr87,fr387,fr8,fr12,fr389,fr473,fr506,fr222,fr398,fr194,fr268,fr185,fr173,fr391],[34126111064,1366371520,345955745,4916378027,1887477588,17880800,2000,2498633700,1051178880,512790340,15767651296,5888328796,4277269565,204083155,10956321920,27316946485,10571233990,20]⟩,⟨[fr411,fr158,fr30,fr387,fr242,fr8,fr23,fr12,fr389,fr473,fr31,fr398,fr243,fr268,fr32,fr67,fr507,fr391],[220430051800,106294999480,142903466008,17880800,66659311140,2000,108782663908,2498633700,1051178880,512790340,6306032770,41180214865,3963568834,10956321920,5489700150,93682513960,7377098768,20]⟩,⟨[fr411,fr158,fr192,fr87,fr387,fr8,fr12,fr389,fr473,fr474,fr31,fr398,fr243,fr268,fr32,fr508,fr185,fr391],[7990108336,5082467052,935709084,404005628,3576160,400,499726740,210235776,102558068,4872937108,1261206554,858944205,55003890,2191264384,1097940030,1725300900,6420154792,4]⟩,⟨[fr411,fr158,fr509,fr510,fr387,fr242,fr8,fr12,fr389,fr473,fr31,fr398,fr511,fr268,fr32,fr185,fr67,fr391],[5423828392,359898344,7927137668,330023340,10728480,1217108506,1200,1499180220,630707328,307674204,3783619662,926715915,7069927506,6573793152,3293820090,13402553754,3291175186,12]⟩,⟨[fr411,fr189,fr190,fr158,fr30,fr387,fr6,fr8,fr12,fr389,fr473,fr398,fr243,fr268,fr55,fr67,fr241,fr391],[14224450792,3110092844,-24754111928,4760209544,3277826740,10728480,489799572,1200,1499180220,630707328,307674204,2576832615,165011670,6573793152,7567239324,16213921692,10487191612,12]⟩,⟨[fr488,fr411,fr158,fr495,fr387,fr5,fr8,fr100,fr12,fr389,fr473,fr31,fr251,fr248,fr32,fr185,fr67,fr391],[1728967843,291350520,-1422335308,13787425012,7152320,13589083216,800,322257508,999453480,420471552,205116136,2522413108,110007780,4382528768,2195880060,15848476440,15209592328,8]⟩,⟨[fr411,fr158,fr192,fr87,fr387,fr8,fr23,fr12,fr389,fr473,fr31,fr398,fr252,fr253,fr268,fr32,fr67,fr391],[23025073192,32715340680,11777409968,28122865032,10728480,1200,7650383772,1499180220,630707328,307674204,3783619662,4226949315,4267005924,330023340,6573793152,3293820090,15091437232,12]⟩]
private theorem frk17003:FQ.allOk 17 frc17003=true:=by decide +kernel
@[reducible] private noncomputable def frc17004:List FQ.C:=[⟨[fr411,fr158,fr192,fr84,fr30,fr88,fr89,fr387,fr8,fr12,fr393,fr389,fr516,fr194,fr268,fr67,fr241,fr391],[14168606120,15593426134,5430569463,207573447,5600418536,1518105167,1788424893,10728480,1200,1499180220,307674204,630707328,2566361739,122449893,6573793152,9963529317,2891383166,12]⟩,⟨[fr411,fr158,fr30,fr387,fr8,fr23,fr12,fr393,fr389,fr31,fr516,fr511,fr243,fr268,fr32,fr67,fr241,fr391],[14224450792,4760209544,6387919584,10728480,1200,18533926240,1499180220,307674204,630707328,3783619662,2576832615,3110092844,165011670,6573793152,3293820090,9993736004,7377098768,12]⟩,⟨[fr411,fr158,fr30,fr89,fr387,fr8,fr12,fr393,fr389,fr31,fr222,fr516,fr251,fr268,fr32,fr67,fr241,fr391],[14224450792,-1650116700,6387919584,697052492,10728480,1200,1499180220,307674204,630707328,3435093416,3205163122,2576832615,165011670,6573793152,2945293844,16404062248,4171935646,12]⟩,⟨[fr411,fr158,fr192,fr87,fr387,fr8,fr23,fr12,fr393,fr389,fr31,fr516,fr252,fr253,fr268,fr32,fr67,fr391],[23025073192,32715340680,11777409968,28122865032,10728480,1200,7650383772,1499180220,307674204,630707328,3783619662,4226949315,4267005924,330023340,6573793152,3293820090,15091437232,12]⟩,⟨[fr411,fr158,fr192,fr30,fr87,fr387,fr8,fr23,fr12,fr393,fr389,fr31,fr516,fr252,fr253,fr268,fr32,fr391],[23025073192,32715340680,11777409968,15091437232,13031427800,10728480,1200,7650383772,1499180220,307674204,630707328,3783619662,4226949315,4267005924,330023340,6573793152,3293820090,12]⟩,⟨[fr517,fr158,fr105,fr95,fr88,fr160,fr387,fr5,fr97,fr8,fr23,fr13,fr389,fr446,fr31,fr518,fr67,fr391],[-15557682412,-10449550776,-2498633700,1497285336,3659800100,6789750676,17880800,2871888228,4120464768,2000,2687142048,550038900,1051178880,512790340,816332620,2598991481,20233452144,20]⟩,⟨[fr519,fr517,fr158,fr105,fr95,fr88,fr160,fr5,fr97,fr8,fr9,fr23,fr13,fr389,fr446,fr31,fr67,fr391],[2598991481,-15557682412,-10449550776,-2498633700,1497285336,3659800100,6789750676,2871888228,4120464768,2000,17880800,2687142048,550038900,1051178880,512790340,816332620,20233452144,20]⟩,⟨[fr517,fr158,fr105,fr192,fr84,fr87,fr88,fr387,fr6,fr8,fr100,fr389,fr446,fr520,fr268,fr67,fr241,fr391],[7444897132,10856239520,-1499180220,4368108348,330023340,10946168488,2522413108,10728480,489799572,1200,55695756,630707328,307674204,1586762595,6573793152,22461958492,1750974916,12]⟩,⟨[fr521,fr158,fr95,fr88,fr160,fr387,fr5,fr97,fr8,fr23,fr13,fr389,fr446,fr108,fr31,fr522,fr67,fr391],[-14724804512,-10449550776,1497285336,3659800100,6789750676,17880800,2871888228,4120464768,2000,2687142048,550038900,1051178880,512790340,832877900,816332620,2598991481,20233452144,20]⟩,⟨[fr527,fr521,fr158,fr531,fr399,fr5,fr8,fr9,fr13,fr446,fr108,fr529,fr268,fr456,fr185,fr55,fr67,fr391],[-308905305,6999482312,2882311452,8287036012,210235776,4713285004,400,3576160,110007780,102558068,166575580,163266524,2191264384,2882311452,6824160420,2195880060,5404640564,4]⟩,⟨[fr527,fr521,fr158,fr531,fr399,fr5,fr6,fr8,fr9,fr13,fr446,fr108,fr268,fr456,fr185,fr55,fr67,fr391],[-308905305,6999482312,2882311452,8287036012,210235776,4713285004,163266524,400,3576160,110007780,102558068,166575580,2191264384,2882311452,6824160420,2522413108,5404640564,4]⟩,⟨[fr527,fr521,fr158,fr399,fr5,fr6,fr8,fr9,fr13,fr446,fr528,fr108,fr458,fr268,fr185,fr55,fr538,fr391],[-308905305,1234691416,-83996,210235776,4713452996,163266524,400,3576160,110007780,102558068,5404808556,166575580,83996,2191264384,6824244416,2522413108,2882479444,4]⟩,⟨[fr527,fr521,fr158,fr30,fr87,fr399,fr6,fr8,fr9,fr13,fr457,fr446,fr108,fr511,fr268,fr185,fr55,fr391],[-926715915,4424374912,359898344,2074066680,360150332,630707328,489799572,1200,10728480,330023340,7927137668,307674204,499726740,8287036012,6573793152,9751228236,7567239324,12]⟩,⟨[fr527,fr521,fr158,fr537,fr399,fr5,fr6,fr8,fr9,fr13,fr457,fr446,fr108,fr268,fr185,fr55,fr67,fr391],[1453948393,-2575107400,-2522413108,8287036012,420471552,9426570008,326533048,800,7152320,220015560,2522413108,205116136,333151160,4382528768,13648320840,5044826216,10809281128,8]⟩,⟨[fr527,fr521,fr189,fr190,fr158,fr84,fr87,fr399,fr5,fr6,fr8,fr9,fr446,fr552,fr108,fr268,fr55,fr391],[-528920865,9639669032,4092397032,1631601592,4202404812,110007780,5192558828,210235776,6495602652,163266524,400,3576160,102558068,10487191612,166575580,2191264384,2522413108,4]⟩,⟨[fr521,fr158,fr192,fr84,fr87,fr88,fr387,fr6,fr8,fr100,fr389,fr446,fr555,fr108,fr268,fr67,fr241,fr391],[7944623872,10856239520,4368108348,330023340,10946168488,2522413108,10728480,489799572,1200,55695756,630707328,307674204,1586762595,499726740,6573793152,22461958492,1750974916,12]⟩,⟨[fr158,fr192,fr95,fr88,fr160,fr387,fr5,fr8,fr13,fr389,fr446,fr31,fr556,fr390,fr268,fr67,fr241,fr391],[185460198,620566123,348417774,1097940030,578298141,5364240,1996938072,600,165011670,315353664,153837102,244899786,508918354,240671756,1781882520,6908096582,1357859235,6]⟩,⟨[fr623,fr624,fr625,fr21,fr366,fr5,fr97,fr7,fr58,fr23,fr35,fr12,fr13,fr561,fr367,fr626,fr621,fr622],[2094248640,38427623712,22523975844,18110423860,3147663480,26736051588,2005438764,12565497960,20317199852,6497089876,62193298020,1693824960,2521583580,52177983144,1957528200,3975911967,25199344080,60]⟩,⟨[fr624,fr625,fr21,fr366,fr5,fr97,fr7,fr58,fr23,fr35,fr12,fr13,fr561,fr367,fr629,fr630,fr621,fr622],[38427623712,22523975844,18110423860,3147663480,26736051588,2005438764,12565497960,20317199852,6497089876,62193298020,1693824960,2521583580,52177983144,1957528200,2094248640,3975911967,25199344080,60]⟩,⟨[fr633,fr392,fr87,fr88,fr89,fr366,fr5,fr7,fr367,fr629,fr578,fr634,fr621,fr268,fr632,fr635,fr173,fr622],[112921664,1525247164,5784388696,112921664,883305464,209844232,7203113248,837699864,130501880,139616576,168105572,711581725,1679956272,1367902472,1645150952,3298013556,2063803172,4]⟩,⟨[fr638,fr627,fr87,fr89,fr387,fr5,fr7,fr8,fr155,fr12,fr561,fr389,fr578,fr639,fr268,fr402,fr173,fr622],[-161912799,161912799,1036554967,10947793,32625470,875119411,209424966,52461058,419989068,28230416,1303591178,34904144,42026393,533716996,180062819,533716996,810520614,1]⟩,⟨[fr638,fr627,fr87,fr89,fr5,fr7,fr9,fr155,fr12,fr561,fr640,fr641,fr578,fr639,fr268,fr406,fr173,fr622],[-161912799,161912799,1036554967,10947793,875119411,209424966,32625470,419989068,28230416,1303591178,34904144,52461058,42026393,533716996,180062819,533716996,810520614,1]⟩,⟨[fr638,fr627,fr87,fr89,fr5,fr7,fr155,fr12,fr561,fr642,fr641,fr578,fr643,fr639,fr268,fr410,fr173,fr622],[-161912799,161912799,1036554967,10947793,875119411,209424966,419989068,28230416,1303591178,32625470,52461058,42026393,34904144,533716996,180062819,533716996,810520614,1]⟩,⟨[fr638,fr652,fr627,fr87,fr89,fr5,fr7,fr12,fr648,fr578,fr639,fr621,fr653,fr654,fr268,fr655,fr173,fr622],[-161912799,34904144,161912799,1036554967,10947793,875119411,209424966,28230416,208291526,42026393,533716996,419989068,52461058,32625470,180062819,378822180,810520614,1]⟩]
private theorem frk17004:FQ.allOk 17 frc17004=true:=by decide +kernel
@[reducible] private noncomputable def frc17005:List FQ.C:=[⟨[fr638,fr658,fr652,fr627,fr87,fr5,fr7,fr11,fr12,fr13,fr648,fr136,fr73,fr659,fr660,fr654,fr268,fr622],[-323825598,-839978136,69808288,323825598,2073109934,1761186615,418849932,2436797996,56460832,84052786,416583052,10947793,2123920191,104922116,204867516,65250940,360125638,2]⟩,⟨[fr661,fr638,fr652,fr627,fr87,fr5,fr7,fr11,fr12,fr13,fr662,fr136,fr73,fr659,fr660,fr654,fr268,fr622],[-136590340,-323825598,69808288,323825598,2073109934,1761186615,418849932,2436797996,56460832,84052786,279992712,10947793,2123920191,104922116,204867516,65250940,360125638,2]⟩,⟨[fr638,fr652,fr627,fr87,fr3,fr5,fr7,fr35,fr12,fr13,fr578,fr663,fr659,fr639,fr621,fr654,fr268,fr622],[-323825598,69808288,323825598,2095005520,1725132952,1772134408,418849932,1703237366,56460832,41098069,42954717,416583052,104922116,204867516,423395084,65250940,360125638,2]⟩,⟨[fr631,fr668,fr627,fr87,fr88,fr669,fr670,fr97,fr7,fr8,fr23,fr155,fr12,fr13,fr561,fr367,fr629,fr622],[3759494047,-10649836396,3405666852,19466411228,3622084772,14821558268,7027751624,13357462684,2513099592,629532696,44480322432,5039868816,338764992,504316716,11324351120,391505640,418849728,12]⟩,⟨[fr671,fr668,fr627,fr88,fr670,fr366,fr5,fr97,fr7,fr23,fr35,fr155,fr12,fr13,fr561,fr367,fr640,fr622],[3975911967,-38427623712,2206775992,18110423860,20317199852,3147663480,6418851736,22322638616,12565497960,6497089876,82510497872,25199344080,1693824960,2521583580,26978639064,1957528200,2094248640,60]⟩,⟨[fr672,fr668,fr627,fr88,fr670,fr387,fr5,fr97,fr7,fr8,fr23,fr35,fr155,fr12,fr13,fr561,fr412,fr622],[3975911967,-38427623712,2206775992,18110423860,20317199852,1957528200,6418851736,22322638616,12565497960,3147663480,6497089876,82510497872,25199344080,1693824960,2521583580,26978639064,2094248640,60]⟩,⟨[fr673,fr668,fr627,fr87,fr88,fr366,fr97,fr7,fr9,fr23,fr11,fr155,fr12,fr13,fr561,fr389,fr674,fr622],[1271199509,-9570150642,4485352606,881660602,9570150642,419688464,1749547662,1675399728,261003760,14831990020,21466282382,3359912544,225843328,336211144,12490086836,279233152,7410779134,8]⟩,⟨[fr673,fr476,fr668,fr87,fr366,fr5,fr7,fr9,fr35,fr155,fr12,fr13,fr389,fr675,fr268,fr456,fr55,fr622],[-485738397,7211014400,1942953588,6780615824,209844232,11699911960,837699864,130501880,4873595992,1679956272,112921664,168105572,139616576,7507991948,1367902472,1942953588,3622084772,4]⟩,⟨[fr673,fr668,fr627,fr87,fr366,fr5,fr97,fr7,fr9,fr35,fr155,fr12,fr13,fr457,fr561,fr389,fr55,fr622],[1325303989,-12809207904,7507991948,3871111328,1049221160,12783128524,668479588,4188499320,652509400,16859988012,8399781360,564608320,840527860,12809207904,8992879688,698082880,18110423860,20]⟩,⟨[fr673,fr668,fr633,fr627,fr30,fr366,fr97,fr7,fr9,fr23,fr155,fr13,fr561,fr389,fr677,fr55,fr67,fr622],[4277205665,-13260894560,112921664,9977574780,398464868,209844232,8609672308,837699864,130501880,20154331940,1679956272,168105572,23196681896,139616576,13373816224,3622084772,22488490916,4]⟩,⟨[fr673,fr668,fr627,fr89,fr366,fr5,fr97,fr7,fr9,fr35,fr155,fr12,fr610,fr561,fr188,fr389,fr173,fr622],[1325303989,-12809207904,7507991948,3871111328,1049221160,8912017196,668479588,4188499320,652509400,20731099340,8399781360,564608320,840527860,8992879688,12809207904,698082880,14239312532,20]⟩,⟨[fr679,fr476,fr668,fr680,fr5,fr7,fr8,fr155,fr367,fr629,fr681,fr682,fr683,fr268,fr508,fr185,fr55,fr622],[-1614955037,20761614080,8718253428,23510986536,10339536008,837699864,209844232,1679956272,130501880,139616576,112921664,4710828188,283581084,1367902472,8153645108,6780615824,3060030300,4]⟩,⟨[fr684,fr476,fr685,fr686,fr687,fr680,fr7,fr8,fr155,fr367,fr629,fr688,fr682,fr683,fr268,fr185,fr55,fr622],[-4844865111,20926698208,26154760284,10339536008,6557672700,18835279568,2513099592,629532696,5039868816,391505640,418849728,338764992,24472020572,850743252,4103707416,20341847472,9180090900,12]⟩,⟨[fr684,fr476,fr685,fr686,fr680,fr7,fr8,fr155,fr367,fr629,fr688,fr682,fr689,fr248,fr185,fr55,fr690,fr622],[-140527856937,705222904736,822766128948,252534151216,350504873356,17591697144,4406728872,35279081712,2740539480,2931948096,13032735060,404768443744,48600723228,28725951912,142392932304,42937876068,10661380116,84]⟩,⟨[fr684,fr476,fr685,fr686,fr478,fr680,fr7,fr8,fr155,fr367,fr629,fr688,fr682,fr689,fr268,fr185,fr55,fr622],[-4844865111,29670261808,26154760284,8153645108,6557672700,29764734068,2513099592,629532696,5039868816,391505640,418849728,338764992,22286129672,850743252,10661380116,20341847472,9180090900,12]⟩,⟨[fr679,fr476,fr668,fr691,fr633,fr680,fr692,fr7,fr8,fr155,fr367,fr629,fr693,fr682,fr248,fr185,fr55,fr622],[-43634254071,351905236088,200602486404,64695372958,6516367530,547582197748,597697302,52775091432,13220186616,105837245136,8221618440,8795844288,10590651036,332423592172,86177855736,427178796912,207010038564,252]⟩,⟨[fr684,fr476,fr685,fr686,fr478,fr680,fr692,fr7,fr8,fr155,fr367,fr629,fr693,fr682,fr268,fr185,fr55,fr622],[-485738397,4620409616,1942953588,647651196,2976342548,8415955836,112921664,837699864,209844232,1679956272,130501880,139616576,168105572,4793871064,4344245020,6780615824,3285873628,4]⟩,⟨[fr679,fr476,fr668,fr633,fr680,fr701,fr702,fr7,fr8,fr155,fr367,fr629,fr682,fr268,fr185,fr55,fr703,fr622],[1844736051,56458458108,2459648068,2459648068,117949073852,57171909362,2605636366,12984347892,3252585596,26039322216,2022779140,2164056928,66726056022,21202488316,105099545272,56142313966,709362276,62]⟩,⟨[fr679,fr476,fr668,fr691,fr633,fr680,fr704,fr702,fr7,fr8,fr155,fr367,fr629,fr682,fr268,fr185,fr55,fr622],[-39530546655,332754601480,175980241908,57171909362,4464513822,542110587860,2649551010,10590651036,52775091432,13220186616,105837245136,8221618440,8795844288,322848274868,86177855736,427178796912,228191340636,252]⟩,⟨[fr679,fr476,fr668,fr633,fr715,fr87,fr7,fr8,fr155,fr367,fr629,fr716,fr681,fr268,fr55,fr717,fr718,fr622],[54307983030,436140381152,100267439825,36275063225,1117976345311,344116253068,42513268098,10649594774,85257780804,6622970410,7085541232,16714077471,12798475320,69421050454,55836048979,43342764097,42662543501,203]⟩,⟨[fr679,fr476,fr668,fr633,fr87,fr7,fr8,fr23,fr155,fr367,fr629,fr506,fr716,fr681,fr268,fr719,fr55,fr622],[-59444271599,226714685616,2248217888,567162168,206611263268,6701598912,1678753856,152366336676,13439650176,1044015040,1116932608,73384590412,48904348012,336211144,10943219776,204247714588,25614566736,32]⟩,⟨[fr679,fr476,fr668,fr633,fr715,fr87,fr7,fr8,fr23,fr155,fr367,fr629,fr506,fr681,fr268,fr55,fr717,fr622],[63656875665,595365393112,84875834220,57978942700,1182332235684,909467159700,107225582592,26860061696,41548334228,215034402816,16704240640,17870921728,293875182376,5379378304,175091516416,409833067776,48904348012,512]⟩,⟨[fr679,fr476,fr668,fr720,fr87,fr7,fr8,fr23,fr155,fr367,fr629,fr506,fr716,fr681,fr268,fr719,fr55,fr622],[-71212886585,261878740032,1681055720,567162168,234402209500,6701598912,1678753856,180157282908,13439650176,1044015040,1116932608,83593509436,57978942700,336211144,10943219776,255859471876,25614566736,32]⟩,⟨[fr679,fr476,fr668,fr633,fr737,fr87,fr7,fr8,fr23,fr155,fr367,fr629,fr716,fr681,fr268,fr719,fr173,fr622],[-43301038391,193302847600,3372326832,850743252,73384590412,126455418872,10052398368,2518130784,45088028984,20159475264,1566022560,1675398912,36664226812,504316716,16414829664,122910095852,38421850104,48]⟩]
private theorem frk17005:FQ.allOk 17 frc17005=true:=by decide +kernel
@[reducible] private noncomputable def frc17006:List FQ.C:=[⟨[fr679,fr476,fr668,fr633,fr737,fr715,fr89,fr5,fr7,fr8,fr155,fr323,fr367,fr629,fr681,fr743,fr268,fr622],[210770427,3887161696,281027236,70895271,7487277404,5034253184,6780615824,4738809599,837699864,209844232,1679956272,3578794982,130501880,139616576,42026393,4427247104,1367902472,4]⟩,⟨[fr679,fr476,fr668,fr633,fr715,fr89,fr5,fr7,fr8,fr35,fr155,fr323,fr367,fr629,fr744,fr681,fr268,fr622],[210770427,3887161696,281027236,70895271,5034253184,6780615824,4738809599,837699864,209844232,7487277404,1679956272,3578794982,130501880,139616576,3060030300,42026393,1367902472,4]⟩,⟨[fr679,fr476,fr668,fr680,fr751,fr7,fr8,fr155,fr367,fr629,fr578,fr752,fr682,fr268,fr185,fr719,fr580,fr622],[-614912017,4122201680,1229824034,7573624422,56460832,418849932,104922116,839978136,65250940,69808288,905521193,1229824034,4532758002,683951236,2160483878,1488171274,821468407,2]⟩,⟨[fr476,fr680,fr715,fr5,fr7,fr8,fr58,fr155,fr367,fr629,fr578,fr753,fr682,fr268,fr185,fr580,fr622],[1662553612,2754935680,2100693434,1273970596,418849932,104922116,282304160,839978136,65250940,69808288,905521193,28230416,2073109934,683951236,3390307912,821468407,2]⟩,⟨[fr679,fr476,fr668,fr5,fr7,fr8,fr35,fr155,fr367,fr629,fr506,fr578,fr756,fr268,fr456,fr185,fr580,fr622],[-1050346717,11727880960,4201386868,2547941192,837699864,209844232,13912645096,1679956272,130501880,139616576,9766425228,1811042386,56460832,1367902472,3636778548,6780615824,1642936814,4]⟩,⟨[fr679,fr476,fr668,fr87,fr757,fr7,fr8,fr155,fr367,fr629,fr506,fr578,fr758,fr268,fr185,fr759,fr580,fr622],[-78495894187,480499904572,188710790314,113941436080,125272786434,25968695784,6505171192,52078644432,4045558280,4328113856,110681406606,56142313966,6343800388,42404976632,96257654464,9187029192,50931041234,124]⟩,⟨[fr679,fr476,fr668,fr760,fr757,fr5,fr7,fr8,fr35,fr155,fr457,fr367,fr629,fr578,fr268,fr185,fr580,fr622],[-1457215191,6617059304,-1679131184,338764992,7507991948,14757888408,2513099592,629532696,4930667656,5039868816,9187123132,391505640,418849728,5433127158,4103707416,20341847472,4928810442,12]⟩,⟨[fr679,fr476,fr668,fr757,fr5,fr7,fr8,fr155,fr367,fr629,fr506,fr578,fr677,fr761,fr268,fr185,fr580,fr622],[-3151040151,24273307236,7148992782,12094255822,20921999576,2513099592,629532696,5039868816,391505640,418849728,12933772218,5433127158,3251438080,169382496,4103707416,26980935472,4928810442,12]⟩,⟨[fr679,fr476,fr668,fr189,fr190,fr87,fr5,fr7,fr8,fr155,fr13,fr367,fr629,fr506,fr756,fr268,fr55,fr622],[-1050346717,11727880960,4201386868,3636778548,-7132029272,13912645096,16460586288,837699864,209844232,1679956272,168105572,130501880,139616576,9766425228,56460832,1367902472,3622084772,4]⟩,⟨[fr684,fr685,fr715,fr5,fr7,fr8,fr58,fr155,fr561,fr367,fr629,fr578,fr762,fr763,fr268,fr185,fr580,fr622],[3791490647,-6873522852,31971510060,26776644240,3350799456,839376928,839516396,6719825088,446616808,522007520,558466304,7244169544,3775573176,225843328,5471609888,35414903032,6571747256,16]⟩,⟨[fr684,fr476,fr685,fr686,fr87,fr7,fr8,fr23,fr35,fr155,fr367,fr629,fr578,fr764,fr765,fr268,fr580,fr622],[-4844865111,24684525544,33633364680,13139381372,31774320540,2513099592,629532696,11432473068,14832924512,5039868816,391505640,418849728,5433127158,7478604396,338764992,4103707416,4928810442,12]⟩,⟨[fr476,fr685,fr686,fr766,fr87,fr21,fr366,fr7,fr58,fr35,fr155,fr13,fr367,fr629,fr767,fr268,fr768,fr622],[71613867864,56605687648,27856189784,2371354944,66427950788,25354593404,4406728872,17591697144,3979643244,50870211168,35279081712,3530217012,2740539480,2931948096,14943216225,28725951912,12652597028,84]⟩,⟨[fr476,fr685,fr686,fr766,fr87,fr21,fr366,fr7,fr58,fr35,fr155,fr13,fr367,fr629,fr769,fr268,fr768,fr622],[71613867864,56605687648,27856189784,2371354944,66427950788,25354593404,4406728872,17591697144,3979643244,50870211168,35279081712,3530217012,2740539480,2931948096,14943216225,28725951912,12652597028,84]⟩,⟨[fr770,fr685,fr658,fr686,fr87,fr21,fr771,fr366,fr5,fr97,fr7,fr58,fr35,fr12,fr13,fr367,fr368,fr622],[-6194623864,-2914430382,-5039868816,1325303989,5062041172,3622084772,2914430382,629532696,8290003501,1725153348,2513099592,353827195,11616352803,338764992,504316716,391505640,418849728,12]⟩,⟨[fr661,fr685,fr686,fr87,fr21,fr771,fr366,fr5,fr97,fr7,fr58,fr35,fr12,fr13,fr367,fr368,fr662,fr622],[-4514667592,-2914430382,1325303989,5062041172,3622084772,2914430382,629532696,8290003501,1725153348,2513099592,353827195,11616352803,338764992,504316716,391505640,418849728,1679956272,12]⟩,⟨[fr685,fr686,fr87,fr21,fr771,fr366,fr5,fr97,fr7,fr11,fr35,fr12,fr13,fr367,fr368,fr772,fr663,fr622],[-2914430382,1325303989,4708213977,3975911967,2914430382,629532696,7936176306,1725153348,2513099592,1061481585,11970179998,338764992,504316716,391505640,418849728,1154755048,5039868816,12]⟩,⟨[fr95,fr21,fr798,fr5,fr6,fr8,fr58,fr23,fr12,fr13,fr786,fr799,fr122,fr310,fr268,fr800,fr67,fr789],[2506092135,2951367820,582898380,1165099356,591807690,1500,4627226924,2673913852,1983858630,411020985,9438423108,441129030,3796993893,1894648686,6137193450,1894648686,2826867225,15]⟩,⟨[fr95,fr21,fr5,fr6,fr8,fr9,fr58,fr23,fr12,fr13,fr786,fr802,fr122,fr310,fr268,fr803,fr67,fr789],[2506092135,2951367820,1165099356,591807690,1500,582898380,4627226924,2673913852,1983858630,411020985,9438423108,441129030,3796993893,1894648686,6137193450,1894648686,2826867225,15]⟩,⟨[fr95,fr21,fr5,fr6,fr8,fr58,fr23,fr12,fr13,fr786,fr805,fr122,fr310,fr806,fr268,fr807,fr67,fr789],[2506092135,2951367820,1165099356,591807690,1500,4627226924,2673913852,1983858630,411020985,9438423108,582898380,3796993893,1894648686,441129030,6137193450,1894648686,2826867225,15]⟩,⟨[fr811,fr95,fr21,fr798,fr5,fr6,fr8,fr58,fr23,fr13,fr792,fr122,fr310,fr788,fr812,fr268,fr67,fr789],[441129030,2506092135,2951367820,11636784,1165099356,591807690,1500,4627226924,2673913852,411020985,11422281738,3796993893,1894648686,1983858630,571261596,6137193450,2826867225,15]⟩,⟨[fr835,fr318,fr836,fr319,fr837,fr5,fr97,fr6,fr8,fr9,fr12,fr13,fr786,fr838,fr725,fr839,fr55,fr789],[257757159,-1038224696,426501978,849659936,188564760,96233708,546881794,78907692,200,77719784,264514484,54802798,1313947208,58817204,188564760,472744306,1180547128,2]⟩,⟨[fr29,fr418,fr95,fr913,fr7,fr23,fr12,fr13,fr915,fr920,fr923,fr31,fr91,fr924,fr32,fr925,fr34,fr912],[1965792646,6671842948,830104642,108555436,200,1930483694,475685082,55943452,44250114,27655888,788238628,891925301,2728678528,2423063166,724718331,2423063166,2423063166,2]⟩,⟨[fr95,fr939,fr88,fr89,fr940,fr5,fr6,fr8,fr11,fr13,fr941,fr942,fr943,fr92,fr944,fr268,fr67,fr945],[1468018659,1978524297,1978524297,538719867,271388590,1151104027,418017425,500,2014666253,139858630,5595855364,110625285,69139720,1970596570,1189212705,607242946,6885053185,5]⟩,⟨[fr95,fr939,fr88,fr940,fr5,fr8,fr100,fr13,fr941,fr942,fr31,fr926,fr943,fr944,fr268,fr32,fr67,fr945],[3724275946,6321764478,1881533816,542777180,4666923938,1000,4440230662,279717260,8038756216,221250570,1637325781,985298285,138279440,2378425410,426247264,801290931,13770106370,10]⟩]
private theorem frk17006:FQ.allOk 17 frc17006=true:=by decide +kernel
@[reducible] private noncomputable def frc17007:List FQ.C:=[⟨[fr95,fr939,fr88,fr940,fr5,fr8,fr100,fr13,fr941,fr187,fr942,fr943,fr92,fr944,fr268,fr185,fr67,fr945],[4404055977,5935572891,4459626505,814165770,3453312081,1500,1475946386,419575890,16787566092,1254052275,331875855,207419160,5911789710,3567638115,1821728838,3092105987,20655159555,15]⟩,⟨[fr95,fr30,fr88,fr940,fr8,fr23,fr13,fr941,fr187,fr942,fr926,fr194,fr946,fr943,fr944,fr173,fr67,fr945],[8301046420,1282879408,1266751045,1085554360,2000,2196540933,306084311,32935551040,658668864,442501140,7238733635,253350209,21072548260,276558880,4756850820,11504750795,26273461695,20]⟩,⟨[fr95,fr939,fr88,fr940,fr5,fr8,fr100,fr23,fr13,fr941,fr187,fr942,fr926,fr943,fr944,fr268,fr67,fr945],[11172827838,18965293434,8919253010,1628331540,14000771814,3000,10046040424,3274651562,839151780,24116268648,2508104550,663751710,2955894855,414838320,7135276230,1278741792,41310319110,30]⟩,⟨[fr141,fr95,fr30,fr89,fr949,fr6,fr8,fr9,fr12,fr13,fr941,fr950,fr31,fr125,fr268,fr952,fr67,fr945],[-102157126,323404224,330968108,1731142516,44250114,140852927,200,108555436,475685082,55943452,2817870022,27655888,26354043,1053627413,506700418,1053627413,2754021274,2]⟩,⟨[fr141,fr95,fr30,fr89,fr6,fr8,fr10,fr12,fr13,fr941,fr953,fr954,fr31,fr125,fr268,fr956,fr67,fr945],[-102157126,323404224,330968108,1731142516,140852927,200,44250114,475685082,55943452,2817870022,27655888,108555436,26354043,1053627413,506700418,1053627413,2754021274,2]⟩,⟨[fr141,fr95,fr30,fr89,fr6,fr8,fr12,fr13,fr941,fr957,fr954,fr31,fr958,fr125,fr268,fr960,fr67,fr945],[-102157126,323404224,330968108,1731142516,140852927,200,475685082,55943452,2817870022,44250114,108555436,26354043,27655888,1053627413,506700418,1053627413,2754021274,2]⟩,⟨[fr141,fr969,fr95,fr87,fr89,fr6,fr8,fr13,fr966,fr31,fr125,fr944,fr970,fr971,fr268,fr972,fr67,fr945],[-102157126,27655888,323404224,330968108,1731142516,140852927,200,55943452,243385412,26354043,1053627413,475685082,108555436,44250114,506700418,762542423,3084989382,2]⟩,⟨[fr141,fr105,fr969,fr95,fr89,fr3,fr5,fr8,fr13,fr966,fr136,fr31,fr975,fr976,fr971,fr268,fr67,fr945],[-153235689,-713527623,41483832,485106336,373237148,1800917845,863512232,300,83915178,365078118,1359964394,250810455,162833154,273794331,66375171,760050627,2330114066,3]⟩,⟨[fr977,fr141,fr969,fr95,fr3,fr5,fr6,fr8,fr13,fr108,fr975,fr976,fr971,fr268,fr185,fr40,fr298,fr945],[-42411859,-374461787,13827944,10500,891925301,319601282,83603485,100,27971726,79280847,54277718,91264777,22125057,415041821,1677821760,485085336,485074836,1]⟩,⟨[fr977,fr141,fr418,fr969,fr95,fr6,fr8,fr23,fr13,fr108,fr122,fr975,fr976,fr971,fr55,fr67,fr40,fr945],[-42411859,455621855,1141493568,13827944,415052321,83603485,100,490936112,27971726,79280847,127147647,54277718,91264777,22125057,891925301,1084378936,292631701,1]⟩,⟨[fr977,fr141,fr969,fr30,fr8,fr13,fr323,fr187,fr108,fr73,fr975,fr976,fr971,fr268,fr185,fr81,fr67,fr945],[-42411859,110623549,13827944,165484054,100,27971726,1377031637,83603485,79280847,891925301,54277718,91264777,22125057,415052321,1512379706,485106336,1377010637,1]⟩,⟨[fr977,fr190,fr141,fr969,fr95,fr5,fr6,fr8,fr13,fr421,fr108,fr975,fr976,fr971,fr268,fr55,fr67,fr945],[-42411859,1031055312,-51078563,13827944,161702112,888143359,83603485,100,27971726,1053627413,79280847,54277718,91264777,22125057,253350209,891925301,323383224,1]⟩,⟨[fr141,fr969,fr95,fr89,fr3,fr5,fr8,fr13,fr136,fr31,fr978,fr975,fr976,fr944,fr971,fr268,fr67,fr945],[-153235689,41483832,485106336,373237148,1800917845,863512232,300,83915178,1359964394,250810455,365078118,162833154,273794331,348449505,66375171,760050627,2330114066,3]⟩,⟨[fr982,fr158,fr88,fr159,fr160,fr97,fr6,fr8,fr9,fr23,fr12,fr13,fr941,fr942,fr983,fr31,fr67,fr945],[438817165,-2597150554,970550650,342223814,1626599904,1592990524,6389313,400,217110872,765495226,951370164,111886904,2401021848,88500228,55311776,328024627,3881442644,4]⟩,⟨[fr984,fr158,fr88,fr160,fr940,fr5,fr97,fr6,fr8,fr23,fr12,fr13,fr941,fr985,fr942,fr31,fr67,fr945],[1851862011,-12643528956,5194977064,7448551892,1085554360,2737790512,6596057364,545282286,2000,1431909432,4756850820,559434520,11320661612,276558880,442501140,1126787414,20091660848,20]⟩,⟨[fr986,fr158,fr88,fr160,fr949,fr5,fr97,fr6,fr8,fr9,fr23,fr12,fr13,fr941,fr953,fr31,fr67,fr945],[1851862011,-12643528956,5194977064,7448551892,442501140,2737790512,6596057364,545282286,2000,1085554360,1431909432,4756850820,559434520,11320661612,276558880,1126787414,20091660848,20]⟩,⟨[fr987,fr158,fr88,fr160,fr940,fr97,fr6,fr8,fr10,fr23,fr11,fr12,fr13,fr941,fr988,fr989,fr67,fr945],[438817165,-2939374368,1312774464,1626599904,217110872,1592990524,334413940,400,88500228,1107719040,370622188,951370164,111886904,3085469476,55311776,684447628,4565890272,4]⟩,⟨[fr987,fr158,fr95,fr88,fr160,fr940,fr5,fr97,fr8,fr10,fr12,fr13,fr941,fr988,fr990,fr31,fr67,fr945],[687325409,-4736895210,68268972,1932582216,2804312994,434221744,1590740340,2356476392,800,177000456,1902740328,223773808,3887231900,110623552,534193954,668827880,7677578148,8]⟩,⟨[fr991,fr961,fr158,fr192,fr84,fr88,fr89,fr5,fr8,fr9,fr12,fr992,fr942,fr194,fr268,fr67,fr241,fr945],[-19006267125,97034565340,89475867474,30954089627,424251285,10080914067,10732253109,6908640858,6000,3256663080,14270552460,829676640,1327503420,1254052275,24903139260,44972035933,19964664606,60]⟩,⟨[fr991,fr961,fr158,fr30,fr242,fr8,fr9,fr23,fr12,fr992,fr942,fr31,fr511,fr243,fr268,fr32,fr993,fr945],[-141754658085,751692650460,354896730780,700004261876,118299330260,6000,3256663080,699792420516,14270552460,829676640,1327503420,26757759030,100459984240,13613741628,24903139260,21741549930,25549179696,60]⟩,⟨[fr991,fr961,fr158,fr994,fr88,fr6,fr8,fr9,fr11,fr12,fr992,fr942,fr511,fr243,fr268,fr67,fr241,fr945],[-7478868879,34977482340,-6254132540,1679545068,41386841996,5685036980,6800,3690884824,63509605520,16173292788,940300192,1504503876,34020047956,111266150,28223557828,25596627404,9671961432,68]⟩,⟨[fr991,fr961,fr158,fr192,fr8,fr9,fr100,fr12,fr250,fr992,fr942,fr31,fr251,fr268,fr32,fr185,fr67,fr945],[-933917307,4692079460,5297032464,2173816182,400,217110872,664981562,951370164,893572559,55311776,88500228,1783850602,55943452,1660209284,1449436662,8723896639,8252682123,4]⟩,⟨[fr991,fr961,fr158,fr192,fr30,fr87,fr8,fr9,fr23,fr12,fr992,fr942,fr31,fr252,fr253,fr268,fr32,fr945],[-4480055481,23027190700,33307415244,12991869392,14245245412,17240666720,1200,651332616,11351547012,2854110492,165935328,265500684,5351551806,7346496492,335660712,4980627852,4348309986,12]⟩,⟨[fr991,fr961,fr158,fr192,fr87,fr8,fr9,fr23,fr12,fr992,fr942,fr31,fr252,fr253,fr268,fr32,fr67,fr945],[-4480055481,23027190700,33307415244,12991869392,31485912132,1200,651332616,11351547012,2854110492,165935328,265500684,5351551806,7346496492,335660712,4980627852,4348309986,14245245412,12]⟩]
private theorem frk17007:FQ.allOk 17 frc17007=true:=by decide +kernel
@[reducible] private noncomputable def frc17008:List FQ.C:=[⟨[fr961,fr158,fr192,fr84,fr30,fr88,fr940,fr6,fr8,fr23,fr12,fr942,fr995,fr996,fr268,fr67,fr241,fr945],[8705666988,6952824796,3394955096,335660712,8948156144,3567701204,651332616,1003241820,1200,3967011348,2854110492,265500684,165935328,1794769785,4980627852,12793511836,2896379780,12]⟩,⟨[fr961,fr158,fr192,fr84,fr30,fr88,fr940,fr6,fr8,fr23,fr12,fr948,fr942,fr997,fr268,fr67,fr241,fr945],[8705666988,6952824796,3394955096,335660712,8948156144,3567701204,651332616,1003241820,1200,3967011348,2854110492,165935328,265500684,1794769785,4980627852,12793511836,2896379780,12]⟩,⟨[fr998,fr158,fr105,fr192,fr88,fr160,fr940,fr5,fr6,fr8,fr13,fr942,fr999,fr31,fr268,fr67,fr241,fr945],[-4340640528,-3378874752,-3329795574,1007393215,3779674888,2621379509,759888052,6390502570,596484015,1400,391604164,309750798,193591216,573964775,567973476,15649376194,2306224929,14]⟩,⟨[fr977,fr158,fr192,fr88,fr160,fr940,fr5,fr6,fr8,fr13,fr942,fr999,fr108,fr31,fr268,fr67,fr241,fr945],[-3230708670,-3378874752,1007393215,3779674888,2621379509,759888052,6390502570,596484015,1400,391604164,309750798,193591216,1109931858,573964775,567973476,15649376194,2306224929,14]⟩,⟨[fr158,fr192,fr88,fr160,fr940,fr5,fr6,fr8,fr13,fr942,fr999,fr31,fr1000,fr978,fr268,fr67,fr241,fr945],[-3378874752,1007393215,3779674888,2621379509,759888052,6390502570,596484015,1400,391604164,309750798,193591216,573964775,1010844954,3329795574,567973476,15649376194,2306224929,14]⟩]
private theorem frk17008:FQ.allOk 17 frc17008=true:=by decide +kernel
@[reducible] private noncomputable def frc18000:List FQ.C:=[⟨[fr95,fr88,fr5,fr97,fr6,fr8,fr9,fr100,fr23,fr35,fr12,fr13,fr15,fr120,fr121,fr122,fr123,fr124,fr94],[4373846410,4469509380,10561016564,4373846410,675018000,2000,1061479680,6586763336,4830323408,1918930840,1162683160,517853080,11481774892,543006020,347437300,4330170882,2764068179,2764068179,20]⟩,⟨[fr95,fr88,fr5,fr97,fr6,fr8,fr100,fr23,fr35,fr12,fr13,fr15,fr127,fr128,fr129,fr122,fr123,fr130,fr94],[4373846410,4469509380,10561016564,4373846410,675018000,2000,6586763336,4830323408,1918930840,1162683160,517853080,11481774892,543006020,1061479680,347437300,4330170882,2764068179,2764068179,20]⟩,⟨[fr95,fr88,fr5,fr97,fr6,fr8,fr100,fr23,fr35,fr12,fr13,fr15,fr127,fr128,fr122,fr123,fr132,fr133,fr94],[4373846410,4469509380,10561016564,4373846410,675018000,2000,6586763336,4830323408,1918930840,1162683160,517853080,11481774892,543006020,1061479680,4330170882,2764068179,347437300,2764068179,20]⟩,⟨[fr135,fr88,fr5,fr6,fr8,fr24,fr11,fr35,fr12,fr13,fr136,fr122,fr123,fr137,fr132,fr138,fr81,fr94],[641679930,1273775616,5211411168,202505400,600,109808265,2423076252,575679252,348804948,155355924,2420599451,1055400506,318443904,162901806,104231190,318443904,2624307846,6]⟩,⟨[fr148,fr147,fr95,fr87,fr89,fr5,fr97,fr8,fr13,fr106,fr136,fr73,fr31,fr122,fr125,fr149,fr93,fr150,fr94],[162901806,104231190,1312153923,575679252,63812448,3370116267,1312153923,600,155355924,987338130,1837386589,1776867597,202505400,193423993,644247516,312693570,348804948,318443904,6]⟩,⟨[fr95,fr88,fr399,fr5,fr6,fr8,fr9,fr100,fr23,fr12,fr13,fr388,fr400,fr122,fr123,fr268,fr401,fr67,fr391],[4633579575,6306032770,1576768320,2691555051,1224498930,3000,26821200,9368293394,4847045692,3747950550,825058350,19588573068,769185510,7796974443,3918581541,11800903305,3918581541,40534804230,30]⟩,⟨[fr95,fr88,fr5,fr6,fr8,fr10,fr100,fr23,fr12,fr13,fr388,fr403,fr404,fr122,fr123,fr268,fr405,fr67,fr391],[4633579575,6306032770,2691555051,1224498930,3000,1576768320,9368293394,4847045692,3747950550,825058350,19588573068,26821200,769185510,7796974443,3918581541,11800903305,3918581541,40534804230,30]⟩,⟨[fr95,fr88,fr5,fr6,fr8,fr100,fr23,fr12,fr13,fr388,fr407,fr403,fr122,fr123,fr408,fr268,fr409,fr67,fr391],[4633579575,6306032770,2691555051,1224498930,3000,9368293394,4847045692,3747950550,825058350,19588573068,1576768320,26821200,7796974443,3918581541,769185510,11800903305,3918581541,40534804230,30]⟩,⟨[fr141,fr422,fr95,fr88,fr3,fr5,fr6,fr8,fr100,fr23,fr13,fr423,fr123,fr390,fr424,fr425,fr268,fr67,fr391],[4672236273,230755653,3726192009,1886852837,14870982,3137636259,367349679,900,2806522423,1437259928,247517505,6983111907,1173343815,1124385165,8046360,473030496,1204152855,12145570287,9]⟩,⟨[fr527,fr521,fr158,fr531,fr399,fr5,fr8,fr9,fr13,fr446,fr108,fr529,fr532,fr268,fr533,fr185,fr55,fr67,fr391],[-308905305,6999482312,2882311452,8287036012,210235776,4713285004,400,3576160,110007780,102558068,166575580,163266524,2882311452,2191264384,2882311452,6824160420,2195880060,5404640564,4]⟩,⟨[fr527,fr521,fr158,fr192,fr95,fr399,fr8,fr9,fr23,fr13,fr446,fr534,fr108,fr529,fr535,fr536,fr55,fr67,fr391],[2222262537,-19549883560,-12156495060,661512472,13147586304,1261414656,2400,21456960,11645382696,660046680,615348408,14141032476,999453480,979599144,14141032476,9992395140,13175280360,31766330912,24]⟩,⟨[fr527,fr521,fr158,fr537,fr399,fr5,fr8,fr9,fr13,fr446,fr534,fr108,fr529,fr535,fr268,fr185,fr55,fr67,fr391],[1453948393,-2575107400,-2522413108,8287036012,420471552,9426570008,800,7152320,220015560,205116136,2522413108,333151160,326533048,2522413108,4382528768,13648320840,4391760120,10809281128,8]⟩,⟨[fr636,fr625,fr21,fr387,fr5,fr97,fr7,fr8,fr58,fr23,fr35,fr155,fr12,fr13,fr561,fr389,fr637,fr401,fr622],[3975911967,5630993961,4527605965,489382050,6684012897,501359691,3141374490,786915870,5079299963,1624272469,15548324505,6299836020,423456240,630395895,6744659766,523562160,2401726482,2401726482,15]⟩,⟨[fr636,fr625,fr21,fr5,fr97,fr7,fr9,fr58,fr23,fr35,fr155,fr12,fr13,fr561,fr640,fr641,fr637,fr405,fr622],[3975911967,5630993961,4527605965,6684012897,501359691,3141374490,489382050,5079299963,1624272469,15548324505,6299836020,423456240,630395895,6744659766,523562160,786915870,2401726482,2401726482,15]⟩,⟨[fr636,fr625,fr21,fr5,fr97,fr7,fr58,fr23,fr35,fr155,fr12,fr13,fr561,fr642,fr641,fr637,fr643,fr409,fr622],[3975911967,5630993961,4527605965,6684012897,501359691,3141374490,5079299963,1624272469,15548324505,6299836020,423456240,630395895,6744659766,489382050,786915870,2401726482,523562160,2401726482,15]⟩,⟨[fr636,fr647,fr625,fr21,fr5,fr7,fr58,fr35,fr12,fr13,fr648,fr73,fr649,fr637,fr621,fr650,fr651,fr81,fr622],[3091945502,453753872,4445683034,3565066764,5783567572,2722524558,4489463668,13475214571,366995408,546343109,10762320270,280698311,172300632,2013632608,5459857884,681993754,424131110,515178595,13]⟩,⟨[fr679,fr476,fr668,fr633,fr87,fr5,fr7,fr8,fr35,fr155,fr367,fr629,fr506,fr681,fr532,fr268,fr533,fr55,fr622],[-1047792869,13955668064,5315280420,70895271,6780615824,11519425423,837699864,209844232,10775167948,1679956272,130501880,139616576,13128536668,42026393,5034253184,1367902472,5034253184,3201820842,4]⟩,⟨[fr721,fr476,fr722,fr715,fr87,fr5,fr7,fr8,fr155,fr367,fr629,fr723,fr506,fr724,fr725,fr268,fr55,fr726,fr622],[238170651,2015621684,176534036,4182592678,3390307912,8560075916,418849932,104922116,839978136,65250940,69808288,105770124,1034893818,56460832,105770124,683951236,1246434066,141790542,2]⟩,⟨[fr679,fr476,fr668,fr633,fr715,fr727,fr87,fr5,fr7,fr8,fr155,fr367,fr629,fr534,fr506,fr535,fr268,fr55,fr622],[97018571,1338091700,-162230956,56460832,1811237734,84052786,3390307912,4099670188,418849932,104922116,839978136,65250940,69808288,218691788,1260737146,218691788,683951236,1811042386,2]⟩,⟨[fr141,fr95,fr88,fr949,fr5,fr6,fr8,fr9,fr100,fr23,fr12,fr13,fr941,fr950,fr123,fr268,fr951,fr67,fr945],[22222344132,22345655676,17838506020,1327503420,28001543628,5016209100,6000,3256663080,20092080848,6549303124,14270552460,1678303560,33961984836,829676640,9482646717,2557483584,9482646717,82620638220,60]⟩,⟨[fr141,fr95,fr88,fr5,fr6,fr8,fr10,fr100,fr23,fr12,fr13,fr941,fr953,fr954,fr123,fr268,fr955,fr67,fr945],[22222344132,22345655676,17838506020,28001543628,5016209100,6000,1327503420,20092080848,6549303124,14270552460,1678303560,33961984836,829676640,3256663080,9482646717,2557483584,9482646717,82620638220,60]⟩,⟨[fr141,fr95,fr88,fr5,fr6,fr8,fr100,fr23,fr12,fr13,fr941,fr957,fr954,fr123,fr958,fr268,fr959,fr67,fr945],[22222344132,22345655676,17838506020,28001543628,5016209100,6000,20092080848,6549303124,14270552460,1678303560,33961984836,1327503420,3256663080,9482646717,829676640,2557483584,9482646717,82620638220,60]⟩,⟨[fr965,fr95,fr88,fr3,fr5,fr6,fr8,fr100,fr23,fr13,fr966,fr122,fr123,fr944,fr967,fr968,fr268,fr67,fr945],[82967664,1123448361,1617162376,500064678,1489011285,501620910,600,1875857504,88190344,167830356,4223176116,1011104271,873254970,1427055246,325666308,132750342,1366865565,7761999144,6]⟩]
private theorem frk18000:FQ.allOk 18 frc18000=true:=by decide +kernel
@[reducible] private noncomputable def frc19000:List FQ.C:=[⟨[fr141,fr142,fr143,fr95,fr88,fr5,fr97,fr6,fr8,fr9,fr100,fr23,fr35,fr13,fr106,fr123,fr144,fr93,fr138,fr94],[8660341764,543006020,347437300,8704017292,4469509380,10561016564,8704017292,675018000,2000,425735441,6586763336,4830323408,1918930840,517853080,12644458052,1721756279,1042311900,1162683160,635744239,20]⟩,⟨[fr141,fr142,fr143,fr95,fr88,fr5,fr97,fr6,fr8,fr100,fr35,fr13,fr106,fr73,fr123,fr145,fr93,fr138,fr81,fr94],[4589188369,352953913,225834245,5094546224,2017730945,5824626989,5094546224,438761700,1300,3565747527,1247305046,336604502,7722711087,1288127101,1395869618,677502735,755744054,689961792,86096254,13]⟩,⟨[fr141,fr146,fr147,fr95,fr88,fr5,fr97,fr6,fr8,fr100,fr35,fr13,fr106,fr136,fr73,fr123,fr145,fr93,fr138,fr94],[4139762500,325803612,208462380,4694189096,1816432422,5320149519,4694189096,405010800,1200,3232667370,1151358504,310711848,7023776052,39982139,1297909809,1262274948,651607224,697609896,636887808,12]⟩]
private theorem frk19000:FQ.allOk 19 frc19000=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashG32x68pc70e8dc82a:MixRules62 .psi 32 ⟨1833653422,1833653422,-1722762757,437384641,985830724,-1423199365,-315404317,0,58134158,1519145907,25892654,33750900,-531538527,100,53073984,0,17371865⟩ 27150301:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 0 z0x0 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz z0x1 z0x3 d0x3 un h.q.hc h.pay.pos ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 1 z0x0 ezr erz ue kwz h.q.hi h.pay.pole.1 z0x1 z0x3 un h.q.hc h.pay.pos d0x3 d0x4 ζ
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d2x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 0 z0x0 d1x0 ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.pay.pos d0x1 z0x1 d3x1 hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 1 z0x0 d1x0 ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos d0x1 z0x1 ut d2x0 h.limit d2x1 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 d1x0 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 d2x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 3 z0x0 d1x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d0x1 z0x1 d2x3 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 d1x0 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d2x3 d2x0 re ζ
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d2x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 5 z0x0 d1x0 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 d1x0 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 d1x0 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 d1x0 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 9 z0x0 d1x0 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact False.elim (FQ.f7 frk7000 0 z0x0 d4x0 d1x0 h.q.hv.2 d2x2 h.q.he.1 vr vw)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 10 z0x0 d1x0 ez h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hc d0x1 z0x1 ut d2x3 d2x0 d3x0 ζ
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d2x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 5 z0x0 d1x0 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 d1x0 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 d1x0 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 d1x0 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 9 z0x0 d1x0 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact False.elim (FQ.f7 frk7000 0 z0x0 d4x0 d1x0 h.q.hv.2 d2x2 h.q.he.1 vr vw)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 d1x0 ez h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hc d0x1 z0x1 ut d2x3 d2x0 d3x0 ζ
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases step53 T (65) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (16) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 13 z0x0 ezr av erz h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc d0x1 z0x1 d2x1 d4x0 ζ
       ·exact False.elim (FQ.f2 frk2000 0 un d4x0 d3x0)
      ·rcases splitGap53 h.modT (by decide) (16) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 z0x0 h.pay.floor ezr d3x0 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d0x1 z0x1 d2x1 az d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 h.pay.floor ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d4x0 d2x1 ζ
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d2x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 z0x0 ezr erz ue h.q.hL h.cz h.q.hv.1 un h.q.hc d0x1 z0x1 d3x1 d1x0 az hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d0x1 z0x1 d1x0 h.limit d2x1 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 18 z0x0 erz h.q.hL h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 d2x0 h.limit ζ
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d2x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d2x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 erz h.q.hL d4x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 20 z0x0 erz h.q.hL d4x1 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d2x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 21 z0x0 erz h.q.hL d4x0 h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 22 z0x0 erz h.q.hL d4x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 erz h.q.hL d4x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d2x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 ezr erz h.q.hL d4x0 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d0x1 z0x1 d2x3 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 1 z0x0 ezr erz h.q.hL d4x0 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc d0x1 z0x1 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 erz h.q.hL d4x0 h.q.hi h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d2x3 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 3 z0x0 ezr erz h.q.hL d4x0 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc d0x1 z0x1 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 4 z0x0 erz h.q.hL d4x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 d3x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 5 z0x0 d2x2 erz h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.q.hc d0x1 z0x1 ut d2x3 d2x0 re ζ
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d2x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 z0x0 erz ue h.q.hL d3x1 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 7 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d2x3 d2x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d2x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d2x0 h.limit hz.hw ζ
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d2x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 z0x0 erz ue h.q.hL d3x1 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d2x3 d2x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d2x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.limit ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 z0x0 h.pay.floor ezr erz h.q.hL h.pay.pole.1 h.q.ha h.q.hv.1 h.q.hr un h.q.hc h.pay.pos d0x1 z0x1 d0x2 ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
   ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 12 z0x0 d2x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 ut az d1x0 ζ
    ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 13 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d2x0 d1x0 re ζ
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 14 z0x0 h.pay.floor ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ur d2x1 ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 2 ez h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d1x1 ut z0x0 rb d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 15 h.pay.floor ezr erz ue h.q.hL h.cz h.q.hv.1 un h.q.hc z0x1 d2x1 z0x0 d1x1 az hz.hw ζ
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 3 ez h.q.hL kwz h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d0x2 kz ut z0x1 z0x0 uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 4 ez h.q.hL kwz h.q.hi h.pay.pole.1 h.q.hc h.pay.pos d0x1 d0x2 kz ut z0x1 z0x0 uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 5 ez d0x1 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut z0x1 d0x0 uk h.q.he.2 ζ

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 0 h.pay.floor z0x1 d1x1 h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hK d0x0 cm ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 z0x1 h.so ie uv h.q.hL d1x0 h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos hg d1x2 ut d0x0 cm ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 1 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x0 cm ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 2 z0x1 d0x0 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg d1x2 z0x0 cm ζ
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 z0x0 h.so ie uv h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos hg z0x1 d1x2 ut d2x0 cm ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 3 z0x0 d2x0 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x1 d1x2 cm ζ
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 18 z0x0 d2x1 h.so ie uv h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d0x0 ut d1x0 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 19 z0x0 d2x0 h.so ie uv h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d2x1 ut d1x0 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 h.so ie uv h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d1x0 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 4 z0x0 d2x1 d1x0 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d0x0 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 5 z0x0 d2x0 d1x0 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 6 z0x0 d1x0 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 ζ
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 21 her ie uv h.q.hi h.b0 h.cz d0x1 h.pay.pos hg d0x2 z0x0 ut z0x2 cm gr ef ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 7 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz d0x1 d0x0 z0x2 cm gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x2 d0x1 z0x0 cm gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 9 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x1 d0x1 z0x0 cm gr hw ζ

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
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 0 h.so av h.q.hi h.b0 h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x1 wax1 hs d0x0 d2x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 10 h.so ie uv h.q.hi h.b0 h.pay.pole.1 h.cz hL h.q.hc h.pay.pos hg d2x1 wax1 ut hs d0x0 d2x0 ζ
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 1 h.so av h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 d2x0 ζ
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 11 h.so ie uv h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg d2x3 wax1 wax3 ut hs d0x0 d2x0 ζ
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 2 h.so av h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 d2x0 ζ
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 h.so ie uv h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg d2x3 wax1 ut hs wax3 d0x0 d2x0 ζ
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 3 g0x0 av h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.pay.pos rv hs d0x0 d2x2 wax2 lmu2 uk ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 g0x0 h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos rv ur hs wax0 d2x2 wax2 h.q.hs uk ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 0 hk y2 y h.so av h.q.hi h.b0 h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 d0x0 d1x0 cm lmu2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 1 hk y2 y h.so av h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 ur d0x0 d1x0 cm lmu2 uk ζ
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 2 hk y2 y h.so av h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 rv ur d1x0 d0x0 cm lmu ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 4 y2 y h.so ie uv h.q.hi h.b0 h.cz h.pay.pos g0x0 rv ur ut hs d0x0 d1x0 cm lmu2 ζ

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
   ·exact False.elim (FQ.f8 frk8000 0 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 1 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 13 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
    ·rcases step53 r (28) with d2x0|d2x0
     ·exact False.elim (FQ.f8 frk8000 2 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 14 wax0 high.eq d2x0 la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hc h.pay.pos hg d0x1 wax1 d1x0 d3x0 ζ
      ·exact False.elim (FQ.f9 frk9000 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 d3x2 hg d1x0 h.q.he.2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 15 wax0 g0x0 high.eq h.so ie av h.q.hL h.q.hi h.b0 h.cz h.q.he.1 h.q.hc h.pay.pos d0x1 wax1 d1x0 ut ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 16 wax0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d0x3 wax3 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact False.elim (FQ.f9 frk9000 1 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
     ·exact False.elim (FQ.f9 frk9000 2 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d2x0 d1x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 23 wax0 g0x0 d1x0 h.so h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 d0x2 d4x0 d2x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 0 wax0 g0x0 h.so h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d4x0 d2x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 17 wax0 high.eq h.so h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d3x1 d3x2 hg wax2 d0x2 um ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 18 wax0 d2x1 d2x0 high.eq h.so ie h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 d0x2 d2x5 ζ
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d2x0 d3x0)
      ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 19 wax0 g0x0 high.eq lm av h.cz wax1 h.q.ha h.q.hc h.pay.pos d0x2 wax2 d3x1 d4x0 d1x0 h.q.he.2 ζ
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (10) with d6x0|d6x0
         ·rcases step53 p (18) with d7x0|d7x0
          ·rcases step53 a (1) with d8x0|d8x0
           ·exact False.elim (FQ.f11 (x10:=0) frk11000 0 wax0 high.eq g0x0 h.q.hi un h.q.he.1 d4x0 d3x1 d6x0 d7x0 d8x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
            ·exact False.elim (FQ.f2 frk2000 1 d8x0 d9x0 ay)
            ·rcases step53 k (26) with d10x0|d10x0
             ·exact False.elim (FQ.f11 frk11000 1 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 d3x1 d6x0 d10x0 d7x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 20 wax0 g0x0 high.eq d10x0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d3x1 d6x0 d1x0 d5x0 d7x0 ζ
          ·rcases step53 k (26) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 21 wax0 g0x0 high.eq ie h.cz wax1 h.q.hv.1 h.q.hc d0x2 wax2 d4x0 high.w5 d3x1 d6x0 d8x0 d5x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 22 wax0 g0x0 high.eq d8x0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d4x0 d3x1 d6x0 d1x0 d5x0 ζ
         ·rcases step53 k (26) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 23 wax0 g0x0 high.eq ie h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos d0x2 wax2 d4x0 high.w5 d3x1 d7x0 d5x0 ζ
          ·rcases step53 T (46) with d8x0|d8x0
           ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 0 wax0 g0x0 high.eq d7x0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d4x0 d3x1 d9x0 d1x0 d5x0 ζ
            ·exact False.elim (FQ.f2 frk2000 2 un d9x0 d8x0)
           ·rcases splitGap53 h.modT (by decide) (11) with d9x0|d9x0
            ·exact False.elim (FQ.f2 frk2000 3 d8x0 d9x0 d5x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 1 wax0 g0x0 high.eq h.pay.floor d7x0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d4x0 d9x0 d1x0 d5x0 ζ
        ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
         ·rcases step53 T (49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 2 wax0 g0x0 high.eq lm h.pay.floor h.cz wax1 h.q.hc d5x2 d0x2 wax2 d3x1 d6x0 d7x0 d1x0 um ζ
          ·rcases step53 k (26) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 wax0 g0x0 d7x0 ie h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos d0x2 wax2 d4x0 high.w5 d8x0 um ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 3 g0x0 lm h.pay.floor d8x0 d7x0 h.q.hi h.cz wax1 h.q.hc d5x2 d0x2 wax2 high.w5 d6x0 d1x0 um ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 4 wax0 g0x0 high.eq h.pay.floor h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d6x0 high.w5 d3x1 d1x0 um ζ
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·rcases step53 p (53) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 2 wax0 high.eq g0x0 h.q.hv.2 d2x1 h.q.hv.1 d2x3 d3x0 h.q.he.2 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 5 wax0 high.eq d4x0 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc hg d0x2 wax2 ut d3x0 d2x0 h.q.he.2 high.w2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 6 wax0 g0x0 high.eq d2x1 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d3x0 ut d2x3 d2x0 d1x0 ζ
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 0 lm h.q.ha d2x1 hg d3x0 d1x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 7 wax0 g0x0 high.eq lm h.q.hi h.cz wax1 h.q.hc d2x1 d0x2 wax2 d3x0 ut d2x3 d2x0 d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 8 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 ut d2x1 d2x3 d2x0 d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 8 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 ut d2x1 d2x3 d2x0 d1x0 ζ
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x4)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 wax0 g0x0 d1x1 d1x0 high.eq ie h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc d0x2 wax2 d2x3 d1x5 high.w2 ζ
     ·exact False.elim (FQ.f6 frk6000 1 d1x0 d1x1 h.q.hi d2x2 h.q.he.2 high.w2)
     ·exact False.elim (FQ.f6 frk6000 2 d1x0 d1x1 ie d2x1 high.w2)
     ·exact False.elim (FQ.f6 frk6000 2 d1x0 d1x1 ie d2x1 high.w2)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 g0x0 lm h.pay.floor av h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc d0x1 y7 wax0 d2x1 d4x0 h.q.he.2 high.w2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 g0x0 high.eq lm h.pay.floor av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc d0x1 y7 d4x0 wax0 d2x1 d3x0 ζ
       ·exact False.elim (FQ.f1 frk1000 0 d1x0 d3x4)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 12 g0x0 high.eq lm h.q.hL d1x1 h.q.hi h.cz h.q.hv.1 h.q.hc d0x1 y7 ut wax0 d1x3 d1x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 13 g0x0 high.eq ie uv h.q.hL h.q.hi h.cz h.q.hc d0x1 y7 ut high.w5 wax0 d1x3 d1x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc d0x1 y7 ut wax0 d1x1 d1x3 d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc d0x1 y7 ut wax0 d1x1 d1x3 d1x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 15 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz h.q.hc wax1 d2x1 ge8 d1x1 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 16 g0x0 high.eq lm h.q.hL d0x1 h.q.hi h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x3 d0x0 high.w2 ζ
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 17 g0x0 high.eq lm h.q.hL h.q.hi h.cz h.q.ha h.q.hc d0x1 wax1 d2x1 ut ge8 d0x3 d0x0 d1x0 ζ
      ·exact False.elim (FQ.f6 frk6000 1 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 18 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 18 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 19 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 20 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz d0x1 h.q.hv.1 h.q.he.1 h.pay.pos y2 y ζ
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d2x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 21 g0x0 high.eq g0x1 lm av h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos y2 y d0x0 d3x1 d1x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 22 g0x0 high.eq g0x1 lm h.q.hL d2x1 h.q.hi h.cz h.q.hv.1 y2 y d0x0 ut d2x3 d2x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 23 g0x0 high.eq g0x1 lm h.q.hL h.q.hi h.cz h.q.ha d2x1 y2 y d0x0 ut d2x3 d2x0 d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 0 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.he.1 y2 y d0x0 ut d2x1 d2x3 d2x0 d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 0 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.he.1 y2 y d0x0 ut d2x1 d2x3 d2x0 d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 1 g0x0 d1x1 d1x0 high.eq g0x1 h.pay.floor ie h.q.hL h.q.hi h.pay.pole.1 h.cz y2 y d0x0 d1x5 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 2 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 3 d0x0 g0x0 lm h.so av h.q.hi h.b0 h.pay.pole.1 h.cz d0x1 un h.q.he.1 h.pay.pos y2 y g0x1 high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 4 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz y2 y d0x0 g0x1 ut high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 5 high.eq h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 cm high.w2 ζ
theorem cashG32x68p11897e1fef:MixRules62 .skip 32 ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 0 ezr erz kwz h.q.hi h.pay.pole.1 h.cz z0x1 z0x3 h.q.hr h.q.he.1 h.q.hc h.pay.pos h.bi uk ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 6 z0x0 d0x0 ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos z0x1 d2x1 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 7 z0x0 d0x0 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos z0x1 ut d1x0 h.limit d1x1 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 8 z0x0 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 10 z0x0 h.q.hv.2 erz h.q.hL d2x1 d2x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 11 z0x0 h.q.hv.2 d1x2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 14 z0x0 d0x0 ezr erz h.q.hL h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc z0x1 d1x3 h.bi d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d2x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 16 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 17 z0x0 h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 18 z0x0 d0x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 18 z0x0 d0x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 21 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 18 z0x0 d0x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 18 z0x0 d0x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact False.elim (FQ.f7 frk7000 0 z0x0 d2x0 d0x0 h.q.hv.2 d1x2 h.q.he.1 vr vw)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 22 z0x0 d0x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 22 z0x0 d0x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 0 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 22 z0x0 d0x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 22 z0x0 d0x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact False.elim (FQ.f7 frk7000 0 z0x0 d2x0 d0x0 h.q.hv.2 d1x2 h.q.he.1 vr vw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 1 z0x0 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos z0x1 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 2 z0x0 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 d0x0 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 3 z0x0 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc z0x1 d0x0 h.bi h.limit d1x1 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 8 z0x0 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 4 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 11 z0x0 h.q.hv.2 d1x2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 5 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc z0x1 d1x3 h.bi d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d2x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 16 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 17 z0x0 h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 6 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 7 z0x0 erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 21 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 8 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 9 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 10 z0x0 d2x1 d2x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr z0x1 d0x0 d1x3 h.bi d2x5 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 11 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 12 z0x0 erz h.q.hL d3x1 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 0 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 13 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 14 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut h.bi d1x0 h.limit ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 15 z0x0 d2x1 d2x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr z0x1 d1x3 h.bi d2x5 vw ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 16 z0x0 d1x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos z0x1 ut az h.bi d0x0 ζ
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 17 z0x0 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc z0x1 d1x0 h.bi h.limit d2x1 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 18 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d2x3 h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 19 z0x0 ezr h.q.hv.2 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc z0x1 ut d2x3 h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 20 z0x0 h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut d2x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 21 z0x0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc z0x1 d1x0 d2x3 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 22 z0x0 ezr h.q.hv.2 uv erz h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc z0x1 d2x3 h.bi h.limit ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 23 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d1x1 h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (FQ.f8 frk8000 3 d1x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 0 h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 ut z0x0 d1x0 h.bi d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 1 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 z0x0 d1x1 h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 1 h.q.hv.2 uv h.q.hL kwz h.cz h.q.he.1 h.q.hc h.pay.pos kz ut z0x1 z0x0 h.bi uk ζ
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 2 h.pay.floor z0x1 ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hK d0x0 cm h.bi uk h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 3 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x0 cm h.bi ζ
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 2 z0x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos hg z0x1 ut d1x0 cm h.bi um ζ
    ·rcases splitGap53 h.q.hp (by decide) (17) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 4 z0x0 d1x0 h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg z0x1 cm d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 5 z0x0 d1x0 h.so ie av h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos hg z0x1 d2x0 ut cm h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 3 z0x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d0x0 ut cm h.bi gr um ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 1 z0x0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 4 ie h.q.hi h.cz d0x1 h.q.he.1 h.pay.pos hg z0x0 ut z0x2 cm h.bi gr um ef ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 6 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz ut d0x0 z0x2 cm h.bi gr um hw ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 h.pay.floor ie av uv h.q.hL h.q.hi h.cz hg z0x2 ut z0x0 cm h.bi gr um hw ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 8 h.pay.floor her ie av uv h.q.hL h.b0 h.cz z0x1 ut z0x0 cm h.bi gr um hw ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 6 h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax1 hs d0x0 h.bi wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 9 h.so ie h.q.hi h.cz hL h.q.he.1 h.q.hc h.pay.pos hg wax1 ut hs d0x0 h.bi wax0 um ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 7 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax1 wax3 hs d0x0 h.bi wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 10 h.so ie h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos hg wax1 wax3 ut hs d0x0 h.bi wax0 um ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 8 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax1 hs d0x0 wax3 h.bi wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 11 h.so ie h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos hg wax1 ut hs wax3 d0x0 h.bi wax0 um ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 5 g0x0 h.so ie h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.pay.pos ur hs wax0 wax2 h.bi ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 9 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 hs d0x0 cm lmu h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 12 y h.so ie h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos g0x0 ur hs d0x0 cm lmu h.bi ζ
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
   ·exact False.elim (FQ.f8 frk8000 0 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 1 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 13 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax2 ζ
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exact False.elim (FQ.f8 frk8000 2 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 14 wax0 high.eq d1x0 h.so av la h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax1 ut d0x0 ζ
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 6 wax0 g0x0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax1 d0x0 h.bi d1x0 ζ
     ·rcases step53 r (30) with d2x0|d2x0
      ·exact False.elim (FQ.f9 frk9000 3 wax0 high.eq h.so ie h.b0 h.q.hv.1 d1x2 hg d0x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 7 wax0 g0x0 d2x0 h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d1x0 d1x1 wax1 h.bi ζ
   ·rcases step53 r (25) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 15 wax0 high.eq h.so ie av h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 un h.q.hc h.pay.pos hg wax3 d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 16 wax0 g0x0 high.eq d0x0 h.so ie av h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax3 ut h.bi ζ
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (FQ.f9 frk9000 1 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0 h.q.he.2)
     ·exact False.elim (FQ.f9 frk9000 2 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d1x0 d0x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 17 wax0 high.eq d0x0 la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 d2x0 d3x0 d1x0 ζ
       ·exact False.elim (FQ.f6 frk6000 3 wax0 high.eq d3x1 hg d3x3 d2x0 h.q.he.2)
      ·rcases step53 w (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 8 wax0 g0x0 ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d2x0 h.bi d1x0 d3x0 ζ
       ·rcases step53 k (21) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 9 wax0 g0x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos wax2 d2x0 d4x0 d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 10 wax0 g0x0 d4x0 d3x0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 h.bi d1x0 ζ
     ·rcases step53 k (21) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 frk9000 4 wax0 high.eq h.so ie h.b0 h.q.hv.1 d1x2 hg d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 18 wax0 high.eq d3x0 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos d1x1 d1x2 hg wax2 d2x0 um ζ
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f1 frk1000 0 d1x1 d3x0)
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d1x1 d4x0)
        ·rcases step53 r (24) with d5x0|d5x0
         ·exact False.elim (FQ.f5 frk5000 0 wax0 high.eq d2x0 d1x2 hg d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 19 wax0 g0x0 high.eq d2x0 d5x0 h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d4x1 h.bi d3x1 um ζ
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 20 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.hc y7 wax0 d1x1 d2x0 h.bi high.w2 ζ
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.modT (by decide) (26) with d4x0|d4x0
         ·rcases step53 k (34) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 g0x0 high.eq ie h.q.hL h.cz h.q.hv.1 h.q.hc y7 d2x0 high.w5 wax0 d1x1 d4x0 h.bi d5x0 d3x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 22 eq7 g0x0 high.eq d5x0 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc y7 d2x0 d1x1 d4x0 h.bi d3x0 ζ
         ·rcases step53 k (34) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 23 g0x0 high.eq h.pay.floor ie h.q.hL h.cz h.q.hv.1 h.q.hc y7 d2x0 high.w5 wax0 d1x1 h.bi d5x0 d3x0 ζ
          ·rcases step53 T (110) with d6x0|d6x0
           ·rcases splitGap53 h.modT (by decide) (27) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 eq7 g0x0 high.eq d5x0 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc y7 d2x0 d1x1 d7x0 h.bi d3x0 ζ
            ·exact False.elim (FQ.f2 frk2000 4 un d7x0 d6x0)
           ·rcases splitGap53 h.modT (by decide) (27) with d7x0|d7x0
            ·exact False.elim (FQ.f2 frk2000 5 d6x0 d7x0 d3x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 1 eq7 g0x0 high.eq h.pay.floor d5x0 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc y7 d2x0 d7x0 h.bi d3x0 ζ
        ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 g0x0 high.eq lm h.pay.floor ie uv h.q.hL h.cz h.q.hc d3x0 d3x2 y7 wax0 d1x1 d4x0 h.bi ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 3 g0x0 high.eq h.pay.floor ie uv h.q.hL h.cz h.q.he.1 h.q.hc d3x0 y7 d4x0 high.w5 wax0 d1x1 h.bi ζ
     ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 g0x0 high.eq ie h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc y7 ut wax0 d0x3 d1x0 h.bi d0x0 high.w2 ζ
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (239) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hc y7 d1x0 ut wax0 d0x3 h.bi d0x0 d2x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 g0x0 high.eq d3x0 h.q.hL d0x1 h.q.hi h.cz h.q.he.1 h.q.hc y7 d1x0 ut wax0 h.bi d0x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 g0x0 d2x1 d2x0 high.eq ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc y7 d1x0 wax0 d0x3 h.bi d2x5 ζ
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 8 g0x0 high.eq lm h.q.hL h.q.hi h.cz h.q.ha h.q.hc d0x1 y7 ut wax0 d0x3 h.bi d0x0 d1x0 ζ
      ·exact False.elim (FQ.f6 frk6000 1 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 ge8 d1x1 h.bi high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 ut ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 12 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc d0x1 wax1 ut high.w5 ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 14 g0x0 high.eq g0x1 lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y g0x1 d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 16 g0x0 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz d0x1 h.q.he.1 h.pay.pos y g0x1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 17 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz un h.q.he.1 y d0x0 g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 high.eq lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y g0x1 cm h.bi high.w2 ζ
theorem cashG256x68pb9177ed997:MixRules62 .skip 256 ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 11 z0x0 ezr erz ue kwz h.pay.pole.1 h.cz z0x1 z0x2 z0x3 h.q.hv.1 un h.q.hc h.pay.pos h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 4 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 19 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 z0x0 ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 d0x0 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 21 z0x0 ezr ez uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX z0x1 d0x0 h.bi h.limit d1x1 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 22 z0x0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 z0x0 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 0 z0x0 h.q.hv.2 erz h.q.hL d2x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 1 z0x0 h.q.hv.2 d1x2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 2 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 4 z0x0 ezr h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d1x3 h.bi d2x0 hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 z0x0 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 6 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 d1x3 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 7 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 8 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 11 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 2 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 13 z0x0 erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 d4x0 d2x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 ez erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 15 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 16 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 17 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 18 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 19 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 ez erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 15 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 20 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 22 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 ez erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 20 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 hz.hw ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 z0x0 d2x1 d2x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc vr h.q.hX z0x1 d0x0 d1x3 h.bi d2x5 ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d3x0 re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 ez erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 2 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 16 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 17 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 3 z0x0 ezr erz h.q.hL d2x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d3x0 re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 4 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 5 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 6 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 7 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 8 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 9 z0x0 ezr erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 4 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 5 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 6 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 7 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 10 z0x0 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d3x0 re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 4 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 11 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 6 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 7 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 5 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 12 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d1x1 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 13 z0x0 ezr ez av erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut d0x0 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 6 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 14 h.pay.floor ezr ez d0x1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 h.q.hX z0x0 az h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 15 ezr ez av erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.q.hc z0x1 h.q.hX ut z0x0 d0x0 h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 12 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut z0x1 z0x0 h.bi uk ζ
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x1 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX d0x0 cm h.bi uk h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 10 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX z0x0 cm h.bi h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 17 z0x0 her h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos z0x1 h.q.hX cm h.bi gr h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 18 her h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX z0x0 z0x2 cm h.bi gr h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 11 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hX z0x2 z0x0 cm h.bi gr h.q.he.2 hw ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 12 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x1 h.q.hX z0x0 cm h.bi gr h.q.he.2 hw ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 5 h.so av hX h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 hs d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 13 hk h.so ie uv hX h.cz hL h.q.hc h.pay.pos hg wax1 ut hs d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 6 h.so av h.q.hi h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 wax3 hs d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 14 hk h.so ie uv h.cz wax2 h.q.hc h.pay.pos hg wax1 wax3 ut hs d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 7 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 hs d0x0 wax3 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 15 hk h.so ie uv h.cz h.q.hc h.pay.pos hg wax2 wax1 ut hs wax3 d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 g0x0 hk ue h.pay.pole.1 h.cz un h.q.hc h.pay.pos wax1 wax0 wax2 h.bi d0x0 uk re d1x0 ζ
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·exact False.elim (FQ.f5 frk5000 1 d1x0 h.so h.b0 h.q.hv.1 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 g0x0 hk d4x0 d1x0 h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax1 wax0 wax2 h.bi d0x0 d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 21 g0x0 hk d3x0 h.so h.pay.pole.1 h.cz h.q.hc h.pay.pos wax1 wax0 wax2 h.bi d0x0 d2x0 h.q.he.2 re ζ
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact False.elim (FQ.f1 frk1000 0 d2x1 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 16 g0x0 hk h.q.hv.2 ue h.cz h.q.hc h.pay.pos d2x0 d2x2 wax1 wax0 wax2 d3x1 h.bi d0x0 uk h.q.he.2 ζ
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 frk2000 6 vr d1x0 h.q.he.2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 22 g0x0 d0x0 h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d1x0 wax1 hs wax0 wax2 h.bi d0x5 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 8 hk y h.so av ue h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 d0x0 cm lmu xmu h.bi h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 17 hk y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ut d0x0 cm lmu xmu h.bi h.q.he.2 ζ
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
   ·exact False.elim (FQ.f8 frk8000 7 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 18 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut h.q.he.2 ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 3 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 4 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d2x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 19 wax0 high.eq d1x0 h.so la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg h.q.hX wax1 d2x0 d0x0 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 5 wax0 high.eq d2x1 hg d2x3 d3x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 20 wax0 g0x0 d2x1 d2x0 high.eq h.pay.floor ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.q.hX wax1 d3x0 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 21 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos d0x1 hg d0x2 h.q.hX wax1 h.bi um h.q.he.2 ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 22 wax0 high.eq av la wax2 h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hc h.pay.pos hg wax3 d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 23 wax0 high.eq h.so uv wax2 h.q.hi h.cz wax1 h.q.hc h.pay.pos d0x1 hg d0x2 wax3 h.bi um h.q.he.2 ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (179) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 6 wax0 high.eq h.so h.b0 h.q.hv.1 h.q.ha hg d2x0 d1x0)
      ·rcases step53 r (178) with d3x0|d3x0
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 7 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d3x0)
       ·rcases step53 w (333) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 23 wax0 g0x0 d2x0 d3x0 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi d0x0 h.q.he.2 d4x0 ζ
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 8 wax0 d4x0 h.so h.q.hv.2 h.b0 h.q.hv.1 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 0 wax0 g0x0 d1x0 h.so h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos d3x0 wax2 h.bi d2x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 0 wax0 g0x0 high.eq d1x0 h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi d3x0 d2x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 1 wax0 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos d3x1 hg wax2 h.bi d2x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 2 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc hg wax2 d3x2 d0x0 h.q.he.2 ζ
      ·rcases step53 r (180) with d3x0|d3x0
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 9 wax0 high.eq d2x1 hg d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 3 wax0 g0x0 d2x1 d2x0 high.eq d3x0 h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 4 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos d0x1 hg d0x2 wax2 h.bi um h.q.he.2 ζ
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 10 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d3x0 h.q.he.2)
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 T (867) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (216) with d6x0|d6x0
           ·rcases step53 p (798) with d7x0|d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 11 high.eq g0x0 lm h.pay.floor h.q.he.1 high.w5 wax0 d9x0 d7x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 5 g0x0 high.eq lm d9x0 h.q.hL h.cz h.q.hc h.q.hX y7 d3x0 wax0 d1x1 d6x0 d8x0 d2x0 d4x0 h.q.he.2 ζ
             ·rcases step53 p (795) with d9x0|d9x0
              ·rcases step53 a (1) with d10x0|d10x0
               ·exact False.elim (FQ.f12 frk12000 0 g0x0 high.eq d8x0 ie h.q.hv.1 un d3x0 wax0 d1x1 d6x0 h.bi d10x0 d9x0)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
                ·exact False.elim (FQ.f2 frk2000 1 d10x0 d11x0 ay)
                ·rcases step53 k (276) with d12x0|d12x0
                 ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 12 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d12x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 6 eq7 g0x0 high.eq d8x0 d12x0 h.q.hL h.cz h.q.hc h.q.hX y7 d1x1 d6x0 h.bi d2x0 d4x0 h.q.he.2 d9x0 ζ
              ·rcases step53 k (276) with d10x0|d10x0
               ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 12 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d10x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 7 eq7 g0x0 high.eq d8x0 d10x0 h.q.hL h.cz h.q.hc h.q.hX y7 d1x1 d6x0 h.bi d2x0 d4x0 h.q.he.2 d7x0 ζ
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases splitGap53 h.modT (by decide) (214) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 8 g0x0 high.eq lm h.q.hL h.q.hi h.cz h.q.hc h.q.hX y7 d3x0 wax0 d1x1 d9x0 d8x0 d2x0 d4x0 h.q.he.2 ζ
              ·rcases step53 k (277) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 9 g0x0 high.eq lm d7x0 h.q.hL h.cz h.q.hc h.q.hX y7 d3x0 wax0 d1x1 d8x0 d2x0 d10x0 d4x0 h.q.he.2 ζ
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 10 eq7 g0x0 high.eq h.pay.floor d10x0 h.q.hL h.q.hi h.cz h.q.ha h.q.hc h.q.hX y7 d1x1 d8x0 d2x0 d4x0 h.q.he.2 ζ
             ·rcases step53 k (276) with d9x0|d9x0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 12 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d9x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 11 eq7 g0x0 high.eq d8x0 d9x0 h.q.hL h.cz h.q.hc h.q.hX y7 d3x0 d1x1 d6x0 h.bi d2x0 d4x0 h.q.he.2 ζ
           ·exact False.elim (FQ.f2 frk2000 7 un d6x0 d5x0)
          ·rcases step53 k (276) with d6x0|d6x0
           ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 12 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d6x0)
           ·rcases step53 p (795) with d7x0|d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 12 eq7 g0x0 high.eq h.pay.floor d6x0 d5x0 h.q.hL h.cz h.q.hc h.q.hX y7 d3x0 d8x0 d2x0 d4x0 h.q.he.2 d7x0 ζ
             ·rcases step53 T (871) with d9x0|d9x0
              ·rcases splitGap53 h.modT (by decide) (217) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 13 eq7 g0x0 high.eq d8x0 d6x0 h.q.hL h.cz h.q.hc h.q.hX y7 d1x1 d10x0 h.bi d2x0 d4x0 h.q.he.2 d7x0 ζ
               ·exact False.elim (FQ.f2 frk2000 8 un d10x0 d9x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 14 eq7 g0x0 high.eq h.pay.floor d8x0 d6x0 d9x0 h.q.hL h.cz h.q.hc h.q.hX y7 d3x0 h.bi d2x0 d4x0 h.q.he.2 ζ
            ·rcases step53 b (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 15 g0x0 high.eq lm h.pay.floor d7x0 d5x0 h.q.hL h.cz h.q.hc h.q.hX y7 d3x0 wax0 d8x0 d2x0 d4x0 h.q.he.2 ζ
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 16 eq7 g0x0 high.eq d8x0 d6x0 d7x0 h.q.hL h.cz h.q.hc h.q.hX y7 d3x0 d1x1 h.bi d2x0 d4x0 h.q.he.2 ζ
         ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 13 lm h.q.hv.2 h.q.hv.1 hg d4x2 d5x0 h.q.he.2)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 17 g0x0 high.eq h.pay.floor h.q.hv.2 ie h.q.hL h.cz h.q.hc h.q.hX y7 d5x0 high.w5 wax0 d1x1 h.bi d2x0 um ζ
       ·exact False.elim (FQ.f1 frk1000 0 d0x0 d2x4)
     ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 10 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d1x0 h.q.he.2)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (2078) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 18 g0x0 high.eq h.q.hv.2 h.q.hL d0x1 h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 d0x3 h.bi d0x0 h.q.he.2 d3x0 ζ
        ·rcases step53 a (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 19 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc h.q.hX y7 d1x0 ut wax0 d0x3 h.bi d0x0 d4x0 d2x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 20 g0x0 high.eq d4x0 d3x0 h.q.hL d0x1 h.cz h.q.hc h.q.hX y7 ut wax0 d0x2 h.bi d0x0 d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 21 g0x0 d2x1 d2x0 high.eq h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.q.hX y7 wax0 d0x3 h.bi d2x5 h.q.he.2 high.w2 ζ
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 b (0) with d2x0|d2x0
       ·rcases step53 i (0) with d3x0|d3x0
        ·rcases step53 k (277) with d4x0|d4x0
         ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 14 high.eq g0x0 lm d0x1 wax0 d3x0 d1x0 d4x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 22 eq7 g0x0 high.eq d4x0 h.q.hL h.q.hi h.cz h.q.ha h.q.hc h.q.hX y7 ut d0x3 d2x0 d0x0 d1x0 h.q.he.2 ζ
        ·exact False.elim (FQ.f3 frk3000 2 d3x0 d0x1 d1x0 h.q.he.2)
       ·exact False.elim (FQ.f4 frk4000 0 d2x0 d0x1 h.bi d1x0 h.q.he.2)
      ·exact False.elim (FQ.f6 frk6000 1 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 23 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 23 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 h.q.hX ge8 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 1 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 2 g0x0 high.eq h.q.hv.2 uv h.q.hL h.cz h.q.hc wax1 h.q.hX ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 3 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 4 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 5 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 6 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz d0x1 h.q.hv.1 h.pay.pos h.q.hX y ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 7 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hX y d0x0 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 8 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y g0x1 ut d0x0 h.q.he.2 ζ
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 15 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d3x0 h.q.he.2)
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 frk2000 9 d4x0 d5x0 d2x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (512) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 1 d0x0 g0x0 d0x2 h.q.hi h.cz d0x1 h.q.hv.1 h.pay.pos y d3x0 g0x1 d5x0 h.bi d7x0 d2x0 high.w2 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 9 d0x0 g0x0 high.eq d7x0 d0x2 h.q.hi h.cz d0x1 h.pay.pos y g0x1 d5x0 d6x0 h.bi ay d1x0 d2x0 h.q.he.2 ζ
         ·rcases step53 k (512) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 10 d0x0 g0x0 high.eq lm h.so d0x2 h.cz d0x1 h.q.hv.1 h.pay.pos y d6x0 g0x1 d5x0 ya d7x0 d2x0 h.q.he.2 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 11 d0x0 g0x0 high.eq d7x0 d0x2 h.q.hi h.cz d0x1 h.pay.pos y d6x0 g0x1 d5x0 ya h.bi d1x0 d2x0 h.q.he.2 ζ
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact False.elim (FQ.f2 frk2000 9 d5x0 d6x0 d2x0)
         ·rcases step53 r (512) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 1 d0x0 g0x0 d0x2 h.q.hi h.cz d0x1 h.q.hv.1 h.pay.pos y d3x0 g0x1 d6x0 h.bi d7x0 d2x0 high.w2 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 9 d0x0 g0x0 high.eq d7x0 d0x2 h.q.hi h.cz d0x1 h.pay.pos y g0x1 d6x0 h.bi d4x0 d1x0 d2x0 h.q.he.2 ζ
        ·rcases step53 r (512) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 2 d0x0 g0x0 d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 h.q.hv.1 h.pay.pos y d3x0 g0x1 h.bi d6x0 d2x0 high.w2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 10 d0x0 g0x0 high.eq d6x0 d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 h.pay.pos y g0x1 h.bi d4x0 d1x0 d2x0 h.q.he.2 ζ
        ·rcases step53 w (1024) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 11 d0x0 g0x0 high.eq d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 h.pay.pos y d3x0 g0x1 d5x2 h.bi d1x0 d2x0 d6x0 ζ
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 16 d0x0 high.eq g0x0 d6x0 h.so h.b0 h.q.hv.1 d5x1 d3x0 d4x0)
        ·exact False.elim (FQ.f7 frk7000 1 high.eq lm ie h.q.hv.1 d5x1 d4x0)
        ·exact False.elim (FQ.f7 frk7000 1 high.eq lm ie h.q.hv.1 d5x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 12 d0x0 g0x0 high.eq h.q.hv.2 ie d0x2 h.pay.pole.1 h.cz d0x1 h.pay.pos d4x1 y g0x1 d4x2 h.bi d1x0 d2x0 ζ
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 frk2000 10 d4x1 d5x0 ay)
        ·rcases step53 k (512) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 17 d0x0 high.eq g0x0 h.so h.b0 h.q.hv.1 d4x1 d7x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 3 d0x0 g0x0 d7x0 h.so d0x2 h.pay.pole.1 h.cz d0x1 h.pay.pos y d3x0 g0x1 h.bi d1x0 d2x0 h.q.he.2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 13 d0x0 g0x0 high.eq d6x0 d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 h.pay.pos d4x1 y g0x1 h.bi d1x0 d2x0 h.q.he.2 ζ
     ·rcases splitGap53 h.q.hp (by decide) (256) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 18 g0x0 lm h.q.hv.2 h.q.hv.1 d2x2 d3x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 4 d0x0 g0x0 h.so d0x2 h.q.hi h.cz d0x1 h.pay.pos d2x1 y d3x0 g0x1 h.bi d1x0 um h.q.he.2 ζ
    ·rcases splitGap53 h.q.hp (by decide) (256) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 19 d1x0 high.eq g0x0 d1x1 h.q.hv.2 d2x0 h.q.he.2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 14 d0x0 g0x0 d1x1 d1x0 high.eq h.pay.floor ie d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 y d2x0 g0x1 h.bi d1x5 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 15 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hX y d0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 16 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos h.q.hX y ut g0x1 cm h.bi h.q.he.2 high.w2 ζ
theorem cashA256x68p95f3ae9b55:Rules53 .a 256 ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 13 z0x0 ezr h.so erz ue h.q.hi h.cz z0x1 z0x2 z0x3 un h.q.hc h.pay.pos h.pay.pole.1 h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 14 z0x0 ezr h.so erz ue h.q.hi z0x1 z0x2 un h.q.hc h.pay.pos h.pay.pole.1 z0x3 z0x4 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 4 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 5 z0x0 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d1x1 az h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 6 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 d0x0 az h.bi hz.hw ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 7 z0x0 ezr ez h.q.hL h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 3 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 8 z0x0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 9 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 10 z0x0 ezr h.q.hv.2 erz h.q.hL d2x1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 11 z0x0 h.q.hv.2 d1x2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 13 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit ζ
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 3 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 3 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 3 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 14 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d4x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 ezr erz h.q.hL d4x1 d4x0 h.cz h.q.hr un h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 3 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 20 z0x0 ezr erz h.q.hL d3x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 22 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d2x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 ezr h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 3 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 1 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 3 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 3 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 4 z0x0 ezr erz h.q.hL h.q.hi h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX z0x1 d1x3 h.bi d2x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 5 z0x0 ezr ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pole.1 h.q.hX z0x1 ut d1x3 h.bi hz.hw ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 3 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 3 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 6 z0x0 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 8 z0x0 ezr erz h.q.hL d3x1 d3x0 h.cz h.q.hv.1 h.q.hr un h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 9 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 10 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 11 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 3 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 12 z0x0 ezr erz h.q.hL d2x1 d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d3x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 13 z0x0 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 14 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 15 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 17 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 3 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 18 z0x0 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 re d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 19 z0x0 ez h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 20 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 15 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 3 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 21 z0x0 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 re d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 19 z0x0 ez h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 20 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 15 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 3 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 3 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 22 z0x0 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 8 z0x0 ezr erz h.q.hL d3x1 d3x0 h.cz h.q.hv.1 h.q.hr un h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 23 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 10 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 11 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 3 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 0 z0x0 ezr erz h.q.hL d2x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 9 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 13 z0x0 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 1 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 15 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 2 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 3 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 3 z0x0 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 re d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 19 z0x0 ez h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 1 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 15 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 3 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 4 z0x0 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 re d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 19 z0x0 ez h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 5 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 15 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 6 z0x0 h.pay.floor ezr ez erz h.q.hL h.q.hr h.q.hc z0x1 h.q.hX z0x2 az rb h.bi hz.hw re ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 7 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hr h.q.hc h.q.hX z0x1 z0x0 az rb h.bi hz.hw re ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
    ·exact False.elim (FQ.f6 frk6000 4 z0x0 ez kwz h.q.hv.1 d1x0)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 15 z0x0 h.so h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d1x0 ut h.bi d3x0 h.q.he.2 d0x0 ζ
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 16 z0x0 d3x0 ve h.q.hL z0x1 h.q.hi h.cz d2x0 h.q.hc h.pay.pos h.pay.pole.1 d3x3 z0x2 h.bi d3x5 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 17 z0x0 ez h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d1x0 ut h.bi d2x0 d2x1 d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 4 z0x0 ez kwz h.q.hv.1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 18 z0x0 h.so h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos d0x0 z0x2 d3x0 h.bi d0x1 d2x0 h.q.he.2 ζ
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 4 z0x0 ez kwz h.q.hv.1 d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 8 z0x0 h.q.hL z0x1 h.q.hi h.cz h.q.hc d2x0 d2x2 z0x2 d3x0 d1x1 h.bi d0x1 uk h.q.he.2 d4x0 ζ
       ·rcases splitGap53 h.modT (by decide) (2) with d5x0|d5x0
        ·exact False.elim (FQ.f2 frk2000 11 d4x0 d5x0 um)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 2 h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d3x0 d5x0 h.bi d0x1 uk um h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 19 z0x0 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos z0x1 h.q.hX z0x2 ut h.bi uk um ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 20 ez z0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX ut z0x0 h.bi uk um ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 9 z0x1 h.q.hv.2 ie uv h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 hg h.q.hX d0x0 cm h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 17 z0x1 d0x0 h.so av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.pay.pole.1 hg h.q.hX z0x0 cm ζ
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 10 h.so ie uv h.q.hL z0x0 h.q.hi h.cz h.pay.pos hg h.q.hX z0x2 ut d0x0 cm h.bi um ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 18 d0x0 h.so av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.pay.pole.1 hg h.q.hX z0x2 z0x1 cm ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 11 z0x0 her h.so ie h.q.hi h.cz z0x1 h.pay.pos hg h.q.hX z0x2 ut cm h.bi gr um ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 19 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz h.q.hX z0x1 ut z0x0 cm h.bi gr hw um ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 12 hk h.so av hX h.q.hi h.b0 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax1 d0x0 wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 20 hk h.so ie uv hX h.q.hi h.cz hL h.q.hc h.pay.pos hg wax1 ut d0x0 h.bi wax0 um ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 13 hk h.so av h.q.hi h.b0 h.cz wax2 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax3 wax1 d0x0 wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 21 hk h.so ie uv h.q.hi h.cz wax2 h.q.hc h.pay.pos hg wax3 wax1 ut d0x0 h.bi wax0 um ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 14 hk h.so av h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax2 wax1 d0x0 wax3 wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 22 hk h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos hg wax2 wax1 ut wax3 d0x0 h.bi wax0 um ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 12 g0x0 hk h.so ie h.q.hi h.cz un h.q.hc h.pay.pos h.pay.pole.1 wax2 rv ur wax1 wax0 h.bi ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 15 hk y h.so av h.q.hi h.cz h.q.ha h.q.he.1 h.pay.pos h.pay.pole.1 g0x0 ur hs d0x0 cm lmu xmu uk ζ
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 23 hk y h.so ie uv h.q.hi h.cz h.pay.pos g0x0 ut d0x0 cm lmu xmu h.bi d1x0 um ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 2 d2x0 g0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 0 hk d2x1 y h.so ie h.q.hi h.cz un h.pay.pos h.pay.pole.1 g0x0 rv ur d1x0 d1x1 xmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 1 d2x0 hk y h.so ie h.q.hi h.cz un h.pay.pos h.pay.pole.1 d2x1 rv ur d1x0 d1x1 xmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 2 hk y h.so ie ue h.q.hi h.cz h.q.he.1 h.pay.pos h.pay.pole.1 ut d2x1 d1x0 d0x0 cm xmu h.bi ζ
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
   ·exact False.elim (FQ.f8 frk8000 9 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 10 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 3 wax0 high.eq h.so ie av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos h.pay.pole.1 hg h.q.hX wax2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 4 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 hg h.q.hX wax1 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 5 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax3 ζ
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 6 wax0 high.eq h.so ie av h.q.hL h.b0 h.cz wax1 h.q.hv.1 un h.q.hc h.pay.pos h.pay.pole.1 hg wax2 d0x0 ζ
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact False.elim (FQ.f2 frk2000 9 d2x0 d3x0 d1x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 13 wax0 g0x0 h.so ie h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 d0x0 d3x0 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 7 wax0 g0x0 high.eq ie h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 wax2 d0x0 h.bi d2x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 8 wax0 high.eq h.so ie h.q.hL h.q.hi h.b0 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 d2x1 hg wax2 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 9 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pole.1 hg wax2 d2x2 d1x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 10 wax0 high.eq h.so uv h.q.hL h.q.hi h.b0 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos d1x1 hg d1x2 wax2 um ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (87) with d3x0|d3x0
       ·rcases step53 r (170) with d4x0|d4x0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 20 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 a (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 11 wax0 g0x0 high.eq d4x0 h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 d1x1 d2x0 d3x0 h.bi d7x0 d5x0 d6x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 12 wax0 g0x0 high.eq lm d7x0 d4x0 h.cz wax1 h.q.hc h.q.hX wax2 d1x1 d2x0 d3x0 h.bi d5x0 d6x0 ζ
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 13 lm h.q.hv.2 h.q.hv.1 hg d6x2 d2x0 h.q.he.2)
         ·exact False.elim (FQ.f1 frk1000 0 d0x0 d5x4)
       ·rcases step53 r (170) with d4x0|d4x0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 20 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 T (355) with d7x0|d7x0
           ·rcases splitGap53 h.modT (by decide) (88) with d8x0|d8x0
            ·rcases step53 p (286) with d9x0|d9x0
             ·rcases step53 b (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 13 wax0 g0x0 high.eq lm d4x0 h.cz wax1 h.q.hc h.q.hX wax2 d1x1 d2x0 d8x0 d10x0 d5x0 d6x0 d9x0 ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 14 wax0 g0x0 high.eq lm d10x0 d4x0 h.cz wax1 h.q.hc h.q.hX wax2 d1x1 d2x0 d8x0 h.bi d5x0 d6x0 ζ
             ·rcases step53 b (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 15 wax0 g0x0 high.eq lm h.pay.floor d4x0 d9x0 h.cz wax1 h.q.hc h.q.hX wax2 d3x0 d2x0 d10x0 d5x0 d6x0 ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 16 wax0 g0x0 high.eq lm d10x0 d4x0 d9x0 h.cz wax1 h.q.hc h.q.hX wax2 d3x0 d2x0 h.bi d5x0 d6x0 ζ
            ·exact False.elim (FQ.f2 frk2000 12 un d8x0 d7x0)
           ·rcases step53 k (212) with d8x0|d8x0
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 21 wax0 g0x0 high.eq lm h.q.hv.2 ie h.q.hv.1 d8x0)
            ·rcases step53 p (283) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 17 wax0 g0x0 high.eq h.pay.floor d4x0 d8x0 d7x0 h.cz wax1 h.q.hc h.q.hX wax2 d2x0 h.bi d5x0 d6x0 d9x0 ζ
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 18 wax0 g0x0 high.eq lm h.pay.floor d4x0 d9x0 d7x0 h.cz wax1 h.q.hc h.q.hX wax2 d2x0 h.bi d5x0 d6x0 ζ
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 13 lm h.q.hv.2 h.q.hv.1 hg d6x2 d2x0 h.q.he.2)
         ·exact False.elim (FQ.f2 frk2000 13 un d3x0 d5x4)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 p (304) with d4x0|d4x0
        ·rcases step53 T (340) with d5x0|d5x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact False.elim (FQ.f11 frk11000 22 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 d1x1 d6x0 d4x0 d5x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 19 wax0 g0x0 high.eq h.pay.floor d6x0 ie h.cz wax1 h.q.hc h.q.hX wax2 high.w5 d1x1 h.bi d3x0 d4x0 d5x0 ζ
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 20 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 d2x0 high.w5 d1x1 h.bi d6x0 d3x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 21 wax0 g0x0 high.eq h.pay.floor d6x0 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 d2x0 d1x1 h.bi d3x0 d4x0 ζ
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 22 wax0 g0x0 high.eq d4x0 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 d2x0 high.w5 d1x1 h.bi d5x0 d3x0 ζ
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 16 wax0 g0x0 high.eq h.pay.floor ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 d2x0 d1x1 d6x0 h.bi ay d3x0 ζ
          ·rcases step53 T (347) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 17 wax0 g0x0 high.eq d5x0 ie h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 d6x0 d2x0 d1x1 ya h.bi d3x0 d7x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 18 wax0 g0x0 high.eq h.pay.floor d5x0 d7x0 ie h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 d6x0 d2x0 ya h.bi d3x0 ζ
       ·rcases step53 k (213) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 23 wax0 g0x0 high.eq lm ie h.q.hv.1 d2x0 d5x0 d4x0 ay)
         ·rcases step53 r (172) with d6x0|d6x0
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 0 lm ie h.q.hv.1 hg d5x0 d2x0 ya d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 23 wax0 g0x0 high.eq h.pay.floor d6x0 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 high.w5 d1x1 h.bi d4x0 um ζ
        ·rcases step53 r (172) with d5x0|d5x0
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 1 wax0 high.eq d4x0 hg d3x2 d5x0)
         ·rcases splitGap53 h.q.hp (by decide) (86) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 0 wax0 g0x0 high.eq h.pay.floor d5x0 d4x0 uv h.q.hi h.cz wax1 h.q.hc d3x0 h.q.hX wax2 d1x1 d6x0 h.bi ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 1 wax0 g0x0 high.eq h.pay.floor d4x0 uv h.q.hi h.cz wax1 h.q.he.1 h.q.hc d3x0 h.q.hX wax2 d6x0 d1x1 h.bi ζ
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 2 high.eq lm h.q.hv.2 d0x1 h.q.hv.1 h.q.ha hg d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (798) with d4x0|d4x0
        ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 3 wax0 g0x0 high.eq h.q.hv.2 d0x1 h.q.hv.1 d0x3 d1x0 h.q.he.2 d4x0)
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 2 wax0 g0x0 high.eq d2x0 d4x0 h.cz wax1 h.q.hc h.q.hX wax2 ut d0x2 d1x0 h.bi d3x0 d5x0 d0x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 g0x0 d2x0 d5x0 h.q.hi h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 ut d0x3 d1x0 h.bi d3x0 d0x0 ζ
       ·exact False.elim (FQ.f7 frk7000 2 d3x0 high.eq d3x1 h.q.hv.2 hg d1x0 h.q.he.2 high.w2)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 4 wax0 g0x0 high.eq h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 d1x0 ut d0x3 h.bi d3x0 d2x0 d0x0 ζ
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 frk2000 10 d3x1 d4x0 ay)
        ·rcases step53 p (829) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 5 wax0 g0x0 high.eq ie d0x1 h.cz wax1 h.q.hc h.q.hX wax2 d1x0 ut d3x3 h.bi d2x0 d5x0 d0x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 6 wax0 g0x0 high.eq d5x0 d0x1 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d3x1 h.q.hX wax2 ut h.bi d2x0 d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 wax0 g0x0 high.eq d0x1 h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 d1x0 ut d3x2 d3x3 h.bi d2x0 d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 8 wax0 g0x0 high.eq d2x1 d2x0 ie h.q.hi h.cz wax1 h.q.hc h.pay.pole.1 h.q.hX wax2 d1x0 d0x3 h.bi d2x5 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 4 wax0 g0x0 high.eq lm d0x1 d1x0 d2x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 wax0 high.eq d2x0 h.q.hi h.cz wax1 h.q.ha h.q.hc hg h.q.hX wax2 ut d0x2 d0x3 h.bi d1x0 d0x0 ζ
     ·exact False.elim (FQ.f6 frk6000 1 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 10 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.q.hX wax2 ut d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 10 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.q.hX wax2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 11 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX wax1 wax0 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 12 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX wax1 ge8 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 13 g0x0 high.eq g0x1 lm ie av la h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.he.1 h.pay.pos h.pay.pole.1 h.q.hX y ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 14 g0x0 high.eq lm ie av la h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.he.1 h.pay.pos h.pay.pole.1 h.q.hX y g0x1 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 15 high.eq lm ie av la h.q.hL h.q.hi h.b0 h.cz un h.q.he.1 h.pay.pos h.pay.pole.1 h.q.hX y g0x0 g0x1 ζ
theorem cashG64x68p1667fda45c:MixRules62 .skip 64 ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 3 z0x0 ezr erz ue h.pay.pole.1 h.cz z0x2 z0x3 h.q.hv.1 un h.q.hc h.pay.pos h.bi uk ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 21 z0x0 d1x0 h.q.hv.2 erz h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX z0x1 ut az h.bi d0x0 ζ
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 22 z0x0 ezr ez uv h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX z0x1 d1x0 h.bi h.limit d2x1 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 23 z0x0 ez d2x2 erz h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 0 z0x0 ez erz d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 1 z0x0 h.q.hv.2 erz d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 2 z0x0 h.q.hv.2 d2x2 erz d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 3 z0x0 h.q.hv.2 erz d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 4 z0x0 h.q.hv.2 erz d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 5 z0x0 ezr h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d2x3 h.bi d3x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 0 z0x0 ez erz d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 6 z0x0 ezr h.q.hv.2 erz d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 7 z0x0 ezr h.q.hv.2 erz d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 d2x3 h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 8 z0x0 ezr h.q.hv.2 erz d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 4 z0x0 h.q.hv.2 erz d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 9 z0x0 ez h.q.hv.2 d2x2 erz h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 10 z0x0 erz d5x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d6x0 d3x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 11 z0x0 h.q.hv.2 erz d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 12 z0x0 h.q.hv.2 erz d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 13 z0x0 h.q.hv.2 erz d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 3 z0x0 h.q.hv.2 erz d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 4 z0x0 h.q.hv.2 erz d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 14 z0x0 erz d5x1 d5x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 d6x0 d3x0 re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 11 z0x0 h.q.hv.2 erz d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 15 z0x0 ez erz d6x1 d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 16 z0x0 ez erz d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d3x0 hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 17 z0x0 ez erz d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 18 z0x0 ez erz d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 19 z0x0 ez erz d5x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d3x0 hz.hw ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 20 z0x0 erz d5x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d6x0 d3x0 re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 11 z0x0 h.q.hv.2 erz d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 21 z0x0 ez erz d6x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 16 z0x0 ez erz d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d3x0 hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 17 z0x0 ez erz d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 18 z0x0 ez erz d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 hz.hw ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 22 z0x0 erz d5x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d6x0 d3x0 re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 11 z0x0 h.q.hv.2 erz d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 21 z0x0 ez erz d6x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 13 z0x0 h.q.hv.2 erz d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 17 z0x0 ez erz d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 18 z0x0 ez erz d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 hz.hw ζ
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 23 z0x0 d5x0 h.q.hi h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 re d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 0 z0x0 ue d5x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 re d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 1 z0x0 ue d5x0 h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.hc h.q.hX z0x1 h.bi d3x0 re d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 2 z0x0 ue d5x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 re d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 3 z0x0 ue d5x0 h.pay.pole.1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d3x0 re d4x0 ζ
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 4 z0x0 d3x1 d3x0 ve h.q.hi h.pay.pole.1 h.cz h.q.hc vr h.q.hX z0x1 d1x0 d2x3 h.bi d3x5 ζ
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 5 z0x0 ezr erz d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 11 z0x0 h.q.hv.2 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 6 z0x0 ez erz d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 7 z0x0 ez erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 8 z0x0 ez erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 9 z0x0 ez erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 10 z0x0 ezr erz d3x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 0 z0x0 ez erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 11 z0x0 h.q.hv.2 erz d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 12 z0x0 h.q.hv.2 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 13 z0x0 h.q.hv.2 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 14 z0x0 h.q.hv.2 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 15 z0x0 h.q.hv.2 erz d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 16 z0x0 ezr erz d3x0 h.pay.pole.1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 0 z0x0 ez erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 11 z0x0 h.q.hv.2 erz d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 12 z0x0 h.q.hv.2 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 13 z0x0 h.q.hv.2 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 14 z0x0 h.q.hv.2 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 17 z0x0 ezr erz d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 0 z0x0 ez erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 11 z0x0 h.q.hv.2 erz d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 7 z0x0 ez erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 13 z0x0 h.q.hv.2 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 14 z0x0 h.q.hv.2 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 18 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d1x1 h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 19 z0x0 ezr ez h.q.hv.2 uv h.cz h.q.hc h.q.hX z0x1 ut rb h.bi d0x0 h.limit d1x1 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 20 z0x0 h.q.hv.2 erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d0x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 21 z0x0 ezr ez h.q.hv.2 erz h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX z0x1 d1x3 h.bi h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 22 z0x0 ez h.q.hv.2 d1x2 erz h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 23 z0x0 ezr ez uv h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX z0x1 rb d1x3 h.bi h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 0 z0x0 ezr ez erz h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 1 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d1x1 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 11 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 2 h.pay.floor ezr ez d0x1 erz h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 h.q.hX z0x0 az h.bi hz.hw ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 3 ezr ez av erz h.cz h.q.hv.1 h.q.he.1 h.q.hc z0x1 h.q.hX ut z0x0 d0x0 az h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 4 ez kwz h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX kz ut z0x1 z0x0 h.bi uk ζ
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 4 z0x1 h.so h.q.hv.2 uv h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX d0x0 cm h.bi uk h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 14 z0x1 d0x0 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX z0x0 cm h.bi h.q.he.2 ζ
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 5 z0x0 her h.so ie uv h.q.hi h.cz d0x0 h.pay.pos z0x1 ut cm h.bi gr um ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 6 z0x0 h.so ie uv h.q.hi h.pay.pole.1 h.cz h.pay.pos z0x1 h.q.hX d0x0 cm h.bi gr h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 7 her ie uv h.q.hi h.cz h.pay.pos hg h.q.hX z0x0 ut z0x2 cm h.bi gr ef ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 15 h.pay.floor her ie av uv h.q.hi h.pay.pole.1 h.cz h.q.hX z0x2 z0x0 cm h.bi gr h.q.he.2 hw ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 16 h.pay.floor her ie av uv h.q.hi h.pay.pole.1 h.cz z0x1 h.q.hX z0x0 cm h.bi gr h.q.he.2 hw ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 h.so av hX h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 hs d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 17 hk h.so h.q.hv.2 uv hX h.cz h.q.hc h.pay.pos hg wax1 ut hs d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 h.so av h.q.hi h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 hs d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 18 hk h.so h.q.hv.2 uv h.cz wax2 h.q.hc h.pay.pos hg wax3 ut hs d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 18 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 hs d0x0 wax3 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 19 hk h.so h.q.hv.2 uv h.cz h.q.hc h.pay.pos hg wax2 ut hs wax3 d0x0 h.bi wax0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 8 g0x0 h.so ue h.q.hi h.pay.pole.1 h.cz un h.q.hc h.pay.pos rv ur wax1 hs wax2 h.bi ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 19 y h.so av hX h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 cm xmu h.bi h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 20 y h.so ie uv ue h.q.hi h.cz h.pay.pos g0x0 rv ut hs d0x0 cm xmu h.bi ζ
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
   ·exact False.elim (FQ.f8 frk8000 12 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 13 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 21 wax0 high.eq h.so av hw la h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ζ
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 22 wax0 high.eq h.so av h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 d0x0 h.q.he.2 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (28) with d3x0|d3x0
       ·exact False.elim (FQ.f2 frk2000 14 d0x0 d3x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 9 wax0 g0x0 d0x0 h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX wax1 d3x0 h.bi d1x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 23 wax0 high.eq h.so h.q.hi h.cz h.q.hc h.pay.pos d2x1 d2x2 hg h.q.hX wax1 h.bi d1x0 um h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 0 wax0 d1x1 d1x0 high.eq h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg h.q.hX wax1 h.bi d1x5 h.q.he.2 ζ
   ·rcases splitGap53 h.q.hp (by decide) (25) with d0x0|d0x0
    ·rcases step53 k (37) with d1x0|d1x0
     ·exact False.elim (FQ.f8 frk8000 14 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 1 wax0 high.eq d1x0 av la wax2 h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 2 wax0 g0x0 high.eq h.so ie av wax2 h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax3 d0x0 ut h.bi ζ
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact False.elim (FQ.f8 frk8000 15 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 wax0 high.eq d1x0 la yn h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 ya d0x0 d2x0 ζ
      ·exact False.elim (FQ.f9 frk9000 5 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 d2x2 hg d0x0 h.q.he.2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 3 wax0 g0x0 high.eq h.so ie av h.q.hi h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos wax2 d0x0 ut h.bi ζ
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
        ·exact False.elim (FQ.f6 frk6000 5 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d3x0 h.q.he.2)
        ·rcases splitGap53 h.modT (by decide) (55) with d4x0|d4x0
         ·rcases step53 w (85) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 4 high.eq av h.q.hi h.cz h.q.ha h.q.hc hg h.q.hX y7 wax0 d1x1 d4x0 h.bi d2x0 h.q.he.2 d5x0 ζ
          ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 T (213) with d8x0|d8x0
             ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 5 g0x0 high.eq lm d5x0 ie h.cz h.q.hc h.q.hX y7 wax0 d1x1 d9x0 d7x0 d8x0 d2x0 d6x0 ζ
              ·rcases step53 p (176) with d10x0|d10x0
               ·rcases step53 T (212) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 6 g0x0 high.eq lm h.pay.floor ie h.cz h.q.hc h.q.hX y7 wax0 d1x1 d7x0 d11x0 d2x0 d6x0 d10x0 ζ
                ·rcases step53 k (69) with d12x0|d12x0
                 ·exact False.elim (FQ.f11 frk11001 5 high.eq g0x0 lm ie h.q.hv.1 un high.w5 wax0 d1x1 d12x0 d10x0 d8x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 7 eq7 g0x0 high.eq h.pay.floor d12x0 ie h.cz h.q.hc h.q.hX y7 d1x1 d7x0 d8x0 d2x0 d6x0 d10x0 ζ
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 8 g0x0 high.eq d10x0 ie h.cz h.q.hv.1 h.q.hc h.q.hX y7 d9x0 high.w5 wax0 d1x1 d7x0 d11x0 d6x0 ζ
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 9 eq7 g0x0 high.eq d11x0 h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 d9x0 d1x1 d7x0 d8x0 d2x0 d6x0 ζ
             ·rcases splitGap53 h.modT (by decide) (53) with d9x0|d9x0
              ·exact False.elim (FQ.f2 frk2000 15 d8x0 d9x0 d6x0)
              ·rcases splitGap53 h.q.hp (by decide) (21) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 10 g0x0 high.eq lm d5x0 ie h.cz h.q.hc h.q.hX y7 wax0 d1x1 d4x0 d10x0 d7x0 d2x0 d6x0 ζ
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 11 g0x0 high.eq lm h.pay.floor ie h.cz h.q.he.1 h.q.hc h.q.hX y7 d10x0 d9x0 wax0 d7x0 d2x0 d6x0 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 12 g0x0 high.eq lm d7x0 ie h.cz h.q.hc h.q.hX y7 d3x0 wax0 d1x1 d4x0 h.bi d2x0 d6x0 ζ
           ·rcases step53 b (0) with d7x0|d7x0
            ·rcases step53 k (69) with d8x0|d8x0
             ·rcases step53 e (0) with d9x0|d9x0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 6 high.eq g0x0 lm ie h.q.hv.1 wax0 d8x0 d9x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 13 g0x0 high.eq lm d9x0 h.cz h.q.hc d6x2 h.q.hX y7 wax0 d1x1 d4x0 d7x0 d2x0 d8x0 um ζ
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 14 eq7 g0x0 high.eq h.pay.floor d8x0 h.q.hi h.cz h.q.hc d6x2 h.q.hX y7 d1x1 d7x0 d2x0 um h.q.he.2 ζ
            ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
             ·exact False.elim (FQ.f6 frk6000 6 lm h.q.hv.2 h.q.hv.1 d6x2 hg d8x0 h.q.he.2)
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 15 g0x0 high.eq d7x0 ie h.cz h.q.hc h.q.hX y7 d8x0 high.w5 wax0 d1x1 d4x0 h.bi d2x0 um ζ
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 a (0) with d6x0|d6x0
           ·rcases step53 r (42) with d7x0|d7x0
            ·exact False.elim (FQ.f6 frk6000 7 lm ie h.q.hv.1 h.q.ha hg d3x0 d7x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 16 g0x0 high.eq h.pay.floor d7x0 h.q.hi h.cz h.q.hc h.q.hX y7 d4x0 wax0 h.bi d6x0 d2x0 d5x0 h.q.he.2 ζ
           ·rcases splitGap53 h.modT (by decide) (56) with d7x0|d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases splitGap53 h.q.hp (by decide) (21) with d10x0|d10x0
               ·exact False.elim (FQ.f5 frk5000 2 lm d6x0 hg d10x0 d9x0 h.q.he.2)
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 17 g0x0 high.eq lm h.pay.floor h.cz h.q.he.1 h.q.hc h.q.hX y7 d10x0 d4x0 wax0 d9x0 d8x0 d2x0 d5x0 ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 18 g0x0 high.eq lm d9x0 ie h.cz h.q.hc h.q.hX y7 d3x0 wax0 d1x1 d7x0 d8x0 d2x0 d5x0 ζ
             ·rcases step53 p (155) with d9x0|d9x0
              ·rcases step53 a (1) with d10x0|d10x0
               ·exact False.elim (FQ.f12 frk12000 1 g0x0 high.eq d8x0 ie h.q.hv.1 un d3x0 wax0 d1x1 d7x0 h.bi d10x0 d9x0)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
                ·exact False.elim (FQ.f2 frk2000 1 d10x0 d11x0 ay)
                ·rcases step53 k (68) with d12x0|d12x0
                 ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 7 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d12x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 19 eq7 g0x0 high.eq d8x0 d12x0 ie h.cz h.q.hc h.q.hX y7 d1x1 d7x0 h.bi d2x0 d5x0 d9x0 ζ
              ·rcases step53 k (68) with d10x0|d10x0
               ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 7 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d10x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 20 eq7 g0x0 d8x0 d6x0 d10x0 h.cz h.q.hc h.q.hX y7 d3x0 d1x1 d7x0 h.bi d2x0 d5x0 h.q.he.2 ζ
            ·rcases step53 k (68) with d8x0|d8x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 7 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d8x0)
             ·rcases step53 p (155) with d9x0|d9x0
              ·rcases step53 b (0) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 21 eq7 g0x0 high.eq h.pay.floor d6x0 d8x0 h.cz h.q.hc h.q.hX y7 d7x0 d10x0 d2x0 d5x0 h.q.he.2 d9x0 ζ
               ·rcases step53 T (231) with d11x0|d11x0
                ·rcases splitGap53 h.modT (by decide) (57) with d12x0|d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 22 eq7 g0x0 high.eq d10x0 d8x0 ie h.cz h.q.hc h.q.hX y7 d1x1 d12x0 h.bi d2x0 d5x0 d9x0 ζ
                 ·exact False.elim (FQ.f2 frk2000 16 un d12x0 d11x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 23 eq7 g0x0 h.pay.floor d10x0 d6x0 d11x0 d8x0 ie h.cz h.q.hc h.q.hX y7 d3x0 h.bi d2x0 d5x0 ζ
              ·rcases step53 b (0) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 0 g0x0 high.eq lm h.pay.floor d6x0 d8x0 ie h.cz h.q.hc h.q.hX y7 d7x0 wax0 d10x0 d2x0 d5x0 ζ
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 1 eq7 g0x0 d10x0 d6x0 d9x0 d8x0 ie h.cz h.q.hc h.q.hX y7 d3x0 d1x1 h.bi d2x0 d5x0 ζ
          ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
           ·exact False.elim (FQ.f6 frk6000 6 lm h.q.hv.2 h.q.hv.1 d5x2 hg d6x0 h.q.he.2)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·rcases step53 k (69) with d8x0|d8x0
             ·exact False.elim (FQ.f9 frk9000 6 high.eq g0x0 lm ie h.q.hv.1 d6x0 wax0 d7x0 d8x0 ay)
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 2 eq7 g0x0 high.eq h.pay.floor d8x0 h.q.hi h.cz h.q.hc d5x2 h.q.hX y7 d6x0 d4x0 h.bi d2x0 um ζ
            ·rcases step53 r (44) with d8x0|d8x0
             ·exact False.elim (FQ.f7 frk7000 3 lm ie h.q.hv.1 hg d7x0 d6x0 ya d8x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 3 g0x0 high.eq h.pay.floor d8x0 ie h.cz h.q.hc h.q.hX y7 d4x0 high.w5 wax0 d1x1 h.bi d2x0 um ζ
       ·exact False.elim (FQ.f1 frk1000 0 d0x0 d2x4)
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exact False.elim (FQ.f6 frk6000 5 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d1x0 h.q.he.2)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 r (42) with d3x0|d3x0
        ·exact False.elim (FQ.f5 frk5000 3 high.eq d0x1 h.q.ha hg d1x0 d3x0)
        ·rcases step53 e (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 4 g0x0 high.eq d3x0 d0x1 h.q.hi h.cz h.q.hc h.q.hX y7 ut wax0 d0x3 h.bi d0x0 d2x0 d4x0 ζ
         ·rcases step53 p (478) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 5 g0x0 high.eq h.q.hv.2 d0x1 h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 d0x3 h.bi d0x0 h.q.he.2 d5x0 ζ
          ·rcases step53 k (69) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 6 g0x0 high.eq d4x0 d3x0 d5x0 h.cz h.q.hc h.q.hX y7 ut wax0 d0x2 h.bi d0x0 d2x0 d6x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 7 g0x0 high.eq d4x0 d3x0 d6x0 h.q.hi h.cz h.q.hc h.q.hX y7 ut d0x2 d0x3 h.bi d0x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 8 g0x0 d2x1 d2x0 high.eq h.q.hv.2 h.pay.pole.1 h.cz h.q.hc h.q.hX y7 wax0 d0x3 h.bi d2x5 h.q.he.2 high.w2 ζ
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 b (0) with d2x0|d2x0
       ·rcases step53 i (0) with d3x0|d3x0
        ·rcases step53 k (69) with d4x0|d4x0
         ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 8 high.eq g0x0 lm d0x1 wax0 d3x0 d1x0 d4x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 9 eq7 g0x0 high.eq d4x0 h.q.hi h.cz h.q.ha h.q.hc h.q.hX y7 ut d0x3 d2x0 d0x0 d1x0 h.q.he.2 ζ
        ·exact False.elim (FQ.f3 frk3000 2 d3x0 d0x1 d1x0 h.q.he.2)
       ·exact False.elim (FQ.f4 frk4000 0 d2x0 d0x1 h.bi d1x0 h.q.he.2)
      ·exact False.elim (FQ.f6 frk6000 1 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 10 g0x0 high.eq lm h.q.hv.2 ie h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 11 g0x0 high.eq lm ie h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 12 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av uv h.cz h.q.hc wax1 h.q.hX ge8 d1x1 h.bi high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 13 g0x0 high.eq h.q.hv.2 ie h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 d0x2 d0x3 h.bi d0x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 14 g0x0 high.eq h.q.hv.2 uv h.cz h.q.hc wax1 h.q.hX ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 15 g0x0 high.eq lm h.q.hv.2 ie h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 16 g0x0 high.eq lm ie h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 17 g0x0 high.eq g0x1 lm h.so av la h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 18 g0x0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos h.q.hX y g0x1 d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 19 d0x0 g0x0 lm h.so av la d0x2 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.pay.pos y g0x1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 20 g0x0 high.eq lm h.pay.floor ie av h.pay.pole.1 h.cz h.q.hX y d0x0 g0x1 ut h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 21 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut g0x1 cm h.bi high.w2 ζ
theorem cashF128x68p76ca51c093:Rules53 .f 128 ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 10 t0 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz l0 x0 y0 un h.q.hc h.pay.pos h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 22 ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc t0 h.q.hX y0 ut rb h.bi d0x0 h.limit d1x1 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 23 ezr d1x2 erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 d1x3 h.bi d2x0 hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 0 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 1 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 2 ezr h.q.hv.2 d1x2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 3 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 4 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 5 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d3x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 6 ezr erz h.q.hL d4x1 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d3x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 7 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d3x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 8 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d3x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 9 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d3x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 10 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 11 h.q.hv.2 erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 12 ezr h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 13 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 14 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 15 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 d1x3 h.bi d2x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 16 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 re ζ
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 frk8000 16 d2x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 17 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 18 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 19 ezr ez erz h.q.hL d4x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 d1x3 h.bi hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 20 ezr ez erz h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 21 ezr ez erz h.q.hL d4x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 22 ezr erz h.q.hL d3x1 d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 23 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 1 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 2 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 3 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 4 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 5 ezr ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 23 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 6 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 1 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 2 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 7 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 8 ezr ez erz h.q.hL d4x0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 23 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 6 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 1 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 2 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 frk8000 16 d2x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 9 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 10 ezr ez erz h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 11 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 12 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 21 ezr ez erz h.q.hL d4x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 13 ezr erz h.q.hL d3x1 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 23 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 14 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 1 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 2 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 15 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 16 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 23 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 17 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 1 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 2 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 18 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 8 ezr ez erz h.q.hL d4x0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 23 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 17 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 1 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 2 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 19 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ur d1x1 h.bi ζ
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 frk6000 8 ez kwz h.q.hv.1 tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 11 ez h.so h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 ut d3x0 h.bi d1x0 d0x0 h.q.he.2 ζ
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 12 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 d2x0 ut h.bi d1x0 d0x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 21 ez d6x0 h.so h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 d2x0 ut h.q.hK d5x0 d1x0 ay d4x1 ζ
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 12 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 d2x0 ut h.bi d1x0 d0x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 13 ez d6x0 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut tf d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 20 h.pay.floor ez h.so d4x1 d4x2 h.q.hL h.cz h.q.hc h.q.hX y0 ut tf h.bi d1x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 21 h.so d4x1 d4x2 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf d4x3 h.bi d1x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 20 h.pay.floor ez h.so d4x1 d4x2 h.q.hL h.cz h.q.hc h.q.hX y0 ut tf h.bi d1x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 22 h.so d4x1 d4x2 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf d4x3 h.bi d1x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 23 h.so d4x1 d4x2 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf d4x3 h.bi d1x0 d0x0 h.q.he.2 ζ
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (FQ.f6 frk6000 8 ez kwz h.q.hv.1 tf d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 frk2000 9 d1x0 d5x0 d3x0)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 14 ez h.so h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 d5x0 d6x0 h.bi d0x0 d3x0 h.q.he.2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 15 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d6x0 d4x0 d5x0 h.bi d0x0 d3x0 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (FQ.f6 frk6000 8 ez kwz h.q.hv.1 tf d4x0)
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases step53 T (10) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 0 h.q.hL h.q.hi h.cz h.q.hc d3x0 d3x2 h.q.hX y0 d4x0 tf d2x1 h.bi d7x0 d0x0 uk h.q.he.2 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 16 d7x0 h.q.hL h.q.hi h.cz d6x0 h.q.hc h.pay.pos d3x0 h.q.hX y0 d4x0 h.bi d0x0 uk h.q.he.2 ζ
         ·rcases splitGap53 h.modT (by decide) (3) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (-2) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 1 h.q.hL kwz h.q.hi h.cz h.q.hc d3x2 h.q.hX y0 d8x0 d2x1 d7x0 h.bi d0x0 um h.q.he.2 d6x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 2 h.q.hL kwz h.q.hi h.cz h.q.hc d3x2 h.q.hX y0 d8x0 d4x0 d2x1 d7x0 h.bi d0x0 um d6x0 ζ
          ·exact False.elim (FQ.f2 frk2000 17 d3x0 d7x0 d5x0)
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exact False.elim (FQ.f2 frk2000 18 d5x0 d6x0 um)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 17 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d4x0 d6x0 h.bi d0x0 uk um h.q.he.2 ζ
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 18 d0x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz d1x0 h.q.hc h.pay.pos d0x3 h.q.hX y0 tf h.bi d0x5 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 19 d0x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX y0 kz tf h.bi d1x1 d0x5 ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 22 h.so d2x0 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.pay.pos hg h.q.hX z0x1 d1x0 cm h.bi h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 3 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg h.q.hX ut z0x0 d2x0 z0x1 cm h.bi h.q.he.2 ζ
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 23 h.so d2x0 av h.q.hL h.q.hi h.cz h.q.ha h.pay.pos hg h.q.hX ut z0x0 z0x1 cm h.bi d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 3 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg h.q.hX ut z0x0 d2x0 z0x1 cm h.bi h.q.he.2 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 0 h.so d3x0 av h.q.hL h.q.hi h.cz h.q.ha h.pay.pos hg d0x0 h.q.hX z0x1 d2x0 cm h.bi d0x1 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 1 h.so h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.pay.pos hg d0x0 h.q.hX z0x0 d1x1 d3x0 z0x1 cm um h.q.he.2 ζ
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 2 h.so d3x0 av h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.pay.pos hg d0x0 h.q.hX z0x0 z0x1 cm h.bi h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 1 h.so h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.pay.pos hg d0x0 h.q.hX z0x0 d1x1 d3x0 z0x1 cm um h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 4 her h.so h.q.hv.2 uv h.q.hL z0x0 h.q.hi h.pay.pole.1 h.cz h.pay.pos z0x1 h.q.hX cm h.bi gr h.q.he.2 ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 19 hk h.so av hX h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 3 hk h.so h.q.hv.2 uv hX h.pay.pole.1 h.cz hL h.q.hc h.pay.pos hg wax1 ut d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 20 hk h.so av h.q.hi h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 4 hk h.so h.q.hv.2 uv h.pay.pole.1 h.cz wax2 h.q.hc h.pay.pos hg wax3 wax1 ut d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 21 hk h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 d0x0 wax3 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 5 hk h.so h.q.hv.2 uv h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 wax1 ut wax3 d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 5 g0x0 hk h.so ue h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax1 wax2 wax0 h.bi d0x0 re d1x0 ζ
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 6 g0x0 hk d1x0 h.so h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos wax1 hs wax2 wax0 d2x0 h.q.he.2 re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 7 g0x0 hk h.q.hv.2 h.cz h.q.hc h.pay.pos d2x0 d2x1 ur wax1 wax2 wax0 h.bi d0x0 uk h.q.he.2 ζ
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 frk2000 6 vr d1x0 h.q.he.2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 8 g0x0 d0x0 hk h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d1x0 wax1 wax2 wax0 h.bi d0x5 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 22 y h.so av ue h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 cm lmu xmu h.bi h.q.he.2 ζ
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 6 hk y h.so ie uv h.pay.pole.1 h.cz h.pay.pos g0x0 ut d0x0 cm lmu xmu h.bi d1x0 h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 3 d2x0 g0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 7 hk d2x1 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ut d1x0 d1x1 xmu h.bi h.q.he.2 ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 8 d2x0 hk y h.so ue h.q.hi h.pay.pole.1 h.cz h.pay.pos d2x1 d1x0 d1x1 xmu h.bi d3x0 re d4x0 ζ
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 9 d2x0 hk d4x0 y h.so h.pay.pole.1 h.cz h.q.hv.1 h.pay.pos d2x1 hs d1x0 d1x1 xmu d5x0 h.q.he.2 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 10 d2x0 hk y h.q.hv.2 h.cz h.pay.pos d5x0 d5x1 d2x1 ur d1x0 d1x1 xmu h.bi d3x0 uk h.q.he.2 ζ
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 6 vr d4x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 11 d2x0 d3x0 hk y h.so h.q.hi h.pay.pole.1 h.cz h.pay.pos d4x0 d2x1 d1x0 d1x1 xmu h.bi d3x5 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 12 hk y h.so uv ue h.q.hi h.cz h.pay.pos rv ut d2x1 d1x0 d1x1 cm xmu h.bi h.q.he.2 ζ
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
   ·exact False.elim (FQ.f8 frk8000 17 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 18 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 13 wax0 high.eq av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 14 wax0 high.eq av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax1 h.q.hX ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 15 wax0 high.eq av la wax2 h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.q.he.2 ζ
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 16 wax0 high.eq av la h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 un h.q.hc h.pay.pos hg wax2 d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 17 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz wax1 h.q.hc h.pay.pos hg wax2 d0x0 ut h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 18 wax0 g0x0 high.eq lm h.pay.floor av uv h.q.hi h.cz wax1 h.q.hc wax2 h.q.hX d1x1 h.bi h.q.he.2 high.w2 ζ
    ·rcases step53 p (373) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 19 wax0 g0x0 high.eq h.q.hv.2 d0x1 h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x2 d0x3 h.bi d0x0 d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 20 wax0 g0x0 high.eq d1x0 av h.pay.pole.1 h.cz wax1 un h.q.hc wax2 h.q.hX d0x2 d0x3 h.bi h.q.he.2 high.w2 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 21 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc d0x1 wax2 h.q.hX ut d0x3 h.bi d0x0 d1x0 h.q.he.2 ζ
     ·exact False.elim (FQ.f6 frk6000 1 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 22 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 23 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX y7 wax0 h.bi h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 1 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ge8 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 2 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 3 g0x0 high.eq lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y g0x1 ut h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 4 high.eq lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
