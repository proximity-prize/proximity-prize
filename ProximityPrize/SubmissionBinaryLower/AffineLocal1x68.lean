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
private noncomputable def fr15:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1651725210 (.sub (.v 0) (.v 1))) (.mul 1203138469 (.v 1))) (.mul (-1729518106) (.v 2))) (.mul 346902196 (.v 3))) (.mul 1023598789 (.sub (.v 4) (.v 5)))) (.mul (-1370484985) (.v 6))) (.mul (-260323979) (.sub (.v 7) (.v 5)))) (.mul 37152691 (.v 8))) (.mul 27853215 (.v 9))) (.mul 41464926 (.v 10))) (.mul 100 (.v 11))) (.mul 53705823 (.v 12))) (.mul 5737012 (.v 13))) (.mul 47869960 (.v 14))) (.k 0)
private noncomputable def fr16:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def fr18:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 256)
private noncomputable def fr19:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr20:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr21:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr24:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr25:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr26:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr27:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr28:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fr29:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr30:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr32:FQ.R:=.le (.k (-256)) (.v 12)
private noncomputable def fr33:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr35:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def fr36:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def fr37:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr38:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr39:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr40:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr42:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr43:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr44:FQ.R:=.le (.add (.sub (.v 2) (.mul 2 (.v 1))) (.k 1)) (.v 0)
private noncomputable def fr45:FQ.R:=.le (.v 0) (.sub (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr46:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr47:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr48:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr49:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr51:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr53:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr54:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr58:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr59:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr60:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr65:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def fr66:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr67:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr69:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr70:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 256))
private noncomputable def fr71:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 256))
private noncomputable def fr72:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def fr73:FQ.R:=.le (.mul (-8) (.k 256)) (.v 13)
private noncomputable def fr74:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr76:FQ.R:=.le (.mul (-12) (.k 256)) (.v 13)
private noncomputable def fr77:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr78:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr79:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def fr80:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr81:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr82:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-256))
private noncomputable def fr83:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr84:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr85:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def fr86:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr87:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr88:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr89:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr90:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr91:FQ.R:=.le (.k (-256)) (.v 13)
private noncomputable def fr92:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr93:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def fr94:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1651725210 (.sub (.v 0) (.v 1))) (.mul 1203138469 (.v 1))) (.mul (-1729518106) (.v 2))) (.mul 346902196 (.v 3))) (.mul 1023598789 (.sub (.v 4) (.v 5)))) (.mul (-1370484985) (.v 6))) (.mul (-260323979) (.sub (.v 7) (.v 5)))) (.mul 37152691 (.v 8))) (.mul 2740974970 (.v 6))) (.mul 27853215 (.v 9))) (.mul 41464926 (.v 10))) (.mul (-553670159) (.v 11))) (.mul 100 (.v 12))) (.mul 53705823 (.v 13))) (.mul 5737012 (.v 14))) (.mul 47869960 (.v 15))) (.k 0)
private noncomputable def fr95:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr97:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def fr98:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr99:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr100:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr101:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr102:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def fr103:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.k 256)) (.v 0)
private noncomputable def fr105:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr106:FQ.R:=.le (.mul 2 (.k 256)) (.v 11)
private noncomputable def fr107:FQ.R:=.eq (.v 11) (.mul 3 (.k 256))
private noncomputable def fr108:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr109:FQ.R:=.le (.mul 4 (.k 256)) (.v 11)
private noncomputable def fr110:FQ.R:=.le (.mul 4 (.k 256)) (.v 8)
private noncomputable def fr111:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr112:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def fr113:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr114:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 256))) (.v 14)
private noncomputable def fr115:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr116:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 256))
private noncomputable def fr117:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr118:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fr119:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr120:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def fr121:FQ.R:=.le (.mul 5 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr122:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr123:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def fr124:FQ.R:=.le (.mul (-5) (.k 256)) (.v 14)
private noncomputable def fr125:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr126:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr127:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fr128:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr129:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def fr130:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def fr131:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr132:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def fr133:FQ.R:=.le (.mul 0 (.k 256)) (.v 15)
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.k 256)) (.v 13)
private noncomputable def fr135:FQ.R:=.le (.mul 2 (.k 256)) (.v 14)
private noncomputable def fr136:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def fr137:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def fr138:FQ.R:=.le (.v 1) (.mul 2 (.k 256))
private noncomputable def fr139:FQ.R:=.le (.mul 9 (.k 256)) (.v 14)
private noncomputable def fr140:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def fr141:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def fr142:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def fr143:FQ.R:=.le (.v 1) (.mul 3 (.k 256))
private noncomputable def fr144:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr145:FQ.R:=.le (.mul 6 (.k 256)) (.v 15)
private noncomputable def fr146:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def fr147:FQ.R:=.le (.mul 4 (.k 256)) (.v 13)
private noncomputable def fr148:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr149:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr150:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr151:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr152:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 13)
private noncomputable def fr153:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr154:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr155:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def fr156:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr157:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr158:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def fr159:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr160:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 256))
private noncomputable def fr161:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr162:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr163:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr164:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr165:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fr166:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 256))
private noncomputable def fr167:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr168:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr169:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr170:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def fr171:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 256))
private noncomputable def fr172:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr173:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def fr174:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 114))
private noncomputable def fr175:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr176:FQ.R:=.le (.mul 2 (.add (.k 114) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr177:FQ.R:=.le (.v 4) (.k 230)
private noncomputable def fr178:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 256))
private noncomputable def fr179:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def fr180:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 115))
private noncomputable def fr181:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr182:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr183:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.k 256))
private noncomputable def fr184:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 1))
private noncomputable def fr185:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr186:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def fr187:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr188:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 115))
private noncomputable def fr189:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr190:FQ.R:=.le (.mul 2 (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr191:FQ.R:=.le (.v 3) (.k 141)
private noncomputable def fr192:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 3)
private noncomputable def fr193:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr194:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr195:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr196:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 256))
private noncomputable def fr198:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr199:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 0)
private noncomputable def fr200:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def fr201:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr202:FQ.R:=.le (.v 1) (.k 232)
private noncomputable def fr203:FQ.R:=.le (.add (.k 232) (.k 1)) (.v 4)
private noncomputable def fr204:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr205:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 256))
private noncomputable def fr206:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def fr207:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def fr208:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def fr209:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr210:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr211:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr212:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr213:FQ.R:=.le (.v 3) (.k 166)
private noncomputable def fr214:FQ.R:=.le (.add (.k 166) (.k 1)) (.v 3)
private noncomputable def fr215:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr216:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr217:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr218:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr219:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr220:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr221:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def fr222:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def fr223:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr224:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fr225:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def fr226:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 87))
private noncomputable def fr227:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def fr228:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr229:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 85))
private noncomputable def fr230:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr231:FQ.R:=.le (.mul 4 (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr232:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr233:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 256))
private noncomputable def fr234:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def fr235:FQ.R:=.eq (.v 9) (.k 256)
private noncomputable def fr236:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5))
private noncomputable def fr237:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr238:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr239:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 7)
private noncomputable def fr240:FQ.R:=.le (.v 2) (.k 213)
private noncomputable def fr241:FQ.R:=.le (.v 7) (.k 304)
private noncomputable def fr242:FQ.R:=.le (.v 8) (.k 340)
private noncomputable def fr243:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fr244:FQ.R:=.le (.v 10) (.k 340)
private noncomputable def fr245:FQ.R:=.le (.v 9) (.k 304)
private noncomputable def fr246:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr247:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr248:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def fr249:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 9)
private noncomputable def fr250:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr251:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr252:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr253:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr254:FQ.R:=.le (.v 10) (.k 347)
private noncomputable def fr255:FQ.R:=.le (.add (.k 347) (.k 1)) (.v 10)
private noncomputable def fr256:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 256))
private noncomputable def fr257:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr258:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def fr259:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr260:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr261:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr262:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr263:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr264:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr265:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr266:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr267:FQ.R:=.le (.v 2) (.k 172)
private noncomputable def fr268:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def fr269:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 6 (.k 256))
private noncomputable def fr270:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 0)
private noncomputable def fr271:FQ.R:=.le (.v 1) (.k 172)
private noncomputable def fr272:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr273:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 86))
private noncomputable def fr274:FQ.R:=.le (.mul 2 (.add (.k 86) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr275:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr276:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr277:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr278:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def fr279:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr280:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr281:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr282:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr283:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr285:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr286:FQ.R:=.le (.v 9) (.k 829)
private noncomputable def fr287:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr288:FQ.R:=.le (.add (.k 829) (.k 1)) (.v 9)
private noncomputable def fr289:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr290:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr291:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr292:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr293:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr294:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr295:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr296:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr297:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr298:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr299:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def fr300:FQ.R:=.le (.v 3) (.k 277)
private noncomputable def fr301:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 256))
private noncomputable def fr302:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def fr303:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr304:FQ.R:=.eq (.v 11) (.mul 2 (.k 256))
private noncomputable def fr305:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 256))
private noncomputable def fr306:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 256))
private noncomputable def fr307:FQ.R:=.le (.mul 11 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr308:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 256))
private noncomputable def fr309:FQ.R:=.le (.mul 17 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr310:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1634494341 (.sub (.v 0) (.v 1))) (.mul 1208885142 (.v 1))) (.mul (-1734954671) (.v 2))) (.mul 336017154 (.v 3))) (.mul 1038957533 (.sub (.v 4) (.v 5)))) (.mul (-1374958687) (.v 6))) (.mul (-246754605) (.sub (.v 7) (.v 5)))) (.mul 27748842 (.v 8))) (.mul 27934555 (.v 9))) (.mul 40718399 (.v 10))) (.mul 100 (.v 11))) (.mul 55504641 (.v 12))) (.mul 26109764 (.v 13))) (.mul 17490347 (.v 14))) (.k 0)
private noncomputable def fr311:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fr312:FQ.R:=.le (.mul 0 (.k 128)) (.v 14)
private noncomputable def fr313:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fr314:FQ.R:=.le (.k (-128)) (.v 12)
private noncomputable def fr315:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def fr316:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fr317:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr318:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 128)
private noncomputable def fr319:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 66))
private noncomputable def fr320:FQ.R:=.le (.mul 4 (.add (.k 66) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr321:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 128))
private noncomputable def fr322:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 128))
private noncomputable def fr323:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def fr324:FQ.R:=.le (.mul (-8) (.k 128)) (.v 13)
private noncomputable def fr325:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr326:FQ.R:=.le (.mul (-12) (.k 128)) (.v 13)
private noncomputable def fr327:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr328:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fr329:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-128))
private noncomputable def fr330:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr331:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fr332:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 6)) (.v 3)) (.v 5)
private noncomputable def fr333:FQ.R:=.le (.neg (.v 0)) (.v 2)
private noncomputable def fr334:FQ.R:=.le (.v 4) (.k (-1286))
private noncomputable def fr335:FQ.R:=.le (.v 5) (.k 5069)
private noncomputable def fr336:FQ.R:=.le (.add (.k (-1286)) (.k 1)) (.v 5)
private noncomputable def fr337:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 128 (.k (-49)))
private noncomputable def fr338:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 127))
private noncomputable def fr339:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr340:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr341:FQ.R:=.le (.k (-128)) (.v 13)
private noncomputable def fr342:FQ.R:=.le (.mul 128 (.add (.k (-49)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr343:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr344:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def fr345:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 127))
private noncomputable def fr346:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1634494341 (.sub (.v 0) (.v 1))) (.mul 1208885142 (.v 1))) (.mul (-1734954671) (.v 2))) (.mul 336017154 (.v 3))) (.mul 1038957533 (.sub (.v 4) (.v 5)))) (.mul (-1374958687) (.v 6))) (.mul (-246754605) (.sub (.v 7) (.v 5)))) (.mul 27748842 (.v 8))) (.mul 5000 (.v 6))) (.mul 27934555 (.v 9))) (.mul 40718399 (.v 10))) (.mul (-561942521) (.v 11))) (.mul 100 (.v 12))) (.mul 55504641 (.v 13))) (.mul 26109764 (.v 14))) (.mul 17490347 (.v 15))) (.k 0)
private noncomputable def fr347:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 3))) (.k 66)) (.mul 3 (.add (.add (.v 7) (.mul 8 (.v 8))) (.mul 4 (.v 4))))
private noncomputable def fr348:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 127))
private noncomputable def fr349:FQ.R:=.le (.v 4) (.add (.v 2) (.v 0))
private noncomputable def fr350:FQ.R:=.le (.v 6) (.k (-1286))
private noncomputable def fr351:FQ.R:=.le (.v 7) (.k 5073)
private noncomputable def fr352:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fr353:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr354:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k (-49)))
private noncomputable def fr355:FQ.R:=.le (.v 7) (.k (-1286))
private noncomputable def fr356:FQ.R:=.le (.add (.k 5069) (.k 1)) (.v 9)
private noncomputable def fr357:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def fr358:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr359:FQ.R:=.eq (.v 11) (.mul 2 (.k 128))
private noncomputable def fr360:FQ.R:=.eq (.v 11) (.mul 3 (.k 128))
private noncomputable def fr361:FQ.R:=.le (.mul 4 (.k 128)) (.v 11)
private noncomputable def fr362:FQ.R:=.le (.mul 4 (.k 128)) (.v 8)
private noncomputable def fr363:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr364:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def fr365:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def fr366:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fr367:FQ.R:=.le (.mul 2 (.k 128)) (.v 0)
private noncomputable def fr368:FQ.R:=.le (.mul 2 (.k 128)) (.v 11)
private noncomputable def fr369:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr370:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fr371:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fr372:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr373:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 128))) (.v 14)
private noncomputable def fr374:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 128))
private noncomputable def fr375:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr376:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def fr377:FQ.R:=.le (.mul 5 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr378:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr379:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def fr380:FQ.R:=.le (.mul (-5) (.k 128)) (.v 14)
private noncomputable def fr381:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fr382:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fr383:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fr384:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def fr385:FQ.R:=.le (.mul 0 (.k 128)) (.v 15)
private noncomputable def fr386:FQ.R:=.le (.mul 2 (.k 128)) (.v 13)
private noncomputable def fr387:FQ.R:=.le (.mul 2 (.k 128)) (.v 14)
private noncomputable def fr388:FQ.R:=.le (.v 17) (.mul 2 (.k 128))
private noncomputable def fr389:FQ.R:=.le (.v 16) (.mul 2 (.k 128))
private noncomputable def fr390:FQ.R:=.le (.v 1) (.mul 2 (.k 128))
private noncomputable def fr391:FQ.R:=.le (.mul 9 (.k 128)) (.v 14)
private noncomputable def fr392:FQ.R:=.le (.v 17) (.mul 3 (.k 128))
private noncomputable def fr393:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 128))
private noncomputable def fr394:FQ.R:=.le (.v 1) (.mul 3 (.k 128))
private noncomputable def fr395:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr396:FQ.R:=.le (.mul 6 (.k 128)) (.v 15)
private noncomputable def fr397:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def fr398:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr399:FQ.R:=.le (.mul 4 (.k 128)) (.v 13)
private noncomputable def fr400:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr401:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr402:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr403:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr404:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr405:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr406:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr407:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr408:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr409:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr410:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 128))
private noncomputable def fr411:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr412:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def fr413:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def fr414:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr415:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 128))
private noncomputable def fr416:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr417:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 128))
private noncomputable def fr418:FQ.R:=.le (.mul (-9) (.k 128)) (.v 14)
private noncomputable def fr419:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 128))
private noncomputable def fr420:FQ.R:=.le (.v 4) (.k 115)
private noncomputable def fr421:FQ.R:=.le (.v 4) (.k 114)
private noncomputable def fr422:FQ.R:=.le (.add (.k 114) (.k 1)) (.v 4)
private noncomputable def fr423:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fr424:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 128))
private noncomputable def fr425:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fr426:FQ.R:=.le (.add (.k 115) (.k 1)) (.v 4)
private noncomputable def fr427:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 128))
private noncomputable def fr428:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr429:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fr430:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 8)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr431:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 128))
private noncomputable def fr432:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr433:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fr434:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr435:FQ.R:=.le (.v 1) (.k 116)
private noncomputable def fr436:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr437:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def fr438:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 128))
private noncomputable def fr439:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fr440:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 128))
private noncomputable def fr441:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def fr442:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr443:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 128))
private noncomputable def fr444:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def fr445:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 46))
private noncomputable def fr446:FQ.R:=.le (.mul 4 (.add (.k 46) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr447:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def fr448:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fr449:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def fr450:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr451:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 128))
private noncomputable def fr452:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 128))
private noncomputable def fr453:FQ.R:=.eq (.v 4) (.mul 2 (.k 128))
private noncomputable def fr454:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def fr455:FQ.R:=.le (.mul 11 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr456:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr457:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 24))
private noncomputable def fr458:FQ.R:=.le (.v 9) (.k 30)
private noncomputable def fr459:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr460:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 22))
private noncomputable def fr461:FQ.R:=.le (.mul 4 (.add (.k 22) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr462:FQ.R:=.le (.add (.k 30) (.k 1)) (.v 9)
private noncomputable def fr463:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr464:FQ.R:=.le (.v 1) (.k 99)
private noncomputable def fr465:FQ.R:=.eq (.v 6) (.mul 2 (.k 128))
private noncomputable def fr466:FQ.R:=.le (.mul 11 (.k 128)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr467:FQ.R:=.le (.v 2) (.k 180)
private noncomputable def fr468:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 3)
private noncomputable def fr469:FQ.R:=.le (.add (.k 99) (.k 1)) (.v 10)
private noncomputable def fr470:FQ.R:=.le (.v 9) (.k 27)
private noncomputable def fr471:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 9)
private noncomputable def fr472:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr473:FQ.R:=.le (.v 9) (.k 158)
private noncomputable def fr474:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr475:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def fr476:FQ.R:=.le (.v 2) (.k 181)
private noncomputable def fr477:FQ.R:=.le (.add (.k 181) (.k 1)) (.v 3)
private noncomputable def fr478:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr479:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr480:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 128))
private noncomputable def fr481:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 128))
private noncomputable def fr482:FQ.R:=.le (.mul 17 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr483:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1718283214 (.sub (.v 0) (.v 1))) (.mul 1180940685 (.v 1))) (.mul (-1708518186) (.v 2))) (.mul 407884523 (.v 3))) (.mul 945335809 (.sub (.v 4) (.v 5)))) (.mul 1353204332 (.v 6))) (.mul (-303314041) (.sub (.v 7) (.v 5)))) (.mul 91192342 (.v 8))) (.mul 27539021 (.v 9))) (.mul 39592624 (.v 10))) (.mul 100 (.v 11))) (.mul 63321523 (.v 12))) (.mul 20029710 (.v 13))) (.mul 15739381 (.v 14))) (.k 0)
private noncomputable def fr484:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def fr485:FQ.R:=.le (.mul 0 (.k 32)) (.v 14)
private noncomputable def fr486:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr487:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr488:FQ.R:=.le (.k (-32)) (.v 12)
private noncomputable def fr489:FQ.R:=.le (.mul (-3) (.k 32)) (.v 14)
private noncomputable def fr490:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def fr491:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 32)
private noncomputable def fr492:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr493:FQ.R:=.le (.add (.v 3) (.mul 2 (.v 5))) (.mul 2 (.v 6))
private noncomputable def fr494:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr495:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr496:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr497:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr498:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def fr499:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def fr500:FQ.R:=.le (.mul (-8) (.k 32)) (.v 13)
private noncomputable def fr501:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)
private noncomputable def fr502:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr503:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def fr504:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-32))
private noncomputable def fr505:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr506:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def fr507:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr508:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr509:FQ.R:=.le (.k (-32)) (.v 13)
private noncomputable def fr510:FQ.R:=.le (.sub (.v 11) (.k 32)) (.v 8)
private noncomputable def fr511:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1718283214 (.sub (.v 0) (.v 1))) (.mul 1180940685 (.v 1))) (.mul (-1708518186) (.v 2))) (.mul 407884523 (.v 3))) (.mul 945335809 (.sub (.v 4) (.v 5)))) (.mul 1353204332 (.v 6))) (.mul (-303314041) (.sub (.v 7) (.v 5)))) (.mul 91192342 (.v 8))) (.mul 5000 (.v 6))) (.mul 27539021 (.v 9))) (.mul 39592624 (.v 10))) (.mul (-527983765) (.v 11))) (.mul 100 (.v 12))) (.mul 63321523 (.v 13))) (.mul 20029710 (.v 14))) (.mul 15739381 (.v 15))) (.k 0)
private noncomputable def fr512:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def fr513:FQ.R:=.le (.mul (-12) (.k 32)) (.v 14)
private noncomputable def fr514:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def fr515:FQ.R:=.le (.mul 2 (.k 32)) (.v 0)
private noncomputable def fr516:FQ.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def fr517:FQ.R:=.eq (.v 11) (.mul 3 (.k 32))
private noncomputable def fr518:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fr519:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def fr520:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr521:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 14)
private noncomputable def fr522:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fr523:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def fr524:FQ.R:=.le (.mul 5 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr525:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr526:FQ.R:=.le (.mul (-4) (.k 32)) (.v 15)
private noncomputable def fr527:FQ.R:=.le (.mul (-5) (.k 32)) (.v 14)
private noncomputable def fr528:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def fr529:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def fr530:FQ.R:=.le (.mul 0 (.k 32)) (.v 15)
private noncomputable def fr531:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def fr532:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def fr533:FQ.R:=.le (.v 17) (.mul 2 (.k 32))
private noncomputable def fr534:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def fr535:FQ.R:=.le (.mul 9 (.k 32)) (.v 14)
private noncomputable def fr536:FQ.R:=.le (.v 17) (.mul 3 (.k 32))
private noncomputable def fr537:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def fr538:FQ.R:=.eq (.v 11) (.k 32)
private noncomputable def fr539:FQ.R:=.le (.mul 6 (.k 32)) (.v 15)
private noncomputable def fr540:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 13)
private noncomputable def fr541:FQ.R:=.le (.mul 4 (.k 32)) (.v 13)
private noncomputable def fr542:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr543:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr544:FQ.R:=.le (.sub (.v 18) (.k 32)) (.v 13)
private noncomputable def fr545:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr546:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr547:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def fr548:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def fr549:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def fr550:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def fr551:FQ.R:=.le (.mul (-9) (.k 32)) (.v 14)
private noncomputable def fr552:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 32))
private noncomputable def fr553:FQ.R:=.le (.v 4) (.k 28)
private noncomputable def fr554:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def fr555:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def fr556:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def fr557:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr558:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 32))
private noncomputable def fr559:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fr560:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr561:FQ.R:=.le (.v 4) (.k 30)
private noncomputable def fr562:FQ.R:=.le (.add (.k 30) (.k 1)) (.v 4)
private noncomputable def fr563:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def fr564:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def fr565:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def fr566:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr567:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr568:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fr569:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def fr570:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr571:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr572:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 32))
private noncomputable def fr573:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def fr574:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def fr575:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr576:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def fr577:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fr578:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fr579:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def fr580:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 32))
private noncomputable def fr581:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 0)
private noncomputable def fr582:FQ.R:=.le (.k 32) (.v 3)
private noncomputable def fr583:FQ.R:=.le (.v 1) (.k 24)
private noncomputable def fr584:FQ.R:=.le (.add (.k 24) (.k 1)) (.v 4)
private noncomputable def fr585:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def fr586:FQ.R:=.le (.mul (-3) (.k 32)) (.v 15)
private noncomputable def fr587:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr588:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 5))) (.mul 6 (.k 32))
private noncomputable def fr589:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 2))
private noncomputable def fr590:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def fr591:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr592:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 2) (.v 4))
private noncomputable def fr593:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 9)) (.v 4))) (.mul 4 (.v 7))) (.mul 10 (.v 3))) (.mul 48 (.v 0))) (.k 28)) (.v 6)
private noncomputable def fr594:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 3))) (.mul 4 (.k 10))
private noncomputable def fr595:FQ.R:=.le (.v 6) (.k 18)
private noncomputable def fr596:FQ.R:=.le (.v 9) (.k 1)
private noncomputable def fr597:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr598:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 32))
private noncomputable def fr599:FQ.R:=.eq (.v 9) (.k 32)
private noncomputable def fr600:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 10))
private noncomputable def fr601:FQ.R:=.le (.v 2) (.k 26)
private noncomputable def fr602:FQ.R:=.le (.v 7) (.k 18)
private noncomputable def fr603:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def fr604:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 10))
private noncomputable def fr605:FQ.R:=.le (.v 9) (.k 18)
private noncomputable def fr606:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr607:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def fr608:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 11))
private noncomputable def fr609:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr610:FQ.R:=.le (.v 1) (.k 46)
private noncomputable def fr611:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 1)
private noncomputable def fr612:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 11))
private noncomputable def fr613:FQ.R:=.le (.mul 4 (.add (.k 11) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr614:FQ.R:=.le (.v 9) (.k 79)
private noncomputable def fr615:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 32))
private noncomputable def fr616:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr617:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr618:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr619:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr620:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 6))
private noncomputable def fr621:FQ.R:=.le (.v 6) (.k 79)
private noncomputable def fr622:FQ.R:=.le (.add (.k 79) (.k 1)) (.v 9)
private noncomputable def fr623:FQ.R:=.le (.mul (-8) (.k 32)) (.v 14)
private noncomputable def fr624:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr625:FQ.R:=.eq (.v 11) (.mul 2 (.k 32))
private noncomputable def fr626:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 32))
private noncomputable def fr627:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 32))
private noncomputable def fr628:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr629:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 32))
private noncomputable def fr630:FQ.R:=.le (.mul 17 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc1000:List FQ.C:=[⟨[fr26,fr27],[1,1]⟩,⟨[fr103,fr104],[1,1]⟩,⟨[fr287,fr26],[1,1]⟩,⟨[fr366,fr367],[1,1]⟩,⟨[fr514,fr515],[1,1]⟩]
private theorem frk1000:FQ.allOk 1 frc1000=true:=by decide +kernel
@[reducible] private noncomputable def frc2000:List FQ.C:=[⟨[fr130,fr131,fr132],[4,1,1]⟩,⟨[fr130,fr131,fr138],[4,1,1]⟩,⟨[fr130,fr131,fr143],[4,1,1]⟩,⟨[fr209,fr210,fr27],[1,1,2]⟩,⟨[fr5,fr231,fr232],[2,1,1]⟩,⟨[fr26,fr282,fr283],[1,1,1]⟩,⟨[fr383,fr131,fr384],[4,1,1]⟩,⟨[fr383,fr131,fr390],[4,1,1]⟩,⟨[fr383,fr131,fr394],[4,1,1]⟩,⟨[fr26,fr282,fr404],[1,1,1]⟩,⟨[fr5,fr463,fr464],[2,1,1]⟩,⟨[fr597,fr282,fr283],[1,1,1]⟩,⟨[fr5,fr609,fr610],[2,1,1]⟩,⟨[fr611,fr612,fr27],[1,1,2]⟩]
private theorem frk2000:FQ.allOk 2 frc2000=true:=by decide +kernel
@[reducible] private noncomputable def frc3000:List FQ.C:=[⟨[fr44,fr45],[1,1]⟩,⟨[fr111,fr112],[1,1]⟩,⟨[fr116,fr117],[1,1]⟩,⟨[fr369,fr370],[1,1]⟩,⟨[fr374,fr375],[1,1]⟩,⟨[fr402,fr478,fr232,fr189],[2,1,1,3]⟩]
private theorem frk3000:FQ.allOk 3 frc3000=true:=by decide +kernel
@[reducible] private noncomputable def frc4000:List FQ.C:=[⟨[fr459,fr479,fr14,fr181,fr230],[2,1,2,1,3]⟩]
private theorem frk4000:FQ.allOk 4 frc4000=true:=by decide +kernel
@[reducible] private noncomputable def frc5000:List FQ.C:=[⟨[fr580,fr198,fr581,fr201,fr582,fr583],[1,-4,4,4,8,8]⟩]
private theorem frk5000:FQ.allOk 5 frc5000=true:=by decide +kernel
@[reducible] private noncomputable def frc6000:List FQ.C:=[⟨[fr294,fr185,fr5,fr295,fr230,fr296],[-3,1,1,1,2,1]⟩,⟨[fr419,fr422,fr162,fr21,fr22,fr23,fr423],[-1,4,4,12,4,28,12]⟩,⟨[fr572,fr184,fr185,fr573,fr187,fr574,fr189],[1,-6,-6,12,2,10,10]⟩]
private theorem frk6000:FQ.allOk 6 frc6000=true:=by decide +kernel
@[reducible] private noncomputable def frc7000:List FQ.C:=[⟨[fr491,fr294,fr492,fr219,fr493,fr33,fr494,fr182],[-4,-62,2,62,1,2,17,22]⟩]
private theorem frk7000:FQ.allOk 7 frc7000=true:=by decide +kernel
@[reducible] private noncomputable def frc8000:List FQ.C:=[⟨[fr18,fr19,fr20,fr21,fr22,fr23,fr11,fr24,fr25],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr70,fr19,fr20,fr21,fr22,fr23,fr11,fr24,fr25],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr19,fr20,fr21,fr22,fr23,fr11,fr74,fr24,fr25],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr160,fr161,fr162,fr21,fr163,fr22,fr23,fr164,fr165],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr166,fr161,fr162,fr21,fr163,fr22,fr23,fr164,fr165],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr318,fr19,fr20,fr21,fr22,fr23,fr11,fr24,fr25],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr321,fr19,fr20,fr21,fr22,fr23,fr11,fr24,fr25],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr19,fr20,fr21,fr22,fr23,fr11,fr325,fr24,fr25],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr415,fr161,fr162,fr21,fr163,fr22,fr23,fr164,fr416],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr417,fr161,fr162,fr21,fr163,fr22,fr23,fr164,fr416],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr548,fr161,fr162,fr21,fr163,fr22,fr23,fr164,fr549],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr550,fr161,fr162,fr21,fr163,fr22,fr23,fr164,fr549],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr552,fr161,fr162,fr21,fr22,fr23,fr164,fr549,fr553],[1,-6,2,6,2,14,6,12,10]⟩]
private theorem frk8000:FQ.allOk 8 frc8000=true:=by decide +kernel
@[reducible] private noncomputable def frc9000:List FQ.C:=[⟨[fr427,fr172,fr20,fr21,fr428,fr22,fr23,fr429,fr430,fr98],[1,-2,2,2,2,2,8,4,2,4]⟩,⟨[fr558,fr172,fr20,fr175,fr22,fr23,fr193,fr559,fr560,fr561],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr565,fr172,fr20,fr21,fr22,fr23,fr12,fr559,fr566,fr98],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr565,fr172,fr20,fr175,fr22,fr23,fr12,fr559,fr567,fr568],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr565,fr172,fr20,fr175,fr22,fr23,fr193,fr559,fr577,fr182],[-1,-4,8,24,8,56,4,8,20,24]⟩]
private theorem frk9000:FQ.allOk 9 frc9000=true:=by decide +kernel
@[reducible] private noncomputable def frc11000:List FQ.C:=[⟨[fr171,fr172,fr20,fr21,fr22,fr23,fr12,fr173,fr174,fr98],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr171,fr172,fr20,fr175,fr22,fr23,fr12,fr173,fr176,fr177],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr183,fr184,fr185,fr186,fr187,fr188,fr189],[1,-6,-6,12,2,10,10]⟩,⟨[fr171,fr172,fr20,fr175,fr22,fr23,fr173,fr193,fr191,fr182],[-1,-4,8,24,8,56,8,4,20,24]⟩,⟨[fr197,fr198,fr199,fr200,fr201,fr202],[1,-4,4,8,4,8]⟩,⟨[fr218,fr219,fr220,fr22,fr11,fr186,fr221],[1,2,1,3,3,4,6]⟩,⟨[fr218,fr219,fr22,fr186,fr228,fr229,fr230],[1,3,3,4,3,6,5]⟩,⟨[fr233,fr234,fr235,fr236,fr237,fr22,fr33,fr238,fr239,fr240,fr241,fr242],[-139,316,584,92,292,292,80,80,8,236,8,32]⟩,⟨[fr256,fr257,fr258,fr259,fr260,fr22,fr261,fr262,fr240,fr263],[-1,4,4,1,3,3,2,1,4,1]⟩,⟨[fr218,fr220,fr22,fr186,fr264,fr265,fr266,fr267],[1,3,3,4,3,2,3,8]⟩,⟨[fr269,fr198,fr270,fr200,fr201,fr271],[1,-4,4,8,4,8]⟩,⟨[fr275,fr276,fr219,fr277,fr22,fr34,fr278,fr221],[-1,1,3,1,3,5,6,9]⟩,⟨[fr256,fr257,fr258,fr259,fr290,fr232,fr240,fr291],[-3,12,8,4,6,6,12,14]⟩,⟨[fr332,fr219,fr220,fr22,fr34,fr333,fr334,fr335],[1,38,1,39,1,8,4,1]⟩,⟨[fr336,fr219,fr22,fr337,fr333,fr338,fr291],[4,4,4,1,4,4,4]⟩,⟨[fr347,fr219,fr22,fr333,fr348,fr349,fr98,fr350,fr351,fr352],[1,195,195,28,40,12,40,20,3,24]⟩,⟨[fr419,fr161,fr162,fr22,fr23,fr164,fr416,fr27,fr420],[1,-6,2,2,8,6,12,6,10]⟩,⟨[fr419,fr161,fr162,fr21,fr22,fr23,fr164,fr416,fr421],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr431,fr198,fr432,fr433,fr434,fr435],[1,-6,-6,12,2,10]⟩,⟨[fr453,fr218,fr219,fr22,fr11,fr454,fr230],[-4,1,3,3,3,6,5]⟩,⟨[fr257,fr465,fr259,fr219,fr260,fr22,fr466,fr467],[12,8,4,8,4,12,3,12]⟩,⟨[fr453,fr218,fr219,fr22,fr228,fr229,fr230],[-4,1,3,3,3,6,5]⟩,⟨[fr257,fr465,fr259,fr290,fr466,fr27,fr232,fr476],[36,24,12,4,9,28,4,36]⟩,⟨[fr588,fr589,fr590,fr5,fr591,fr33,fr592,fr593,fr594,fr595,fr596],[-10,60,120,48,2,105,100,1,4,1,55]⟩]
private theorem frk11000:FQ.allOk 11 frc11000=true:=by decide +kernel
@[reducible] private noncomputable def frc11001:List FQ.C:=[⟨[fr598,fr234,fr599,fr236,fr237,fr22,fr33,fr238,fr239,fr600,fr601,fr602],[-139,316,584,92,292,292,16,80,8,32,236,8]⟩,⟨[fr615,fr294,fr616,fr617,fr618,fr219,fr260,fr619,fr620,fr621],[-10,-42,40,80,30,2,40,40,1,2]⟩]
private theorem frk11001:FQ.allOk 11 frc11001=true:=by decide +kernel
@[reducible] private noncomputable def frc15000:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[-346886196,257532878,607226175,505725932,16000,90170362,41464926,100,53705823,5737012,47869960,257516878,37152691,27853215,448586741,1]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr11,fr12,fr13,fr16,fr17,fr14,fr15],[-346886196,257532878,607226175,505725932,16000,90170362,41464926,53705823,5737012,257516878,37152691,27853215,100,47869960,448586741,1]⟩,⟨[fr30,fr78,fr32,fr4,fr5,fr7,fr12,fr13,fr79,fr80,fr47,fr81,fr82,fr14,fr83,fr15],[16445819820,2021082748,644469876,9159297720,14437469628,1200,445832292,334238580,574439520,1143657352,497579112,68844144,2864263935,5383040892,6143056748,12]⟩,⟨[fr30,fr78,fr32,fr4,fr5,fr12,fr13,fr16,fr17,fr80,fr47,fr81,fr82,fr14,fr83,fr15],[16445819820,2021082748,644469876,9159297720,14437469628,445832292,334238580,1200,574439520,1143657352,497579112,68844144,2864263935,5383040892,6143056748,12]⟩,⟨[fr30,fr84,fr78,fr32,fr4,fr5,fr7,fr12,fr13,fr80,fr47,fr81,fr85,fr14,fr83,fr15],[16445819820,574439520,2021082748,644469876,9159297720,14437469628,1200,445832292,334238580,1143657352,497579112,68844144,2289824415,5383040892,6143056748,12]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr310],[-672002308,569411153,1165543518,1014962703,32000,237232063,81436798,200,111009282,52219528,34980694,569379153,55497684,55869110,851218398,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr11,fr12,fr13,fr311,fr312,fr14,fr310],[-672002308,569411153,1165543518,1014962703,32000,237232063,81436798,111009282,52219528,569379153,55497684,55869110,200,34980694,851218398,2]⟩,⟨[fr30,fr78,fr314,fr4,fr5,fr7,fr12,fr13,fr328,fr80,fr47,fr81,fr329,fr14,fr83,fr310],[5499834748,821312968,222018564,3168811712,4835476568,400,110995368,111738220,69961388,309335484,162873596,104439056,725640365,1702436796,2021751552,4]⟩,⟨[fr30,fr78,fr314,fr4,fr5,fr12,fr13,fr311,fr312,fr80,fr47,fr81,fr329,fr14,fr83,fr310],[5499834748,821312968,222018564,3168811712,4835476568,110995368,111738220,400,69961388,309335484,162873596,104439056,725640365,1702436796,2021751552,4]⟩,⟨[fr30,fr330,fr78,fr314,fr4,fr5,fr7,fr12,fr13,fr80,fr47,fr81,fr331,fr14,fr83,fr310],[5499834748,69961388,821312968,222018564,3168811712,4835476568,400,110995368,111738220,309335484,162873596,104439056,655678977,1702436796,2021751552,4]⟩,⟨[fr1,fr2,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr33,fr34,fr12,fr13,fr14,fr83,fr483],[261694099,592564994,289250953,180491168,39592624,100,63321523,20029710,15739381,91076716,2207463425,91192342,27539021,537342529,118633570,1]⟩,⟨[fr1,fr2,fr4,fr5,fr6,fr8,fr9,fr33,fr34,fr12,fr13,fr484,fr485,fr14,fr83,fr483],[261694099,592564994,289250953,180491168,39592624,63321523,20029710,91076716,2207463425,91192342,27539021,100,15739381,537342529,118633570,1]⟩,⟨[fr21,fr2,fr488,fr7,fr23,fr33,fr34,fr12,fr501,fr499,fr47,fr502,fr317,fr14,fr49,fr483],[18046652608,15143747808,759858276,1200,27831929992,1094896176,31382199792,1094308104,240356520,188872572,4513067112,2325214409,110156084,6448110348,6681701640,12]⟩,⟨[fr21,fr78,fr488,fr4,fr7,fr34,fr12,fr13,fr503,fr80,fr47,fr81,fr504,fr14,fr83,fr483],[2067355764,4958057804,759858276,7704261216,1200,16238451984,1094308104,330468252,188872572,6738402332,475111488,240356520,2114937867,6448110348,1795980436,12]⟩,⟨[fr21,fr78,fr488,fr4,fr34,fr12,fr13,fr484,fr485,fr80,fr47,fr81,fr504,fr14,fr83,fr483],[2067355764,4958057804,759858276,7704261216,16238451984,1094308104,330468252,1200,188872572,6738402332,475111488,240356520,2114937867,6448110348,1795980436,12]⟩,⟨[fr505,fr21,fr78,fr488,fr4,fr7,fr34,fr12,fr13,fr80,fr47,fr81,fr506,fr14,fr83,fr483],[188872572,2067355764,4958057804,759858276,7704261216,1200,16238451984,1094308104,330468252,6738402332,475111488,240356520,1926065295,6448110348,1795980436,12]⟩]
private theorem frk15000:FQ.allOk 15 frc15000=true:=by decide +kernel
@[reducible] private noncomputable def frc16000:List FQ.C:=[⟨[fr28,fr29,fr1,fr30,fr31,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr37,fr14,fr15],[-450723662,34973967,451658072,560845549,138636282,2878087734,107411646,200,3899937231,520346420,1288257667,74305382,95739920,11474024,20732463,897173482,2]⟩,⟨[fr28,fr29,fr1,fr30,fr31,fr2,fr32,fr23,fr33,fr34,fr12,fr16,fr36,fr17,fr37,fr14,fr15],[-450723662,34973967,451658072,560845549,138636282,2878087734,107411646,3899937231,520346420,1288257667,74305382,200,11474024,95739920,20732463,897173482,2]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr7,fr23,fr33,fr12,fr35,fr36,fr37,fr38,fr39,fr14,fr40,fr15],[-497355618,659612495,840637285,1078767930,107411646,200,858361923,309872825,74305382,95739920,11474024,20732463,11657989,278532150,897173482,1522047240,2]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr23,fr33,fr12,fr16,fr36,fr17,fr37,fr38,fr39,fr14,fr40,fr15],[-497355618,659612495,840637285,1078767930,107411646,858361923,309872825,74305382,200,11474024,95739920,20732463,11657989,278532150,897173482,1522047240,2]⟩,⟨[fr28,fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr35,fr36,fr38,fr14,fr41,fr42,fr43,fr15],[-1882568871,1938970640,3040131144,214823292,298788760,165859704,400,824842040,148610764,191479840,22948048,37137620,1794346964,4100097600,4657161900,317150056,4]⟩,⟨[fr28,fr1,fr30,fr32,fr5,fr6,fr11,fr12,fr16,fr36,fr17,fr38,fr14,fr41,fr42,fr43,fr15],[-1882568871,1938970640,3040131144,214823292,298788760,165859704,824842040,148610764,400,22948048,191479840,37137620,1794346964,4100097600,4657161900,317150056,4]⟩,⟨[fr28,fr30,fr46,fr2,fr32,fr7,fr23,fr33,fr12,fr35,fr36,fr47,fr48,fr14,fr49,fr50,fr15],[-1807932992,502266774,819016097,9904548806,429646584,800,4246962338,6334989571,297221528,382959680,45896096,3053099240,111412860,3588693928,2721379832,2752160794,8]⟩,⟨[fr28,fr30,fr2,fr32,fr51,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr15],[-451983248,813606892,2885645250,107411646,27853215,200,2568796880,412421020,2350942922,74305382,95739920,11474024,763274810,897173482,680344958,278532150,2]⟩,⟨[fr28,fr21,fr2,fr32,fr52,fr7,fr23,fr33,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr53,fr15],[-451983248,813606892,1771516650,107411646,27853215,200,897603980,835628450,74305382,95739920,11474024,763274810,897173482,680344958,278532150,133856870,2]⟩,⟨[fr28,fr21,fr46,fr2,fr32,fr54,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr14,fr49,fr15],[-451983248,813606892,417798225,2050048800,107411646,27853215,200,1454668280,551687095,701739580,74305382,95739920,11474024,763274810,897173482,680344958,2]⟩,⟨[fr28,fr21,fr2,fr32,fr55,fr7,fr23,fr33,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr53,fr15],[-903966496,1627213784,3543033300,214823292,9284405,400,1795207960,1856945000,148610764,191479840,22948048,1526549620,1794346964,1360689916,371376200,82025640,4]⟩,⟨[fr28,fr21,fr2,fr32,fr56,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr15],[-1807932992,3254427568,7828819000,429646584,9284405,800,5075920720,3877941280,578701120,297221528,382959680,45896096,3053099240,3588693928,2721379832,371376200,8]⟩,⟨[fr28,fr21,fr2,fr32,fr23,fr33,fr34,fr12,fr16,fr36,fr17,fr47,fr48,fr14,fr49,fr41,fr15],[-451983248,813606892,2885645250,107411646,2568796880,412421020,283941355,74305382,200,11474024,95739920,763274810,27853215,897173482,680344958,278532150,2]⟩,⟨[fr28,fr1,fr2,fr32,fr57,fr7,fr33,fr12,fr35,fr36,fr47,fr58,fr14,fr49,fr50,fr59,fr15],[-9039664960,1175716090,36309915320,2148232920,289526929,4000,39616979990,1486107640,1914798400,229480480,14089780110,267537371,17943469640,12431183070,10921390420,1519734685,40]⟩,⟨[fr28,fr1,fr2,fr32,fr60,fr7,fr33,fr12,fr35,fr36,fr47,fr58,fr14,fr49,fr50,fr59,fr15],[-9039664960,9861523960,24728838160,2148232920,289526929,4000,36721710700,1486107640,1914798400,229480480,5403972240,267537371,17943469640,3745375200,10921390420,10205542555,40]⟩,⟨[fr28,fr1,fr2,fr32,fr61,fr7,fr33,fr12,fr35,fr36,fr47,fr58,fr14,fr49,fr50,fr59,fr15],[-18079329920,19723047920,49457676320,4296465840,289526929,8000,67652882820,2972215280,3829596800,458960960,10807944480,824601671,35886939280,7490750400,16052242260,21858719755,80]⟩,⟨[fr28,fr1,fr2,fr32,fr62,fr7,fr33,fr12,fr35,fr36,fr47,fr58,fr14,fr49,fr50,fr59,fr15],[-58757822240,69890444320,154946909460,13963513980,289526929,26000,230005311680,9659699660,12446189600,1491623120,29335280980,1883756376,116632552660,18554400220,68093768440,64164574640,260]⟩,⟨[fr28,fr1,fr2,fr32,fr63,fr7,fr33,fr12,fr35,fr36,fr47,fr58,fr14,fr49,fr50,fr59,fr15],[-126555309440,138061335440,346203734240,30075260880,289526929,56000,502522872640,20805506960,26807177600,3212726720,75655611360,4324577052,251208574960,52435252800,141318388720,145772865060,560]⟩,⟨[fr28,fr21,fr2,fr32,fr51,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr15],[-451983248,813606892,2885645250,107411646,27853215,200,2568796880,412421020,1537336030,74305382,95739920,11474024,763274810,897173482,680344958,278532150,2]⟩,⟨[fr28,fr21,fr2,fr32,fr52,fr64,fr7,fr33,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr59,fr15],[-2259916240,3170430480,7062375290,537058230,94385876,44880199,1000,5745030580,371526910,478699600,57370120,3816374050,4485867410,3401724790,2290264730,2464492310,10]⟩,⟨[fr28,fr21,fr2,fr32,fr54,fr7,fr23,fr33,fr12,fr35,fr36,fr47,fr58,fr14,fr49,fr59,fr15],[-903966496,1070149484,3543033300,214823292,27853215,400,1238143660,2496034940,148610764,191479840,22948048,1526549620,27853215,1794346964,1360689916,406979815,4]⟩,⟨[fr28,fr21,fr2,fr32,fr55,fr7,fr23,fr33,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr59,fr15],[-903966496,1627213784,3543033300,214823292,9284405,400,1795207960,1938970640,148610764,191479840,22948048,1526549620,1794346964,1360689916,371376200,82025640,4]⟩,⟨[fr28,fr1,fr2,fr32,fr5,fr6,fr7,fr23,fr11,fr12,fr35,fr36,fr58,fr14,fr65,fr43,fr15],[-451983248,1526549620,657388050,107411646,579053858,82929852,200,908839128,1526549620,74305382,95739920,11474024,27853215,897173482,835596450,417766225,2]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr6,fr23,fr11,fr12,fr16,fr36,fr17,fr58,fr14,fr41,fr43,fr15],[-451983248,1526549620,256542592,657388050,107411646,82929852,1165381720,1526549620,74305382,200,11474024,95739920,27853215,897173482,835596450,161223633,2]⟩]
private theorem frk16000:FQ.allOk 16 frc16000=true:=by decide +kernel
@[reducible] private noncomputable def frc16001:List FQ.C:=[⟨[fr28,fr30,fr21,fr46,fr2,fr32,fr7,fr23,fr33,fr12,fr35,fr36,fr47,fr66,fr14,fr49,fr15],[-451983248,551655095,261951797,417798225,2050048800,107411646,200,1454668280,551687095,74305382,95739920,11474024,763274810,27853215,897173482,680344958,2]⟩,⟨[fr28,fr30,fr21,fr46,fr2,fr32,fr23,fr33,fr12,fr16,fr36,fr17,fr47,fr66,fr14,fr49,fr15],[-451983248,551655095,261951797,417798225,2050048800,107411646,1454668280,551687095,74305382,200,11474024,95739920,763274810,27853215,897173482,680344958,2]⟩,⟨[fr28,fr2,fr32,fr57,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr67,fr14,fr49,fr50,fr15],[-18079329920,83321325480,4296465840,846591229,8000,11349377900,81585392160,17349774985,2972215280,3829596800,458960960,30530992400,267537371,35886939280,27213798320,29868901970,80]⟩,⟨[fr28,fr30,fr2,fr32,fr52,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr15],[-451983248,813606892,1771516650,107411646,27853215,200,897603980,969485320,679750022,74305382,95739920,11474024,763274810,897173482,680344958,278532150,2]⟩,⟨[fr28,fr30,fr2,fr32,fr54,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr67,fr14,fr49,fr15],[-4971815728,8114079362,21714940350,1181528106,222825720,2200,13494561730,10664338520,11237434267,817359202,1053139120,126214264,8396022910,83559645,9868908302,7483794538,22]⟩,⟨[fr28,fr30,fr2,fr32,fr55,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr15],[-903966496,1627213784,3543033300,214823292,9284405,400,1795207960,1938970640,1545188144,148610764,191479840,22948048,1526549620,1794346964,1360689916,371376200,4]⟩,⟨[fr28,fr30,fr2,fr32,fr56,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr15],[-1807932992,3254427568,7828819000,429646584,9284405,800,5075920720,3877941280,3833128688,297221528,382959680,45896096,3053099240,3588693928,2721379832,371376200,8]⟩,⟨[fr28,fr1,fr2,fr32,fr60,fr68,fr7,fr33,fr12,fr35,fr36,fr47,fr14,fr49,fr50,fr53,fr15],[-9039664960,9861523960,24728838160,2148232920,289526929,267537371,4000,33204602420,1486107640,1914798400,229480480,5403972240,17943469640,3745375200,10921390420,3517108280,40]⟩,⟨[fr28,fr30,fr21,fr2,fr32,fr52,fr7,fr23,fr33,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr15],[-451983248,133856870,679750022,1771516650,107411646,27853215,200,897603980,969485320,74305382,95739920,11474024,763274810,897173482,680344958,278532150,2]⟩,⟨[fr28,fr21,fr2,fr32,fr54,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr67,fr14,fr49,fr15],[-4971815728,8114079362,21714940350,1181528106,222825720,2200,13494561730,10664338520,3123354905,817359202,1053139120,126214264,8396022910,83559645,9868908302,7483794538,22]⟩,⟨[fr28,fr30,fr21,fr2,fr32,fr55,fr7,fr23,fr33,fr12,fr35,fr36,fr47,fr14,fr49,fr41,fr15],[-903966496,82025640,1545188144,3543033300,214823292,9284405,400,1795207960,1938970640,148610764,191479840,22948048,1526549620,1794346964,1360689916,371376200,4]⟩,⟨[fr28,fr21,fr2,fr32,fr61,fr7,fr23,fr33,fr12,fr35,fr36,fr47,fr67,fr14,fr49,fr40,fr15],[-4971815728,8114079362,18591585445,1181528106,222825720,2200,7247851920,10664338520,817359202,1053139120,126214264,8396022910,83559645,9868908302,7483794538,3123354905,22]⟩,⟨[fr28,fr1,fr2,fr32,fr62,fr7,fr33,fr12,fr35,fr36,fr47,fr67,fr14,fr49,fr50,fr53,fr15],[-112995812000,140200874080,292178652420,26852911500,846591229,50000,397172836080,18576345500,23934980000,2868506000,50617828420,1883756376,224293370500,29885365420,184564159240,74125938320,500]⟩,⟨[fr28,fr21,fr2,fr32,fr54,fr7,fr23,fr33,fr12,fr35,fr36,fr47,fr67,fr14,fr49,fr40,fr15],[-4971815728,8114079362,18591585445,1181528106,222825720,2200,7247851920,10664338520,817359202,1053139120,126214264,8396022910,83559645,9868908302,7483794538,3123354905,22]⟩,⟨[fr28,fr1,fr2,fr32,fr63,fr7,fr33,fr12,fr35,fr36,fr47,fr67,fr14,fr49,fr50,fr53,fr15],[-235031288960,256399622960,642949792160,55854055920,846591229,104000,841696777660,38638798640,49784758400,5966492480,140503278240,4324577052,466530210640,97379755200,379829813320,165695592420,1040]⟩,⟨[fr28,fr1,fr30,fr32,fr5,fr6,fr11,fr12,fr16,fr36,fr17,fr38,fr67,fr14,fr41,fr43,fr15],[-873517126,1938970640,3040131144,214823292,1695937330,165859704,824842040,148610764,400,22948048,191479840,6089874,46571619,1794346964,3634381410,239530691,4]⟩,⟨[fr28,fr2,fr32,fr57,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr69,fr14,fr49,fr50,fr15],[-13559497440,59815620400,3222349380,568059079,6000,4498972860,66539791540,7327162105,2229161460,2872197600,344220720,22898244300,267537371,26915204460,20410348740,24408206760,60]⟩,⟨[fr28,fr30,fr2,fr32,fr54,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr69,fr14,fr49,fr15],[-903966496,1627213784,4100097600,214823292,38994501,400,2909336560,1938970640,2278656139,148610764,191479840,22948048,1526549620,16711929,1794346964,1360689916,4]⟩,⟨[fr28,fr1,fr2,fr32,fr60,fr7,fr33,fr12,fr35,fr36,fr47,fr69,fr14,fr49,fr50,fr53,fr15],[-13559497440,14792285940,37093257240,3222349380,568059079,6000,51144590485,2229161460,2872197600,344220720,8105958360,267537371,26915204460,5618062800,24408206760,11964096695,60]⟩,⟨[fr28,fr21,fr2,fr32,fr54,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr69,fr14,fr49,fr15],[-903966496,1627213784,4100097600,214823292,38994501,400,2909336560,1938970640,651442355,148610764,191479840,22948048,1526549620,16711929,1794346964,1360689916,4]⟩,⟨[fr28,fr21,fr2,fr32,fr61,fr7,fr23,fr33,fr34,fr12,fr35,fr36,fr47,fr69,fr14,fr49,fr15],[-903966496,1627213784,4100097600,214823292,38994501,400,2909336560,1938970640,651442355,148610764,191479840,22948048,1526549620,16711929,1794346964,1360689916,4]⟩,⟨[fr28,fr1,fr2,fr32,fr62,fr7,fr33,fr12,fr35,fr36,fr47,fr69,fr14,fr49,fr50,fr53,fr15],[-85876817120,105045659200,223562780940,20408212740,568059079,38000,319181914080,14118022580,18190584800,2180064560,39976554700,1883756376,170462961580,24219882820,154585309480,69145256480,380]⟩,⟨[fr28,fr1,fr2,fr32,fr63,fr7,fr33,fr12,fr35,fr36,fr47,fr69,fr14,fr49,fr50,fr53,fr15],[-180793299200,197230479200,494576763200,42964658400,568059079,80000,685714933660,29722152800,38295968000,4589609600,108079444800,4324577052,358869392800,74907504000,325442756800,155734228740,800]⟩,⟨[fr28,fr1,fr30,fr2,fr32,fr5,fr6,fr11,fr12,fr16,fr36,fr17,fr69,fr14,fr41,fr43,fr15],[-451983248,969485320,1319418072,100323750,107411646,505811180,82929852,412421020,74305382,200,11474024,95739920,27853215,897173482,1949725050,212476753,2]⟩]
private theorem frk16001:FQ.allOk 16 frc16001=true:=by decide +kernel
@[reducible] private noncomputable def frc16002:List FQ.C:=[⟨[fr71,fr29,fr1,fr21,fr31,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr72,fr73,fr37,fr14,fr15],[-450723662,34973967,451658072,560845549,138636282,2878087734,107411646,200,3899937231,520346420,727412118,74305382,95739920,11474024,20732463,897173482,2]⟩,⟨[fr71,fr1,fr30,fr2,fr32,fr7,fr23,fr33,fr12,fr72,fr73,fr37,fr38,fr39,fr14,fr40,fr15],[-497355618,659612495,840637285,1078767930,107411646,200,858361923,309872825,74305382,95739920,11474024,20732463,11657989,278532150,897173482,1522047240,2]⟩,⟨[fr71,fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr72,fr73,fr38,fr14,fr41,fr42,fr43,fr15],[-1882568871,1938970640,3040131144,214823292,298788760,165859704,400,824842040,148610764,191479840,22948048,37137620,1794346964,4100097600,4657161900,317150056,4]⟩,⟨[fr71,fr21,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr72,fr73,fr47,fr48,fr14,fr49,fr41,fr15],[-451983248,813606892,2885645250,107411646,200,2568796880,412421020,283941355,74305382,95739920,11474024,763274810,27853215,897173482,680344958,278532150,2]⟩,⟨[fr71,fr1,fr30,fr2,fr32,fr6,fr7,fr23,fr11,fr12,fr72,fr73,fr58,fr14,fr41,fr43,fr15],[-451983248,1526549620,256542592,657388050,107411646,82929852,200,1165381720,1526549620,74305382,95739920,11474024,27853215,897173482,835596450,161223633,2]⟩,⟨[fr71,fr30,fr21,fr46,fr2,fr32,fr7,fr23,fr33,fr12,fr72,fr73,fr47,fr66,fr14,fr49,fr15],[-451983248,551655095,261951797,417798225,2050048800,107411646,200,1454668280,551687095,74305382,95739920,11474024,763274810,27853215,897173482,680344958,2]⟩,⟨[fr71,fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr72,fr73,fr38,fr67,fr14,fr41,fr43,fr15],[-873517126,1938970640,3040131144,214823292,1695937330,165859704,400,824842040,148610764,191479840,22948048,6089874,46571619,1794346964,3634381410,239530691,4]⟩,⟨[fr71,fr1,fr30,fr2,fr32,fr5,fr6,fr7,fr11,fr12,fr72,fr73,fr69,fr14,fr41,fr43,fr15],[-451983248,969485320,1319418072,100323750,107411646,505811180,82929852,200,412421020,74305382,95739920,11474024,27853215,897173482,1949725050,212476753,2]⟩,⟨[fr29,fr1,fr30,fr2,fr32,fr7,fr75,fr23,fr33,fr12,fr76,fr72,fr77,fr37,fr14,fr40,fr15],[34973967,659612495,560845549,1381875644,107411646,200,138636282,1184785615,312391997,74305382,11474024,95739920,450723662,20732463,897173482,1496212090,2]⟩,⟨[fr1,fr30,fr2,fr32,fr7,fr23,fr33,fr12,fr76,fr72,fr77,fr37,fr38,fr39,fr14,fr40,fr15],[659612495,840637285,1078767930,107411646,200,858361923,309872825,74305382,11474024,95739920,497355618,20732463,11657989,278532150,897173482,1522047240,2]⟩,⟨[fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr76,fr72,fr77,fr38,fr14,fr41,fr42,fr43,fr15],[1938970640,3040131144,214823292,298788760,165859704,400,824842040,148610764,22948048,191479840,1882568871,37137620,1794346964,4100097600,4657161900,317150056,4]⟩,⟨[fr21,fr2,fr32,fr7,fr23,fr33,fr34,fr12,fr76,fr72,fr47,fr77,fr48,fr14,fr49,fr41,fr15],[813606892,2885645250,107411646,200,2568796880,412421020,283941355,74305382,11474024,95739920,763274810,451983248,27853215,897173482,680344958,278532150,2]⟩,⟨[fr1,fr30,fr2,fr32,fr6,fr7,fr23,fr11,fr12,fr76,fr72,fr77,fr58,fr14,fr41,fr43,fr15],[1526549620,256542592,657388050,107411646,82929852,200,1165381720,1526549620,74305382,11474024,95739920,451983248,27853215,897173482,835596450,161223633,2]⟩,⟨[fr30,fr21,fr46,fr2,fr32,fr7,fr23,fr33,fr12,fr76,fr72,fr47,fr77,fr66,fr14,fr49,fr15],[551655095,261951797,417798225,2050048800,107411646,200,1454668280,551687095,74305382,11474024,95739920,763274810,451983248,27853215,897173482,680344958,2]⟩,⟨[fr1,fr30,fr32,fr5,fr6,fr7,fr11,fr12,fr76,fr72,fr77,fr38,fr67,fr14,fr41,fr43,fr15],[1938970640,3040131144,214823292,1695937330,165859704,400,824842040,148610764,22948048,191479840,873517126,6089874,46571619,1794346964,3634381410,239530691,4]⟩,⟨[fr1,fr30,fr2,fr32,fr5,fr6,fr7,fr11,fr12,fr76,fr72,fr77,fr69,fr14,fr41,fr43,fr15],[969485320,1319418072,100323750,107411646,505811180,82929852,200,412421020,74305382,11474024,95739920,451983248,27853215,897173482,1949725050,212476753,2]⟩,⟨[fr87,fr95,fr89,fr91,fr96,fr5,fr8,fr34,fr13,fr16,fr97,fr47,fr92,fr93,fr14,fr98,fr94],[11474024,404817450,1839766412,107411646,5464445,1505041380,200,901213558,55706430,2829699204,95739920,82929852,1931367070,74305382,492356032,1360689916,2]⟩,⟨[fr28,fr95,fr89,fr91,fr5,fr8,fr34,fr13,fr16,fr102,fr97,fr47,fr92,fr93,fr14,fr98,fr94],[28957627,404817450,1839766412,107411646,1505041380,200,901213558,55706430,2829699204,11474024,95739920,82929852,1931367070,74305382,492356032,1360689916,2]⟩,⟨[fr28,fr105,fr95,fr89,fr91,fr5,fr8,fr34,fr13,fr102,fr97,fr106,fr47,fr92,fr14,fr98,fr94],[28957627,-74305382,404817450,1839766412,107411646,1505041380,200,901213558,55706430,11474024,95739920,2829699204,82929852,1931367070,492356032,1360689916,2]⟩,⟨[fr28,fr107,fr95,fr89,fr91,fr5,fr8,fr34,fr13,fr102,fr97,fr108,fr47,fr92,fr14,fr98,fr94],[86872881,-8414792230,1214452350,5519299236,322234938,4515124140,600,2703640674,167119290,34422072,287219760,74305382,248789556,5794101210,1477068096,4082069748,6]⟩,⟨[fr28,fr95,fr89,fr91,fr5,fr8,fr34,fr13,fr102,fr97,fr47,fr109,fr110,fr92,fr14,fr98,fr94],[28957627,404817450,1839766412,107411646,1505041380,200,901213558,55706430,11474024,95739920,82929852,2755393822,74305382,1931367070,492356032,1360689916,2]⟩,⟨[fr95,fr89,fr22,fr8,fr9,fr34,fr13,fr16,fr97,fr113,fr47,fr114,fr93,fr14,fr115,fr98,fr94],[404817450,1839766412,3436408450,200,107411646,901213558,55706430,898332134,95739920,5464445,82929852,11474024,74305382,3928764482,1931367070,1360689916,2]⟩,⟨[fr141,fr95,fr89,fr5,fr6,fr8,fr11,fr34,fr12,fr13,fr144,fr125,fr147,fr145,fr139,fr14,fr94],[553670159,173451098,919883206,723563063,41464926,100,1168092260,450606779,37152691,27853215,965683535,28957627,53705823,47869960,5737012,275135643,1]⟩,⟨[fr178,fr141,fr95,fr89,fr91,fr22,fr6,fr8,fr23,fr12,fr13,fr123,fr72,fr190,fr191,fr182,fr94],[-3264842047,4429361272,15141960020,32212078380,429646584,11553266092,331719408,800,78943773612,297221528,222825720,382959680,45896096,21248158500,40568070660,6106198480,8]⟩]
private theorem frk16002:FQ.allOk 16 frc16002=true:=by decide +kernel
@[reducible] private noncomputable def frc16003:List FQ.C:=[⟨[fr178,fr141,fr192,fr89,fr91,fr5,fr6,fr8,fr23,fr12,fr13,fr123,fr72,fr190,fr14,fr182,fr94],[260323979,2214680636,2428904700,8535059180,214823292,13347613056,165859704,400,1616986756,148610764,111412860,191479840,22948048,3053099240,1794346964,3053099240,4]⟩,⟨[fr207,fr141,fr95,fr89,fr91,fr22,fr8,fr23,fr12,fr13,fr17,fr133,fr211,fr212,fr213,fr182,fr94],[-3264842047,4429361272,15141960020,32212078380,429646584,11553266092,800,78943773612,297221528,222825720,45896096,382959680,21248158500,331719408,40568070660,5442759664,8]⟩,⟨[fr207,fr141,fr214,fr89,fr91,fr5,fr8,fr34,fr12,fr13,fr17,fr133,fr211,fr212,fr14,fr182,fr94],[260323979,2214680636,2428904700,6918072424,214823292,11730626300,400,1616986756,148610764,111412860,22948048,191479840,3053099240,165859704,1794346964,2721379832,4]⟩,⟨[fr313,fr1,fr30,fr21,fr314,fr7,fr23,fr12,fr315,fr316,fr47,fr317,fr14,fr49,fr41,fr42,fr310],[-5549822239,2802141936,13697362308,2812994396,666055692,1200,1295184524,332986104,209884164,313317168,2621504952,111738220,5107310388,4814601444,13697554308,13697554308,12]⟩,⟨[fr313,fr30,fr46,fr2,fr314,fr7,fr23,fr33,fr12,fr315,fr316,fr47,fr48,fr14,fr49,fr50,fr310],[-1789416508,496686850,711087863,9944291546,444037128,800,4270868174,6236122613,221990736,139922776,208878112,3168811712,111738220,3404873592,2843064520,2539557926,8]⟩,⟨[fr313,fr30,fr2,fr314,fr51,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr310],[-447354127,759061194,2841616818,111009282,27934555,200,2413694388,467023656,2247488388,55497684,34980694,52219528,792202928,851218398,710766130,279345550,2]⟩,⟨[fr313,fr21,fr2,fr314,fr52,fr7,fr23,fr33,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr53,fr310],[-447354127,759061194,1724234618,111009282,27934555,200,737621088,838068650,55497684,34980694,52219528,792202928,851218398,710766130,279345550,187646106,2]⟩,⟨[fr313,fr21,fr46,fr2,fr314,fr54,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr14,fr49,fr310],[-447354127,759061194,419018325,2003580168,111009282,27934555,200,1296312188,606696431,650390544,55497684,34980694,52219528,792202928,851218398,710766130,2]⟩,⟨[fr313,fr21,fr2,fr314,fr55,fr7,fr23,fr33,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr53,fr310],[-2684124762,4554367164,10345407708,666055692,27934555,1200,4425726528,5587103000,332986104,209884164,313317168,4753217568,5107310388,4264596780,1117382200,567185536,12]⟩,⟨[fr313,fr21,fr2,fr314,fr56,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr310],[-5368249524,9108734328,22925579816,1332111384,27934555,2400,13320981856,12308577072,1100393328,665972208,419768328,626634336,9506435136,10214620776,8529193560,1117382200,24]⟩,⟨[fr313,fr1,fr2,fr314,fr57,fr7,fr33,fr34,fr12,fr315,fr316,fr47,fr58,fr14,fr49,fr50,fr310],[-4473541270,121857800,18821855300,1110092820,159416639,2000,19729602640,15015865,554976840,349806940,522195280,7800171480,119928911,8512183980,6985803500,5192033720,20]⟩,⟨[fr313,fr1,fr2,fr314,fr60,fr7,fr33,fr12,fr315,fr316,fr47,fr58,fr14,fr49,fr50,fr59,fr310],[-4473541270,4904356970,12445189740,1110092820,159416639,2000,18135436250,554976840,349806940,522195280,3017672310,119928911,8512183980,2203304330,5192033720,4767483305,20]⟩,⟨[fr313,fr1,fr2,fr314,fr61,fr7,fr33,fr12,fr315,fr316,fr47,fr58,fr14,fr49,fr50,fr59,fr310],[-8947082540,9808713940,24890379480,2220185640,159416639,4000,33082539720,1109953680,699613880,1044390560,6035344620,399274461,17024367960,4406608660,7195734660,10332049805,40]⟩,⟨[fr313,fr1,fr2,fr314,fr62,fr7,fr33,fr12,fr315,fr316,fr47,fr58,fr14,fr49,fr50,fr59,fr310],[-29078018255,35066653085,77705400530,7215603330,159416639,13000,113097836455,3607349460,2273745110,3394269320,16426537235,859246241,55329195870,11133145365,32154052790,29793016690,130]⟩,⟨[fr313,fr1,fr2,fr314,fr63,fr7,fr33,fr12,fr315,fr316,fr47,fr58,fr14,fr49,fr50,fr59,fr310],[-62629577780,68660997580,174232656360,15541299480,159416639,28000,247519441940,7769675760,4897297160,7310733920,42247412340,1997838032,119170575720,30846260620,66311806520,68338932660,280]⟩,⟨[fr313,fr21,fr2,fr314,fr51,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr310],[-447354127,759061194,2841616818,111009282,27934555,200,2413694388,467023656,1488427194,55497684,34980694,52219528,792202928,851218398,710766130,279345550,2]⟩,⟨[fr313,fr21,fr2,fr314,fr52,fr64,fr7,fr33,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr59,fr310],[-11183853175,15288424410,35729654570,2775232050,513958603,184405272,5000,29330974340,1387442100,874517350,1305488200,19805073200,21280459950,17769153250,10671744190,12067363530,50]⟩,⟨[fr313,fr21,fr2,fr314,fr54,fr7,fr23,fr33,fr12,fr315,fr316,fr47,fr58,fr14,fr49,fr59,fr310],[-894708254,959431288,3448469236,222018564,27934555,400,916551076,2610120612,110995368,69961388,104439056,1584405856,27934555,1702436796,1421532260,514964987,4]⟩,⟨[fr313,fr21,fr2,fr314,fr55,fr7,fr23,fr33,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr59,fr310],[-2684124762,4554367164,10345407708,666055692,27934555,1200,4425726528,6154288536,332986104,209884164,313317168,4753217568,5107310388,4264596780,1117382200,567185536,12]⟩,⟨[fr313,fr1,fr2,fr314,fr5,fr6,fr7,fr23,fr11,fr12,fr315,fr316,fr58,fr14,fr65,fr43,fr310],[-447354127,1584405856,606852418,111009282,637666556,81436798,200,912607206,1584405856,55497684,34980694,52219528,27934555,851218398,838036650,418986325,2]⟩,⟨[fr313,fr30,fr21,fr46,fr2,fr314,fr7,fr23,fr33,fr12,fr315,fr316,fr47,fr66,fr14,fr49,fr310],[-447354127,606664431,152396763,419018325,2003580168,111009282,200,1296312188,606696431,55497684,34980694,52219528,792202928,27934555,851218398,710766130,2]⟩,⟨[fr313,fr2,fr314,fr57,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr67,fr14,fr49,fr50,fr310],[-8947082540,42440867040,2220185640,438762189,4000,6708303460,39702920880,9980273565,1109953680,699613880,1044390560,15844058560,119928911,17024367960,14215322600,13981934770,40]⟩,⟨[fr313,fr30,fr2,fr314,fr52,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr310],[-447354127,759061194,1724234618,111009282,27934555,200,737621088,1025714756,571415088,55497684,34980694,52219528,792202928,851218398,710766130,279345550,2]⟩,⟨[fr313,fr30,fr2,fr314,fr54,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr67,fr14,fr49,fr310],[-447354127,682876044,1927395018,111009282,20316040,200,1067756738,1025714756,914248263,55497684,34980694,52219528,792202928,7618515,851218398,710766130,2]⟩]
private theorem frk16003:FQ.allOk 16 frc16003=true:=by decide +kernel
@[reducible] private noncomputable def frc16004:List FQ.C:=[⟨[fr313,fr30,fr2,fr314,fr55,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr310],[-2684124762,4554367164,10345407708,666055692,27934555,1200,4425726528,6154288536,3987181628,332986104,209884164,313317168,4753217568,5107310388,4264596780,1117382200,12]⟩,⟨[fr313,fr30,fr2,fr314,fr56,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr310],[-5368249524,9108734328,22925579816,1332111384,27934555,2400,13320981856,12308577072,10209127656,665972208,419768328,626634336,9506435136,10214620776,8529193560,1117382200,24]⟩,⟨[fr313,fr1,fr2,fr314,fr60,fr68,fr7,fr33,fr12,fr315,fr316,fr47,fr14,fr49,fr50,fr53,fr310],[-4473541270,4904356970,12445189740,1110092820,159416639,119928911,2000,16366175720,554976840,349806940,522195280,3017672310,8512183980,2203304330,5192033720,1769260530,20]⟩,⟨[fr313,fr30,fr21,fr2,fr314,fr52,fr7,fr23,fr33,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr310],[-447354127,187646106,571415088,1724234618,111009282,27934555,200,737621088,1025714756,55497684,34980694,52219528,792202928,851218398,710766130,279345550,2]⟩,⟨[fr313,fr21,fr2,fr314,fr54,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr67,fr14,fr49,fr310],[-447354127,682876044,1927395018,111009282,20316040,200,1067756738,1025714756,231372219,55497684,34980694,52219528,792202928,7618515,851218398,710766130,2]⟩,⟨[fr313,fr30,fr21,fr2,fr314,fr55,fr7,fr23,fr33,fr12,fr315,fr316,fr47,fr14,fr49,fr41,fr310],[-2684124762,567185536,3987181628,10345407708,666055692,27934555,1200,4425726528,6154288536,332986104,209884164,313317168,4753217568,5107310388,4264596780,1117382200,12]⟩,⟨[fr313,fr21,fr2,fr314,fr61,fr7,fr23,fr33,fr12,fr315,fr316,fr47,fr67,fr14,fr49,fr40,fr310],[-447354127,682876044,1696022799,111009282,20316040,200,605012300,1025714756,55497684,34980694,52219528,792202928,7618515,851218398,710766130,231372219,2]⟩,⟨[fr313,fr1,fr2,fr314,fr62,fr7,fr33,fr12,fr315,fr316,fr47,fr67,fr14,fr49,fr50,fr53,fr310],[-55919265875,70079705905,146789627970,13876160250,438762189,25000,195893343405,6937210500,4372586750,6527441000,28945660095,859246241,106402299750,18766060345,86290186840,34821668870,250]⟩,⟨[fr313,fr21,fr2,fr314,fr54,fr7,fr23,fr33,fr12,fr315,fr316,fr47,fr67,fr14,fr49,fr40,fr310],[-447354127,682876044,1696022799,111009282,20316040,200,605012300,1025714756,55497684,34980694,52219528,792202928,7618515,851218398,710766130,231372219,2]⟩,⟨[fr313,fr1,fr2,fr314,fr63,fr7,fr33,fr12,fr315,fr316,fr47,fr67,fr14,fr49,fr50,fr53,fr310],[-116312073020,127513281220,323574933240,28862413320,438762189,52000,415531378560,14429397840,9094980440,13577077280,78459480060,1997838032,221316783480,57285912580,177377530120,78396237020,520]⟩,⟨[fr313,fr2,fr314,fr57,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr69,fr14,fr49,fr50,fr310],[-6710311905,30631361170,1665139230,299089414,3000,3232293930,32175768880,4936715815,832465260,524710410,783292920,11883043920,119928911,12768275970,10661491950,11385917910,30]⟩,⟨[fr313,fr30,fr2,fr314,fr54,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr69,fr14,fr49,fr310],[-894708254,1518122388,4007160336,222018564,39108377,400,2592624376,2051429512,2064670491,110995368,69961388,104439056,1584405856,16760733,1702436796,1421532260,4]⟩,⟨[fr313,fr1,fr2,fr314,fr60,fr6,fr7,fr23,fr33,fr11,fr12,fr315,fr316,fr69,fr14,fr50,fr310],[-6710311905,13008649025,18667784610,1665139230,299089414,1221551970,3000,11304227140,25148908135,2251210210,832465260,524710410,783292920,119928911,12768275970,11385917910,30]⟩,⟨[fr313,fr21,fr2,fr314,fr54,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr69,fr14,fr49,fr310],[-894708254,1518122388,4007160336,222018564,39108377,400,2592624376,2051429512,546548103,110995368,69961388,104439056,1584405856,16760733,1702436796,1421532260,4]⟩,⟨[fr313,fr21,fr2,fr314,fr61,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr47,fr69,fr14,fr49,fr310],[-894708254,1518122388,4007160336,222018564,39108377,400,2592624376,2051429512,546548103,110995368,69961388,104439056,1584405856,16760733,1702436796,1421532260,4]⟩,⟨[fr313,fr1,fr2,fr314,fr62,fr7,fr33,fr12,fr315,fr316,fr47,fr69,fr14,fr49,fr50,fr53,fr310],[-42498642065,52573179495,112247514250,10545881790,299089414,19000,156784006405,5272279980,3323165930,4960855160,22686098665,859246241,80865747810,14949602855,72110813430,32307342780,190]⟩,⟨[fr313,fr1,fr2,fr314,fr63,fr7,fr33,fr12,fr315,fr316,fr47,fr69,fr14,fr49,fr50,fr53,fr310],[-44735412700,49043569700,124451897400,11100928200,149544707,20000,168656352280,5549768400,3498069400,5221952800,30176723100,998919016,85121839800,22033043300,75906119400,36683792420,200]⟩,⟨[fr313,fr1,fr30,fr21,fr314,fr23,fr12,fr311,fr316,fr312,fr47,fr317,fr14,fr49,fr41,fr42,fr310],[-5549822239,2802141936,13697362308,2812994396,666055692,1295184524,332986104,1200,313317168,209884164,2621504952,111738220,5107310388,4814601444,13697554308,13697554308,12]⟩,⟨[fr313,fr21,fr2,fr314,fr23,fr33,fr34,fr12,fr311,fr316,fr312,fr47,fr48,fr14,fr49,fr41,fr310],[-447354127,759061194,2841616818,111009282,2413694388,467023656,231372219,55497684,200,52219528,34980694,792202928,27934555,851218398,710766130,279345550,2]⟩,⟨[fr313,fr1,fr30,fr2,fr314,fr6,fr23,fr11,fr12,fr311,fr316,fr312,fr58,fr14,fr41,fr43,fr310],[-447354127,1584405856,200370094,606852418,111009282,81436798,1112977300,1584405856,55497684,200,52219528,34980694,27934555,851218398,838036650,218616231,2]⟩,⟨[fr313,fr30,fr21,fr46,fr2,fr314,fr23,fr33,fr12,fr311,fr316,fr312,fr47,fr66,fr14,fr49,fr310],[-447354127,606664431,152396763,419018325,2003580168,111009282,1296312188,606696431,55497684,200,52219528,34980694,792202928,27934555,851218398,710766130,2]⟩,⟨[fr313,fr1,fr30,fr314,fr5,fr11,fr12,fr311,fr316,fr312,fr317,fr67,fr14,fr49,fr41,fr43,fr310],[-21516823380,46180439980,81134587140,5550464100,36387260472,11098468032,2774884200,10000,2610976400,1749034700,170176594,1141462859,42560919900,12398356,91317028720,4473527285,100]⟩,⟨[fr313,fr1,fr30,fr2,fr314,fr5,fr6,fr11,fr12,fr311,fr316,fr312,fr69,fr14,fr41,fr43,fr310],[-447354127,1025714756,1322157194,48161318,111009282,563096000,81436798,467023656,55497684,200,52219528,34980694,27934555,851218398,1955418850,214211331,2]⟩,⟨[fr313,fr29,fr1,fr31,fr2,fr314,fr7,fr23,fr33,fr34,fr12,fr315,fr316,fr37,fr319,fr14,fr310],[-17873310419,581797446,11384821667,6332522266,112122116250,3441287742,6200,145779208498,12401670805,44592021589,1720428204,1084401514,1618805368,1150144964,2076039118,26387770338,62]⟩]
private theorem frk16004:FQ.allOk 16 frc16004=true:=by decide +kernel
@[reducible] private noncomputable def frc16005:List FQ.C:=[⟨[fr313,fr29,fr1,fr21,fr2,fr314,fr7,fr75,fr23,fr33,fr11,fr12,fr315,fr316,fr320,fr14,fr310],[-279746797,55869110,858075426,1150144964,1835972838,111009282,200,55869110,3068332150,502853990,294618592,55497684,34980694,52219528,81436798,851218398,2]⟩,⟨[fr313,fr29,fr1,fr21,fr31,fr2,fr314,fr23,fr33,fr34,fr12,fr311,fr316,fr312,fr37,fr14,fr310],[-885240786,71019821,968896137,1038019559,274611816,5626428828,222018564,7563462621,1101468311,1370102033,110995368,400,104439056,69961388,40718399,1702436796,4]⟩,⟨[fr322,fr29,fr1,fr30,fr2,fr314,fr7,fr23,fr33,fr12,fr323,fr324,fr37,fr39,fr14,fr40,fr310],[-885240786,71019821,1380813861,1038019559,2806389512,222018564,400,2472607621,1238774219,110995368,69961388,104439056,40718399,274611816,1702436796,2270815684,4]⟩,⟨[fr322,fr1,fr30,fr2,fr314,fr7,fr23,fr33,fr12,fr323,fr324,fr37,fr38,fr39,fr14,fr40,fr310],[-2939801642,4142441583,4818534381,6572653190,666055692,1200,5429267875,2011846953,332986104,209884164,313317168,122155197,71019821,1676073300,5107310388,8658962398,12]⟩,⟨[fr322,fr1,fr30,fr314,fr5,fr6,fr7,fr11,fr12,fr323,fr324,fr38,fr14,fr41,fr42,fr43,fr310],[-5549822239,6154288536,8510878980,666055692,604365216,488620788,1200,2802141936,332986104,209884164,313317168,111738220,5107310388,12021481008,13697554308,1275645628,12]⟩,⟨[fr322,fr21,fr2,fr314,fr7,fr23,fr33,fr34,fr12,fr323,fr324,fr47,fr48,fr14,fr49,fr41,fr310],[-447354127,759061194,2841616818,111009282,200,2413694388,467023656,231372219,55497684,34980694,52219528,792202928,27934555,851218398,710766130,279345550,2]⟩,⟨[fr322,fr1,fr30,fr2,fr314,fr6,fr7,fr23,fr11,fr12,fr323,fr324,fr58,fr14,fr41,fr43,fr310],[-447354127,1584405856,200370094,606852418,111009282,81436798,200,1112977300,1584405856,55497684,34980694,52219528,27934555,851218398,838036650,218616231,2]⟩,⟨[fr322,fr30,fr21,fr46,fr2,fr314,fr7,fr23,fr33,fr12,fr323,fr324,fr47,fr66,fr14,fr49,fr310],[-447354127,606664431,152396763,419018325,2003580168,111009282,200,1296312188,606696431,55497684,34980694,52219528,792202928,27934555,851218398,710766130,2]⟩,⟨[fr322,fr1,fr30,fr314,fr5,fr6,fr7,fr11,fr12,fr323,fr324,fr38,fr67,fr14,fr41,fr43,fr310],[-21516823380,51285737800,70923991500,5550464100,39280262570,4071839900,10000,23351182800,2774884200,1749034700,2610976400,170176594,1141462859,42560919900,88764379810,8727942135,100]⟩,⟨[fr322,fr1,fr30,fr2,fr314,fr5,fr6,fr7,fr11,fr12,fr323,fr324,fr69,fr14,fr41,fr43,fr310],[-447354127,1025714756,1322157194,48161318,111009282,563096000,81436798,200,467023656,55497684,34980694,52219528,27934555,851218398,1955418850,214211331,2]⟩,⟨[fr29,fr1,fr30,fr2,fr314,fr7,fr23,fr33,fr12,fr326,fr323,fr327,fr37,fr39,fr14,fr40,fr310],[71019821,1380813861,1038019559,2806389512,222018564,400,2472607621,1238774219,110995368,104439056,69961388,885240786,40718399,274611816,1702436796,2270815684,4]⟩,⟨[fr1,fr30,fr2,fr314,fr7,fr23,fr33,fr12,fr326,fr323,fr327,fr37,fr38,fr39,fr14,fr40,fr310],[4142441583,4818534381,6572653190,666055692,1200,5429267875,2011846953,332986104,313317168,209884164,2939801642,122155197,71019821,1676073300,5107310388,8658962398,12]⟩,⟨[fr1,fr30,fr314,fr5,fr6,fr7,fr11,fr12,fr326,fr323,fr327,fr38,fr14,fr41,fr42,fr43,fr310],[6154288536,8510878980,666055692,604365216,488620788,1200,2802141936,332986104,313317168,209884164,5549822239,111738220,5107310388,12021481008,13697554308,1275645628,12]⟩,⟨[fr21,fr2,fr314,fr7,fr23,fr33,fr34,fr12,fr326,fr323,fr47,fr327,fr48,fr14,fr49,fr41,fr310],[759061194,2841616818,111009282,200,2413694388,467023656,231372219,55497684,52219528,34980694,792202928,447354127,27934555,851218398,710766130,279345550,2]⟩,⟨[fr1,fr30,fr2,fr314,fr6,fr7,fr23,fr11,fr12,fr326,fr323,fr327,fr58,fr14,fr41,fr43,fr310],[1584405856,200370094,606852418,111009282,81436798,200,1112977300,1584405856,55497684,52219528,34980694,447354127,27934555,851218398,838036650,218616231,2]⟩,⟨[fr30,fr21,fr46,fr2,fr314,fr7,fr23,fr33,fr12,fr326,fr323,fr47,fr327,fr66,fr14,fr49,fr310],[606664431,152396763,419018325,2003580168,111009282,200,1296312188,606696431,55497684,52219528,34980694,792202928,447354127,27934555,851218398,710766130,2]⟩,⟨[fr1,fr30,fr314,fr5,fr6,fr7,fr11,fr12,fr326,fr323,fr327,fr38,fr67,fr14,fr41,fr43,fr310],[51285737800,70923991500,5550464100,39280262570,4071839900,10000,23351182800,2774884200,2610976400,1749034700,21516823380,170176594,1141462859,42560919900,88764379810,8727942135,100]⟩,⟨[fr1,fr30,fr2,fr314,fr5,fr6,fr7,fr11,fr12,fr326,fr323,fr327,fr69,fr14,fr41,fr43,fr310],[1025714756,1322157194,48161318,111009282,563096000,81436798,200,467023656,55497684,52219528,34980694,447354127,27934555,851218398,1955418850,214211331,2]⟩,⟨[fr339,fr340,fr353,fr21,fr341,fr8,fr311,fr47,fr354,fr343,fr92,fr344,fr345,fr14,fr49,fr43,fr346],[313317168,209884164,111738220,20819456052,666055692,1200,2207874548,5423646888,149119247,13697554308,4309099348,332986104,1506957412,5107310388,7616743380,18006401656,12]⟩,⟨[fr339,fr340,fr353,fr21,fr341,fr8,fr311,fr342,fr47,fr92,fr344,fr345,fr14,fr49,fr43,fr355,fr346],[156658584,104942082,55869110,10409728026,333027846,600,14801491582,1637634665,2711823444,9003326828,166493052,753478706,2553655194,3808371690,9003200828,6848777154,6]⟩,⟨[fr356,fr339,fr340,fr21,fr341,fr8,fr311,fr342,fr47,fr343,fr92,fr344,fr345,fr14,fr49,fr43,fr346],[111738220,104439056,69961388,6939818684,222018564,400,16751769716,136523951,1584405856,2331087036,9444272216,110995368,6275460504,1702436796,1421532260,11775275252,4]⟩,⟨[fr339,fr95,fr89,fr78,fr341,fr96,fr6,fr8,fr13,fr311,fr364,fr47,fr92,fr344,fr14,fr43,fr346],[26109764,194257253,166089545,791836114,55504641,65204954,40534992,100,27934555,1438726683,17490347,183407,986460181,27748842,231351946,1541043232,1]⟩,⟨[fr313,fr95,fr21,fr78,fr341,fr6,fr8,fr13,fr311,fr365,fr364,fr47,fr92,fr344,fr14,fr43,fr346],[13124338,194257253,166089545,791836114,55504641,40534992,100,27934555,1438726683,26109764,17490347,183407,986460181,27748842,231351946,1374953687,1]⟩,⟨[fr313,fr105,fr95,fr21,fr78,fr341,fr6,fr8,fr13,fr365,fr364,fr368,fr47,fr92,fr14,fr43,fr346],[13124338,-27748842,194257253,166089545,791836114,55504641,40534992,100,27934555,26109764,17490347,1438726683,183407,986460181,231351946,1374953687,1]⟩]
private theorem frk16005:FQ.allOk 16 frc16005=true:=by decide +kernel
@[reducible] private noncomputable def frc16006:List FQ.C:=[⟨[fr313,fr360,fr95,fr21,fr78,fr341,fr6,fr8,fr13,fr365,fr364,fr108,fr47,fr92,fr14,fr43,fr346],[13124338,-1429477069,194257253,166089545,791836114,55504641,40534992,100,27934555,26109764,17490347,9249614,183407,986460181,231351946,1374953687,1]⟩,⟨[fr313,fr95,fr89,fr78,fr341,fr6,fr8,fr13,fr365,fr364,fr47,fr361,fr362,fr92,fr14,fr43,fr346],[13124338,194257253,166089545,791836114,55504641,40534992,100,27934555,26109764,17490347,183407,1410977841,27748842,986460181,231351946,1541043232,1]⟩,⟨[fr371,fr95,fr78,fr5,fr6,fr8,fr9,fr11,fr13,fr364,fr372,fr373,fr344,fr14,fr115,fr43,fr346],[452266502,194257253,957925659,820370636,40718399,100,55504641,165722731,27934555,17490347,65204954,26109764,27748842,231351946,534193679,922687185,1]⟩,⟨[fr357,fr398,fr3,fr5,fr6,fr8,fr12,fr13,fr399,fr396,fr391,fr14,fr181,fr83,fr53,fr400,fr346],[561942521,-335996154,792181928,416682214,40718399,100,27748842,27934555,55504641,17490347,26109764,425609199,1734954671,21000,582771759,582750759,1]⟩,⟨[fr357,fr401,fr95,fr6,fr8,fr23,fr12,fr13,fr125,fr399,fr396,fr391,fr27,fr14,fr182,fr43,fr346],[1123885042,2959380543,336017154,81436798,200,2029989406,55497684,55869110,1038957533,111009282,34980694,52219528,1371136623,515201244,1584405856,2749907374,2]⟩,⟨[fr357,fr398,fr402,fr95,fr6,fr8,fr12,fr13,fr399,fr396,fr391,fr14,fr181,fr182,fr43,fr53,fr346],[561942521,52497352,820370636,194257253,40718399,100,27748842,27934555,55504641,17490347,26109764,231351946,957925659,792202928,388493506,986460181,1]⟩,⟨[fr357,fr403,fr95,fr5,fr6,fr8,fr12,fr13,fr405,fr125,fr399,fr396,fr391,fr14,fr182,fr43,fr346],[561942521,957925659,168008577,794121960,40718399,100,27748842,27934555,986460181,26248676,55504641,17490347,26109764,257600622,792202928,388493506,1]⟩,⟨[fr424,fr357,fr402,fr422,fr425,fr21,fr341,fr6,fr8,fr12,fr13,fr379,fr323,fr14,fr182,fr43,fr346],[246754605,2247770084,11775359252,3168811712,2331087036,6939818684,222018564,162873596,400,110995368,111738220,69961388,104439056,1702436796,3168811712,5499814748,4]⟩,⟨[fr424,fr357,fr426,fr95,fr341,fr5,fr8,fr12,fr13,fr195,fr379,fr323,fr14,fr181,fr182,fr43,fr346],[13124338,561942521,986460181,194257253,55504641,820370636,100,27748842,27934555,40718399,17490347,26109764,231351946,957925659,792202928,1374953687,1]⟩,⟨[fr486,fr487,fr1,fr2,fr488,fr7,fr75,fr23,fr33,fr34,fr12,fr13,fr489,fr490,fr37,fr14,fr483],[-37371576801,1403856996,46701457888,241321406880,10891301956,17200,9916271156,282180601544,24061201584,530690281028,15685082824,3034228780,2707173532,3445110120,1702482832,92422914988,172]⟩,⟨[fr486,fr487,fr95,fr21,fr488,fr7,fr23,fr34,fr12,fr13,fr489,fr490,fr47,fr49,fr41,fr42,fr483],[-5113006706,1179364297,1074685058,47519131174,126643046,200,48400835034,3885772961,182384684,55078042,31478762,40059420,642021768,562836520,11171349221,12350713518,2]⟩,⟨[fr486,fr46,fr2,fr488,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr48,fr14,fr49,fr50,fr483],[-958664943,767935060,4613606656,253286092,400,1291579728,3770331412,10301814194,364769368,62957524,80118840,1284043536,55078042,2149370116,1125673040,2086650540,4]⟩,⟨[fr486,fr21,fr2,fr488,fr51,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr14,fr49,fr41,fr483],[-958664943,2086650540,6149476776,253286092,55078042,400,6449970508,364965392,14316196204,364769368,62957524,80118840,1284043536,2149370116,1125673040,550780420,4]⟩,⟨[fr486,fr21,fr2,fr488,fr52,fr64,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr14,fr49,fr41,fr483],[-23966623575,36439823560,67205997520,6332152300,590629053,786321997,10000,52389595740,243834962220,9119234200,1573938100,2002971000,32101088400,53734252900,28141826000,29495950440,100]⟩,⟨[fr486,fr21,fr46,fr2,fr488,fr54,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr14,fr49,fr483],[-958664943,2086650540,826170630,4497135516,253286092,55078042,400,4246848828,640355602,12663854944,364769368,62957524,80118840,1284043536,2149370116,1125673040,4]⟩,⟨[fr486,fr21,fr2,fr488,fr55,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr14,fr49,fr41,fr483],[-2875994829,6259951620,11839065288,759858276,27539021,1200,9435863964,4399578696,33585321472,1094308104,188872572,240356520,3852130608,6448110348,3377019120,1101560840,12]⟩,⟨[fr486,fr21,fr2,fr488,fr56,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr14,fr49,fr41,fr483],[-5751989658,12519903240,25881252256,1519716552,27539021,2400,23277971288,8799157392,69373764624,2188616208,377745144,480713040,7704261216,12896220696,6754038240,1101560840,24]⟩,⟨[fr486,fr487,fr1,fr2,fr488,fr6,fr7,fr33,fr11,fr34,fr12,fr489,fr490,fr58,fr14,fr50,fr483],[-42557095669,667251560,63966508388,82966055608,10891301956,6809931328,17200,185893577828,17505272680,392192739690,15685082824,2707173532,3445110120,2368355806,92422914988,70383422620,172]⟩,⟨[fr486,fr21,fr2,fr488,fr52,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr14,fr49,fr41,fr483],[-958664943,2086650540,3946355096,253286092,55078042,400,3145287988,1466526232,11011513684,364769368,62957524,80118840,1284043536,2149370116,1125673040,550780420,4]⟩,⟨[fr486,fr21,fr2,fr488,fr54,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr58,fr14,fr49,fr483],[-958664943,1535870120,3946355096,253286092,27539021,400,2594507568,2017306652,10873818579,364769368,62957524,80118840,1284043536,27539021,2149370116,1125673040,4]⟩,⟨[fr486,fr21,fr46,fr2,fr488,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr66,fr14,fr49,fr483],[-958664943,2086650540,826170630,4497135516,253286092,400,4246848828,640355602,10185343054,364769368,62957524,80118840,1284043536,55078042,2149370116,1125673040,4]⟩,⟨[fr486,fr487,fr2,fr488,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr67,fr14,fr49,fr50,fr181,fr483],[-46963339029,2870373240,14669283528,10891301956,17200,430516063976,262132580902,15685082824,2707173532,3445110120,55213872048,2368355806,92422914988,48403940720,186598091240,264526560936,172]⟩,⟨[fr486,fr21,fr2,fr488,fr64,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr14,fr49,fr41,fr181,fr483],[-958664943,985089700,1743233416,253286092,55078042,400,2568087072,8808392004,364769368,62957524,80118840,1284043536,2149370116,1125673040,1652341260,2362516212,4]⟩,⟨[fr486,fr21,fr2,fr488,fr54,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr67,fr14,fr49,fr483],[-10545314373,21300814680,47816149416,2786147012,440624336,4400,41758313328,16131788552,130214527454,4012463048,692532764,881307240,14124478896,165234126,23643071276,12382403440,44]⟩]
private theorem frk16006:FQ.allOk 16 frc16006=true:=by decide +kernel
@[reducible] private noncomputable def frc16007:List FQ.C:=[⟨[fr486,fr21,fr2,fr488,fr61,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr67,fr14,fr49,fr483],[-10545314373,21300814680,47816149416,2786147012,440624336,4400,41758313328,16131788552,130214527454,4012463048,692532764,881307240,14124478896,165234126,23643071276,12382403440,44]⟩,⟨[fr486,fr487,fr2,fr488,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr69,fr14,fr49,fr50,fr181,fr483],[-44760217349,1768812400,48817669568,10891301956,17200,387555191216,295179406102,15685082824,2707173532,3445110120,55213872048,2368355806,92422914988,48403940720,164016094020,196229788856,172]⟩,⟨[fr486,fr21,fr2,fr488,fr54,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr69,fr14,fr49,fr483],[-4793324715,10433252700,22485677580,1266430460,192773147,2000,21234244140,7332631160,59601506885,1823846840,314787620,400594200,6420217680,82617063,10746850580,5628365200,20]⟩,⟨[fr486,fr21,fr2,fr488,fr61,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr69,fr14,fr49,fr483],[-4793324715,10433252700,22485677580,1266430460,192773147,2000,21234244140,7332631160,59601506885,1823846840,314787620,400594200,6420217680,82617063,10746850580,5628365200,20]⟩,⟨[fr486,fr29,fr1,fr31,fr2,fr488,fr7,fr23,fr33,fr34,fr12,fr13,fr489,fr490,fr37,fr14,fr483],[-37371576801,1403856996,31827051154,9916271156,241321406880,10891301956,17200,262348059232,38935608318,515815874294,15685082824,1630371784,2707173532,3445110120,1702482832,92422914988,172]⟩,⟨[fr486,fr1,fr21,fr31,fr2,fr488,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr37,fr38,fr14,fr483],[-3117066889,779729358,6584638392,1652341260,19894862688,759858276,1200,29083945512,315166818,37859750690,1094308104,188872572,240356520,118777872,70563460,6448110348,12]⟩,⟨[fr486,fr1,fr21,fr78,fr488,fr6,fr7,fr11,fr34,fr12,fr489,fr490,fr38,fr14,fr41,fr42,fr483],[-6111151361,4399578696,9564634140,2138426700,759858276,475111488,1200,3233322876,21188811100,1094308104,188872572,240356520,110156084,6448110348,13491406548,15143747808,12]⟩,⟨[fr486,fr1,fr21,fr2,fr488,fr64,fr6,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr14,fr41,fr483],[-958664943,1181258106,985089700,1743233416,253286092,55078042,55585066,400,1386828966,9989650110,364769368,62957524,80118840,102785430,2149370116,1652341260,4]⟩,⟨[fr486,fr1,fr2,fr488,fr5,fr6,fr7,fr33,fr11,fr34,fr12,fr489,fr490,fr58,fr14,fr50,fr483],[-958664943,1673802956,1743233416,253286092,667251560,158370496,400,4198966636,779518840,9105243910,364769368,62957524,80118840,55078042,2149370116,1652341260,4]⟩,⟨[fr486,fr2,fr488,fr57,fr7,fr23,fr33,fr34,fr12,fr489,fr490,fr47,fr67,fr14,fr49,fr50,fr483],[-1917329886,7691343192,506572184,71759331,800,279354276,9076532944,22296928163,729538736,125915048,160237680,2568087072,38396753,4298740232,2251346080,3789333550,8]⟩,⟨[fr486,fr2,fr488,fr60,fr68,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr14,fr49,fr50,fr181,fr483],[-958664943,2410484976,253286092,16681289,38396753,400,4871892252,9475643564,364769368,62957524,80118840,1284043536,2149370116,1125673040,1318715480,2013102792,4]⟩,⟨[fr486,fr2,fr488,fr62,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr67,fr14,fr49,fr50,fr181,fr483],[-23966623575,57391751160,6332152300,143518662,10000,130678901240,223995112150,9119234200,1573938100,2002971000,32101088400,515839078,53734252900,28141826000,47007872720,56068316280,100]⟩,⟨[fr486,fr2,fr488,fr63,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr67,fr14,fr49,fr50,fr181,fr483],[-24925288518,62672609376,6585438392,71759331,10400,135217167712,234964177904,9484003568,1636895624,2083089840,33385131936,570917120,55883623016,29267499040,48543742840,52340672592,104]⟩,⟨[fr486,fr495,fr403,fr488,fr5,fr6,fr7,fr34,fr12,fr496,fr489,fr490,fr38,fr67,fr14,fr182,fr483],[-23583383355,99808598060,170851818600,6332152300,57962683080,3959262400,10000,142013568340,9119234200,236280351920,1573938100,2002971000,76648044,1261978984,53734252900,64202176800,100]⟩,⟨[fr486,fr2,fr488,fr57,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr69,fr14,fr49,fr50,fr181,fr483],[-2875994829,10769079728,759858276,88440620,1200,15150669536,31813530242,1094308104,188872572,240356520,3852130608,76793506,6448110348,3377019120,6259951620,732871176,12]⟩,⟨[fr486,fr2,fr488,fr60,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr69,fr14,fr49,fr50,fr181,fr483],[-2875994829,7231454928,759858276,88440620,1200,16919481936,26507093042,1094308104,188872572,240356520,3852130608,76793506,6448110348,3377019120,6259951620,6039308376,12]⟩,⟨[fr486,fr2,fr488,fr62,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr69,fr14,fr49,fr50,fr181,fr483],[-18214633917,44030402144,4812435748,88440620,7600,107156718928,167141250766,6930617992,1196192956,1522257960,24396827184,515839078,40838032204,21387787760,39646360260,41786577848,76]⟩,⟨[fr486,fr2,fr488,fr63,fr7,fr33,fr34,fr12,fr489,fr490,fr47,fr69,fr14,fr49,fr50,fr181,fr483],[-1917329886,4820969952,506572184,4422031,800,11279654624,17700875568,729538736,125915048,160237680,2568087072,57091712,4298740232,2251346080,4173301080,4026205584,8]⟩,⟨[fr486,fr495,fr403,fr488,fr5,fr6,fr7,fr34,fr12,fr496,fr489,fr490,fr69,fr14,fr182,fr400,fr483],[-958664943,3855462940,6834072744,253286092,2410484976,158370496,400,5688207538,364769368,9819124688,62957524,80118840,55078042,2149370116,2568087072,641672576,4]⟩,⟨[fr486,fr487,fr1,fr2,fr488,fr75,fr23,fr33,fr34,fr12,fr13,fr484,fr490,fr485,fr37,fr14,fr483],[-37371576801,1403856996,46701457888,241321406880,10891301956,9916271156,282180601544,24061201584,530690281028,15685082824,3034228780,17200,3445110120,2707173532,1702482832,92422914988,172]⟩,⟨[fr486,fr487,fr95,fr21,fr488,fr23,fr34,fr12,fr13,fr484,fr490,fr485,fr47,fr49,fr41,fr42,fr483],[-5113006706,1179364297,1074685058,47519131174,126643046,48400835034,3885772961,182384684,55078042,200,40059420,31478762,642021768,562836520,11171349221,12350713518,2]⟩,⟨[fr486,fr21,fr2,fr488,fr23,fr33,fr34,fr12,fr484,fr490,fr485,fr47,fr48,fr14,fr49,fr41,fr483],[-958664943,2086650540,6149476776,253286092,6449970508,364965392,11837684314,364769368,400,80118840,62957524,1284043536,55078042,2149370116,1125673040,550780420,4]⟩,⟨[fr486,fr1,fr21,fr2,fr488,fr6,fr33,fr34,fr12,fr484,fr490,fr485,fr47,fr58,fr14,fr41,fr483],[-958664943,1181258106,985089700,1743233416,253286092,55585066,1386828966,8612699060,364769368,400,80118840,62957524,102785430,55078042,2149370116,1652341260,4]⟩,⟨[fr486,fr21,fr46,fr2,fr488,fr23,fr33,fr34,fr12,fr484,fr490,fr485,fr47,fr66,fr14,fr49,fr483],[-958664943,2086650540,826170630,4497135516,253286092,4246848828,640355602,10185343054,364769368,400,80118840,62957524,1284043536,55078042,2149370116,1125673040,4]⟩]
private theorem frk16007:FQ.allOk 16 frc16007=true:=by decide +kernel
@[reducible] private noncomputable def frc16008:List FQ.C:=[⟨[fr486,fr487,fr1,fr21,fr2,fr488,fr6,fr11,fr34,fr12,fr484,fr490,fr485,fr67,fr14,fr41,fr483],[-33003539921,1642463344,42177386504,116595434168,5453023944,7851868852,4909485376,4744073776,225607307470,11307850408,12400,2483684040,1951683244,1707419302,66630473596,134951080816,124]⟩,⟨[fr486,fr487,fr1,fr21,fr2,fr488,fr6,fr11,fr34,fr12,fr484,fr490,fr485,fr69,fr14,fr41,fr483],[-30249637821,265512294,44931288604,75837683088,23077997384,7851868852,4909485376,10251877976,244609231960,11307850408,12400,2483684040,1951683244,1707419302,66630473596,119253838846,124]⟩,⟨[fr486,fr29,fr1,fr31,fr2,fr488,fr23,fr33,fr34,fr12,fr13,fr484,fr490,fr485,fr37,fr14,fr483],[-37371576801,1403856996,31827051154,9916271156,241321406880,10891301956,262348059232,38935608318,515815874294,15685082824,1630371784,17200,3445110120,2707173532,1702482832,92422914988,172]⟩,⟨[fr486,fr1,fr497,fr21,fr2,fr488,fr75,fr23,fr34,fr12,fr484,fr490,fr485,fr38,fr39,fr14,fr483],[-22510634641,33481396752,237555744,103090780296,122168628864,6838724484,3057405756,229870867440,307544969732,9848772936,10800,2163208680,1699853148,912219508,11813665584,58032993132,108]⟩,⟨[fr486,fr1,fr21,fr78,fr488,fr6,fr11,fr34,fr12,fr484,fr490,fr485,fr38,fr14,fr41,fr42,fr483],[-6111151361,4399578696,9564634140,2138426700,759858276,475111488,3233322876,21188811100,1094308104,1200,240356520,188872572,110156084,6448110348,13491406548,15143747808,12]⟩,⟨[fr486,fr1,fr21,fr2,fr488,fr6,fr11,fr34,fr12,fr484,fr490,fr485,fr38,fr67,fr14,fr41,fr483],[-314314771895,505951550040,677696892360,334077552120,87383701740,54637821120,125913060240,2794248386050,125845431960,138000,27640999800,21720345780,3284926688,14074534458,741532690020,1076688856320,1380]⟩,⟨[fr486,fr1,fr21,fr2,fr488,fr6,fr11,fr34,fr12,fr484,fr490,fr485,fr38,fr69,fr14,fr41,fr483],[-14232467315,21997893480,32184799080,13165252560,3799291380,2375557440,5474480880,120412505695,5471540520,6000,1201782600,944362860,29501366,781918581,32240551740,54291780180,60]⟩,⟨[fr498,fr487,fr21,fr2,fr488,fr7,fr23,fr34,fr12,fr13,fr499,fr500,fr47,fr39,fr14,fr49,fr483],[-2975971595,1284043536,53334903564,15685229616,253286092,400,77871290052,22382090480,364769368,110156084,62957524,80118840,1284043536,1284043536,2149370116,1125673040,4]⟩,⟨[fr498,fr21,fr2,fr488,fr7,fr75,fr23,fr33,fr34,fr12,fr499,fr500,fr47,fr38,fr14,fr49,fr483],[-2325214409,11216975400,15143747808,759858276,1200,1652341260,21002252784,1094896176,31932980212,1094308104,188872572,240356520,3852130608,110156084,6448110348,3377019120,12]⟩,⟨[fr498,fr29,fr1,fr21,fr2,fr488,fr7,fr75,fr23,fr33,fr34,fr12,fr499,fr500,fr37,fr14,fr483],[-944937683,70563460,1086080416,1630371784,6067113216,253286092,400,268526580,9102686304,407900336,12834537540,364769368,62957524,80118840,39592624,2149370116,4]⟩,⟨[fr29,fr1,fr21,fr2,fr488,fr7,fr75,fr23,fr33,fr34,fr12,fr501,fr499,fr502,fr37,fr14,fr483],[70563460,1086080416,1630371784,6067113216,253286092,400,268526580,9102686304,407900336,12834537540,364769368,80118840,62957524,944937683,39592624,2149370116,4]⟩,⟨[fr507,fr95,fr89,fr509,fr96,fr5,fr8,fr34,fr13,fr484,fr512,fr47,fr92,fr510,fr14,fr98,fr511],[80118840,948264752,3041013736,253286092,174108667,2351895148,400,2371823592,110156084,5285537956,62957524,158370496,3516351824,364769368,1201105364,2251346080,4]⟩,⟨[fr486,fr95,fr89,fr509,fr5,fr8,fr34,fr13,fr484,fr513,fr512,fr47,fr92,fr510,fr14,fr98,fr511],[66247853,948264752,3041013736,253286092,2351895148,400,2371823592,110156084,5285537956,80118840,62957524,158370496,3516351824,364769368,1201105364,2251346080,4]⟩,⟨[fr486,fr105,fr95,fr89,fr509,fr5,fr8,fr34,fr13,fr513,fr512,fr516,fr47,fr92,fr14,fr98,fr511],[66247853,-364769368,948264752,3041013736,253286092,2351895148,400,2371823592,110156084,80118840,62957524,5285537956,158370496,3516351824,1201105364,2251346080,4]⟩,⟨[fr486,fr517,fr95,fr89,fr509,fr5,fr8,fr34,fr13,fr513,fr512,fr108,fr47,fr92,fr14,fr98,fr511],[198743559,-15491844500,2844794256,9123041208,759858276,7055685444,1200,7115470776,330468252,240356520,188872572,364769368,475111488,10549055472,3603316092,6754038240,12]⟩,⟨[fr486,fr95,fr89,fr509,fr5,fr8,fr34,fr13,fr513,fr512,fr47,fr518,fr519,fr92,fr14,fr98,fr511],[66247853,948264752,3041013736,253286092,2351895148,400,2371823592,110156084,80118840,62957524,158370496,4920768588,364769368,3516351824,1201105364,2251346080,4]⟩,⟨[fr95,fr89,fr5,fr8,fr9,fr34,fr13,fr484,fr512,fr520,fr47,fr521,fr510,fr14,fr115,fr98,fr511],[948264752,3041013736,5868246972,400,253286092,2371823592,110156084,1769186132,62957524,174108667,158370496,80118840,364769368,1201105364,3516351824,2251346080,4]⟩,⟨[fr538,fr95,fr89,fr5,fr6,fr8,fr11,fr34,fr12,fr13,fr144,fr125,fr541,fr539,fr535,fr14,fr511],[1055967530,407884523,1520506868,1109699721,79185248,200,2232308288,1185911796,182384684,55078042,1758175912,66247853,126643046,31478762,40059420,666800535,2]⟩,⟨[fr554,fr538,fr95,fr89,fr509,fr5,fr6,fr8,fr34,fr12,fr13,fr526,fr499,fr557,fr14,fr182,fr511],[66247853,2111935060,948264752,3041013736,253286092,5868246972,158370496,400,5888175416,364769368,110156084,62957524,80118840,3516351824,1201105364,2568087072,4]⟩,⟨[fr554,fr538,fr562,fr95,fr78,fr509,fr5,fr8,fr34,fr12,fr13,fr272,fr195,fr526,fr499,fr14,fr511],[66247853,2111935060,3516351824,948264752,3041013736,253286092,2827233236,400,5412837328,364769368,110156084,472926664,158370496,62957524,80118840,1201105364,4]⟩,⟨[fr569,fr538,fr89,fr509,fr5,fr6,fr8,fr34,fr12,fr13,fr485,fr530,fr575,fr14,fr182,fr576,fr511],[-407884523,2111935060,6834072744,253286092,11557835484,158370496,400,3991645912,364769368,110156084,80118840,62957524,5412881328,2149370116,2568087072,2844794256,4]⟩,⟨[fr569,fr538,fr95,fr89,fr509,fr22,fr6,fr8,fr23,fr12,fr13,fr485,fr530,fr575,fr577,fr182,fr511],[-388360779,527983765,1856757157,3851988257,63321523,1319414628,39592624,100,9570498699,91192342,27539021,20029710,15739381,2498778925,4859072907,642021768,1]⟩,⟨[fr569,fr538,fr578,fr579,fr95,fr89,fr509,fr5,fr6,fr8,fr12,fr13,fr485,fr530,fr14,fr182,fr511],[945335809,2111935060,4702263620,2923395926,355308854,5412837328,253286092,9425982360,158370496,400,364769368,110156084,80118840,62957524,1794061262,2568087072,4]⟩]
private theorem frk16008:FQ.allOk 16 frc16008=true:=by decide +kernel
@[reducible] private noncomputable def frc17000:List FQ.C:=[⟨[fr86,fr87,fr88,fr21,fr89,fr90,fr78,fr91,fr5,fr6,fr8,fr13,fr16,fr92,fr93,fr14,fr83,fr94],[5,22948048,191479840,811918009,5481959945,5,624194465,214823292,5624427695,165859704,400,111412855,4040128568,3053099220,148610764,1794346964,2428904760,4]⟩,⟨[fr87,fr88,fr99,fr95,fr90,fr91,fr5,fr6,fr8,fr23,fr11,fr34,fr13,fr16,fr100,fr93,fr14,fr94],[5737012,47869960,579410121,395545432,579410121,53705823,412047605,41464926,100,432073743,974955553,1370489985,27853215,642302774,45966171,37152691,53041309,1]⟩,⟨[fr87,fr99,fr95,fr90,fr91,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr16,fr97,fr100,fr93,fr14,fr94],[17211036,1738230363,1186636296,763274810,161117469,1236142815,124394778,300,974955553,321265676,4111469955,83559645,1926908322,143609880,281508393,111458073,159123927,3]⟩,⟨[fr28,fr99,fr95,fr90,fr91,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr16,fr102,fr97,fr93,fr14,fr94],[333141501,1738230363,1186636296,763274810,161117469,1236142815,124394778,300,974955553,321265676,4111469955,83559645,1926908322,17211036,143609880,111458073,159123927,3]⟩,⟨[fr28,fr105,fr99,fr95,fr90,fr91,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr102,fr97,fr106,fr14,fr94],[333141501,-111458073,1738230363,1186636296,763274810,161117469,1236142815,124394778,300,974955553,321265676,4111469955,83559645,17211036,143609880,1926908322,159123927,3]⟩,⟨[fr28,fr107,fr99,fr95,fr90,fr91,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr102,fr97,fr108,fr14,fr94],[333141501,-1889755631,1738230363,1186636296,763274810,161117469,1236142815,124394778,300,974955553,321265676,4111469955,83559645,17211036,143609880,37152691,159123927,3]⟩,⟨[fr28,fr99,fr95,fr90,fr91,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr102,fr97,fr109,fr110,fr14,fr94],[333141501,1738230363,1186636296,763274810,161117469,1236142815,124394778,300,974955553,321265676,4111469955,83559645,17211036,143609880,1815450249,111458073,159123927,3]⟩,⟨[fr86,fr118,fr89,fr90,fr78,fr91,fr22,fr8,fr97,fr47,fr77,fr114,fr93,fr14,fr115,fr98,fr119,fr94],[27853215,135344482,1533687682,27853215,167977209,53705823,1873376486,100,47869960,41464926,159643015,5737012,37152691,2321963227,516517468,428808104,941464755,1]⟩,⟨[fr86,fr89,fr90,fr78,fr91,fr22,fr8,fr16,fr120,fr97,fr47,fr121,fr93,fr14,fr115,fr98,fr119,fr94],[27853215,1398343200,27853215,303321691,53705823,1738032004,100,135344482,5737012,47869960,41464926,142431979,37152691,2186618745,651861950,293463622,941464755,1]⟩,⟨[fr86,fr89,fr90,fr78,fr91,fr5,fr8,fr16,fr102,fr97,fr47,fr122,fr93,fr14,fr115,fr98,fr119,fr94],[27853215,1398343200,27853215,303321691,53705823,1738032004,100,135344482,5737012,47869960,41464926,142431979,37152691,448586741,651861950,293463622,941464755,1]⟩,⟨[fr95,fr89,fr5,fr8,fr9,fr34,fr12,fr13,fr16,fr123,fr124,fr47,fr125,fr128,fr14,fr129,fr98,fr94],[346902196,1839766412,1447126126,200,107411646,901213558,74305382,55706430,2755393822,95739920,11474024,82929852,57915254,965683535,550271286,965683535,1360689916,2]⟩,⟨[fr95,fr89,fr5,fr8,fr34,fr12,fr13,fr16,fr133,fr134,fr135,fr47,fr125,fr128,fr14,fr137,fr98,fr94],[346902196,1839766412,1447126126,200,901213558,74305382,55706430,2755393822,95739920,107411646,11474024,82929852,57915254,965683535,550271286,965683535,1360689916,2]⟩,⟨[fr141,fr95,fr89,fr5,fr8,fr34,fr12,fr13,fr133,fr134,fr47,fr125,fr139,fr128,fr14,fr142,fr98,fr94],[1107340318,346902196,1839766412,1447126126,200,901213558,74305382,55706430,95739920,107411646,82929852,57915254,11474024,965683535,550271286,965683535,1360689916,2]⟩,⟨[fr71,fr167,fr95,fr89,fr90,fr168,fr169,fr22,fr6,fr8,fr9,fr23,fr12,fr13,fr16,fr97,fr170,fr94],[2501861901,-5312039625,2258940385,12008429915,1526549620,9177894495,3785490005,7138399949,248789556,600,322234938,27335592459,222916146,167119290,7302058296,287219760,34422072,6]⟩,⟨[fr178,fr167,fr179,fr169,fr91,fr5,fr22,fr6,fr8,fr12,fr13,fr16,fr123,fr72,fr180,fr181,fr182,fr94],[260323979,-1214452350,8535059180,1214452350,214823292,1749091440,634557736,165859704,400,148610764,111412860,214224064,191479840,22948048,6696412290,2060263024,3053099240,4]⟩,⟨[fr178,fr167,fr194,fr95,fr91,fr22,fr8,fr23,fr12,fr13,fr195,fr16,fr196,fr123,fr72,fr191,fr98,fr94],[366673849,-2627699760,5481959940,2202300280,214823292,407953316,400,1891128696,148610764,111412860,165859704,3040718884,2627699760,191479840,22948048,1550296380,3053099240,4]⟩,⟨[fr178,fr141,fr167,fr192,fr203,fr91,fr5,fr8,fr34,fr12,fr13,fr123,fr72,fr204,fr14,fr181,fr98,fr94],[831634903,5258659792,414649260,9418951260,5276899960,429646584,13605740648,800,11378569140,297221528,139895868,382959680,45896096,82929852,3588693928,13836144848,5276899960,8]⟩,⟨[fr205,fr167,fr95,fr90,fr169,fr5,fr22,fr6,fr8,fr9,fr23,fr34,fr12,fr13,fr16,fr206,fr35,fr94],[333141501,-1738230363,211680743,763274810,974955553,420311189,815831626,124394778,300,161117469,321265676,5086425508,111458073,83559645,1815450249,143609880,17211036,3]⟩,⟨[fr207,fr167,fr95,fr89,fr90,fr91,fr22,fr6,fr8,fr23,fr11,fr12,fr13,fr16,fr17,fr133,fr208,fr94],[3612333571,-20284035330,9999884710,3572050770,20284035330,859293168,2822496854,663438816,1600,36183335244,48639709030,594443056,445651440,31709348116,91792192,765919360,18355788990,16]⟩,⟨[fr207,fr141,fr167,fr89,fr91,fr5,fr6,fr8,fr34,fr12,fr13,fr17,fr133,fr211,fr14,fr215,fr182,fr94],[-86725549,1768122509,607226175,1729518106,53705823,2932656575,41464926,100,1618699039,37152691,27853215,5737012,47869960,1977727160,448586741,607226175,763274810,1]⟩,⟨[fr207,fr167,fr95,fr89,fr91,fr5,fr6,fr8,fr34,fr12,fr13,fr216,fr16,fr17,fr133,fr14,fr182,fr94],[111047167,-579410121,395545432,147336378,53705823,559383983,41464926,100,1223153607,37152691,27853215,579410121,605150083,5737012,47869960,53041309,763274810,1]⟩,⟨[fr207,fr167,fr86,fr95,fr21,fr91,fr22,fr6,fr8,fr23,fr12,fr16,fr17,fr133,fr217,fr182,fr43,fr94],[1021942171,-3008463465,27853215,2328748300,125335995,53705823,1880161559,41464926,100,4674494409,37152691,5463256771,5737012,47869960,3036316680,763274810,4674290160,1]⟩,⟨[fr207,fr167,fr95,fr78,fr91,fr5,fr8,fr34,fr12,fr13,fr195,fr16,fr196,fr17,fr133,fr14,fr98,fr94],[111047167,-579410121,395545432,147336378,53705823,412047605,100,1370489985,37152691,27853215,41464926,605150083,579410121,5737012,47869960,53041309,615938432,1]⟩,⟨[fr222,fr141,fr167,fr223,fr86,fr224,fr90,fr8,fr9,fr12,fr225,fr120,fr204,fr226,fr227,fr14,fr181,fr94],[-103371381243,569502516989,648114482259,226113642142,1734542517,737300532982,67992684174,32100,17239569183,11926013811,15366257160,1841580852,7206339498,15515116746,703807167334,143996343861,487182627852,321]⟩]
private theorem frk17000:FQ.allOk 17 frc17000=true:=by decide +kernel
@[reducible] private noncomputable def frc17001:List FQ.C:=[⟨[fr222,fr141,fr167,fr223,fr86,fr224,fr21,fr8,fr9,fr12,fr225,fr120,fr204,fr227,fr14,fr181,fr182,fr94],[-450723662,3210913850,2878087734,913150484,34973967,5042043792,422209267,200,107411646,74305382,95739920,11474024,20732463,3792766736,897173482,3036826945,1319224990,2]⟩,⟨[fr222,fr141,fr167,fr86,fr243,fr89,fr8,fr9,fr23,fr12,fr225,fr120,fr204,fr14,fr244,fr182,fr245,fr94],[142631473691,534679657414,154944786430,66189849470,1950926477780,711363720340,40600,21804564138,9179369304,15083992546,19435203760,2329226872,17750987392,182126216846,54169189612,132379698940,72632431572,406]⟩,⟨[fr222,fr141,fr167,fr86,fr89,fr8,fr9,fr23,fr12,fr225,fr120,fr246,fr247,fr204,fr14,fr248,fr182,fr94],[-30357563857,114215070944,1109090256,279791736,110384772380,1600,859293168,82712482684,594443056,765919360,91792192,35778758420,25784541972,165859704,7177387856,107007098244,10553799920,16]⟩,⟨[fr222,fr141,fr167,fr86,fr243,fr89,fr8,fr9,fr23,fr12,fr225,fr120,fr246,fr204,fr14,fr182,fr245,fr94],[49308224207,228799532840,43529986068,30261209748,634279747548,502713801452,25600,13748690688,59957166316,9511088896,12254709760,1468675072,108338379224,2653755264,114838205696,168860798720,25784541972,256]⟩,⟨[fr222,fr141,fr167,fr249,fr89,fr8,fr9,fr23,fr12,fr225,fr120,fr246,fr247,fr204,fr14,fr248,fr182,fr94],[-36163242379,131562158576,829298520,279791736,124094567444,1600,859293168,96422277748,594443056,765919360,91792192,40815009668,30261209748,165859704,7177387856,132468146220,10553799920,16]⟩,⟨[fr222,fr141,fr167,fr86,fr268,fr89,fr8,fr9,fr23,fr12,fr225,fr120,fr247,fr204,fr14,fr248,fr98,fr94],[-23174621773,99765089576,1663635384,419687604,35778758420,76130262520,2400,1288939752,34621827976,891664584,1148879040,137688288,20787433748,248789556,10766081784,71063751316,15830699880,24]⟩,⟨[fr222,fr141,fr167,fr86,fr268,fr243,fr78,fr5,fr8,fr9,fr12,fr272,fr225,fr120,fr204,fr273,fr14,fr94],[234139201,1384612882,138636282,34973967,4128893308,2739451452,3459036212,2317242185,200,107411646,74305382,2139811222,95739920,11474024,20732463,2879616252,897173482,2]⟩,⟨[fr222,fr141,fr167,fr86,fr243,fr78,fr5,fr8,fr9,fr34,fr12,fr272,fr225,fr120,fr274,fr204,fr14,fr94],[234139201,1384612882,138636282,34973967,2739451452,3459036212,2317242185,200,107411646,4128893308,74305382,2139811222,95739920,11474024,1249277056,20732463,897173482,2]⟩,⟨[fr222,fr141,fr167,fr224,fr21,fr8,fr9,fr12,fr225,fr120,fr47,fr279,fr280,fr227,fr14,fr49,fr281,fr94],[-3163882736,22760364086,7504490930,39396744830,5695248244,1400,751881522,520137674,670179440,80318168,5342923670,5554765880,194972505,30296391550,6280214374,4762414706,3240809840,14]⟩,⟨[fr222,fr141,fr167,fr89,fr5,fr8,fr9,fr34,fr12,fr225,fr120,fr246,fr47,fr280,fr14,fr49,fr215,fr94],[-451983248,5764502218,2328580950,3459036212,4695478120,200,107411646,4351526678,74305382,95739920,11474024,5069582920,763274810,27853215,897173482,680344958,2050048800,2]⟩,⟨[fr222,fr141,fr167,fr89,fr284,fr8,fr9,fr12,fr225,fr120,fr246,fr47,fr285,fr14,fr49,fr181,fr286,fr94],[-38746016678,238820735908,102246593025,65555352010,68877560385,6200,3329761026,2303466842,2967937520,355694744,49462533325,23661519110,3336903264,27812377942,21090693698,41674770562,4946907198,62]⟩,⟨[fr222,fr141,fr167,fr288,fr89,fr284,fr5,fr8,fr9,fr12,fr216,fr225,fr120,fr246,fr47,fr14,fr49,fr94],[-346902196,3835091958,810205661,111412860,6918072424,1618699039,11730626300,400,214823292,148610764,808493378,191479840,22948048,3054811523,1526549620,1794346964,1360689916,4]⟩,⟨[fr222,fr141,fr167,fr89,fr284,fr5,fr8,fr9,fr12,fr225,fr120,fr246,fr47,fr279,fr289,fr14,fr49,fr94],[-903966496,7428906836,2607113100,7043786963,2175763339,9768099857,400,214823292,148610764,191479840,22948048,3989019440,1526549620,988414061,55706430,1794346964,1360689916,4]⟩,⟨[fr222,fr167,fr243,fr5,fr8,fr9,fr12,fr292,fr16,fr225,fr120,fr47,fr217,fr293,fr14,fr49,fr181,fr94],[1635814836,-2072859510,11967058320,11130256304,600,322234938,222916146,802009330,823698066,287219760,34422072,2289824430,1237263060,83559645,2691520446,2041034874,14087573926,6]⟩,⟨[fr222,fr141,fr167,fr223,fr89,fr8,fr9,fr23,fr34,fr12,fr225,fr120,fr47,fr297,fr298,fr14,fr49,fr94],[-1095773097,5805427607,8289485205,3108638320,7471252098,300,161117469,2282697780,4545469957,111458073,143609880,17211036,1144912215,1454227980,83559645,1345760223,1020517437,3]⟩,⟨[fr141,fr167,fr223,fr86,fr89,fr90,fr91,fr8,fr101,fr12,fr97,fr299,fr122,fr204,fr227,fr14,fr281,fr94],[75683713350,221007833621,114837135151,2937813228,170614597948,36938299720,9022578264,16800,98210719800,6241652088,8042153280,963818016,37860787608,1741526892,186110302371,75362572488,20751536035,168]⟩,⟨[fr141,fr167,fr223,fr86,fr89,fr91,fr5,fr8,fr34,fr12,fr97,fr299,fr246,fr122,fr204,fr14,fr182,fr94],[3210913850,2878087734,913150484,34973967,3459036212,107411646,3036826945,200,1583007580,74305382,95739920,11474024,1249277056,450723662,20732463,897173482,1319224990,2]⟩,⟨[fr141,fr167,fr86,fr89,fr91,fr8,fr23,fr12,fr97,fr299,fr246,fr247,fr122,fr204,fr14,fr300,fr98,fr94],[114215070944,1109090256,279791736,110384772380,859293168,1600,82712482684,594443056,765919360,91792192,35778758420,25784541972,30357563857,165859704,7177387856,107007098244,10553799920,16]⟩,⟨[fr301,fr141,fr167,fr86,fr302,fr78,fr91,fr5,fr8,fr34,fr12,fr272,fr196,fr97,fr299,fr204,fr14,fr94],[390298833,135335826,-486002246,34973967,3364089980,3459036212,107411646,2317242185,200,2879616252,74305382,2139811222,624638528,95739920,11474024,20732463,897173482,2]⟩,⟨[fr141,fr167,fr89,fr91,fr8,fr101,fr23,fr12,fr97,fr299,fr47,fr122,fr280,fr227,fr14,fr49,fr281,fr94],[2481999638,133659501,2050618583,214823292,400,423404799,13226555755,148610764,191479840,22948048,1526549620,903966496,55706430,3431341357,1794346964,1360689916,4523502399,4]⟩,⟨[fr141,fr167,fr89,fr91,fr284,fr5,fr8,fr34,fr12,fr97,fr299,fr246,fr47,fr122,fr280,fr14,fr49,fr94],[3714453418,1303556550,3459036212,107411646,1025024400,4695478120,200,251429078,74305382,95739920,11474024,1994509720,763274810,451983248,27853215,897173482,680344958,2]⟩,⟨[fr141,fr223,fr89,fr91,fr5,fr8,fr12,fr292,fr97,fr299,fr47,fr247,fr122,fr293,fr14,fr49,fr281,fr94],[14308681628,557064300,7045356499,644469876,7643224801,1200,445832292,2739754827,574439520,68844144,4579648860,2473224230,2711899488,167119290,5383040892,4082069748,4947750350,12]⟩,⟨[fr141,fr167,fr223,fr89,fr91,fr8,fr23,fr34,fr12,fr97,fr299,fr47,fr122,fr297,fr298,fr14,fr49,fr94],[5805427607,8289485205,3108638320,7471252098,161117469,300,2282697780,4545469957,111458073,143609880,17211036,1144912215,1095773097,1454227980,83559645,1345760223,1020517437,3]⟩,⟨[fr141,fr167,fr223,fr86,fr89,fr90,fr91,fr5,fr8,fr34,fr12,fr102,fr97,fr303,fr204,fr14,fr281,fr94],[7134187438,7524882014,2809399386,104921901,4620358894,1319224990,322234938,2034506103,600,6827889248,222916146,34422072,287219760,1352170986,62197389,2691520446,1109381188,6]⟩]
private theorem frk17001:FQ.allOk 17 frc17001=true:=by decide +kernel
@[reducible] private noncomputable def frc17002:List FQ.C:=[⟨[fr141,fr167,fr89,fr91,fr284,fr8,fr23,fr34,fr12,fr102,fr97,fr47,fr303,fr280,fr14,fr49,fr281,fr94],[7154340814,1916159930,279693716,322234938,1080563480,600,5858662840,6862682714,222916146,34422072,287219760,2289824430,1355949744,83559645,2691520446,2041034874,3989019440,6]⟩,⟨[fr141,fr223,fr89,fr91,fr5,fr8,fr12,fr292,fr102,fr97,fr47,fr247,fr303,fr293,fr14,fr49,fr281,fr94],[14308681628,557064300,7045356499,644469876,7643224801,1200,445832292,2739754827,68844144,574439520,4579648860,2473224230,2711899488,167119290,5383040892,4082069748,4947750350,12]⟩,⟨[fr141,fr167,fr223,fr89,fr91,fr8,fr23,fr34,fr12,fr102,fr97,fr47,fr303,fr297,fr298,fr14,fr49,fr94],[5805427607,8289485205,3108638320,7471252098,161117469,300,2282697780,4545469957,111458073,17211036,143609880,1144912215,1095773097,1454227980,83559645,1345760223,1020517437,3]⟩,⟨[fr304,fr167,fr105,fr95,fr90,fr169,fr91,fr5,fr22,fr6,fr8,fr23,fr34,fr13,fr206,fr35,fr305,fr94],[-1926908322,-1738230363,-111458073,211680743,763274810,974955553,161117469,420311189,815831626,124394778,300,321265676,5086425508,83559645,143609880,17211036,333141501,3]⟩,⟨[fr306,fr304,fr167,fr105,fr95,fr90,fr169,fr5,fr22,fr6,fr8,fr9,fr23,fr34,fr13,fr206,fr35,fr94],[333141501,-1926908322,-1738230363,-111458073,211680743,763274810,974955553,420311189,815831626,124394778,300,161117469,321265676,5086425508,83559645,143609880,17211036,3]⟩,⟨[fr304,fr167,fr105,fr223,fr86,fr89,fr90,fr91,fr5,fr8,fr34,fr206,fr35,fr307,fr204,fr14,fr281,fr94],[6911271292,7524882014,-222916146,2809399386,104921901,4620358894,1319224990,322234938,2034506103,600,6827889248,287219760,34422072,1352170986,62197389,2691520446,1109381188,6]⟩,⟨[fr304,fr167,fr105,fr89,fr91,fr284,fr8,fr23,fr34,fr206,fr35,fr307,fr47,fr280,fr14,fr49,fr281,fr94],[6931424668,1916159930,-222916146,279693716,322234938,1080563480,600,5858662840,6862682714,287219760,34422072,1355949744,2289824430,83559645,2691520446,2041034874,3989019440,6]⟩,⟨[fr304,fr105,fr223,fr89,fr91,fr5,fr8,fr292,fr206,fr35,fr307,fr47,fr247,fr293,fr14,fr49,fr281,fr94],[13862849336,-445832292,557064300,7045356499,644469876,7643224801,1200,2739754827,574439520,68844144,2711899488,4579648860,2473224230,167119290,5383040892,4082069748,4947750350,12]⟩,⟨[fr304,fr167,fr105,fr223,fr89,fr91,fr8,fr23,fr34,fr206,fr35,fr307,fr47,fr297,fr298,fr14,fr49,fr94],[5693969534,8289485205,-111458073,3108638320,7471252098,161117469,300,2282697780,4545469957,143609880,17211036,1095773097,1144912215,1454227980,83559645,1345760223,1020517437,3]⟩,⟨[fr107,fr167,fr95,fr90,fr169,fr91,fr5,fr22,fr6,fr8,fr23,fr34,fr13,fr206,fr35,fr108,fr308,fr94],[-1889755631,-1738230363,211680743,763274810,974955553,161117469,420311189,815831626,124394778,300,321265676,5086425508,83559645,143609880,17211036,37152691,333141501,3]⟩,⟨[fr107,fr167,fr223,fr95,fr90,fr169,fr5,fr6,fr8,fr9,fr34,fr13,fr206,fr35,fr108,fr14,fr281,fr94],[-226001918,-650695880,524505087,343045067,1526549620,697661521,2391969211,248789556,600,322234938,9445106518,167119290,287219760,34422072,74305382,953152337,1171933166,6]⟩,⟨[fr107,fr167,fr223,fr86,fr89,fr90,fr91,fr6,fr8,fr101,fr34,fr206,fr35,fr309,fr108,fr14,fr281,fr94],[15161374935,16486442395,7229611380,584917515,17839686716,5342923670,1127822283,870763446,2100,444385590,18755131864,1005269160,120477252,2991071559,260068837,9420321561,3284317460,21]⟩,⟨[fr167,fr223,fr95,fr90,fr169,fr91,fr5,fr6,fr8,fr34,fr13,fr206,fr35,fr109,fr110,fr14,fr281,fr94],[-650695880,524505087,343045067,1526549620,697661521,322234938,2391969211,248789556,600,9445106518,167119290,287219760,34422072,77391154,222916146,953152337,1171933166,6]⟩,⟨[fr86,fr339,fr340,fr21,fr90,fr341,fr8,fr311,fr342,fr47,fr343,fr92,fr344,fr345,fr14,fr49,fr43,fr346],[111738220,104439056,69961388,6828080464,111738220,222018564,400,6918806356,24785731,1416798526,3671945676,4527790536,110995368,1805931704,1702436796,1253924930,7194008232,4]⟩,⟨[fr357,fr86,fr339,fr340,fr353,fr21,fr90,fr78,fr341,fr8,fr11,fr12,fr358,fr343,fr14,fr49,fr43,fr346],[4495540168,149119247,208878112,139922776,24785731,6732152722,149119247,6998365399,444037128,800,810670944,221990736,4254002576,7938748896,3404873592,269110352,6596507673,8]⟩,⟨[fr359,fr105,fr86,fr339,fr340,fr353,fr21,fr90,fr78,fr341,fr8,fr47,fr343,fr92,fr14,fr49,fr43,fr346],[-4234455720,-221990736,149119247,208878112,139922776,24785731,10986155298,149119247,2744362823,444037128,800,1721665816,7938748896,4254002576,3404873592,1990776168,10850510249,8]⟩,⟨[fr360,fr86,fr339,fr340,fr353,fr21,fr90,fr78,fr341,fr8,fr108,fr47,fr343,fr92,fr14,fr49,fr43,fr346],[-4160458808,149119247,208878112,139922776,24785731,10986155298,149119247,2744362823,444037128,800,73996912,1721665816,7938748896,4254002576,3404873592,1990776168,10850510249,8]⟩,⟨[fr86,fr339,fr340,fr353,fr21,fr90,fr78,fr341,fr8,fr47,fr361,fr362,fr343,fr92,fr14,fr49,fr43,fr346],[149119247,208878112,139922776,24785731,10986155298,149119247,2744362823,444037128,800,1721665816,4012464984,221990736,7938748896,4254002576,3404873592,1990776168,10850510249,8]⟩,⟨[fr86,fr339,fr340,fr363,fr21,fr341,fr8,fr101,fr13,fr311,fr343,fr92,fr344,fr14,fr181,fr83,fr43,fr346],[821531569,939951504,629652492,81436798,41276426731,1998167076,3600,1228715559,102675613,27977913900,8019432604,23604443172,998958312,15321931164,21181941425,27704937428,48269617173,36]⟩,⟨[fr339,fr340,fr99,fr95,fr90,fr341,fr5,fr6,fr8,fr101,fr23,fr13,fr311,fr100,fr344,fr14,fr43,fr346],[783292920,524710410,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,19486756146,478521513,832465260,1021797294,41248610610,30]⟩,⟨[fr339,fr99,fr95,fr90,fr341,fr5,fr6,fr8,fr101,fr23,fr13,fr311,fr364,fr100,fr344,fr14,fr43,fr346],[783292920,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,19486756146,524710410,1003231923,832465260,1021797294,41248610610,30]⟩,⟨[fr313,fr99,fr95,fr90,fr341,fr5,fr6,fr8,fr101,fr23,fr13,fr311,fr365,fr364,fr344,fr14,fr43,fr346],[3353110683,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,19486756146,783292920,524710410,832465260,1021797294,41248610610,30]⟩,⟨[fr313,fr105,fr99,fr95,fr90,fr341,fr5,fr6,fr8,fr101,fr23,fr13,fr365,fr364,fr368,fr14,fr43,fr346],[3353110683,-832465260,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,783292920,524710410,19486756146,1021797294,41248610610,30]⟩,⟨[fr313,fr360,fr99,fr95,fr90,fr341,fr5,fr6,fr8,fr101,fr23,fr13,fr365,fr364,fr108,fr14,fr43,fr346],[3353110683,-19209267726,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,783292920,524710410,277488420,1021797294,41248610610,30]⟩]
private theorem frk17002:FQ.allOk 17 frc17002=true:=by decide +kernel
@[reducible] private noncomputable def frc17003:List FQ.C:=[⟨[fr313,fr99,fr95,fr90,fr341,fr5,fr6,fr8,fr101,fr23,fr13,fr365,fr364,fr361,fr362,fr14,fr43,fr346],[3353110683,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,783292920,524710410,18654290886,832465260,1021797294,41248610610,30]⟩,⟨[fr86,fr371,fr89,fr90,fr78,fr341,fr22,fr6,fr8,fr364,fr327,fr373,fr344,fr14,fr115,fr43,fr119,fr346],[55869110,292542058,1997241706,55869110,1416798526,111009282,2683069580,81436798,200,34980694,436405381,52219528,55497684,3534287978,1068387358,4398737912,1835972838,2]⟩,⟨[fr86,fr371,fr21,fr90,fr78,fr341,fr5,fr6,fr8,fr376,fr364,fr377,fr344,fr14,fr115,fr43,fr119,fr346],[55869110,292542058,1997241706,55869110,1416798526,111009282,2683069580,81436798,200,52219528,34980694,279746797,55497684,851218398,1068387358,2401496206,1835972838,2]⟩,⟨[fr86,fr371,fr21,fr90,fr78,fr341,fr22,fr6,fr8,fr365,fr364,fr378,fr344,fr14,fr115,fr43,fr119,fr346],[55869110,292542058,1997241706,55869110,1416798526,111009282,2683069580,81436798,200,52219528,34980694,279746797,55497684,3534287978,1068387358,2401496206,1835972838,2]⟩,⟨[fr95,fr89,fr78,fr5,fr8,fr9,fr12,fr13,fr311,fr379,fr380,fr47,fr125,fr128,fr14,fr382,fr43,fr346],[336017154,494319058,1421532260,109642616,200,111009282,55497684,55869110,2821955682,34980694,52219528,81436798,52497352,986460181,515201244,986460181,3244226432,2]⟩,⟨[fr95,fr89,fr78,fr5,fr8,fr12,fr13,fr311,fr385,fr386,fr387,fr47,fr125,fr128,fr14,fr389,fr43,fr346],[336017154,494319058,1421532260,109642616,200,55497684,55869110,2821955682,34980694,111009282,52219528,81436798,52497352,986460181,515201244,986460181,3244226432,2]⟩,⟨[fr357,fr95,fr89,fr78,fr5,fr8,fr12,fr13,fr385,fr386,fr47,fr125,fr391,fr128,fr14,fr393,fr43,fr346],[1123885042,336017154,494319058,1421532260,109642616,200,55497684,55869110,34980694,111009282,81436798,52497352,52219528,986460181,515201244,986460181,3244226432,2]⟩,⟨[fr357,fr398,fr21,fr3,fr8,fr12,fr13,fr272,fr196,fr399,fr396,fr391,fr204,fr14,fr181,fr83,fr43,fr346],[2247770084,1801386400,338610988,2354443732,400,110995368,71019821,4367006986,203591995,222018564,69961388,104439056,40718399,1702436796,6601207696,4774190976,2941779021,4]⟩,⟨[fr357,fr403,fr95,fr21,fr6,fr8,fr12,fr13,fr125,fr399,fr396,fr391,fr128,fr14,fr393,fr182,fr43,fr346],[1123885042,1531174876,336017154,384676442,81436798,200,55497684,55869110,52497352,111009282,34980694,52219528,986460181,515201244,986460181,1584405856,2749907374,2]⟩,⟨[fr322,fr167,fr95,fr90,fr168,fr169,fr22,fr8,fr9,fr23,fr12,fr13,fr311,fr364,fr418,fr47,fr43,fr346],[760529915,-3641164430,309479122,1421532260,449538892,2219632170,2195088268,600,333027846,1128249402,166493052,167607330,3910673734,104942082,156658584,244310394,6030089952,6]⟩,⟨[fr424,fr357,fr167,fr426,fr341,fr5,fr6,fr8,fr12,fr13,fr379,fr323,fr14,fr215,fr181,fr182,fr43,fr346],[-168008577,3454972078,1165543518,3915492892,111009282,2417770284,81436798,200,55497684,55869110,34980694,52219528,851218398,1165543518,3469909342,1584405856,2749907374,2]⟩,⟨[fr424,fr167,fr95,fr341,fr5,fr6,fr8,fr12,fr13,fr311,fr216,fr379,fr323,fr14,fr181,fr182,fr43,fr346],[1117703561,-5918761086,3915492892,555046410,4257865636,407183990,1000,277488420,279345550,6218096962,5918761086,174903470,261097640,340599098,1687575142,7922029280,13749536870,10]⟩,⟨[fr424,fr357,fr436,fr403,fr167,fr437,fr341,fr5,fr6,fr8,fr12,fr13,fr379,fr323,fr14,fr182,fr43,fr346],[-168008577,3454972078,1165543518,3469909342,1165543518,3915492892,111009282,2417770284,81436798,200,55497684,55869110,34980694,52219528,851218398,1584405856,2749907374,2]⟩,⟨[fr424,fr167,fr95,fr78,fr341,fr5,fr8,fr12,fr13,fr311,fr195,fr196,fr379,fr323,fr14,fr98,fr43,fr346],[1117703561,-5918761086,3915492892,1687575142,555046410,4257865636,1000,277488420,279345550,6218096962,407183990,5918761086,174903470,261097640,340599098,6234454138,13749536870,10]⟩,⟨[fr438,fr167,fr95,fr90,fr169,fr5,fr22,fr8,fr9,fr23,fr12,fr13,fr311,fr439,fr315,fr47,fr43,fr346],[3353110683,-17756283258,1097856718,7107661300,10648621958,3146772244,9626824664,3000,1665139230,2044935874,832465260,838036650,18654290886,524710410,783292920,1221551970,30599988652,30]⟩,⟨[fr440,fr167,fr90,fr169,fr341,fr22,fr6,fr8,fr101,fr12,fr13,fr311,fr312,fr385,fr441,fr182,fr43,fr346],[962460033,-5144791974,803682640,3268988682,444037128,3133103772,325747192,800,1072120652,221990736,223476440,5794043780,208878112,139922776,682971842,3926575504,8413612656,8]⟩,⟨[fr440,fr357,fr167,fr95,fr78,fr169,fr341,fr5,fr6,fr8,fr12,fr13,fr312,fr385,fr442,fr182,fr43,fr346],[168173325,859658408,-694055838,314325120,2906294852,694055838,222018564,2818778652,162873596,400,110995368,111738220,104439056,69961388,2789080994,262516860,2016677916,4]⟩,⟨[fr440,fr167,fr95,fr78,fr341,fr5,fr8,fr12,fr13,fr311,fr195,fr196,fr312,fr385,fr14,fr98,fr43,fr346],[1117703561,-5918761086,3915492892,1687575142,555046410,4257865636,1000,277488420,279345550,6218096962,407183990,5918761086,261097640,174903470,340599098,6234454138,13749536870,10]⟩,⟨[fr443,fr357,fr167,fr223,fr86,fr90,fr8,fr9,fr101,fr12,fr444,fr376,fr204,fr445,fr14,fr181,fr43,fr346],[-25555002459,134288658282,159472204938,57121817058,348285618,17259512932,7800,4329361998,4135067282,2164409676,1364247066,2036561592,1830609672,4146403566,33197517522,118066951406,40623236550,78]⟩,⟨[fr443,fr357,fr167,fr223,fr86,fr21,fr90,fr8,fr9,fr23,fr12,fr444,fr376,fr446,fr14,fr43,fr281,fr346],[-839240391,4321741970,3932980126,1728968352,167607330,4704359822,1421532260,600,333027846,2015917608,166493052,104942082,156658584,244310394,2553655194,6353146440,1574938388,6]⟩,⟨[fr443,fr357,fr167,fr21,fr284,fr8,fr9,fr23,fr12,fr444,fr376,fr47,fr279,fr280,fr14,fr49,fr447,fr346],[-13507091421,71883614130,34255979502,67027989002,11418701834,600,333027846,66452472954,166493052,104942082,156658584,2376608784,9834211978,1300306569,2553655194,2132298390,2433005808,6]⟩,⟨[fr443,fr357,fr167,fr448,fr90,fr6,fr8,fr9,fr11,fr12,fr444,fr376,fr279,fr280,fr14,fr43,fr281,fr346],[-42152545717,213453677550,-17462458366,11342543270,240579033846,17997532358,44200,24533051322,371583407362,12264988164,7730733374,11540515688,218093925280,502265020,188119265958,171541679094,77044251364,442]⟩,⟨[fr443,fr357,fr167,fr223,fr8,fr9,fr101,fr12,fr292,fr444,fr376,fr47,fr293,fr14,fr49,fr181,fr43,fr346],[-1342062381,7003459250,8524850454,3354474196,600,333027846,700535484,166493052,1488859533,104942082,156658584,2376608784,83803665,2553655194,2132298390,13574660859,12713973125,6]⟩,⟨[fr443,fr357,fr167,fr223,fr89,fr8,fr9,fr23,fr12,fr444,fr376,fr47,fr297,fr298,fr14,fr49,fr43,fr346],[-726699677,3824329350,5543404874,2096591360,5045255106,200,111009282,1575345764,55497684,34980694,52219528,792202928,1025714756,55869110,851218398,710766130,2438091964,2]⟩]
private theorem frk17003:FQ.allOk 17 frc17003=true:=by decide +kernel
@[reducible] private noncomputable def frc17004:List FQ.C:=[⟨[fr443,fr357,fr167,fr223,fr21,fr89,fr8,fr9,fr23,fr12,fr444,fr376,fr47,fr297,fr298,fr14,fr49,fr346],[-726699677,3824329350,5543404874,2096591360,2438091964,2607163142,200,111009282,1575345764,55497684,34980694,52219528,792202928,1025714756,55869110,851218398,710766130,2]⟩,⟨[fr357,fr167,fr223,fr86,fr21,fr90,fr78,fr341,fr8,fr12,fr364,fr449,fr378,fr204,fr14,fr43,fr281,fr346],[41566317036,41188704934,15260255897,639178389,13934238788,7063569101,3663942195,1998167076,3600,998958312,629652492,939951504,7967167074,366465591,15321931164,31766570491,9449154518,36]⟩,⟨[fr357,fr167,fr21,fr341,fr8,fr23,fr12,fr364,fr449,fr47,fr378,fr279,fr280,fr14,fr49,fr43,fr281,fr346],[7003459250,1815902062,2277183582,333027846,600,9065359688,166493052,104942082,156658584,2376608784,1342062381,977865412,83803665,2553655194,2132298390,6293991298,4055009680,6]⟩,⟨[fr357,fr167,fr223,fr89,fr341,fr8,fr12,fr364,fr449,fr47,fr247,fr378,fr293,fr14,fr49,fr43,fr281,fr346],[7003459250,817278678,551771776,2277183582,333027846,600,166493052,104942082,156658584,2376608784,1051083468,1342062381,83803665,2553655194,2132298390,11225113592,2452154436,6]⟩,⟨[fr357,fr167,fr223,fr21,fr89,fr341,fr8,fr23,fr12,fr364,fr449,fr47,fr378,fr297,fr298,fr14,fr49,fr346],[3824329350,5543404874,2096591360,2438091964,2607163142,111009282,200,1575345764,55497684,34980694,52219528,792202928,726699677,1025714756,55869110,851218398,710766130,2]⟩,⟨[fr357,fr167,fr223,fr89,fr341,fr8,fr23,fr12,fr364,fr449,fr47,fr378,fr297,fr298,fr14,fr49,fr43,fr346],[3824329350,5543404874,2096591360,5045255106,111009282,200,1575345764,55497684,34980694,52219528,792202928,726699677,1025714756,55869110,851218398,710766130,2438091964,2]⟩,⟨[fr357,fr167,fr223,fr86,fr21,fr90,fr78,fr341,fr8,fr12,fr365,fr364,fr450,fr204,fr14,fr43,fr281,fr346],[41566317036,41188704934,15260255897,639178389,13934238788,7063569101,3663942195,1998167076,3600,998958312,939951504,629652492,7967167074,366465591,15321931164,31766570491,9449154518,36]⟩,⟨[fr357,fr167,fr21,fr341,fr8,fr23,fr12,fr365,fr364,fr47,fr450,fr279,fr280,fr14,fr49,fr43,fr281,fr346],[7003459250,1815902062,2277183582,333027846,600,9065359688,166493052,156658584,104942082,2376608784,1342062381,977865412,83803665,2553655194,2132298390,6293991298,4055009680,6]⟩,⟨[fr357,fr167,fr223,fr89,fr341,fr8,fr12,fr365,fr364,fr47,fr247,fr450,fr293,fr14,fr49,fr43,fr281,fr346],[7003459250,817278678,551771776,2277183582,333027846,600,166493052,156658584,104942082,2376608784,1051083468,1342062381,83803665,2553655194,2132298390,11225113592,2452154436,6]⟩,⟨[fr357,fr167,fr223,fr89,fr341,fr8,fr23,fr12,fr365,fr364,fr47,fr450,fr297,fr298,fr14,fr49,fr43,fr346],[3824329350,5543404874,2096591360,5045255106,111009282,200,1575345764,55497684,52219528,34980694,792202928,726699677,1025714756,55869110,851218398,710766130,2438091964,2]⟩,⟨[fr359,fr167,fr105,fr95,fr90,fr169,fr341,fr5,fr22,fr8,fr23,fr13,fr439,fr315,fr47,fr451,fr43,fr346],[-19486756146,-17756283258,-832465260,1097856718,7107661300,10648621958,1665139230,3146772244,9626824664,3000,2044935874,838036650,524710410,783292920,1221551970,3353110683,30599988652,30]⟩,⟨[fr452,fr359,fr167,fr105,fr95,fr90,fr169,fr5,fr22,fr8,fr9,fr23,fr13,fr439,fr315,fr47,fr43,fr346],[3353110683,-19486756146,-17756283258,-832465260,1097856718,7107661300,10648621958,3146772244,9626824664,3000,1665139230,2044935874,838036650,524710410,783292920,1221551970,30599988652,30]⟩,⟨[fr359,fr167,fr105,fr223,fr86,fr341,fr8,fr439,fr315,fr455,fr456,fr204,fr457,fr232,fr181,fr182,fr458,fr346],[1853337590272,1892765939232,-22532059704,591489888885,16955269827,45069768492,81200,14202161764,21201128368,304804027416,406676232382,20268200550,48009462212,345594669588,1408783192852,536605696460,14540611717,812]⟩,⟨[fr359,fr167,fr105,fr223,fr459,fr341,fr8,fr439,fr315,fr455,fr456,fr204,fr457,fr14,fr181,fr182,fr43,fr346],[13357924510,13553070354,-166493052,4238344568,2583428988,333027846,600,104942082,156658584,2180099031,3077144268,167607330,426118926,5137084182,10409728026,3929382120,96196636,6]⟩,⟨[fr359,fr167,fr105,fr223,fr341,fr5,fr8,fr439,fr315,fr455,fr456,fr204,fr460,fr232,fr181,fr182,fr43,fr346],[13357924510,13553070354,-166493052,4238344568,333027846,5137084182,600,104942082,156658584,2180099031,3077144268,167607330,426118926,2553655194,10409728026,3929382120,96196636,6]⟩,⟨[fr359,fr167,fr105,fr223,fr86,fr341,fr8,fr439,fr315,fr455,fr456,fr461,fr204,fr232,fr181,fr182,fr43,fr346],[275742881722,227777421654,-5827256820,72998158544,5137084182,11655974610,21000,3672972870,5483050440,35206792629,148796722836,5634174318,729172368,89377931790,364340480910,147802542564,58162446868,210]⟩,⟨[fr359,fr167,fr105,fr223,fr459,fr462,fr341,fr8,fr439,fr315,fr455,fr456,fr204,fr14,fr181,fr182,fr43,fr346],[16773074080,14322572928,-332986104,4570598981,6658274217,213059463,666055692,1200,209884164,313317168,2229603432,8284883166,122155197,11765584605,20819456052,8284883166,3033186112,12]⟩,⟨[fr359,fr167,fr105,fr223,fr86,fr468,fr469,fr341,fr8,fr439,fr315,fr456,fr232,fr181,fr182,fr43,fr470,fr346],[14653324205,6970307757,-471730314,2092145963,693869868,11263250562,692212783,943578897,1700,297335899,443865988,12079710040,7235356383,29494229407,13467449776,8508486808,218982433,17]⟩,⟨[fr359,fr167,fr105,fr223,fr86,fr459,fr468,fr341,fr8,fr439,fr315,fr456,fr204,fr14,fr181,fr182,fr43,fr346],[3893234260,2085465684,-110995368,603617956,71019821,2777555401,3540963144,222018564,400,69961388,104439056,2619588080,40718399,4479992197,6939818684,2761627722,2001996896,4]⟩,⟨[fr359,fr167,fr105,fr223,fr86,fr471,fr469,fr341,fr8,fr439,fr315,fr455,fr456,fr14,fr181,fr182,fr43,fr346],[6371066954,4569967782,-166493052,1493507671,89444769,78162561,244310394,333027846,600,104942082,156658584,682915269,4574328030,2553655194,10409728026,4753217568,2092441652,6]⟩,⟨[fr359,fr167,fr105,fr86,fr21,fr89,fr341,fr8,fr439,fr315,fr455,fr246,fr247,fr204,fr14,fr181,fr98,fr346],[34837259788,1373059080,-554976840,355099105,789661939,3027376776,1110092820,2000,349806940,522195280,4426203930,18449757412,5351817012,203591995,8512183980,30882054705,13808138610,20]⟩,⟨[fr359,fr167,fr105,fr223,fr341,fr8,fr439,fr315,fr455,fr456,fr47,fr280,fr14,fr49,fr472,fr181,fr281,fr346],[3870495448,2126348647,-55497684,362647301,111009282,200,34980694,52219528,447354127,2387260073,792202928,27934555,851218398,710766130,759061194,2843601058,156577071,2]⟩,⟨[fr359,fr167,fr105,fr21,fr341,fr284,fr8,fr23,fr439,fr315,fr455,fr47,fr280,fr14,fr49,fr43,fr473,fr346],[23905707026,11418659834,-55497684,15786521682,111009282,7084304604,200,12316612340,34980694,52219528,4502363807,792202928,433435523,851218398,710766130,9834211978,811001936,2]⟩,⟨[fr359,fr167,fr105,fr474,fr475,fr21,fr341,fr8,fr439,fr315,fr455,fr47,fr279,fr14,fr49,fr181,fr43,fr346],[2367437398,-418862338,-166493052,4334355230,167607330,577674932,333027846,600,104942082,156658584,504025731,2376608784,3915492892,2553655194,2132298390,5916560202,418736338,6]⟩]
private theorem frk17004:FQ.allOk 17 frc17004=true:=by decide +kernel
@[reducible] private noncomputable def frc17005:List FQ.C:=[⟨[fr359,fr436,fr403,fr167,fr105,fr21,fr341,fr6,fr8,fr439,fr315,fr455,fr280,fr14,fr182,fr43,fr281,fr346],[6836966198,977865412,-11021090512,1815902062,-166493052,1299318170,333027846,244310394,600,104942082,156658584,1342062381,83803665,2553655194,4753217568,8249722122,5032875092,6]⟩,⟨[fr359,fr167,fr105,fr223,fr477,fr341,fr5,fr8,fr101,fr439,fr315,fr47,fr293,fr232,fr49,fr181,fr43,fr346],[1086044394,1052200310,-55497684,521685896,1789416508,111009282,1648061884,200,233511828,34980694,52219528,792202928,27934555,851218398,710766130,4028600442,3345603678,2]⟩,⟨[fr359,fr167,fr105,fr223,fr89,fr341,fr8,fr23,fr439,fr315,fr455,fr47,fr297,fr298,fr14,fr49,fr43,fr346],[3768831666,5543404874,-55497684,2096591360,5045255106,111009282,200,1575345764,34980694,52219528,726699677,792202928,1025714756,55869110,851218398,710766130,2438091964,2]⟩,⟨[fr359,fr167,fr105,fr223,fr21,fr89,fr341,fr8,fr23,fr439,fr315,fr455,fr47,fr297,fr298,fr14,fr49,fr346],[3768831666,5543404874,-55497684,2096591360,2438091964,2607163142,111009282,200,1575345764,34980694,52219528,726699677,792202928,1025714756,55869110,851218398,710766130,2]⟩,⟨[fr360,fr167,fr95,fr90,fr169,fr341,fr5,fr22,fr8,fr23,fr13,fr439,fr315,fr108,fr47,fr480,fr43,fr346],[-19209267726,-17756283258,1097856718,7107661300,10648621958,1665139230,3146772244,9626824664,3000,2044935874,838036650,524710410,783292920,277488420,1221551970,3353110683,30599988652,30]⟩,⟨[fr481,fr360,fr167,fr223,fr95,fr90,fr169,fr5,fr22,fr8,fr9,fr13,fr439,fr315,fr108,fr47,fr43,fr346],[7433984877,-42830345144,-38934195246,1022467937,2021375361,17058387120,24943211937,8779214910,21263936907,7200,3996334152,2011287960,1259304984,1879903008,665972208,2931724728,73030985590,72]⟩,⟨[fr360,fr167,fr223,fr86,fr21,fr90,fr341,fr6,fr8,fr101,fr439,fr315,fr482,fr108,fr14,fr43,fr281,fr346],[29475226214,31888443290,14281569668,1173251310,35109309958,11090840992,2331194922,1710172758,4200,1038676032,734594574,1096610088,5874682737,388483788,17875586358,42293233876,6666986308,42]⟩,⟨[fr167,fr223,fr95,fr90,fr169,fr341,fr5,fr8,fr13,fr439,fr315,fr47,fr361,fr362,fr14,fr43,fr281,fr346],[-3066085246,1992819285,673791787,5686129040,3358414061,1332111384,10014383939,2400,670429320,419768328,626634336,977241576,616827128,665972208,2824000867,27647655142,4955989918,24]⟩,⟨[fr86,fr507,fr508,fr21,fr89,fr90,fr509,fr5,fr6,fr8,fr11,fr13,fr484,fr92,fr510,fr14,fr83,fr511],[3,80118840,62957524,1421235410,5412837331,3,253286092,6144954036,158370496,400,276707229,110156081,3389008428,2568087060,364769368,2149370116,2844794292,4]⟩,⟨[fr507,fr508,fr99,fr95,fr89,fr90,fr509,fr5,fr6,fr8,fr23,fr11,fr13,fr484,fr100,fr510,fr14,fr511],[400594200,314787620,10549055472,8257675584,27064186640,10549055472,1266430460,34167649172,791852480,2000,36473580728,18806731056,550780420,12362282484,572844957,1823846840,2489174996,20]⟩,⟨[fr507,fr99,fr95,fr90,fr509,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr484,fr512,fr100,fr510,fr14,fr511],[400594200,10549055472,8257675584,4280145120,1266430460,7103462532,791852480,2000,6268910352,3140483736,27064186640,550780420,12362282484,314787620,887632577,1823846840,2489174996,20]⟩,⟨[fr486,fr99,fr95,fr90,fr509,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr484,fr513,fr512,fr510,fr14,fr511],[2089415177,10549055472,8257675584,4280145120,1266430460,7103462532,791852480,2000,6268910352,3140483736,27064186640,550780420,12362282484,400594200,314787620,1823846840,2489174996,20]⟩,⟨[fr486,fr105,fr99,fr95,fr90,fr509,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr513,fr512,fr516,fr14,fr511],[2089415177,-1823846840,10549055472,8257675584,4280145120,1266430460,7103462532,791852480,2000,6268910352,3140483736,27064186640,550780420,400594200,314787620,12362282484,2489174996,20]⟩,⟨[fr486,fr517,fr99,fr95,fr90,fr509,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr513,fr512,fr108,fr14,fr511],[6268245531,-35263000612,31647166416,24773026752,12840435360,3799291380,21310387596,2375557440,6000,18806731056,9421451208,81192559920,1652341260,1201782600,944362860,1823846840,7467524988,60]⟩,⟨[fr486,fr99,fr95,fr90,fr509,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr513,fr512,fr518,fr519,fr14,fr511],[2089415177,10549055472,8257675584,4280145120,1266430460,7103462532,791852480,2000,6268910352,3140483736,27064186640,550780420,400594200,314787620,10538435644,1823846840,2489174996,20]⟩,⟨[fr86,fr522,fr89,fr90,fr78,fr509,fr5,fr8,fr512,fr47,fr502,fr521,fr510,fr14,fr115,fr98,fr119,fr511],[110156084,380297044,5903290456,110156084,820626204,253286092,7212214592,400,62957524,158370496,868553211,80118840,364769368,2149370116,1747165692,1100251624,4166667264,4]⟩,⟨[fr86,fr522,fr89,fr90,fr78,fr509,fr5,fr8,fr523,fr512,fr47,fr524,fr510,fr14,fr115,fr98,fr119,fr511],[110156084,380297044,5903290456,110156084,820626204,253286092,7212214592,400,80118840,62957524,158370496,628196691,364769368,2149370116,1747165692,1100251624,4166667264,4]⟩,⟨[fr86,fr522,fr89,fr90,fr78,fr509,fr22,fr8,fr513,fr512,fr47,fr525,fr510,fr14,fr115,fr98,fr119,fr511],[110156084,380297044,5903290456,110156084,820626204,253286092,7212214592,400,80118840,62957524,158370496,628196691,364769368,9361584708,1747165692,1100251624,4166667264,4]⟩,⟨[fr95,fr89,fr5,fr8,fr9,fr34,fr12,fr13,fr484,fr526,fr527,fr47,fr125,fr128,fr14,fr529,fr98,fr511],[407884523,1520506868,1109699721,200,126643046,1185911796,182384684,55078042,2460384294,31478762,40059420,79185248,66247853,879087956,666800535,879087956,1125673040,2]⟩,⟨[fr95,fr89,fr5,fr8,fr34,fr12,fr13,fr484,fr530,fr531,fr532,fr47,fr125,fr128,fr14,fr534,fr98,fr511],[407884523,1520506868,1109699721,200,1185911796,182384684,55078042,2460384294,31478762,126643046,40059420,79185248,66247853,879087956,666800535,879087956,1125673040,2]⟩,⟨[fr95,fr89,fr5,fr8,fr34,fr12,fr13,fr484,fr530,fr531,fr47,fr125,fr535,fr128,fr14,fr537,fr98,fr511],[407884523,1520506868,1109699721,200,1185911796,182384684,55078042,2460384294,31478762,126643046,79185248,66247853,40059420,879087956,666800535,879087956,1125673040,2]⟩,⟨[fr498,fr167,fr95,fr89,fr90,fr168,fr169,fr22,fr6,fr8,fr9,fr23,fr12,fr13,fr484,fr512,fr551,fr511],[4919331523,-9995115700,4858941556,23665540612,2568087072,18328412084,7427028628,13264888464,475111488,1200,759858276,54875290188,1094308104,330468252,13654426220,188872572,240356520,12]⟩,⟨[fr554,fr167,fr555,fr95,fr90,fr169,fr509,fr22,fr8,fr23,fr12,fr13,fr484,fr526,fr499,fr47,fr556,fr511],[4180321147,-21504542820,59272302248,952059128,6754038240,14750504580,2279574828,11108737244,3600,8057638376,3282924312,991404756,24001670100,566617716,721069560,1425334464,63466040532,36]⟩,⟨[fr563,fr167,fr95,fr90,fr169,fr5,fr22,fr6,fr8,fr9,fr23,fr34,fr12,fr13,fr484,fr564,fr489,fr511],[2089415177,-10549055472,1988765232,4280145120,6268910352,3323727176,3779735356,791852480,2000,1266430460,3140483736,33333096992,1823846840,550780420,10538435644,314787620,400594200,20]⟩]
private theorem frk17005:FQ.allOk 17 frc17005=true:=by decide +kernel
@[reducible] private noncomputable def frc17006:List FQ.C:=[⟨[fr569,fr167,fr570,fr169,fr509,fr5,fr22,fr6,fr8,fr12,fr13,fr484,fr485,fr530,fr571,fr181,fr182,fr511],[303314041,-1422397128,7980924400,1422397128,253286092,1183544344,695424140,158370496,400,364769368,110156084,732859196,80118840,62957524,6835234456,1144484232,2568087072,4]⟩,⟨[fr569,fr167,fr194,fr95,fr509,fr22,fr8,fr23,fr12,fr13,fr195,fr196,fr484,fr485,fr530,fr577,fr98,fr511],[253458292,-1822174259,4059627996,1718283214,189964569,106255627,300,1747578298,273577026,82617063,118777872,1822174259,2060397223,60089130,47218143,1199079691,1926065304,3]⟩,⟨[fr569,fr538,fr167,fr578,fr584,fr509,fr5,fr8,fr34,fr12,fr13,fr485,fr530,fr204,fr14,fr181,fr98,fr511],[451786381,2507861300,197963120,5022388576,2172160832,253286092,6624208692,400,5610800448,364769368,70563460,80118840,62957524,39592624,2149370116,6834072744,2172160832,4]⟩,⟨[fr585,fr538,fr223,fr90,fr8,fr9,fr101,fr23,fr12,fr13,fr586,fr523,fr204,fr587,fr14,fr43,fr281,fr511],[-2411432289,720377196,1403856996,2172160832,1200,759858276,2633299516,44314162952,1094308104,211690380,188872572,240356520,118777872,18755493288,6448110348,519234948,15661055088,12]⟩,⟨[fr585,fr538,fr167,fr603,fr89,fr5,fr8,fr9,fr12,fr586,fr523,fr247,fr204,fr604,fr14,fr182,fr605,fr511],[6091647675,24772029460,6557409560,84983557640,34170363720,119368390396,2000,1266430460,1823846840,314787620,400594200,274383760,1311481912,4454075168,10746850580,8633766576,760701492,20]⟩,⟨[fr585,fr538,fr167,fr89,fr8,fr9,fr23,fr12,fr586,fr523,fr606,fr247,fr204,fr604,fr14,fr607,fr182,fr511],[-2546118716,9524073351,137695105,8398060527,100,63321523,6689542341,91192342,15739381,20029710,2546806402,2180174844,27539021,70563460,537342529,8675029501,507758478,1]⟩,⟨[fr585,fr538,fr167,fr603,fr89,fr5,fr8,fr9,fr34,fr12,fr586,fr523,fr606,fr204,fr604,fr14,fr182,fr511],[179099839,803373975,137695105,2225844719,1708518186,4211331879,100,63321523,149017809,91192342,15739381,20029710,366631558,27539021,70563460,537342529,507758478,1]⟩,⟨[fr585,fr538,fr167,fr89,fr8,fr9,fr23,fr12,fr13,fr586,fr523,fr606,fr247,fr204,fr14,fr607,fr182,fr511],[-17105389703,62644402488,395926240,58787432476,800,506572184,45119286988,729538736,141126920,125915048,160237680,18751491636,14407169972,79185248,4298740232,61991072708,4344321664,8]⟩,⟨[fr585,fr538,fr167,fr603,fr89,fr5,fr8,fr9,fr34,fr12,fr586,fr523,fr606,fr204,fr608,fr14,fr182,fr511],[179099839,803373975,137695105,2225844719,1708518186,4211331879,100,63321523,149017809,91192342,15739381,20029710,366631558,27539021,70563460,537342529,507758478,1]⟩,⟨[fr585,fr538,fr167,fr86,fr603,fr89,fr5,fr8,fr9,fr34,fr12,fr586,fr523,fr606,fr613,fr14,fr182,fr511],[96482776,583061807,27539021,27539021,1014127795,1708518186,2035749220,100,63321523,259173893,91192342,15739381,20029710,586943726,39592624,537342529,562836520,1]⟩,⟨[fr585,fr538,fr167,fr223,fr89,fr78,fr8,fr9,fr12,fr13,fr272,fr196,fr586,fr523,fr204,fr571,fr14,fr511],[-1607621526,653329780,10440703392,6112986781,5090542959,8577602529,800,506572184,729538736,141126920,4233280865,8294183191,125915048,160237680,79185248,12244044718,4298740232,8]⟩,⟨[fr585,fr538,fr167,fr86,fr89,fr78,fr8,fr9,fr34,fr12,fr272,fr586,fr523,fr575,fr247,fr204,fr14,fr511],[-4724688415,36439287644,1342632900,352817300,6809226020,27361137700,2000,1266430460,49148522988,1823846840,16500333540,314787620,400594200,15953756196,5798586636,197963120,10746850580,20]⟩,⟨[fr585,fr538,fr167,fr89,fr8,fr9,fr101,fr23,fr12,fr586,fr523,fr47,fr280,fr587,fr14,fr49,fr281,fr511],[-958664943,3065707148,476886044,2160544916,400,253286092,73894376,13610591740,364769368,62957524,80118840,1284043536,55078042,3252292412,2149370116,1125673040,4571029892,4]⟩,⟨[fr585,fr538,fr167,fr89,fr284,fr8,fr9,fr12,fr586,fr523,fr606,fr47,fr280,fr14,fr49,fr181,fr614,fr511],[-76167855913,471275787296,202902900218,120361785000,139379464518,12400,7851868852,11307850408,1951683244,2483684040,91943292350,39805349616,6352343570,66630473596,34895864240,91494470064,9289848536,124]⟩,⟨[fr585,fr538,fr167,fr622,fr89,fr284,fr5,fr8,fr9,fr34,fr12,fr586,fr523,fr606,fr47,fr14,fr49,fr511],[-407884523,4956729316,1422397128,110156084,6834072744,1422397128,11557835484,400,253286092,1146851656,364769368,62957524,80118840,3990484200,1284043536,2149370116,1125673040,4]⟩,⟨[fr585,fr538,fr167,fr223,fr5,fr8,fr9,fr101,fr12,fr292,fr586,fr523,fr47,fr293,fr14,fr49,fr181,fr511],[-8627984487,47105118804,55345290984,20648219676,12601574548,3600,2279574828,1642344264,3282924312,16511886836,566617716,721069560,11556391824,495702378,19344331044,10131057360,87932589092,36]⟩,⟨[fr585,fr538,fr167,fr223,fr89,fr8,fr9,fr23,fr34,fr12,fr586,fr523,fr47,fr297,fr298,fr14,fr49,fr511],[-4528336089,24514192988,32762056584,11836431340,28277839092,1200,759858276,7775620860,17415413008,1094308104,188872572,240356520,3852130608,4399578696,330468252,6448110348,3377019120,12]⟩,⟨[fr538,fr167,fr223,fr86,fr89,fr90,fr509,fr5,fr8,fr34,fr12,fr512,fr623,fr525,fr204,fr14,fr281,fr511],[15482070108,16452559576,5939713556,211690380,11334937112,2172160832,759858276,5077240668,1200,11648868168,1094308104,188872572,240356520,2834813049,118777872,6448110348,1748780072,12]⟩,⟨[fr538,fr167,fr89,fr509,fr284,fr8,fr23,fr34,fr12,fr512,fr623,fr47,fr525,fr280,fr14,fr49,fr281,fr511],[15701706268,4682950544,198733052,759858276,3030609284,1200,9417266740,13009169648,1094308104,188872572,240356520,3852130608,2875994829,165234126,6448110348,3377019120,7430187980,12]⟩,⟨[fr538,fr223,fr89,fr509,fr5,fr8,fr12,fr292,fr512,fr623,fr47,fr247,fr525,fr293,fr14,fr49,fr281,fr511],[15701706268,550780420,9884829647,759858276,7677950761,1200,1094308104,2026536367,188872572,240356520,3852130608,2892255692,2875994829,165234126,6448110348,3377019120,3987151868,12]⟩,⟨[fr538,fr167,fr223,fr89,fr509,fr8,fr23,fr34,fr12,fr512,fr623,fr47,fr525,fr297,fr298,fr14,fr49,fr511],[24514192988,32762056584,11836431340,28277839092,759858276,1200,7775620860,17415413008,1094308104,188872572,240356520,3852130608,4528336089,4399578696,330468252,6448110348,3377019120,12]⟩,⟨[fr538,fr167,fr223,fr86,fr89,fr90,fr509,fr5,fr8,fr34,fr12,fr513,fr512,fr624,fr204,fr14,fr281,fr511],[15482070108,16452559576,5939713556,211690380,11334937112,2172160832,759858276,5077240668,1200,11648868168,1094308104,240356520,188872572,2834813049,118777872,6448110348,1748780072,12]⟩,⟨[fr538,fr167,fr89,fr509,fr284,fr8,fr23,fr34,fr12,fr513,fr512,fr47,fr624,fr280,fr14,fr49,fr281,fr511],[15701706268,4682950544,198733052,759858276,3030609284,1200,9417266740,13009169648,1094308104,240356520,188872572,3852130608,2875994829,165234126,6448110348,3377019120,7430187980,12]⟩,⟨[fr538,fr223,fr89,fr509,fr5,fr8,fr12,fr292,fr513,fr512,fr47,fr247,fr624,fr293,fr14,fr49,fr281,fr511],[15701706268,550780420,9884829647,759858276,7677950761,1200,1094308104,2026536367,240356520,188872572,3852130608,2892255692,2875994829,165234126,6448110348,3377019120,3987151868,12]⟩]
private theorem frk17006:FQ.allOk 17 frc17006=true:=by decide +kernel
@[reducible] private noncomputable def frc17007:List FQ.C:=[⟨[fr538,fr167,fr223,fr89,fr509,fr8,fr23,fr34,fr12,fr513,fr512,fr47,fr624,fr297,fr298,fr14,fr49,fr511],[24514192988,32762056584,11836431340,28277839092,759858276,1200,7775620860,17415413008,1094308104,240356520,188872572,3852130608,4528336089,4399578696,330468252,6448110348,3377019120,12]⟩,⟨[fr625,fr167,fr105,fr95,fr90,fr169,fr509,fr5,fr22,fr6,fr8,fr23,fr34,fr13,fr564,fr489,fr626,fr511],[-12362282484,-10549055472,-1823846840,1988765232,4280145120,6268910352,1266430460,3323727176,3779735356,791852480,2000,3140483736,33333096992,550780420,314787620,400594200,2089415177,20]⟩,⟨[fr627,fr625,fr167,fr105,fr95,fr90,fr169,fr5,fr22,fr6,fr8,fr9,fr23,fr34,fr13,fr564,fr489,fr511],[2089415177,-12362282484,-10549055472,-1823846840,1988765232,4280145120,6268910352,3323727176,3779735356,791852480,2000,1266430460,3140483736,33333096992,550780420,314787620,400594200,20]⟩,⟨[fr625,fr167,fr105,fr223,fr89,fr90,fr509,fr5,fr6,fr8,fr34,fr13,fr564,fr489,fr628,fr14,fr281,fr511],[1931637148,1988765232,-364769368,948264752,2553927624,856029024,253286092,3576867084,158370496,400,3807174456,110156084,62957524,80118840,407884523,2149370116,856029024,4]⟩,⟨[fr517,fr167,fr95,fr90,fr169,fr509,fr5,fr22,fr6,fr8,fr23,fr34,fr13,fr564,fr489,fr108,fr629,fr511],[-35263000612,-31647166416,5966295696,12840435360,18806731056,3799291380,9971181528,11339206068,2375557440,6000,9421451208,99999290976,1652341260,944362860,1201782600,1823846840,6268245531,60]⟩,⟨[fr517,fr167,fr223,fr95,fr90,fr169,fr5,fr6,fr8,fr9,fr34,fr13,fr564,fr489,fr108,fr14,fr281,fr511],[-366471556,-843764298,1071302351,957722859,2568087072,1489584279,4026541239,475111488,1200,759858276,18799398614,330468252,188872572,240356520,364769368,2511218931,2036225652,12]⟩,⟨[fr517,fr167,fr223,fr86,fr89,fr90,fr509,fr6,fr8,fr11,fr34,fr564,fr489,fr630,fr108,fr14,fr281,fr511],[9684675500,10761290996,4361043234,330468252,10895068090,2652306958,759858276,475111488,1200,252659658,10034955380,188872572,240356520,1884590073,364769368,6448110348,1738710796,12]⟩,⟨[fr167,fr223,fr95,fr90,fr169,fr509,fr5,fr6,fr8,fr34,fr13,fr564,fr489,fr519,fr510,fr14,fr281,fr511],[-843764298,1071302351,957722859,2568087072,1489584279,759858276,4026541239,475111488,1200,18799398614,330468252,188872572,240356520,731240924,363067180,2511218931,2036225652,12]⟩]
private theorem frk17007:FQ.allOk 17 frc17007=true:=by decide +kernel
@[reducible] private noncomputable def frc18000:List FQ.C:=[⟨[fr95,fr90,fr5,fr6,fr8,fr9,fr101,fr23,fr34,fr12,fr13,fr16,fr123,fr124,fr125,fr126,fr14,fr127,fr94],[2081413176,3053099240,2279439252,497579112,1200,644469876,3899822212,1285062704,16445879820,445832292,334238580,7261800996,574439520,68844144,2665132008,1738230363,3301627716,1738230363,12]⟩,⟨[fr95,fr90,fr5,fr6,fr8,fr101,fr23,fr34,fr12,fr13,fr16,fr133,fr134,fr135,fr125,fr126,fr14,fr136,fr94],[2081413176,3053099240,2279439252,497579112,1200,3899822212,1285062704,16445879820,445832292,334238580,7261800996,574439520,644469876,68844144,2665132008,1738230363,3301627716,1738230363,12]⟩,⟨[fr95,fr90,fr5,fr6,fr8,fr101,fr23,fr34,fr12,fr13,fr16,fr133,fr134,fr125,fr126,fr139,fr14,fr140,fr94],[2081413176,3053099240,2279439252,497579112,1200,3899822212,1285062704,16445879820,445832292,334238580,7261800996,574439520,644469876,2665132008,1738230363,68844144,3301627716,1738230363,12]⟩,⟨[fr141,fr95,fr89,fr5,fr6,fr8,fr101,fr11,fr34,fr12,fr13,fr144,fr125,fr126,fr145,fr139,fr146,fr14,fr94],[124023575,173451098,633452150,580347535,41464926,100,214823292,452014620,737037835,37152691,27853215,607644715,100565391,53705823,47869960,5737012,53705823,275135643,1]⟩,⟨[fr156,fr154,fr95,fr89,fr5,fr8,fr34,fr13,fr106,fr47,fr125,fr128,fr157,fr93,fr158,fr14,fr142,fr98,fr94],[95739920,11474024,346902196,1839766412,1447126126,200,901213558,55706430,300219296,82929852,57915254,931261463,34422072,74305382,107411646,550271286,632369977,1360689916,2]⟩,⟨[fr156,fr154,fr95,fr89,fr5,fr6,fr8,fr11,fr34,fr13,fr106,fr144,fr125,fr159,fr128,fr157,fr93,fr14,fr94],[47869960,5737012,173451098,919883206,723563063,41464926,100,716288436,450606779,27853215,150109648,739781623,28957627,53705823,95739920,17211036,37152691,275135643,1]⟩,⟨[fr222,fr141,fr167,fr86,fr89,fr5,fr8,fr9,fr34,fr12,fr225,fr120,fr246,fr204,fr250,fr14,fr251,fr182,fr94],[-450723662,6863515786,2878087734,34973967,3459036212,5776278397,200,107411646,6148760000,74305382,95739920,11474024,6728179960,20732463,2739451452,897173482,2739451452,1319224990,2]⟩,⟨[fr222,fr141,fr167,fr243,fr89,fr5,fr8,fr9,fr12,fr225,fr120,fr252,fr246,fr204,fr253,fr14,fr254,fr182,fr94],[810612511,2268886780,27103072,9086573228,6918072424,17078443580,400,214823292,148610764,191479840,22948048,529961228,879048184,111412860,529961228,1794346964,279791736,1938970640,4]⟩,⟨[fr222,fr141,fr167,fr86,fr243,fr255,fr89,fr5,fr8,fr9,fr12,fr225,fr120,fr252,fr246,fr253,fr14,fr182,fr94],[532080361,931932460,-641374088,111412860,4407233108,165859704,6918072424,8276827640,400,214823292,148610764,191479840,22948048,752786948,1324699624,752786948,1794346964,3053099240,4]⟩,⟨[fr95,fr90,fr5,fr6,fr8,fr9,fr101,fr23,fr12,fr13,fr311,fr379,fr380,fr125,fr126,fr14,fr381,fr43,fr346],[10080514620,15844058560,12134751084,2443103940,6000,3330278460,19668507956,5718607708,1664930520,1676073300,37308581772,1049420820,1566585840,13412442732,8878141629,15456037320,8878141629,82497221220,60]⟩,⟨[fr95,fr90,fr5,fr6,fr8,fr101,fr23,fr12,fr13,fr311,fr385,fr386,fr387,fr125,fr126,fr14,fr388,fr43,fr346],[10080514620,15844058560,12134751084,2443103940,6000,19668507956,5718607708,1664930520,1676073300,37308581772,1049420820,3330278460,1566585840,13412442732,8878141629,15456037320,8878141629,82497221220,60]⟩,⟨[fr95,fr90,fr5,fr6,fr8,fr101,fr23,fr12,fr13,fr311,fr385,fr386,fr125,fr126,fr391,fr14,fr392,fr43,fr346],[10080514620,15844058560,12134751084,2443103940,6000,19668507956,5718607708,1664930520,1676073300,37308581772,1049420820,3330278460,13412442732,8878141629,1566585840,15456037320,8878141629,82497221220,60]⟩,⟨[fr357,fr95,fr90,fr3,fr5,fr6,fr8,fr11,fr12,fr13,fr395,fr125,fr126,fr396,fr391,fr397,fr14,fr43,fr346],[235810786,336017154,444037128,792976139,351230653,81436798,200,540681667,55497684,55869110,439882343,200509728,111009282,34980694,52219528,111009282,515201244,1956931235,2]⟩,⟨[fr411,fr409,fr95,fr89,fr78,fr6,fr8,fr13,fr368,fr47,fr125,fr128,fr157,fr344,fr412,fr14,fr393,fr43,fr346],[34980694,52219528,336017154,384676442,1531174876,54821308,200,55869110,282129658,26615490,52497352,829801597,156658584,55497684,111009282,515201244,648830927,3134583816,2]⟩,⟨[fr411,fr409,fr95,fr78,fr3,fr5,fr8,fr13,fr368,fr395,fr47,fr125,fr159,fr414,fr157,fr344,fr14,fr43,fr346],[17490347,26109764,168008577,239951575,470814555,166648821,100,27934555,141064829,358987042,40718399,26248676,55504641,34980694,78329292,27748842,257600622,904139132,1]⟩,⟨[fr95,fr90,fr5,fr6,fr8,fr9,fr101,fr23,fr34,fr12,fr13,fr484,fr526,fr527,fr125,fr126,fr14,fr528,fr511],[2039422615,2140072560,1462316089,395926240,1000,633215230,3134455176,1570241868,13532093320,911923420,275390210,5269217822,157393810,200297100,2089415177,1318631934,3334002675,1318631934,10]⟩,⟨[fr95,fr90,fr5,fr6,fr8,fr101,fr23,fr34,fr12,fr13,fr484,fr530,fr531,fr532,fr125,fr126,fr14,fr533,fr511],[2039422615,2140072560,1462316089,395926240,1000,3134455176,1570241868,13532093320,911923420,275390210,5269217822,157393810,633215230,200297100,2089415177,1318631934,3334002675,1318631934,10]⟩,⟨[fr95,fr90,fr5,fr6,fr8,fr101,fr23,fr34,fr12,fr13,fr484,fr530,fr531,fr125,fr126,fr535,fr14,fr536,fr511],[2039422615,2140072560,1462316089,395926240,1000,3134455176,1570241868,13532093320,911923420,275390210,5269217822,157393810,633215230,2089415177,1318631934,200297100,3334002675,1318631934,10]⟩,⟨[fr538,fr95,fr89,fr5,fr6,fr8,fr101,fr11,fr34,fr12,fr13,fr144,fr125,fr126,fr539,fr535,fr540,fr14,fr511],[128469486,1223653569,2535231868,2315954795,237555744,600,1519716552,1631203024,5584024124,547154052,165234126,2741666816,705315743,379929138,94436286,120178260,379929138,2000401605,6]⟩,⟨[fr545,fr546,fr95,fr89,fr5,fr6,fr8,fr34,fr13,fr516,fr395,fr144,fr125,fr128,fr157,fr510,fr547,fr14,fr511],[31478762,40059420,407884523,527313900,613103237,79185248,200,2179104764,55078042,365532474,496596484,642021768,66247853,189600570,120178260,182384684,126643046,666800535,2]⟩]
private theorem frk18000:FQ.allOk 18 frc18000=true:=by decide +kernel
@[reducible] private noncomputable def frc19000:List FQ.C:=[⟨[fr148,fr149,fr95,fr90,fr5,fr6,fr8,fr9,fr101,fr23,fr34,fr13,fr106,fr125,fr126,fr150,fr93,fr146,fr14,fr94],[574439520,68844144,2081413176,3053099240,2279439252,497579112,1200,261650985,3899822212,1285062704,16445879820,334238580,7707633288,2665132008,1531697931,206532432,445832292,382818891,3301627716,12]⟩,⟨[fr148,fr149,fr95,fr90,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr106,fr125,fr126,fr151,fr93,fr146,fr152,fr14,fr94],[2010538320,240954504,7284946116,10685847340,6931433442,1741526892,4200,12079471832,2404511584,57560579370,1169835030,29069924388,8804660058,5691329793,1308254925,1560413022,1670253153,585391413,11555697006,42]⟩,⟨[fr153,fr154,fr95,fr89,fr90,fr5,fr6,fr8,fr101,fr34,fr13,fr106,fr125,fr126,fr151,fr93,fr146,fr14,fr155,fr94],[287219760,34422072,1040706588,1723410128,1526549620,1680159014,248789556,600,175454996,6499529782,167119290,2602662504,741080634,425501154,1478713425,222916146,322234938,1650813858,904273905,6]⟩,⟨[fr153,fr154,fr95,fr89,fr90,fr5,fr6,fr8,fr101,fr34,fr13,fr106,fr144,fr125,fr126,fr151,fr93,fr146,fr14,fr94],[47869960,5737012,173451098,488184778,53475180,480976259,41464926,100,230192256,882305207,27853215,433777084,301424635,123513439,70916859,95739920,37152691,53705823,275135643,1]⟩,⟨[fr406,fr407,fr95,fr90,fr5,fr6,fr8,fr9,fr101,fr23,fr13,fr368,fr125,fr126,fr150,fr344,fr397,fr14,fr43,fr346],[1049420820,1566585840,10080514620,15844058560,12134751084,2443103940,6000,1250735991,19668507956,5718607708,1676073300,38973512292,13412442732,4178384109,4699757520,1664930520,2079542469,15456037320,82497221220,60]⟩,⟨[fr406,fr407,fr95,fr90,fr5,fr6,fr8,fr11,fr13,fr368,fr395,fr125,fr126,fr151,fr344,fr397,fr14,fr43,fr53,fr346],[104942082,156658584,1008051462,2171648040,1653132216,244310394,600,1761726552,167607330,3018037014,340187597,881374736,542912010,469975752,166493052,333027846,1545603732,7230513537,1019208585,6]⟩,⟨[fr408,fr409,fr95,fr90,fr5,fr6,fr8,fr101,fr23,fr13,fr368,fr125,fr126,fr151,fr344,fr397,fr14,fr410,fr43,fr346],[104942082,156658584,1008051462,1584405856,987313602,244310394,600,1627608536,119537758,167607330,4058403366,1228163520,803003598,282701883,166493052,333027846,1545603732,72817719,8249722122,6]⟩,⟨[fr408,fr409,fr95,fr90,fr3,fr5,fr6,fr8,fr101,fr11,fr13,fr368,fr125,fr126,fr413,fr344,fr397,fr14,fr43,fr346],[17490347,26109764,168008577,244144683,94233961,164552267,40718399,100,291191049,34465082,27934555,676400561,204693920,133833933,34980694,27748842,55504641,257600622,1280719726,1]⟩,⟨[fr542,fr543,fr95,fr90,fr5,fr6,fr8,fr9,fr101,fr23,fr34,fr13,fr516,fr125,fr126,fr150,fr510,fr540,fr14,fr511],[157393810,200297100,2039422615,2140072560,1462316089,395926240,1000,230262216,3134455176,1570241868,13532093320,275390210,6181141242,2089415177,717740634,600891300,911923420,402953014,3334002675,10]⟩,⟨[fr542,fr543,fr95,fr89,fr90,fr5,fr6,fr8,fr101,fr34,fr13,fr516,fr144,fr125,fr126,fr151,fr510,fr540,fr14,fr511],[94436286,120178260,1223653569,751499132,776412352,1035882251,237555744,600,1498794488,7367756860,165234126,3371804262,761446776,957145839,568801710,360534780,547154052,379929138,2000401605,6]⟩,⟨[fr542,fr543,fr95,fr90,fr5,fr6,fr8,fr101,fr23,fr34,fr13,fr516,fr125,fr150,fr157,fr510,fr540,fr544,fr14,fr511],[220351334,280415940,2855191661,2996101584,1678822979,554296736,1400,3835607928,1461499524,18944930648,385546294,9390436830,2740971475,1707927378,460524432,1276692788,19821764,866679558,4667603745,14]⟩]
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
theorem cashG256x68p47a988ab15:MixRules62 .psi 256 ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960:=by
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
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 9 z0x0 h.q.hv.2 d1x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 10 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 h.limit ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 13 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 z0x0 ezr erz h.q.hL d5x1 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 18 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 22 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi d3x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc d2x1 z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 1 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 18 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 3 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 4 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 5 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 7 z0x0 ezr erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 12 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 14 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 15 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 3 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 5 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 18 z0x0 ezr erz h.q.hL d3x1 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 21 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 23 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 1 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 0 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 2 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 3 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 4 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 5 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 6 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 2 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 8 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 z0x0 d1x1 h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 9 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d3x1 z0x0 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 10 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 11 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 12 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 13 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 14 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 15 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 16 z0x1 h.so ie h.q.hL d1x0 h.q.hi h.cz h.q.he.1 h.pay.pos hg d1x2 ut d0x0 cm h.bi um ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 1 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.pay.pos hg z0x0 cm h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 2 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg d1x2 z0x0 cm h.bi ζ
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 17 z0x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos hg z0x1 d2x2 ut d0x0 cm h.bi um ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 18 z0x0 d2x1 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 d1x0 ut d0x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 19 z0x0 d2x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 ut d0x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 20 z0x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d0x0 h.bi um ζ
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 3 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x1 d2x2 cm h.bi ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 4 z0x0 d2x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d1x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 5 z0x0 d2x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 6 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 h.so ie h.b0 h.cz d0x1 h.q.he.1 h.pay.pos hg d1x2 z0x0 ut z0x2 cm h.bi gr um ζ
    ·exact False.elim (FQ.f3 frk3000 2 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 frk3000 2 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 7 h.pay.floor her ie av uv h.q.hL h.b0 h.cz d1x1 ut d0x0 z0x2 cm h.bi gr um hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 h.pay.floor ie av uv h.q.hL h.b0 h.cz hg z0x2 d0x1 ut z0x0 cm h.bi gr um hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 9 h.pay.floor ie av uv h.q.hL h.q.hi h.cz hg z0x1 d0x1 ut z0x0 cm h.bi gr um hw ζ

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
      exact False.elim (FQ.f2 frk2000 0 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 1 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 11 h.so ie h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 um ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 1 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 2 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 g0x0 h.so ie h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 um ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 3 g0x0 h.so ie h.q.hi h.pay.pole.1 h.cz h.q.ha un h.q.he.1 h.q.hc h.pay.pos ur hs d0x0 d2x2 wax2 lmu2 h.bi ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 22 g0x0 h.so ie h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.pay.pos ur hs wax0 d2x2 wax2 h.bi ζ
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 2 y2 y h.so ie av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 hs d2x0 d0x0 cm lmu h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 4 y2 y h.so ie h.q.hi h.cz h.q.he.1 h.pay.pos g0x0 ut hs d0x0 d2x0 cm lmu2 h.bi d1x0 um ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 3 y2 y h.so ie av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 ur hs d2x0 d0x0 cm lmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 5 y2 y h.so ie h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos g0x0 ur hs d1x0 d0x0 d2x0 cm h.bi ζ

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
   ·exact False.elim (FQ.f8 frk8000 3 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 4 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 13 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (230) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
     ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 1 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d2x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 14 wax0 high.eq d1x0 la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg d0x1 wax1 d3x0 d4x0 d2x0 ζ
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 wax0 high.eq d4x1 hg d4x3 d3x0 h.q.he.2)
      ·rcases step53 k (141) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 23 wax0 g0x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos d0x1 wax1 d3x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 wax0 g0x0 d4x0 ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos d0x1 wax1 d3x0 h.bi d2x0 ζ
     ·rcases step53 k (141) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 3 wax0 high.eq h.so ie h.b0 h.q.hv.1 hg d2x2 d3x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 15 wax0 high.eq d4x0 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos d2x1 hg d2x2 d0x1 wax1 d3x0 um ζ
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (FQ.f1 frk1000 0 d2x1 d4x0)
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d2x1 d5x0)
        ·rcases step53 r (232) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 4 wax0 high.eq d3x0 hg d2x2 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 16 wax0 g0x0 high.eq d3x0 d6x0 h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d0x1 wax1 d5x1 h.bi d4x1 um ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 17 wax0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d0x3 wax3 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 18 wax0 high.eq h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.pay.pos hg wax2 d0x2 d1x0 ζ
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 3 d3x0 d4x0 d2x0)
       ·rcases step53 k (166) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 1 wax0 g0x0 h.so ie h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos wax2 d0x2 d1x0 d4x0 d5x0 d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 wax0 g0x0 d5x0 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d1x0 d4x0 h.bi d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 19 wax0 g0x0 high.eq ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d1x0 h.bi d3x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 20 wax0 high.eq h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos d3x1 hg wax2 d0x2 h.bi d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 21 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc hg wax2 d0x2 d3x2 d2x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 22 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d2x1 hg d2x2 wax2 d0x2 h.bi um ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
       ·rcases step53 r (170) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 5 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d5x0)
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 23 wax0 g0x0 high.eq lm h.pay.floor d5x0 av h.cz wax1 h.q.hc d2x2 wax2 d1x1 d4x0 d3x0 h.bi d6x0 ζ
         ·exact False.elim (FQ.f1 frk1000 0 d0x0 d6x4)
       ·rcases step53 r (170) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 5 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d5x0)
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 0 wax0 g0x0 high.eq lm h.pay.floor d5x0 h.q.hv.2 h.cz wax1 h.q.hc d2x2 wax2 d1x1 d3x0 h.bi d6x0 d7x0 ζ
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 6 lm h.q.hv.2 h.q.hv.1 hg d7x2 d3x0 h.q.he.2)
         ·exact False.elim (FQ.f2 frk2000 4 un d4x0 d6x4)
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 p (304) with d5x0|d5x0
        ·rcases step53 T (340) with d6x0|d6x0
         ·rcases step53 k (213) with d7x0|d7x0
          ·exact False.elim (FQ.f11 frk11000 7 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 d1x1 d7x0 d5x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 1 wax0 g0x0 high.eq h.pay.floor d7x0 ie h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d1x1 h.bi d6x0 d4x0 d5x0 ζ
         ·rcases step53 k (213) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 2 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d3x0 high.w5 d1x1 h.bi d7x0 d4x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 3 wax0 g0x0 high.eq h.pay.floor d7x0 ie h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d3x0 d1x1 h.bi d4x0 d5x0 ζ
        ·rcases step53 k (213) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 4 wax0 g0x0 high.eq d5x0 ie h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d3x0 high.w5 d1x1 h.bi d6x0 d4x0 ζ
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 6 wax0 g0x0 high.eq h.pay.floor ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc d2x2 wax2 d3x0 d1x1 d7x0 h.bi ay d4x0 ζ
          ·rcases step53 T (347) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 7 wax0 g0x0 high.eq d6x0 ie h.q.hi h.cz wax1 h.q.hc d2x2 wax2 d7x0 d3x0 d1x1 ya h.bi d8x0 d4x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 8 wax0 g0x0 high.eq h.pay.floor d6x0 d8x0 ie h.q.hi h.cz wax1 h.q.hc d2x2 wax2 d7x0 d3x0 ya h.bi d4x0 ζ
       ·rcases step53 k (213) with d5x0|d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 8 wax0 high.eq g0x0 lm ie h.q.hv.1 d3x0 d6x0 d5x0 ay)
         ·rcases step53 r (172) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 9 lm ie h.q.hv.1 hg d6x0 d3x0 ya d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 5 wax0 g0x0 high.eq h.pay.floor d7x0 ie h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 high.w5 d1x1 h.bi d5x0 um ζ
        ·rcases step53 r (172) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 10 wax0 high.eq d5x0 hg d4x2 d6x0)
         ·rcases splitGap53 h.q.hp (by decide) (86) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 6 wax0 g0x0 high.eq h.pay.floor d6x0 d5x0 uv h.q.hi h.cz wax1 h.q.hc d4x0 d2x2 wax2 d1x1 d7x0 h.bi ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 7 wax0 g0x0 high.eq h.pay.floor d5x0 uv h.q.hi h.cz wax1 h.q.he.1 h.q.hc d4x0 d2x2 wax2 d7x0 d1x1 h.bi ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 11 high.eq lm h.q.hv.2 d0x1 h.q.hv.1 h.q.ha hg d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 8 wax0 g0x0 high.eq d3x0 h.q.hv.2 h.cz wax1 h.q.hc d1x2 wax2 ut d0x2 d0x3 d2x0 h.bi d0x0 high.w2 ζ
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 wax0 g0x0 high.eq ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc d1x2 wax2 d2x0 ut d0x3 h.bi d0x0 d3x0 ζ
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 5 d3x1 d4x0 ay)
       ·rcases step53 p (829) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 wax0 g0x0 high.eq ie d0x1 h.cz wax1 h.q.hc d1x2 wax2 d2x0 ut d3x3 h.bi d0x0 d6x0 d5x0 ζ
         ·exact False.elim (FQ.f1 frk1000 2 d6x1 d3x1)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 wax0 g0x0 high.eq d5x0 ie d0x1 h.q.hi h.cz wax1 h.q.hc d3x1 d1x2 wax2 d2x0 ut h.bi d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 12 wax0 g0x0 high.eq ie d0x1 h.q.hi h.cz wax1 h.q.hc d1x2 wax2 d2x0 ut d0x2 d3x3 h.bi d0x0 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (213) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 12 wax0 high.eq g0x0 lm d0x1 d2x0 d3x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 13 wax0 high.eq d3x0 h.q.hi h.cz wax1 h.q.hc d0x1 hg d1x2 wax2 ut d0x2 d0x3 h.bi d0x0 d2x0 ζ
     ·exact False.elim (FQ.f6 frk6000 0 d2x0 d2x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 15 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.hc d2x1 y7 wax0 d1x1 d3x0 h.bi high.w2 ζ
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 16 g0x0 high.eq lm h.pay.floor ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc d2x1 y7 d3x0 wax0 d1x1 h.bi d4x0 ζ
        ·rcases step53 k (277) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 17 g0x0 high.eq h.pay.floor ie h.q.hL h.cz h.q.hv.1 h.q.hc d2x1 y7 d3x0 high.w5 wax0 d1x1 h.bi d5x0 um ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 18 eq7 g0x0 high.eq h.pay.floor d5x0 uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc d4x0 d4x2 d2x1 y7 d1x1 h.bi ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 19 g0x0 high.eq ie h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x3 d2x0 h.bi d0x0 high.w2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 20 g0x0 high.eq ie h.q.hL d0x1 h.q.hi h.cz h.q.he.1 h.q.hc d1x1 y7 d2x0 ut wax0 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 21 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc d0x1 d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 22 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 22 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 23 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 d2x1 ge8 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 0 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 1 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc d0x1 wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 2 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 2 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 3 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 4 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz d0x1 h.q.hv.1 h.q.he.1 h.pay.pos y2 y ζ
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 5 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 y2 y d0x0 d2x1 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 6 g0x0 high.eq g0x1 ie h.q.hL d1x1 h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x3 h.bi d1x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 7 g0x0 g0x1 lm ie h.q.hL h.q.hi h.cz d1x1 y2 y d0x0 ut high.w5 d1x3 h.bi d1x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 8 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 8 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 9 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 10 g0x0 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz d0x1 h.q.he.1 h.pay.pos y2 y g0x1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 11 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.he.1 y2 y d0x0 g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 12 high.eq lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y2 y g0x0 g0x1 h.bi high.w2 ζ
theorem cashG128x68pba7eeb91ab:MixRules62 .psi 128 ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347:=by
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
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 3 z0x0 ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 z0x1 ut rb h.bi d0x0 h.limit d2x1 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x0 ez d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 z0x0 h.q.hv.2 d2x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 8 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 z0x0 ezr erz h.q.hL d5x1 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 12 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 14 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 16 z0x0 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 17 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 19 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d1x1 z0x1 d2x3 h.bi d3x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 z0x0 ez h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (FQ.f8 frk8000 5 z0x0 d3x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 21 z0x0 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 22 z0x0 ez erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 0 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 1 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 2 z0x0 ezr erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 4 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 hz.hw ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 7 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 8 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 4 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 11 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 0 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 1 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 ezr erz h.q.hL d3x1 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc d1x1 z0x1 d2x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 15 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 16 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 17 z0x0 ezr ez h.q.hv.2 h.q.hL h.q.hv.1 h.q.hc d1x1 z0x1 d1x2 ut rb h.bi d0x0 h.limit d2x1 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 18 z0x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 d1x2 ut d2x3 h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 19 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc d1x1 z0x1 d1x2 d2x3 h.bi h.limit h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 20 z0x0 ez h.q.hv.2 d2x2 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 d1x2 ut d2x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 z0x0 ezr ez h.q.hL h.q.hi un h.q.hc d1x1 z0x1 d1x2 rb d2x3 h.bi d0x0 h.limit h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 22 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d1x1 z0x1 d1x2 d2x3 h.bi h.limit h.q.he.2 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (66) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 z0x0 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 d3x0 h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr un h.q.hc d2x1 z0x1 d3x0 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 d1x1 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 6 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 2 z0x0 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d1x1 az h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 3 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 4 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 5 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 6 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 7 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 8 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 9 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 7 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 10 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 z0x0 d1x1 az h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 11 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d3x1 z0x0 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 12 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 13 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 14 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 15 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 17 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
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
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·rcases step53 p (5069) with d4x0|d4x0
       ·rcases step53 w (-1286) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 13 h.pay.floor h.q.hv.2 ie h.q.hv.1 h.q.ha h.q.hK d5x0 d4x0)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 14 d5x0 h.q.hv.2 h.q.hv.1 d6x0 h.q.hK d3x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 13 h.pay.floor z0x1 d1x1 h.q.hv.2 av h.q.hL h.cz hg d6x0 ut h.q.hK d0x0 cm d3x0 h.bi d2x0 h.q.he.2 ζ
       ·rcases step53 w (-1286) with d5x0|d5x0
        ·rcases step53 p (5073) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 15 lf h.q.hv.2 h.q.hv.1 h.q.hK d3x0 uk h.q.he.2 d5x0 d6x0 d2x0)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 18 z0x1 d1x1 lf h.q.hv.2 h.q.hL h.cz hg ut d7x0 h.q.hK d0x0 cm d3x0 h.bi d2x0 h.q.he.2 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x1 d1x1 lf h.q.hv.2 h.q.hL h.cz hg d7x0 ut d0x0 cm d3x0 h.bi d2x0 h.q.he.2 d5x0 ζ
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 14 d5x0 h.q.hv.2 h.q.hv.1 d6x0 h.q.hK d3x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 d4x0 z0x1 d1x1 h.q.hv.2 h.q.hL h.cz hg d6x0 ut h.q.hK d0x0 cm d3x0 h.bi d2x0 h.q.he.2 ζ
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 14 d4x0 h.pay.floor z0x1 d1x1 lf h.q.hv.2 av uv h.q.hL h.cz un h.q.hc d3x0 h.q.hK h.bi d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 15 d4x0 d4x1 h.pay.floor z0x1 d1x1 lf h.q.hv.2 av uv h.q.hL h.cz ut h.q.hK d0x0 h.bi d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 16 d4x0 h.pay.floor z0x1 d1x1 lf h.q.hv.2 av uv h.q.hL h.cz d4x1 ut h.q.hK d0x0 h.bi d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 17 h.pay.floor z0x1 d1x1 lf h.q.hv.2 av uv h.q.hL h.cz ut d4x0 d4x1 h.q.hK d0x0 h.bi d2x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 18 h.pay.floor z0x1 d1x1 d2x2 h.q.hv.2 h.q.hL h.cz h.q.ha h.pay.pos hg h.q.hK d0x0 cm h.bi d2x1 uk h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 21 z0x1 h.so ie uv h.q.hL d1x0 h.pay.pole.1 h.cz h.pay.pos hg d1x2 ut d0x0 cm h.bi h.q.he.2 ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 19 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg z0x0 cm h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 20 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg d1x2 z0x0 cm h.bi h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 22 z0x0 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg z0x1 d2x2 ut d0x0 cm h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 3 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 23 z0x0 d2x1 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d1x0 ut d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 0 z0x0 d2x0 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d2x1 ut d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 1 z0x0 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d0x0 h.bi h.q.he.2 ζ
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 21 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg z0x1 d2x2 cm h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 3 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 22 z0x0 d2x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d1x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 23 z0x0 d2x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d2x1 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 0 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi h.q.he.2 ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 3 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 2 her h.so uv h.q.hi h.pay.pole.1 h.cz d0x1 un h.pay.pos d1x2 z0x0 z0x2 cm h.bi gr h.q.he.2 ζ
    ·exact False.elim (FQ.f3 frk3000 4 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 frk3000 4 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 1 h.pay.floor her ie av uv h.q.hL h.b0 h.pay.pole.1 h.cz d1x1 d0x0 z0x2 cm h.bi gr h.q.he.2 hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 2 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x2 d0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 3 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz z0x1 d0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ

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
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 9 h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x1 wax1 hs d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 4 h.so ie uv h.q.hi h.cz hL h.q.hc h.pay.pos hg d3x1 wax1 ut hs d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 6 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 10 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 5 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 7 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 11 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 6 g0x0 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 8 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 12 g0x0 h.so av ue h.q.hi h.pay.pole.1 h.cz un h.q.hc h.pay.pos rv hs d0x0 d2x2 wax2 lmu2 h.bi h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 3 g0x0 hk ue h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax0 d2x2 wax2 h.bi d3x0 uk re d4x0 ζ
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 4 g0x0 d4x0 h.so h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hs wax0 d2x2 wax2 d6x0 h.bi d5x0 h.q.he.2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 5 g0x0 hk d6x0 h.so h.pay.pole.1 h.cz h.q.hc h.pay.pos wax0 d2x2 wax2 h.bi d3x0 d5x0 h.q.he.2 re ζ
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d5x1 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 7 g0x0 hk h.q.hv.2 ue h.cz h.q.hc h.pay.pos d5x0 d5x2 wax0 d2x2 wax2 d6x1 h.bi d3x0 uk h.q.he.2 ζ
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 8 g0x0 d3x0 h.so h.q.hv.2 h.pay.pole.1 h.cz h.q.hc h.pay.pos hs wax0 d2x2 wax2 d0x0 h.bi d4x0 d3x5 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 frk2000 9 vr d5x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 6 g0x0 d3x0 h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d5x0 hs wax0 d2x2 wax2 h.bi d3x5 h.q.he.2 ζ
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 13 y2 y h.so ie uv h.pay.pole.1 h.cz h.pay.pos g0x0 ut hs d0x0 d2x0 cm lmu2 h.bi d1x0 h.q.he.2 ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 7 y2 y h.so av ue h.q.hi h.pay.pole.1 h.cz h.q.ha un h.pay.pos g0x0 hs d2x0 d1x1 cm lmu h.bi h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 14 y2 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ut hs d1x0 d1x1 d2x0 cm h.bi h.q.he.2 ζ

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
   ·exact False.elim (FQ.f8 frk8000 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 9 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 9 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (115) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 16 wax0 high.eq h.so h.b0 h.q.hv.1 h.q.ha hg d3x0 d2x0)
      ·rcases step53 r (114) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 17 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d4x0)
       ·rcases step53 k (69) with d5x0|d5x0
        ·exact False.elim (FQ.f6 frk6000 1 wax0 d4x0 h.so h.q.hv.2 h.b0 h.q.hv.1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 7 d0x0 g0x0 d3x0 d4x0 d5x0 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.pay.pos d0x1 wax1 h.bi d1x0 h.q.he.2 ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 8 wax0 g0x0 d2x0 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos d4x0 d0x1 wax1 h.bi d3x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 10 wax0 g0x0 high.eq d2x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d0x1 wax1 h.bi d4x0 d3x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 11 wax0 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg d4x1 d0x1 wax1 h.bi d3x0 d1x0 h.q.he.2 ζ
       ·exact False.elim (FQ.f9 frk9000 0 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 hg d4x2 h.q.he.2)
      ·rcases step53 r (116) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 18 wax0 high.eq d3x1 hg d3x3 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 12 wax0 g0x0 d3x1 d3x0 high.eq d4x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d0x1 wax1 h.bi d1x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 13 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos hg d1x1 d1x2 d0x1 wax1 h.bi um h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 14 wax0 high.eq h.so av la h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x3 wax3 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 15 wax0 high.eq av la h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hc h.pay.pos hg wax2 d0x2 d2x0 d1x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 16 wax0 g0x0 high.eq h.so uv la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 d0x2 d2x0 d1x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 17 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos hg d1x1 d1x2 wax2 d0x2 h.bi um h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.modT (by decide) (46) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 18 wax0 g0x0 high.eq lm h.pay.floor av h.cz wax1 h.q.ha h.q.hc d2x2 wax2 d1x1 d4x0 h.bi d3x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 19 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d4x0 h.bi h.q.he.2 high.w2 ζ
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d3x4)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 20 wax0 g0x0 high.eq h.q.hv.2 d0x1 h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x2 d0x3 h.bi d0x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 21 wax0 g0x0 high.eq d2x0 av h.pay.pole.1 h.cz wax1 un h.q.hc d1x2 wax2 d0x2 d0x3 h.bi h.q.he.2 high.w2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 22 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc d0x1 d1x2 wax2 ut d0x3 h.bi d0x0 d2x0 h.q.he.2 ζ
     ·exact False.elim (FQ.f6 frk6000 0 d2x0 d2x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 23 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 0 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 1 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc d2x1 y7 wax0 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 2 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 3 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 4 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 5 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 6 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 d2x1 ge8 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 7 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 8 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 9 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 9 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 10 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 11 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz d0x1 h.q.hv.1 h.pay.pos y2 y ut h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 19 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d4x0 h.q.he.2)
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 T (99) with d6x0|d6x0
         ·rcases splitGap53 h.modT (by decide) (24) with d7x0|d7x0
          ·rcases step53 p (30) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 12 g0x0 high.eq g0x1 lm h.pay.floor h.q.hL h.cz y2 y d0x0 d4x0 d2x1 d7x0 d9x0 d3x0 d5x0 d8x0 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 13 g0x0 high.eq g0x1 lm d9x0 h.q.hL h.cz y2 y d0x0 d4x0 d2x1 d7x0 h.bi d3x0 d5x0 h.q.he.2 ζ
           ·rcases step53 b (0) with d9x0|d9x0
            ·rcases splitGap53 h.modT (by decide) (22) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 14 g0x0 high.eq g0x1 lm h.q.hL h.q.hi h.cz y2 y d0x0 d4x0 d2x1 d10x0 d9x0 d3x0 d5x0 h.q.he.2 ζ
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 15 g0x0 high.eq g0x1 lm h.pay.floor h.q.hL h.cz y2 y d0x0 d4x0 d10x0 d2x1 d9x0 d3x0 d5x0 h.q.he.2 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 16 g0x0 high.eq g0x1 lm d9x0 d8x0 h.q.hL h.cz y2 y d0x0 d4x0 d2x1 h.bi d3x0 d5x0 h.q.he.2 ζ
          ·exact False.elim (FQ.f2 frk2000 10 un d7x0 d6x0)
         ·rcases step53 k (180) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 20 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d0x0 d7x0)
          ·rcases step53 p (27) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 17 g0x0 high.eq g0x1 lm h.pay.floor d7x0 d6x0 h.q.hL h.cz y2 y d4x0 d9x0 d3x0 d5x0 h.q.he.2 d8x0 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 18 g0x0 high.eq g0x1 lm h.pay.floor d9x0 d7x0 h.q.hL h.cz y2 y d4x0 d2x1 h.bi d3x0 d5x0 h.q.he.2 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 19 g0x0 high.eq g0x1 lm h.pay.floor d8x0 d6x0 h.q.hL h.cz y2 y d0x0 d4x0 h.bi d3x0 d5x0 h.q.he.2 ζ
        ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 21 g0x0 lm h.q.hv.2 h.q.hv.1 d5x2 d6x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 20 g0x0 high.eq g0x1 h.pay.floor h.q.hv.2 ie h.q.hL h.cz y2 y d0x0 d6x0 high.w5 d2x1 h.bi d3x0 um ζ
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d3x4)
    ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 19 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d2x0 h.q.he.2)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 21 g0x0 high.eq g0x1 lm h.q.hL h.cz y2 y d0x0 d2x0 ut d1x3 h.bi d1x0 d4x0 d3x0 high.w2 ζ
       ·rcases step53 p (158) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 22 g0x0 high.eq g0x1 h.q.hv.2 h.q.hL d1x1 h.cz h.q.hv.1 y2 y d0x0 ut d1x3 h.bi d1x0 h.q.he.2 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 23 g0x0 high.eq g0x1 d4x0 d5x0 h.q.hv.2 h.q.hL h.cz y2 y d0x0 ut d1x2 h.bi d1x0 d3x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 0 g0x0 d3x1 d3x0 high.eq g0x1 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz y2 y d0x0 d1x3 h.bi d3x5 h.q.he.2 high.w2 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (181) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 22 high.eq g0x0 lm d1x1 d0x0 d4x0 d2x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 1 g0x0 high.eq g0x1 lm d5x0 h.q.hL h.q.hi h.cz h.q.ha y2 y ut d1x3 d3x0 d1x0 d2x0 h.q.he.2 ζ
       ·exact False.elim (FQ.f3 frk3000 5 d4x0 d1x1 d2x0 h.q.he.2)
      ·exact False.elim (FQ.f4 frk4000 0 d3x0 d1x1 h.bi d2x0 h.q.he.2)
     ·exact False.elim (FQ.f6 frk6000 0 d2x0 d2x1 h.q.hi d1x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 2 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 3 g0x0 high.eq g0x1 lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 4 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y g0x1 ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 5 d0x0 g0x0 high.eq lm h.so av la h.q.hi h.b0 h.cz d0x1 h.pay.pos y2 y g0x1 ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 6 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha y2 y d0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 7 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos y2 y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
theorem cashG32x68p0e0e53e45e:MixRules62 .psi 32 ⟨1718283214,1180940685,-1708518186,407884523,945335809,1353204332,-303314041,0,91192342,5000,27539021,39592624,-527983765,100,63321523,0,20029710⟩ 15739381:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 10 ezr erz kwz h.q.hi h.pay.pole.1 h.cz z0x1 z0x3 d0x3 h.q.hr h.q.he.1 h.q.hc h.pay.pos h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 11 ezr erz kwz h.q.hi h.pay.pole.1 z0x1 z0x3 h.q.hr h.q.he.1 h.q.hc h.pay.pos d0x3 d0x4 h.bi uk ζ
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d2x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 9 z0x0 d1x0 ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 d3x1 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 10 z0x0 d1x0 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 ut d2x0 h.limit d2x1 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d2x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 11 z0x0 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 13 z0x0 h.q.hv.2 erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 14 z0x0 h.q.hv.2 d2x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d2x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 d1x0 ezr erz h.q.hL h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 d2x3 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 20 z0x0 h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d2x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 d1x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 22 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 d1x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 d1x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 d1x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (FQ.f7 frk7000 0 z0x0 d3x0 d1x0 h.q.hv.2 d2x2 h.q.he.1 vr vw)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d2x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 1 z0x0 d1x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 22 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 1 z0x0 d1x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 3 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 1 z0x0 d1x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 1 z0x0 d1x0 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (FQ.f7 frk7000 0 z0x0 d3x0 d1x0 h.q.hv.2 d2x2 h.q.he.1 vr vw)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 4 z0x0 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 d2x1 h.bi ζ
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d2x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 5 z0x0 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d3x1 d1x0 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 6 z0x0 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc d0x1 z0x1 d1x0 h.bi h.limit d2x1 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d2x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 11 z0x0 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 ezr h.q.hv.2 erz h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 14 z0x0 h.q.hv.2 d2x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d2x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 8 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 d2x3 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 20 z0x0 h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d2x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 9 z0x0 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 22 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 10 z0x0 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 11 z0x0 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 12 z0x0 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 13 z0x0 d3x1 d3x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr d0x1 z0x1 d1x0 d2x3 h.bi d3x5 ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d2x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 14 z0x0 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 22 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 15 z0x0 erz h.q.hL d4x1 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 3 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 z0x0 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d2x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 17 z0x0 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x3 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d2x0 h.limit ζ
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 18 z0x0 d3x1 d3x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr d0x1 z0x1 d2x3 h.bi d3x5 vw ζ
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d2x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 19 z0x0 d1x0 ezr erz h.q.hL h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 d0x2 d3x1 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 20 z0x0 d1x0 h.so h.q.hv.2 h.q.hL h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 d0x2 ut d2x0 h.limit d2x1 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 21 z0x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d0x2 ut d2x3 h.bi d2x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 22 z0x0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d0x2 ut d2x3 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 23 z0x0 h.q.hv.2 d2x2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d0x2 ut d2x3 h.bi d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 0 z0x0 d1x0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 un h.q.he.1 h.q.hc d0x1 z0x1 d0x2 d2x3 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 1 z0x0 d1x0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 un h.q.he.1 h.q.hc d0x1 z0x1 d0x2 d2x3 h.bi h.limit ζ
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 2 z0x0 h.pay.floor ezr av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 d0x2 d2x1 h.bi ζ
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 3 z0x0 ezr d2x1 h.q.hv.2 erz h.q.hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc d0x1 z0x1 d0x2 d1x0 az h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 4 z0x0 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 un h.q.he.1 h.q.hc d0x1 z0x1 d0x2 d1x0 h.bi h.limit d2x1 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 21 z0x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d0x2 ut d2x3 h.bi d2x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 22 z0x0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d0x2 ut d2x3 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 23 z0x0 h.q.hv.2 d2x2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d0x2 ut d2x3 h.bi d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 5 z0x0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 un h.q.he.1 h.q.hc d0x1 z0x1 d0x2 d1x0 d2x3 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 6 z0x0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 un h.q.he.1 h.q.hc d0x1 z0x1 d0x2 d1x0 d2x3 h.bi h.limit ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
   ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 7 z0x0 d2x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 ut az h.bi d1x0 ζ
    ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 8 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d2x0 h.bi d1x0 ζ
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 9 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d2x1 h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d1x1 ut z0x0 rb h.bi d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 10 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 z0x0 d1x1 h.bi ζ
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 h.q.hv.2 uv h.q.hL kwz h.cz h.q.he.1 h.q.hc h.pay.pos d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 14 h.q.hv.2 uv h.q.hL kwz h.q.he.1 h.q.hc h.pay.pos d0x1 d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 d0x1 h.q.hv.2 uv h.q.hL kwz h.cz h.q.he.1 h.q.hc h.pay.pos kz ut z0x1 d0x0 h.bi uk ζ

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 8 h.pay.floor z0x1 d1x1 h.q.hv.2 ie av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.pay.pos hg d0x0 cm h.bi uk ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 11 z0x1 h.so ie h.q.hL d1x0 h.q.hi h.cz h.q.he.1 h.pay.pos hg d1x2 ut d0x0 cm h.bi um ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 9 z0x1 d1x1 d0x0 h.so ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.pay.pos hg z0x0 cm h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 10 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg d1x2 z0x0 cm h.bi ζ
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 12 z0x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos hg z0x1 d1x2 ut d2x0 cm h.bi um ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 11 z0x0 d2x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x1 d1x2 cm h.bi ζ
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 4 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 13 z0x0 d2x1 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 d0x0 ut d1x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 14 z0x0 d2x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 ut d1x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 15 z0x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d1x0 h.bi um ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 4 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 12 z0x0 d2x1 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d0x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 13 z0x0 d2x0 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 14 z0x0 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi ζ
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 16 h.so ie h.q.hi h.cz d0x1 h.q.he.1 h.pay.pos hg d0x2 z0x0 ut z0x2 cm h.bi gr um ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 15 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz d0x1 ut d0x0 z0x2 cm h.bi gr um hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 16 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz z0x2 d0x1 ut z0x0 cm h.bi gr um hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 17 h.pay.floor her ie av uv h.q.hL h.b0 h.cz z0x1 d0x1 ut z0x0 cm h.bi gr um hw ζ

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
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 15 h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x1 wax1 hs d0x0 h.bi d2x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 18 h.so ie h.q.hi h.cz hL h.q.he.1 h.q.hc h.pay.pos hg d2x1 wax1 ut hs d0x0 h.bi d2x0 um ζ
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 16 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 ζ
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 19 h.so ie h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 ut hs d0x0 h.bi d2x0 um ζ
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 17 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 ζ
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 20 h.so ie h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 ut hs wax3 d0x0 h.bi d2x0 um ζ
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 18 g0x0 h.so ie h.q.hi h.pay.pole.1 h.cz h.q.ha un h.q.he.1 h.q.hc h.pay.pos ur hs d0x0 d2x2 wax2 lmu2 h.bi ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 17 g0x0 h.so ie h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.pay.pos ur hs wax0 d2x2 wax2 h.bi ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 8 y2 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 9 y2 y h.so ie av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 ur hs d0x0 d1x0 cm lmu2 h.bi ζ
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 10 y2 y h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 hs d1x0 d0x0 cm lmu2 lmu h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 19 y2 y h.so ie h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos g0x0 rv ur hs d0x0 d1x0 cm lmu2 h.bi ζ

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
   ·exact False.elim (FQ.f8 frk8000 10 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 11 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 21 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
    ·rcases step53 r (28) with d2x0|d2x0
     ·exact False.elim (FQ.f8 frk8000 12 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 22 wax0 high.eq d2x0 h.so av la h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg d0x1 wax1 ut d1x0 ζ
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 18 wax0 g0x0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos d0x1 wax1 d1x0 h.bi d2x0 ζ
     ·rcases step53 r (30) with d3x0|d3x0
      ·exact False.elim (FQ.f9 frk9000 1 wax0 high.eq h.so ie h.b0 h.q.hv.1 d2x2 hg d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 19 wax0 g0x0 d3x0 h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d2x0 d2x1 d0x1 wax1 h.bi ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 23 wax0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d0x3 wax3 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact False.elim (FQ.f9 frk9000 2 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
     ·exact False.elim (FQ.f9 frk9000 3 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d2x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 0 wax0 high.eq d1x0 la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 d0x2 d3x0 d4x0 d2x0 ζ
       ·exact False.elim (FQ.f6 frk6000 2 wax0 high.eq d4x1 hg d4x3 d3x0 h.q.he.2)
      ·rcases step53 w (42) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 20 wax0 g0x0 ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d3x0 h.bi d2x0 d4x0 ζ
       ·rcases step53 k (21) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 21 wax0 g0x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos wax2 d0x2 d3x0 d5x0 d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 22 wax0 g0x0 d5x0 d4x0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 d0x2 h.bi d2x0 ζ
     ·rcases step53 k (21) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact False.elim (FQ.f9 frk9000 4 wax0 high.eq h.so ie h.b0 h.q.hv.1 d2x2 hg d3x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 1 wax0 high.eq d4x0 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos d2x1 d2x2 hg wax2 d0x2 d3x0 um ζ
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (FQ.f1 frk1000 0 d2x1 d4x0)
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d2x1 d5x0)
        ·rcases step53 r (24) with d6x0|d6x0
         ·exact False.elim (FQ.f5 frk5000 0 wax0 high.eq d3x0 d2x2 hg d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 2 wax0 g0x0 high.eq d3x0 d6x0 h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d5x1 h.bi d4x1 um ζ
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 wax0 g0x0 lm av h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos d0x2 wax2 d2x1 d3x0 h.bi h.q.he.2 high.w2 ζ
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (10) with d5x0|d5x0
        ·rcases step53 p (18) with d6x0|d6x0
         ·rcases step53 a (1) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x10:=0) frk11000 23 wax0 high.eq g0x0 h.q.hi un h.q.he.1 d3x0 d2x1 d5x0 d6x0 d7x0)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·exact False.elim (FQ.f2 frk2000 11 d7x0 d8x0 ay)
           ·rcases step53 k (26) with d9x0|d9x0
            ·exact False.elim (FQ.f11 frk11001 0 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 d2x1 d5x0 d9x0 d6x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 4 wax0 g0x0 high.eq d9x0 ie h.q.hi h.cz wax1 h.q.hc d0x2 wax2 high.w5 d2x1 d5x0 h.bi d4x0 d6x0 ζ
         ·rcases step53 k (26) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 5 wax0 g0x0 high.eq ie h.cz wax1 h.q.hv.1 h.q.hc d0x2 wax2 d3x0 high.w5 d2x1 d5x0 h.bi d7x0 d4x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 6 wax0 g0x0 high.eq d7x0 ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d3x0 d2x1 d5x0 h.bi d4x0 ζ
        ·rcases step53 k (26) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 wax0 g0x0 high.eq ie h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos d0x2 wax2 d3x0 high.w5 d2x1 h.bi d6x0 d4x0 ζ
         ·rcases step53 T (46) with d7x0|d7x0
          ·rcases splitGap53 h.modT (by decide) (11) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 8 wax0 g0x0 high.eq d6x0 ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d3x0 d2x1 d8x0 h.bi d4x0 ζ
           ·exact False.elim (FQ.f2 frk2000 12 un d8x0 d7x0)
          ·rcases splitGap53 h.modT (by decide) (11) with d8x0|d8x0
           ·exact False.elim (FQ.f2 frk2000 13 d7x0 d8x0 d4x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 wax0 g0x0 high.eq h.pay.floor d6x0 ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d3x0 d8x0 h.bi d4x0 ζ
       ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 10 wax0 g0x0 high.eq lm ie uv h.cz wax1 h.q.hc h.pay.pos d4x0 d4x2 d0x2 wax2 d2x1 d5x0 h.bi ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 11 wax0 g0x0 high.eq h.pay.floor ie uv h.cz wax1 h.q.he.1 h.q.hc d4x0 d0x2 wax2 d5x0 high.w5 d2x1 h.bi ζ
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 12 wax0 g0x0 high.eq ie h.cz wax1 h.q.ha h.q.hv.1 h.q.hc d0x2 wax2 ut d1x3 d2x0 h.bi d1x0 high.w2 ζ
     ·rcases step53 p (79) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 13 wax0 g0x0 high.eq ie d1x1 h.cz wax1 h.q.hc d0x2 wax2 d2x0 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 1 wax0 d4x0 high.eq g0x0 d4x1 h.q.hv.2 ie d2x0 d1x3 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 14 wax0 g0x0 high.eq d3x0 ie d1x1 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d2x0 ut h.bi d1x0 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 15 wax0 g0x0 high.eq lm h.q.hi h.cz wax1 h.q.ha h.q.hc d1x1 d0x2 wax2 ut d1x3 h.bi d1x0 d2x0 ζ
     ·exact False.elim (FQ.f6 frk6000 0 d2x0 d2x1 h.q.hi d1x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d0x2 wax2 ut d1x1 d1x3 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d0x2 wax2 ut d1x1 d1x3 h.bi d1x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc d0x1 y7 wax0 d2x1 h.bi high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 18 g0x0 high.eq ie h.q.hL d1x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc d0x1 y7 ut wax0 d1x3 h.bi d1x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 19 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc d1x1 d0x1 y7 ut high.w5 wax0 d1x3 h.bi d1x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d0x1 y7 ut wax0 d1x1 d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d0x1 y7 ut wax0 d1x1 d1x3 h.bi d1x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 21 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 d2x1 ge8 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 22 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 23 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc d0x1 wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 0 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 0 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 1 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 2 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz d0x1 h.q.hv.1 h.q.he.1 h.pay.pos y2 y ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 3 g0x0 high.eq g0x1 lm ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y2 y d0x0 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 4 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 5 g0x0 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz d0x1 h.q.he.1 h.pay.pos y2 y g0x1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 6 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz un h.q.he.1 y2 y d0x0 g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 7 high.eq lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y2 y g0x1 cm h.bi high.w2 ζ
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
