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
private noncomputable def fr15:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1652568929 (.sub (.v 0) (.v 1))) (.mul 1202857080 (.v 1))) (.mul (-1729251902) (.v 2))) (.mul 359443572 (.v 3))) (.mul 1010838356 (.sub (.v 4) (.v 5)))) (.mul (-1370265928) (.v 6))) (.mul (-250794897) (.sub (.v 7) (.v 5)))) (.mul 23862469 (.v 8))) (.mul 27849232 (.v 9))) (.mul 40594046 (.v 10))) (.mul 100 (.v 11))) (.mul 55782106 (.v 12))) (.mul 5249180 (.v 13))) (.mul 46951184 (.v 14))) (.k 0)
private noncomputable def fr16:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 128)) (.v 14)
private noncomputable def fr18:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr19:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr20:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fr21:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr22:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr23:FQ.R:=.le (.k (-128)) (.v 12)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr25:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def fr26:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fr27:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr28:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr29:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr30:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr31:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr32:FQ.R:=.le (.add (.sub (.v 2) (.mul 2 (.v 1))) (.k 1)) (.v 0)
private noncomputable def fr33:FQ.R:=.le (.v 0) (.sub (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr34:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr37:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr38:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr40:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr41:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr42:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr46:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr47:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr48:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr53:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def fr54:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr55:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr56:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 128)
private noncomputable def fr57:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr58:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr60:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr61:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr62:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr64:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr65:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr66:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr67:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr68:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr69:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 66))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr71:FQ.R:=.le (.mul 4 (.add (.k 66) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr72:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 128))
private noncomputable def fr73:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 128))
private noncomputable def fr74:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def fr75:FQ.R:=.le (.mul (-8) (.k 128)) (.v 13)
private noncomputable def fr76:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr77:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr78:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr79:FQ.R:=.le (.mul (-12) (.k 128)) (.v 13)
private noncomputable def fr80:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr81:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr82:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fr83:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr84:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr85:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-128))
private noncomputable def fr86:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr87:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr88:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fr89:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr90:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr91:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr92:FQ.R:=.le (.k (-128)) (.v 13)
private noncomputable def fr93:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr94:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def fr95:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1652568929 (.sub (.v 0) (.v 1))) (.mul 1202857080 (.v 1))) (.mul (-1729251902) (.v 2))) (.mul 359443572 (.v 3))) (.mul 1010838356 (.sub (.v 4) (.v 5)))) (.mul (-1370265928) (.v 6))) (.mul (-250794897) (.sub (.v 7) (.v 5)))) (.mul 23862469 (.v 8))) (.mul 5000 (.v 6))) (.mul 27849232 (.v 9))) (.mul 40594046 (.v 10))) (.mul (-552072147) (.v 11))) (.mul 100 (.v 12))) (.mul 55782106 (.v 13))) (.mul 5249180 (.v 14))) (.mul 46951184 (.v 15))) (.k 0)
private noncomputable def fr96:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr97:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def fr98:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr99:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr100:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr101:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr102:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)
private noncomputable def fr103:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.k 128)) (.v 0)
private noncomputable def fr105:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr106:FQ.R:=.le (.mul 2 (.k 128)) (.v 11)
private noncomputable def fr107:FQ.R:=.eq (.v 11) (.mul 3 (.k 128))
private noncomputable def fr108:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr109:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr110:FQ.R:=.le (.mul 4 (.k 128)) (.v 11)
private noncomputable def fr111:FQ.R:=.le (.mul 4 (.k 128)) (.v 8)
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr113:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fr114:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fr115:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr116:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 128))) (.v 14)
private noncomputable def fr117:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr118:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 128))
private noncomputable def fr119:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr120:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr121:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr122:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def fr123:FQ.R:=.le (.mul 5 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr124:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr125:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def fr126:FQ.R:=.le (.mul (-5) (.k 128)) (.v 14)
private noncomputable def fr127:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr128:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr129:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fr130:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr131:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fr132:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fr133:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr134:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def fr135:FQ.R:=.le (.mul 0 (.k 128)) (.v 15)
private noncomputable def fr136:FQ.R:=.le (.mul 2 (.k 128)) (.v 13)
private noncomputable def fr137:FQ.R:=.le (.mul 2 (.k 128)) (.v 14)
private noncomputable def fr138:FQ.R:=.le (.v 17) (.mul 2 (.k 128))
private noncomputable def fr139:FQ.R:=.le (.v 16) (.mul 2 (.k 128))
private noncomputable def fr140:FQ.R:=.le (.v 1) (.mul 2 (.k 128))
private noncomputable def fr141:FQ.R:=.le (.mul 9 (.k 128)) (.v 14)
private noncomputable def fr142:FQ.R:=.le (.v 17) (.mul 3 (.k 128))
private noncomputable def fr143:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def fr144:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 128))
private noncomputable def fr145:FQ.R:=.le (.v 1) (.mul 3 (.k 128))
private noncomputable def fr146:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr147:FQ.R:=.le (.mul 6 (.k 128)) (.v 15)
private noncomputable def fr148:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def fr149:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr150:FQ.R:=.le (.mul 4 (.k 128)) (.v 13)
private noncomputable def fr151:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr152:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr153:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr154:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr155:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr156:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr157:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr158:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr159:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr160:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr161:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr162:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr163:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr164:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr165:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr166:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr167:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 13)
private noncomputable def fr168:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr169:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr170:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 128))
private noncomputable def fr171:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr172:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr173:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def fr174:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def fr175:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr176:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 128))
private noncomputable def fr178:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr179:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr180:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr181:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr182:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr183:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 128))
private noncomputable def fr184:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr185:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr186:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr187:FQ.R:=.le (.mul (-9) (.k 128)) (.v 14)
private noncomputable def fr188:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 128))
private noncomputable def fr189:FQ.R:=.le (.v 4) (.k 115)
private noncomputable def fr190:FQ.R:=.le (.v 4) (.k 114)
private noncomputable def fr191:FQ.R:=.le (.add (.k 114) (.k 1)) (.v 4)
private noncomputable def fr192:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fr193:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 128))
private noncomputable def fr194:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fr195:FQ.R:=.le (.add (.k 115) (.k 1)) (.v 4)
private noncomputable def fr196:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr197:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr198:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr199:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 128))
private noncomputable def fr200:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr201:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr202:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fr203:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 8)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr204:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr205:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 128))
private noncomputable def fr206:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr207:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr208:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fr209:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr210:FQ.R:=.le (.v 1) (.k 116)
private noncomputable def fr211:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr212:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def fr213:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 128))
private noncomputable def fr214:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fr215:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 128))
private noncomputable def fr216:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def fr217:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr218:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 128))
private noncomputable def fr219:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr220:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def fr221:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 46))
private noncomputable def fr222:FQ.R:=.le (.mul 4 (.add (.k 46) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr223:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr225:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr226:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr227:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def fr228:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fr229:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr230:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr231:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr232:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr233:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr234:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr235:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr236:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr237:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr238:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def fr239:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr240:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr241:FQ.R:=.eq (.v 11) (.mul 2 (.k 128))
private noncomputable def fr242:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 128))
private noncomputable def fr243:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 128))
private noncomputable def fr244:FQ.R:=.eq (.v 4) (.mul 2 (.k 128))
private noncomputable def fr245:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr246:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr247:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def fr248:FQ.R:=.le (.mul 11 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr249:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr250:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 24))
private noncomputable def fr251:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr252:FQ.R:=.le (.v 9) (.k 30)
private noncomputable def fr253:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr254:FQ.R:=.le (.add (.k 30) (.k 1)) (.v 9)
private noncomputable def fr255:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr256:FQ.R:=.le (.v 1) (.k 99)
private noncomputable def fr257:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr258:FQ.R:=.eq (.v 6) (.mul 2 (.k 128))
private noncomputable def fr259:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr260:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr261:FQ.R:=.le (.mul 11 (.k 128)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr262:FQ.R:=.le (.v 2) (.k 180)
private noncomputable def fr263:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 3)
private noncomputable def fr264:FQ.R:=.le (.add (.k 99) (.k 1)) (.v 10)
private noncomputable def fr265:FQ.R:=.le (.v 9) (.k 27)
private noncomputable def fr266:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 9)
private noncomputable def fr267:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr268:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 85))
private noncomputable def fr269:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr270:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr271:FQ.R:=.le (.v 9) (.k 158)
private noncomputable def fr272:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr273:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def fr274:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr275:FQ.R:=.le (.v 2) (.k 181)
private noncomputable def fr276:FQ.R:=.le (.add (.k 181) (.k 1)) (.v 3)
private noncomputable def fr277:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr278:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr279:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr280:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 128))
private noncomputable def fr281:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 128))
private noncomputable def fr282:FQ.R:=.le (.mul 17 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr283:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1657952138 (.sub (.v 0) (.v 1))) (.mul 1201061724 (.v 1))) (.mul (-1727553429) (.v 2))) (.mul 359060891 (.v 3))) (.mul 1009823378 (.sub (.v 4) (.v 5)))) (.mul (-1368868269) (.v 6))) (.mul (-259358070) (.sub (.v 7) (.v 5)))) (.mul 34320828 (.v 8))) (.mul 27823820 (.v 9))) (.mul 40557009 (.v 10))) (.mul 100 (.v 11))) (.mul 55864744 (.v 12))) (.mul 6607379 (.v 13))) (.mul 45017381 (.v 14))) (.k 0)
private noncomputable def fr284:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1657952138 (.sub (.v 0) (.v 1))) (.mul 1201061724 (.v 1))) (.mul (-1727553429) (.v 2))) (.mul 359060891 (.v 3))) (.mul 1009823378 (.sub (.v 4) (.v 5)))) (.mul (-1368868269) (.v 6))) (.mul (-259358070) (.sub (.v 7) (.v 5)))) (.mul 34320828 (.v 8))) (.mul 1675659434 (.v 6))) (.mul 27823820 (.v 9))) (.mul 40557009 (.v 10))) (.mul (-553023672) (.v 11))) (.mul 100 (.v 12))) (.mul 55864744 (.v 13))) (.mul 6607379 (.v 14))) (.mul 45017381 (.v 15))) (.k 0)
private noncomputable def fr285:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr286:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr287:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr288:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 57))
private noncomputable def fr289:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr290:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr291:FQ.R:=.le (.mul 2 (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr292:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr293:FQ.R:=.le (.v 7) (.k 141)
private noncomputable def fr294:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 7)
private noncomputable def fr295:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fr296:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fr297:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def fr298:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fr299:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 42))
private noncomputable def fr300:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr301:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 42))
private noncomputable def fr302:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fr303:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fr304:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 43))
private noncomputable def fr305:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr306:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 128))
private noncomputable def fr307:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr308:FQ.R:=.eq (.v 7) (.k 128)
private noncomputable def fr309:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 8))
private noncomputable def fr310:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 6))
private noncomputable def fr311:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 42))
private noncomputable def fr312:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr313:FQ.R:=.le (.v 6) (.k 373)
private noncomputable def fr314:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def fr315:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1680286798 (.sub (.v 0) (.v 1))) (.mul 1193612884 (.v 1))) (.mul (-1720506552) (.v 2))) (.mul 365671594 (.v 3))) (.mul 997413861 (.sub (.v 4) (.v 5)))) (.mul 707370391 (.v 6))) (.mul (-290035470) (.sub (.v 7) (.v 5)))) (.mul 59742782 (.v 8))) (.mul 27718387 (.v 9))) (.mul 38729519 (.v 10))) (.mul 100 (.v 11))) (.mul 50382760 (.v 12))) (.mul 12309596 (.v 13))) (.mul 35580081 (.v 14))) (.k 0)
private noncomputable def fr316:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr317:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def fr318:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr319:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr320:FQ.R:=.le (.k (-64)) (.v 12)
private noncomputable def fr321:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def fr322:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fr323:FQ.R:=.le (.v 7) (.k (-1))
private noncomputable def fr324:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr325:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr326:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 34))
private noncomputable def fr327:FQ.R:=.le (.v 3) (.k 15)
private noncomputable def fr328:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 3)
private noncomputable def fr329:FQ.R:=.le (.mul 4 (.add (.k 34) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr330:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr331:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fr332:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def fr333:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr334:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def fr335:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr336:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr337:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-64))
private noncomputable def fr338:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr339:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr340:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr341:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr342:FQ.R:=.le (.k (-64)) (.v 13)
private noncomputable def fr343:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fr344:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1680286798 (.sub (.v 0) (.v 1))) (.mul 1193612884 (.v 1))) (.mul (-1720506552) (.v 2))) (.mul 365671594 (.v 3))) (.mul 997413861 (.sub (.v 4) (.v 5)))) (.mul 707370391 (.v 6))) (.mul (-290035470) (.sub (.v 7) (.v 5)))) (.mul 59742782 (.v 8))) (.mul 5000 (.v 6))) (.mul 27718387 (.v 9))) (.mul 38729519 (.v 10))) (.mul (-525791882) (.v 11))) (.mul 100 (.v 12))) (.mul 50382760 (.v 13))) (.mul 12309596 (.v 14))) (.mul 35580081 (.v 15))) (.k 0)
private noncomputable def fr345:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fr346:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def fr347:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr348:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr349:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr350:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def fr351:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr352:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr353:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr354:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fr355:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr356:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 14)
private noncomputable def fr357:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def fr358:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr359:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr360:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr361:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr362:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr363:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def fr364:FQ.R:=.le (.mul (-5) (.k 64)) (.v 14)
private noncomputable def fr365:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr366:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr367:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fr368:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def fr369:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def fr370:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr371:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def fr372:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr373:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr374:FQ.R:=.le (.v 1) (.mul 2 (.k 64))
private noncomputable def fr375:FQ.R:=.le (.mul 9 (.k 64)) (.v 14)
private noncomputable def fr376:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def fr377:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fr378:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr379:FQ.R:=.le (.v 1) (.mul 3 (.k 64))
private noncomputable def fr380:FQ.R:=.le (.mul 6 (.k 64)) (.v 15)
private noncomputable def fr381:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def fr382:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def fr383:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr384:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr385:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr386:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr387:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr388:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr389:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def fr390:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr391:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr392:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr393:FQ.R:=.le (.mul (-9) (.k 64)) (.v 14)
private noncomputable def fr394:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr395:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def fr396:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def fr397:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def fr398:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def fr399:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr400:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fr401:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr402:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr403:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr404:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr405:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fr406:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr407:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr408:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 64))
private noncomputable def fr409:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr410:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr411:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 22))
private noncomputable def fr412:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr413:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr414:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr415:FQ.R:=.le (.v 4) (.k 46)
private noncomputable def fr416:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def fr417:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr418:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr419:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr420:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr421:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr422:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def fr423:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 23))
private noncomputable def fr424:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr425:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr426:FQ.R:=.le (.mul 4 (.add (.k 23) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr427:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def fr428:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 64))
private noncomputable def fr429:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def fr430:FQ.R:=.eq (.v 9) (.k 64)
private noncomputable def fr431:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5))
private noncomputable def fr432:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 6)
private noncomputable def fr433:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr434:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 7)
private noncomputable def fr435:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 21))
private noncomputable def fr436:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 24))
private noncomputable def fr437:FQ.R:=.le (.v 7) (.k 26)
private noncomputable def fr438:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr439:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr440:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def fr441:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fr442:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fr443:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr444:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr445:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr446:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def fr447:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr448:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 4)) (.v 6)
private noncomputable def fr449:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 2)
private noncomputable def fr450:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 21))
private noncomputable def fr451:FQ.R:=.le (.v 6) (.k 14)
private noncomputable def fr452:FQ.R:=.le (.v 9) (.k 18)
private noncomputable def fr453:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr454:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 9)
private noncomputable def fr455:FQ.R:=.le (.mul 4 (.add (.k 23) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr456:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr457:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr458:FQ.R:=.le (.v 7) (.k 48)
private noncomputable def fr459:FQ.R:=.le (.v 8) (.k 84)
private noncomputable def fr460:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr461:FQ.R:=.le (.v 10) (.k 84)
private noncomputable def fr462:FQ.R:=.le (.v 9) (.k 48)
private noncomputable def fr463:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr464:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr465:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr466:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr467:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 22))
private noncomputable def fr468:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr469:FQ.R:=.le (.mul 4 (.add (.k 22) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr470:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr471:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 9)
private noncomputable def fr472:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr473:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr474:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr475:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr476:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fr477:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr478:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr479:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr480:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 6 (.k 64))
private noncomputable def fr481:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 0)
private noncomputable def fr482:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr483:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr484:FQ.R:=.le (.v 1) (.k 44)
private noncomputable def fr485:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr486:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr487:FQ.R:=.le (.v 6) (.k 158)
private noncomputable def fr488:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr489:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr490:FQ.R:=.le (.mul (-8) (.k 64)) (.v 14)
private noncomputable def fr491:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 55))
private noncomputable def fr492:FQ.R:=.le (.mul 4 (.add (.k 55) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr493:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 64))
private noncomputable def fr494:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr495:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def fr496:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def fr497:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def fr498:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr499:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr500:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc1000:List FQ.C:=[⟨[fr18,fr19],[1,1]⟩,⟨[fr103,fr104],[1,1]⟩,⟨[fr347,fr348],[1,1]⟩]
private theorem frk1000:FQ.allOk 1 frc1000=true:=by decide +kernel
@[reducible] private noncomputable def frc2000:List FQ.C:=[⟨[fr132,fr133,fr134],[4,1,1]⟩,⟨[fr132,fr133,fr140],[4,1,1]⟩,⟨[fr132,fr133,fr145],[4,1,1]⟩,⟨[fr18,fr160,fr161],[1,1,1]⟩,⟨[fr5,fr255,fr256],[2,1,1]⟩,⟨[fr289,fr290,fr19],[1,1,2]⟩,⟨[fr367,fr133,fr368],[4,1,1]⟩,⟨[fr367,fr133,fr374],[4,1,1]⟩,⟨[fr367,fr133,fr379],[4,1,1]⟩,⟨[fr5,fr455,fr251],[2,1,1]⟩]
private theorem frk2000:FQ.allOk 2 frc2000=true:=by decide +kernel
@[reducible] private noncomputable def frc3000:List FQ.C:=[⟨[fr32,fr33],[1,1]⟩,⟨[fr112,fr113],[1,1]⟩,⟨[fr118,fr119],[1,1]⟩,⟨[fr155,fr277,fr251,fr278],[2,1,1,3]⟩,⟨[fr353,fr354],[1,1]⟩,⟨[fr357,fr358],[1,1]⟩]
private theorem frk3000:FQ.allOk 3 frc3000=true:=by decide +kernel
@[reducible] private noncomputable def frc4000:List FQ.C:=[⟨[fr253,fr279,fr14,fr151,fr234],[2,1,2,1,3]⟩]
private theorem frk4000:FQ.allOk 4 frc4000=true:=by decide +kernel
@[reducible] private noncomputable def frc5000:List FQ.C:=[⟨[fr480,fr206,fr481,fr482,fr483,fr484],[1,-4,4,4,8,8]⟩]
private theorem frk5000:FQ.allOk 5 frc5000=true:=by decide +kernel
@[reducible] private noncomputable def frc6000:List FQ.C:=[⟨[fr188,fr191,fr179,fr22,fr59,fr24,fr192],[-1,4,4,12,4,28,12]⟩,⟨[fr231,fr232,fr5,fr233,fr234,fr235],[-3,1,1,1,2,1]⟩,⟨[fr245,fr246,fr417,fr59,fr11,fr418,fr419],[1,2,1,3,3,4,6]⟩,⟨[fr245,fr246,fr59,fr267,fr418,fr425,fr234],[1,3,3,3,4,6,5]⟩]
private theorem frk6000:FQ.allOk 6 frc6000=true:=by decide +kernel
@[reducible] private noncomputable def frc7000:List FQ.C:=[⟨[fr443,fr444,fr445,fr446,fr246,fr417,fr59,fr47],[6,8,1,6,2,1,3,3]⟩,⟨[fr245,fr417,fr59,fr418,fr472,fr473,fr474,fr475],[1,3,3,4,3,2,3,8]⟩,⟨[fr443,fr445,fr246,fr485,fr59,fr39,fr486,fr419],[-1,1,3,1,3,5,6,9]⟩,⟨[fr231,fr443,fr488,fr246,fr486,fr425,fr234,fr235],[-5,-1,-1,1,2,3,3,1]⟩]
private theorem frk7000:FQ.allOk 7 frc7000=true:=by decide +kernel
@[reducible] private noncomputable def frc8000:List FQ.C:=[⟨[fr56,fr57,fr58,fr22,fr59,fr24,fr11,fr60,fr61],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr72,fr57,fr58,fr22,fr59,fr24,fr11,fr60,fr61],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr57,fr58,fr22,fr59,fr24,fr11,fr78,fr60,fr61],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr177,fr178,fr179,fr22,fr180,fr59,fr24,fr181,fr182],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr183,fr178,fr179,fr22,fr180,fr59,fr24,fr181,fr182],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr57,fr58,fr22,fr59,fr24,fr11,fr333,fr60,fr61],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr390,fr178,fr179,fr22,fr180,fr59,fr24,fr181,fr391],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr392,fr178,fr179,fr22,fr180,fr59,fr24,fr181,fr391],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr401,fr178,fr179,fr22,fr59,fr24,fr181,fr391,fr402],[1,-6,2,6,2,14,6,12,10]⟩]
private theorem frk8000:FQ.allOk 8 frc8000=true:=by decide +kernel
@[reducible] private noncomputable def frc9000:List FQ.C:=[⟨[fr199,fr200,fr58,fr22,fr201,fr59,fr24,fr202,fr203,fr204],[1,-2,2,2,2,2,8,4,2,4]⟩,⟨[fr408,fr200,fr58,fr22,fr59,fr24,fr409,fr410,fr411,fr204],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr438,fr257,fr439,fr259,fr260,fr59,fr463,fr464,fr457,fr465],[-1,4,4,1,3,3,2,1,4,1]⟩]
private theorem frk9000:FQ.allOk 9 frc9000=true:=by decide +kernel
@[reducible] private noncomputable def frc11000:List FQ.C:=[⟨[fr188,fr178,fr179,fr59,fr24,fr181,fr182,fr19,fr189],[1,-6,2,2,8,6,12,6,10]⟩,⟨[fr188,fr178,fr179,fr22,fr59,fr24,fr181,fr182,fr190],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr205,fr206,fr207,fr208,fr209,fr210],[1,-6,-6,12,2,10]⟩,⟨[fr244,fr245,fr246,fr59,fr11,fr247,fr234],[-4,1,3,3,3,6,5]⟩,⟨[fr257,fr258,fr259,fr246,fr260,fr59,fr261,fr262],[12,8,4,8,4,12,3,12]⟩,⟨[fr244,fr245,fr246,fr59,fr267,fr268,fr234],[-4,1,3,3,3,6,5]⟩,⟨[fr257,fr258,fr259,fr274,fr261,fr19,fr251,fr275],[36,24,12,4,9,28,4,36]⟩,⟨[fr188,fr178,fr179,fr22,fr59,fr24,fr181,fr182,fr192],[-1,-4,8,24,8,56,4,8,20]⟩,⟨[fr199,fr200,fr287,fr59,fr24,fr12,fr202,fr288,fr19,fr204],[1,-6,2,4,8,4,12,10,8,8]⟩,⟨[fr306,fr307,fr308,fr246,fr309,fr59,fr310,fr311,fr312,fr313],[-10,25,50,42,15,42,1,5,20,2]⟩,⟨[fr408,fr200,fr58,fr413,fr59,fr24,fr409,fr410,fr414,fr415],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr428,fr429,fr430,fr431,fr432,fr433,fr59,fr35,fr434,fr435,fr436,fr437],[-50,319,246,98,19,54,54,10,5,69,20,5]⟩,⟨[fr438,fr257,fr439,fr259,fr246,fr260,fr59,fr440],[-3,12,8,4,8,4,12,12]⟩,⟨[fr438,fr307,fr447,fr448,fr449,fr246,fr59,fr450,fr312,fr451],[3,4,8,4,44,124,124,8,4,4]⟩,⟨[fr428,fr429,fr430,fr431,fr433,fr59,fr35,fr456,fr434,fr457,fr458,fr459],[-139,316,584,92,292,292,80,80,8,236,8,32]⟩,⟨[fr438,fr439,fr476,fr260,fr59,fr477,fr457,fr478],[-5,16,4,20,20,4,20,12]⟩,⟨[fr438,fr307,fr447,fr246,fr309,fr59,fr310,fr450,fr312,fr487],[-10,25,50,42,15,42,1,5,20,2]⟩,⟨[fr438,fr257,fr439,fr259,fr274,fr251,fr457,fr312],[-3,12,8,4,6,6,12,14]⟩]
private theorem frk11000:FQ.allOk 11 frc11000=true:=by decide +kernel
@[reducible] private noncomputable def frc15000:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[-359427572,254387482,610238469,505639977,16000,86962634,40594046,100,55782106,5249180,46951184,254371482,23862469,27849232,449711849,1]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr11,fr12,fr13,fr16,fr17,fr14,fr15],[-359427572,254387482,610238469,505639977,16000,86962634,40594046,55782106,5249180,254371482,23862469,27849232,100,46951184,449711849,1]⟩,⟨[fr20,fr21,fr22,fr2,fr23,fr24,fr35,fr12,fr16,fr26,fr17,fr27,fr28,fr14,fr29,fr15],[-1096149998,1218256914,7201201180,7003338654,334692636,12050623990,1218352914,143174814,600,31495080,281707104,2614321161,55698464,2698271094,3707520021,6]⟩,⟨[fr21,fr81,fr23,fr4,fr5,fr7,fr12,fr13,fr82,fr83,fr27,fr84,fr85,fr14,fr86,fr15],[1370265928,165406590,55782106,760043459,1202841080,100,23862469,27849232,46951184,96789692,40594046,5249180,236962049,449711849,513448777,1]⟩,⟨[fr21,fr81,fr23,fr4,fr5,fr12,fr13,fr16,fr17,fr83,fr27,fr84,fr85,fr14,fr86,fr15],[1370265928,165406590,55782106,760043459,1202841080,23862469,27849232,100,46951184,96789692,40594046,5249180,236962049,449711849,513448777,1]⟩,⟨[fr21,fr87,fr81,fr23,fr4,fr5,fr7,fr12,fr13,fr83,fr27,fr84,fr88,fr14,fr86,fr15],[1370265928,46951184,165406590,55782106,760043459,1202841080,100,23862469,27849232,96789692,40594046,5249180,190010865,449711849,513448777,1]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr283],[-718089782,490715507,1236837922,1010183109,32000,155070417,81114018,200,111729488,13214758,90034762,490683507,68641656,55647640,913780828,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr11,fr12,fr13,fr16,fr17,fr14,fr283],[-718089782,490715507,1236837922,1010183109,32000,155070417,81114018,111729488,13214758,490683507,68641656,55647640,200,90034762,913780828,2]⟩,⟨[fr20,fr21,fr22,fr2,fr23,fr24,fr35,fr12,fr16,fr26,fr17,fr27,fr28,fr14,fr29,fr283],[-2190135473,2327674896,14609097148,14098744332,670376928,24403619560,2327866896,411849936,1200,79288548,540208572,5170563528,111295280,5482684968,7354966140,12]⟩,⟨[fr21,fr81,fr23,fr4,fr5,fr7,fr12,fr13,fr82,fr83,fr27,fr84,fr85,fr14,fr86,fr283],[2737736538,307033212,111729488,1500930616,2402091448,200,68641656,55647640,90034762,205168554,81114018,13214758,465267415,913780828,1031669368,2]⟩,⟨[fr21,fr81,fr23,fr4,fr5,fr12,fr13,fr16,fr17,fr83,fr27,fr84,fr85,fr14,fr86,fr283],[2737736538,307033212,111729488,1500930616,2402091448,68641656,55647640,200,90034762,205168554,81114018,13214758,465267415,913780828,1031669368,2]⟩,⟨[fr21,fr87,fr81,fr23,fr4,fr5,fr7,fr12,fr13,fr83,fr27,fr84,fr88,fr14,fr86,fr283],[2737736538,90034762,307033212,111729488,1500930616,2402091448,200,68641656,55647640,205168554,81114018,13214758,375232653,913780828,1031669368,2]⟩,⟨[fr1,fr2,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr35,fr39,fr12,fr13,fr14,fr86,fr315],[911924603,1668835225,798728815,814988645,116188557,300,151148280,36928788,106740243,411481755,4702871001,179228346,83155161,1460021742,298285967,3]⟩,⟨[fr1,fr2,fr4,fr5,fr6,fr8,fr9,fr35,fr39,fr12,fr13,fr316,fr317,fr14,fr86,fr315],[911924603,1668835225,798728815,814988645,116188557,151148280,36928788,411481755,4702871001,179228346,83155161,300,106740243,1460021742,298285967,3]⟩,⟨[fr22,fr81,fr320,fr4,fr7,fr39,fr12,fr13,fr336,fr83,fr27,fr84,fr337,fr14,fr86,fr315],[2033670852,5997834236,604593120,8488540692,1200,8488444692,716913384,332620644,426960972,6307286768,464754228,147715152,2549096127,5840086968,1561198000,12]⟩,⟨[fr22,fr81,fr320,fr4,fr39,fr12,fr13,fr316,fr317,fr83,fr27,fr84,fr337,fr14,fr86,fr315],[2033670852,5997834236,604593120,8488540692,8488444692,716913384,332620644,1200,426960972,6307286768,464754228,147715152,2549096127,5840086968,1561198000,12]⟩,⟨[fr338,fr22,fr81,fr320,fr4,fr7,fr39,fr12,fr13,fr83,fr27,fr84,fr339,fr14,fr86,fr315],[426960972,2033670852,5997834236,604593120,8488540692,1200,8488444692,716913384,332620644,6307286768,464754228,147715152,2122135155,5840086968,1561198000,12]⟩]
private theorem frk15000:FQ.allOk 15 frc15000=true:=by decide +kernel
@[reducible] private noncomputable def frc16000:List FQ.C:=[⟨[fr20,fr1,fr21,fr22,fr23,fr7,fr24,fr12,fr25,fr26,fr27,fr28,fr14,fr29,fr30,fr31,fr15],[-5693969323,2436705828,14006485308,2832430880,669385272,1200,961305020,286349628,563414208,62990160,2791936494,111396928,5396542188,4978334214,14006677308,14006677308,12]⟩,⟨[fr20,fr21,fr34,fr2,fr23,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr36,fr14,fr29,fr37,fr15],[-458214106,125635000,207890081,2475650696,111564212,200,1061447948,1586772521,47724938,93902368,10498360,760043459,27849232,899423698,678855367,694272482,2]⟩,⟨[fr20,fr21,fr2,fr23,fr38,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr15],[-458214106,819907482,2891430858,111564212,27849232,200,2587280754,406117638,2363268084,47724938,93902368,10498360,760043459,899423698,678855367,278492320,2]⟩,⟨[fr20,fr22,fr2,fr23,fr40,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr41,fr15],[-458214106,819907482,1777461578,111564212,27849232,200,916326834,835508960,47724938,93902368,10498360,760043459,899423698,678855367,278492320,127593318,2]⟩,⟨[fr20,fr22,fr34,fr2,fr23,fr42,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr15],[-458214106,819907482,417738480,2055953898,111564212,27849232,200,1473311474,545363798,707883642,47724938,93902368,10498360,760043459,899423698,678855367,2]⟩,⟨[fr20,fr22,fr2,fr23,fr43,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr41,fr15],[-1374642318,2459722446,5332384734,334692636,13924616,600,2748980502,2785019200,143174814,281707104,31495080,2280130377,2698271094,2036566101,556984640,104287634,6]⟩,⟨[fr20,fr22,fr2,fr23,fr44,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr15],[-1374642318,2459722446,5889369374,334692636,6962308,600,3862949782,2889306834,452697006,143174814,281707104,31495080,2280130377,2698271094,2036566101,278492320,6]⟩,⟨[fr20,fr1,fr2,fr23,fr45,fr7,fr35,fr12,fr25,fr26,fr27,fr46,fr14,fr29,fr37,fr47,fr15],[-9164282120,1275797950,36172010680,2231284240,286277059,4000,39642854090,954498760,1878047360,209967200,13925071230,270707581,17988473960,12301309390,10983998020,1695437635,40]⟩,⟨[fr20,fr1,fr2,fr23,fr48,fr7,fr35,fr12,fr25,fr26,fr27,fr46,fr14,fr29,fr37,fr47,fr15],[-9164282120,9864109720,24720928320,2231284240,286277059,4000,36780083500,954498760,1878047360,209967200,5336759460,270707581,17988473960,3712997620,10983998020,10283749405,40]⟩,⟨[fr20,fr1,fr2,fr23,fr49,fr7,fr35,fr12,fr25,fr26,fr27,fr46,fr14,fr29,fr37,fr47,fr15],[-18328564240,19728219440,49441856640,4462568480,286277059,8000,67834625820,1908997520,3756094720,419934400,10673518920,827692221,35976947920,7425995240,16242454860,21998884105,80]⟩,⟨[fr20,fr1,fr2,fr23,fr50,fr7,fr35,fr12,fr25,fr26,fr27,fr46,fr14,fr29,fr37,fr47,fr15],[-59567833780,69842254360,154960492900,14503347560,286277059,26000,230482230980,6204241940,12207307840,1364786800,28963395310,1902737806,116925080740,18408943350,68533216540,64697293190,260]⟩,⟨[fr20,fr1,fr2,fr23,fr51,fr7,fr35,fr12,fr25,fr26,fr27,fr46,fr14,fr29,fr37,fr47,fr15],[-128299949680,138097536080,346092996480,31237979360,286277059,56000,503470086640,13362982640,26292663040,2939540800,74714632440,4362460252,251838635440,51981966680,142324889920,146835262260,560]⟩,⟨[fr20,fr22,fr2,fr23,fr38,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr15],[-458214106,819907482,2891430858,111564212,27849232,200,2587280754,406117638,1543360602,47724938,93902368,10498360,760043459,899423698,678855367,278492320,2]⟩,⟨[fr20,fr22,fr2,fr23,fr40,fr52,fr7,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr47,fr15],[-22910705300,31832105760,70546542220,5578210600,934298183,458163417,10000,57318382240,2386246900,4695118400,524918000,38002172950,44971184900,33942768350,23087884340,24706202580,100]⟩,⟨[fr20,fr22,fr2,fr23,fr42,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr46,fr14,fr29,fr47,fr15],[-458214106,541415162,1777461578,111564212,13924616,200,637834514,1241594598,47724938,93902368,10498360,760043459,13924616,899423698,678855367,197216398,2]⟩,⟨[fr20,fr22,fr2,fr23,fr43,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr47,fr15],[-1374642318,2459722446,5332384734,334692636,13924616,600,2748980502,2889306834,143174814,281707104,31495080,2280130377,2698271094,2036566101,556984640,104287634,6]⟩,⟨[fr20,fr1,fr2,fr23,fr5,fr6,fr7,fr24,fr11,fr12,fr25,fr26,fr46,fr14,fr53,fr54,fr15],[-229107053,760043459,331746149,55782106,286277059,40594046,100,454327314,760043459,23862469,46951184,5249180,13924616,449711849,417738480,208853240,1]⟩,⟨[fr20,fr21,fr22,fr34,fr2,fr23,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr55,fr14,fr29,fr15],[-458214106,545331798,274575684,417738480,2055953898,111564212,200,1473311474,545363798,47724938,93902368,10498360,760043459,27849232,899423698,678855367,2]⟩,⟨[fr20,fr2,fr23,fr45,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr37,fr15],[-18328564240,83172324600,4462568480,843261699,8000,11139263060,81837304080,17067673215,1908997520,3756094720,419934400,30401738360,270707581,35976947920,27154214680,30089223470,80]⟩,⟨[fr20,fr21,fr2,fr23,fr40,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr15],[-458214106,819907482,1777461578,111564212,27849232,200,916326834,963102278,692314164,47724938,93902368,10498360,760043459,899423698,678855367,278492320,2]⟩,⟨[fr20,fr21,fr2,fr23,fr42,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr15],[-5040355166,8183505342,21780015918,1227206332,222793856,2200,13699995334,10594125058,11375102124,524974318,1032926048,115481960,8360478049,83547696,9893660678,7467409037,22]⟩,⟨[fr20,fr21,fr2,fr23,fr43,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr15],[-1374642318,2459722446,5332384734,334692636,13924616,600,2748980502,2889306834,2355434812,143174814,281707104,31495080,2280130377,2698271094,2036566101,556984640,6]⟩,⟨[fr20,fr21,fr2,fr23,fr44,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr15],[-1374642318,2459722446,5889369374,334692636,6962308,600,3862949782,2889306834,2912419452,143174814,281707104,31495080,2280130377,2698271094,2036566101,278492320,6]⟩,⟨[fr20,fr1,fr2,fr23,fr48,fr63,fr7,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr37,fr41,fr15],[-9164282120,9864109720,24720928320,2231284240,286277059,270707581,4000,33264023620,954498760,1878047360,209967200,5336759460,17988473960,3712997620,10983998020,3516059880,40]⟩]
private theorem frk16000:FQ.allOk 16 frc16000=true:=by decide +kernel
@[reducible] private noncomputable def frc16001:List FQ.C:=[⟨[fr20,fr21,fr22,fr2,fr23,fr40,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr15],[-458214106,127593318,692314164,1777461578,111564212,27849232,200,916326834,963102278,47724938,93902368,10498360,760043459,899423698,678855367,278492320,2]⟩,⟨[fr20,fr22,fr2,fr23,fr42,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr15],[-5040355166,8183505342,21780015918,1227206332,222793856,2200,13699995334,10594125058,3191596782,524974318,1032926048,115481960,8360478049,83547696,9893660678,7467409037,22]⟩,⟨[fr20,fr21,fr22,fr2,fr23,fr43,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr15],[-1374642318,104287634,2355434812,5332384734,334692636,13924616,600,2748980502,2889306834,143174814,281707104,31495080,2280130377,2698271094,2036566101,556984640,6]⟩,⟨[fr20,fr22,fr2,fr23,fr49,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr64,fr15],[-5040355166,8183505342,18588419136,1227206332,222793856,2200,7316801770,10594125058,524974318,1032926048,115481960,8360478049,83547696,9893660678,7467409037,3191596782,22]⟩,⟨[fr20,fr1,fr2,fr23,fr50,fr7,fr35,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr37,fr41,fr15],[-114553526500,140166605480,292146370020,27891053000,843261699,50000,397853989230,11931234500,23475592000,2624590000,49844259270,1902737806,224855924500,29547236270,185949492440,74653959670,500]⟩,⟨[fr20,fr22,fr2,fr23,fr42,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr64,fr15],[-5040355166,8183505342,18588419136,1227206332,222793856,2200,7316801770,10594125058,524974318,1032926048,115481960,8360478049,83547696,9893660678,7467409037,3191596782,22]⟩,⟨[fr20,fr1,fr2,fr23,fr51,fr7,fr35,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr37,fr41,fr15],[-238271335120,256466852720,642744136320,58013390240,843261699,104000,843052312860,24816967760,48829231360,5459147200,138755745960,4362460252,467700322960,96537938120,382727288120,166748595220,1040]⟩,⟨[fr20,fr2,fr23,fr45,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr37,fr15],[-13746423180,59672167640,3346926360,564769379,6000,4293833580,66792129680,7048218815,1431748140,2817071040,314950800,22801303770,270707581,26982710940,20365661010,24597224460,60]⟩,⟨[fr20,fr21,fr2,fr23,fr42,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr15],[-2291070530,4099537410,10279769490,557821060,97472312,1000,7366557370,4815511390,5759132460,238624690,469511840,52491800,3800217295,41773848,4497118490,3394276835,10]⟩,⟨[fr20,fr1,fr2,fr23,fr48,fr6,fr7,fr24,fr35,fr11,fr12,fr25,fr26,fr65,fr14,fr37,fr15],[-13746423180,26837943925,37081392480,3346926360,564769379,2435642760,6000,24083558690,51249573335,8073280310,1431748140,2817071040,314950800,270707581,26982710940,24597224460,60]⟩,⟨[fr20,fr22,fr2,fr23,fr42,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr15],[-2291070530,4099537410,10279769490,557821060,97472312,1000,7366557370,4815511390,1659595050,238624690,469511840,52491800,3800217295,41773848,4497118490,3394276835,10]⟩,⟨[fr20,fr22,fr2,fr23,fr49,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr15],[-2291070530,4099537410,10279769490,557821060,97472312,1000,7366557370,4815511390,1659595050,238624690,469511840,52491800,3800217295,41773848,4497118490,3394276835,10]⟩,⟨[fr20,fr1,fr2,fr23,fr50,fr7,fr35,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr37,fr41,fr15],[-87060680140,105004429920,223553431460,21197200280,564769379,38000,319874219630,9067738220,17841449920,1994688400,39403827290,1902737806,170890502620,23978089810,155782421580,69675626430,380]⟩,⟨[fr20,fr1,fr2,fr23,fr51,fr7,fr35,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr37,fr41,fr15],[-183285642400,197282194400,494418566400,44625684800,564769379,80000,687092773660,19089975200,37560947200,4199344000,106735189200,4362460252,359769479200,74259952400,327962992800,156791928740,800]⟩,⟨[fr20,fr66,fr1,fr67,fr2,fr23,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr68,fr69,fr14,fr15],[-18703053974,516855654,9985960691,6565839304,116624856726,3458490572,6200,152573856214,10873376551,48220169185,1479473078,2910973408,325449160,1209796730,2322356068,27882134638,62]⟩,⟨[fr20,fr66,fr1,fr22,fr2,fr23,fr7,fr70,fr24,fr35,fr11,fr12,fr25,fr26,fr71,fr14,fr15],[-145559357,27849232,397987443,604898365,944429253,55782106,100,27849232,1560479855,250659088,117119519,23862469,46951184,5249180,40594046,449711849,1]⟩,⟨[fr20,fr66,fr1,fr22,fr67,fr2,fr23,fr24,fr35,fr39,fr12,fr16,fr26,fr17,fr68,fr14,fr15],[-453494898,35401441,453228510,580589017,136886556,2863115610,111564212,3891660009,519312184,712698820,47724938,200,10498360,93902368,20297023,899423698,2]⟩,⟨[fr73,fr66,fr1,fr21,fr67,fr2,fr23,fr7,fr24,fr35,fr39,fr12,fr74,fr75,fr68,fr14,fr15],[-453494898,35401441,453228510,580589017,136886556,2863115610,111564212,200,3891660009,519312184,1293287837,47724938,93902368,10498360,20297023,899423698,2]⟩,⟨[fr73,fr1,fr21,fr2,fr23,fr7,fr24,fr35,fr12,fr74,fr75,fr68,fr76,fr77,fr14,fr64,fr15],[-1502090458,1975675032,2591401635,3173056351,334692636,600,2513352989,913631802,143174814,281707104,31495080,60891069,35401441,835476960,2698271094,4594971143,6]⟩,⟨[fr73,fr1,fr21,fr23,fr5,fr6,fr7,fr11,fr12,fr74,fr75,fr76,fr14,fr30,fr31,fr54,fr15],[-5693969323,5778613668,9193795488,669385272,932442756,487128552,1200,2436705828,286349628,563414208,62990160,111396928,5396542188,12335723388,14006677308,913797340,12]⟩,⟨[fr73,fr22,fr2,fr23,fr7,fr24,fr35,fr39,fr12,fr74,fr75,fr27,fr36,fr14,fr29,fr30,fr15],[-458214106,819907482,2891430858,111564212,200,2587280754,406117638,290145162,47724938,93902368,10498360,760043459,27849232,899423698,678855367,278492320,2]⟩,⟨[fr73,fr1,fr21,fr2,fr23,fr6,fr7,fr24,fr11,fr12,fr74,fr75,fr46,fr14,fr30,fr54,fr15],[-229107053,760043459,131461421,331746149,55782106,40594046,100,585788735,760043459,23862469,46951184,5249180,13924616,449711849,417738480,77391819,1]⟩,⟨[fr73,fr21,fr22,fr34,fr2,fr23,fr7,fr24,fr35,fr12,fr74,fr75,fr27,fr55,fr14,fr29,fr15],[-458214106,545331798,274575684,417738480,2055953898,111564212,200,1473311474,545363798,47724938,93902368,10498360,760043459,27849232,899423698,678855367,2]⟩,⟨[fr73,fr1,fr21,fr23,fr5,fr6,fr7,fr11,fr12,fr74,fr75,fr76,fr62,fr14,fr30,fr54,fr15],[-22159910330,48155113900,76614962400,5578210600,42787049570,4059404600,10000,20305881900,2386246900,4695118400,524918000,150158994,1167223109,44971184900,91125463810,5669605985,100]⟩]
private theorem frk16001:FQ.allOk 16 frc16001=true:=by decide +kernel
@[reducible] private noncomputable def frc16002:List FQ.C:=[⟨[fr73,fr1,fr21,fr2,fr23,fr5,fr6,fr7,fr11,fr12,fr74,fr75,fr65,fr14,fr30,fr54,fr15],[-229107053,481551139,659641966,53253829,55782106,249688225,40594046,100,203058819,23862469,46951184,5249180,13924616,449711849,974723120,106195914,1]⟩,⟨[fr66,fr1,fr21,fr2,fr23,fr7,fr70,fr24,fr35,fr12,fr79,fr74,fr80,fr68,fr14,fr64,fr15],[35401441,658558344,580589017,1364497939,111564212,200,136886556,1168197779,313982350,47724938,10498360,93902368,453494898,20297023,899423698,1498617671,2]⟩,⟨[fr1,fr21,fr2,fr23,fr7,fr24,fr35,fr12,fr79,fr74,fr80,fr68,fr76,fr77,fr14,fr64,fr15],[1975675032,2591401635,3173056351,334692636,600,2513352989,913631802,143174814,31495080,281707104,1502090458,60891069,35401441,835476960,2698271094,4594971143,6]⟩,⟨[fr1,fr21,fr23,fr5,fr6,fr7,fr11,fr12,fr79,fr74,fr80,fr76,fr14,fr30,fr31,fr54,fr15],[5778613668,9193795488,669385272,932442756,487128552,1200,2436705828,286349628,62990160,563414208,5693969323,111396928,5396542188,12335723388,14006677308,913797340,12]⟩,⟨[fr22,fr2,fr23,fr7,fr24,fr35,fr39,fr12,fr79,fr74,fr27,fr80,fr36,fr14,fr29,fr30,fr15],[819907482,2891430858,111564212,200,2587280754,406117638,290145162,47724938,10498360,93902368,760043459,458214106,27849232,899423698,678855367,278492320,2]⟩,⟨[fr1,fr21,fr2,fr23,fr6,fr7,fr24,fr11,fr12,fr79,fr74,fr80,fr46,fr14,fr30,fr54,fr15],[760043459,131461421,331746149,55782106,40594046,100,585788735,760043459,23862469,5249180,46951184,229107053,13924616,449711849,417738480,77391819,1]⟩,⟨[fr21,fr22,fr34,fr2,fr23,fr7,fr24,fr35,fr12,fr79,fr74,fr27,fr80,fr55,fr14,fr29,fr15],[545331798,274575684,417738480,2055953898,111564212,200,1473311474,545363798,47724938,10498360,93902368,760043459,458214106,27849232,899423698,678855367,2]⟩,⟨[fr1,fr21,fr23,fr5,fr6,fr7,fr11,fr12,fr79,fr74,fr80,fr76,fr62,fr14,fr30,fr54,fr15],[48155113900,76614962400,5578210600,42787049570,4059404600,10000,20305881900,2386246900,524918000,4695118400,22159910330,150158994,1167223109,44971184900,91125463810,5669605985,100]⟩,⟨[fr1,fr21,fr2,fr23,fr5,fr6,fr7,fr11,fr12,fr79,fr74,fr80,fr65,fr14,fr30,fr54,fr15],[481551139,659641966,53253829,55782106,249688225,40594046,100,203058819,23862469,5249180,46951184,229107053,13924616,449711849,974723120,106195914,1]⟩,⟨[fr89,fr90,fr91,fr22,fr81,fr92,fr5,fr6,fr8,fr13,fr16,fr93,fr94,fr14,fr86,fr54,fr95],[5249180,46951184,1,1579446905,149804993,55782106,1412022057,40594046,100,27849232,991877242,760043460,23862469,449711848,610238466,1370260928,1]⟩,⟨[fr89,fr91,fr22,fr81,fr92,fr96,fr6,fr8,fr13,fr16,fr97,fr27,fr93,fr94,fr14,fr54,fr95],[10498360,406825646,334849696,1496351524,111564212,7804043,69320395,200,55698464,2797405772,93902368,11867697,1926912564,47724938,492598052,2740521856,2]⟩,⟨[fr20,fr91,fr22,fr81,fr92,fr6,fr8,fr13,fr16,fr102,fr97,fr27,fr93,fr94,fr14,fr54,fr95],[23691037,406825646,334849696,1496351524,111564212,69320395,200,55698464,2797405772,10498360,93902368,11867697,1926912564,47724938,492598052,2740521856,2]⟩,⟨[fr20,fr105,fr91,fr22,fr81,fr92,fr6,fr8,fr13,fr102,fr97,fr106,fr27,fr93,fr14,fr54,fr95],[23691037,-47724938,406825646,334849696,1496351524,111564212,69320395,200,55698464,10498360,93902368,2797405772,11867697,1926912564,492598052,2740521856,2]⟩,⟨[fr20,fr107,fr91,fr22,fr81,fr92,fr6,fr8,fr13,fr102,fr97,fr108,fr27,fr93,fr14,fr54,fr95],[71073111,-8344492378,1220476938,1004549088,4489054572,334692636,207961185,600,167095392,31495080,281707104,47724938,35603091,5780737692,1477794156,8221565568,6]⟩,⟨[fr20,fr91,fr109,fr81,fr92,fr6,fr8,fr13,fr102,fr97,fr27,fr110,fr111,fr93,fr14,fr54,fr95],[23691037,406825646,334849696,1496351524,111564212,69320395,200,55698464,10498360,93902368,11867697,2749680834,47724938,1926912564,492598052,3075371552,2]⟩,⟨[fr114,fr91,fr22,fr81,fr5,fr6,fr8,fr9,fr13,fr97,fr115,fr116,fr94,fr14,fr117,fr54,fr95],[870493208,406825646,311114302,1520086918,1903177170,81188092,200,111564212,55698464,93902368,7804043,10498360,47724938,492598052,1056419356,1870028648,2]⟩,⟨[fr143,fr149,fr3,fr5,fr6,fr8,fr12,fr13,fr150,fr147,fr141,fr14,fr151,fr86,fr41,fr152,fr95],[552072147,-359422572,760022459,442813621,40594046,100,23862469,27849232,55782106,46951184,5249180,449711849,1729251902,21000,610238469,610217469,1]⟩,⟨[fr143,fr153,fr91,fr6,fr8,fr24,fr12,fr13,fr127,fr150,fr147,fr141,fr19,fr14,fr154,fr54,fr95],[552072147,1445184423,179721786,40594046,100,1011311954,23862469,27849232,505419178,55782106,46951184,5249180,672844026,269990063,760043459,1370260928,1]⟩,⟨[fr143,fr149,fr155,fr91,fr6,fr8,fr12,fr13,fr150,fr147,fr141,fr14,fr151,fr154,fr54,fr41,fr95],[552072147,47382074,796031434,203412823,40594046,100,23862469,27849232,55782106,46951184,5249180,246299026,915600610,760043459,406804646,963456282,1]⟩,⟨[fr143,fr159,fr91,fr5,fr6,fr8,fr12,fr13,fr162,fr127,fr150,fr147,fr141,fr14,fr154,fr54,fr95],[552072147,915600610,179721786,772340397,40594046,100,23862469,27849232,963456282,23691037,55782106,46951184,5249180,269990063,760043459,406804646,1]⟩,⟨[fr193,fr143,fr155,fr191,fr194,fr22,fr92,fr6,fr8,fr12,fr13,fr125,fr74,fr14,fr154,fr54,fr95],[250794897,2208288588,11728435928,3040173836,2440953876,6917007608,223128424,162376184,400,95449876,111396928,187804736,20996720,1798847396,3040173836,5481043712,4]⟩,⟨[fr193,fr143,fr195,fr91,fr92,fr5,fr8,fr12,fr13,fr196,fr125,fr74,fr14,fr151,fr154,fr54,fr95],[23691037,1104144294,1926912564,406825646,111564212,1592062868,200,47724938,55698464,81188092,93902368,10498360,492598052,1831201220,1520086918,2740521856,2]⟩,⟨[fr20,fr1,fr21,fr22,fr23,fr7,fr24,fr12,fr25,fr26,fr27,fr28,fr14,fr29,fr30,fr31,fr283],[-1428705389,581966724,3524638083,709554928,167594232,300,215466172,102962484,135052143,19822137,710674158,27823820,1370671242,1256774811,3524686083,3524686083,3]⟩,⟨[fr20,fr21,fr34,fr2,fr23,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr36,fr14,fr29,fr37,fr283],[-915537291,252141630,433720499,4945093246,223458976,400,2119161606,3190069929,137283312,180069524,26429516,1500930616,55647640,1827561656,1338702580,1423917398,4]⟩]
private theorem frk16002:FQ.allOk 16 frc16002=true:=by decide +kernel
@[reducible] private noncomputable def frc16003:List FQ.C:=[⟨[fr20,fr21,fr2,fr23,fr38,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr283],[-915537291,1676059028,5812534244,223458976,55647640,400,5277961000,775955632,4795502196,137283312,180069524,26429516,1500930616,1827561656,1338702580,556476400,4]⟩,⟨[fr20,fr22,fr2,fr23,fr40,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr41,fr283],[-915537291,1676059028,3586628644,223458976,55647640,400,1939102600,1669493200,137283312,180069524,26429516,1500930616,1827561656,1338702580,556476400,219415232,4]⟩,⟨[fr20,fr22,fr34,fr2,fr23,fr42,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr283],[-915537291,1676059028,834714600,4143105044,223458976,55647640,400,3052055400,1054193832,1450013968,137283312,180069524,26429516,1500930616,1827561656,1338702580,4]⟩,⟨[fr20,fr22,fr2,fr23,fr43,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr41,fr283],[-2746611873,5028177084,10759885932,670376928,27823820,1200,5817307800,5564956000,411849936,540208572,79288548,4502791848,5482684968,4016107740,1112952800,101769296,12]⟩,⟨[fr20,fr22,fr2,fr23,fr44,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr283],[-2746611873,5028177084,11872838732,670376928,13911910,1200,8043213400,5666725296,1011183504,411849936,540208572,79288548,4502791848,5482684968,4016107740,556476400,12]⟩,⟨[fr20,fr1,fr2,fr23,fr5,fr6,fr7,fr35,fr11,fr12,fr25,fr26,fr46,fr14,fr37,fr47,fr283],[-915537291,2094383814,1360723044,223458976,1106322972,162228036,400,4246335818,1186906396,137283312,180069524,26429516,55647640,1827561656,1669429200,1742128018,4]⟩,⟨[fr20,fr22,fr2,fr23,fr38,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr283],[-915537291,1676059028,5812534244,223458976,55647640,400,5277961000,775955632,3119443168,137283312,180069524,26429516,1500930616,1827561656,1338702580,556476400,4]⟩,⟨[fr20,fr22,fr2,fr23,fr40,fr52,fr7,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr47,fr283],[-915537291,1288238508,2810987604,223458976,36256614,19391026,400,2276728952,137283312,180069524,26429516,1500930616,1827561656,1338702580,944296920,995056272,4]⟩,⟨[fr20,fr22,fr2,fr23,fr42,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr46,fr14,fr29,fr47,fr283],[-915537291,1119582628,3586628644,223458976,27823820,400,1382626200,2445384832,137283312,180069524,26429516,1500930616,27823820,1827561656,1338702580,358534332,4]⟩,⟨[fr20,fr22,fr2,fr23,fr43,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr47,fr283],[-2746611873,5028177084,10759885932,670376928,27823820,1200,5817307800,5666725296,411849936,540208572,79288548,4502791848,5482684968,4016107740,1112952800,101769296,12]⟩,⟨[fr20,fr1,fr2,fr23,fr5,fr6,fr7,fr24,fr11,fr12,fr25,fr26,fr46,fr14,fr53,fr54,fr283],[-915537291,3001861232,1360723044,223458976,1106322972,162228036,400,1814954836,3001861232,137283312,180069524,26429516,55647640,1827561656,1669429200,834650600,4]⟩,⟨[fr20,fr21,fr22,fr34,fr2,fr23,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr55,fr14,fr29,fr283],[-915537291,1054129832,621929196,834714600,4143105044,223458976,400,3052055400,1054193832,137283312,180069524,26429516,1500930616,55647640,1827561656,1338702580,4]⟩,⟨[fr20,fr2,fr23,fr45,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr37,fr283],[-18310745820,82663206040,4469179520,833057143,8000,10460994900,82561473760,16206079955,2745666240,3601390480,528590320,30018612320,279895657,36551233120,26774051600,30722223990,80]⟩,⟨[fr20,fr21,fr2,fr23,fr40,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr283],[-915537291,1676059028,3586628644,223458976,55647640,400,1939102600,1888908432,1456643796,137283312,180069524,26429516,1500930616,1827561656,1338702580,556476400,4]⟩,⟨[fr20,fr21,fr2,fr23,fr42,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr283],[-10070910201,16767220108,43904726284,2458048736,445181120,4400,28564321800,20777992752,23535513156,1510116432,1980764764,290724676,16510236776,166942920,20103178216,14725728380,44]⟩,⟨[fr20,fr21,fr2,fr23,fr43,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr283],[-2746611873,5028177084,10759885932,670376928,27823820,1200,5817307800,5666725296,4926407788,411849936,540208572,79288548,4502791848,5482684968,4016107740,1112952800,12]⟩,⟨[fr20,fr21,fr2,fr23,fr44,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr283],[-2746611873,5028177084,11872838732,670376928,13911910,1200,8043213400,5666725296,6039360588,411849936,540208572,79288548,4502791848,5482684968,4016107740,556476400,12]⟩,⟨[fr20,fr1,fr2,fr23,fr48,fr63,fr7,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr37,fr41,fr283],[-9155372910,9880608420,24670460160,2234589760,276580743,279895657,4000,33422373140,1372833120,1800695240,264295160,5128697740,18275616560,3506417380,11162677140,3509370180,40]⟩,⟨[fr20,fr21,fr22,fr2,fr23,fr40,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr283],[-915537291,219415232,1456643796,3586628644,223458976,55647640,400,1939102600,1888908432,137283312,180069524,26429516,1500930616,1827561656,1338702580,556476400,4]⟩,⟨[fr20,fr22,fr2,fr23,fr42,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr283],[-10070910201,16767220108,43904726284,2458048736,445181120,4400,28564321800,20777992752,6768293048,1510116432,1980764764,290724676,16510236776,166942920,20103178216,14725728380,44]⟩,⟨[fr20,fr21,fr22,fr2,fr23,fr43,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr14,fr29,fr30,fr283],[-2746611873,101769296,4926407788,10759885932,670376928,27823820,1200,5817307800,5666725296,411849936,540208572,79288548,4502791848,5482684968,4016107740,1112952800,12]⟩,⟨[fr20,fr22,fr2,fr23,fr49,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr64,fr283],[-10070910201,16767220108,37136433236,2458048736,445181120,4400,15027735704,20777992752,1510116432,1980764764,290724676,16510236776,166942920,20103178216,14725728380,6768293048,44]⟩,⟨[fr20,fr1,fr2,fr23,fr50,fr7,fr35,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr37,fr41,fr283],[-114442161375,140168748110,291719609140,27932372000,833057143,50000,399661032110,17160414000,22508690500,3303689500,47447578890,1957612142,228445207000,27169074390,189931257080,76146287940,500]⟩,⟨[fr20,fr22,fr2,fr23,fr42,fr7,fr24,fr35,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr64,fr283],[-10070910201,16767220108,37136433236,2458048736,445181120,4400,15027735704,20777992752,1510116432,1980764764,290724676,16510236776,166942920,20103178216,14725728380,6768293048,44]⟩]
private theorem frk16003:FQ.allOk 16 frc16003=true:=by decide +kernel
@[reducible] private noncomputable def frc16004:List FQ.C:=[⟨[fr20,fr1,fr2,fr23,fr51,fr7,fr35,fr12,fr25,fr26,fr27,fr62,fr14,fr29,fr37,fr41,fr283],[-238039695660,256895818920,641431964160,58099333760,833057143,104000,846623198220,35693661120,46818076240,6871674160,133346141240,4471700684,475166030560,91166851880,391058340440,169713856060,1040]⟩,⟨[fr20,fr2,fr23,fr45,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr37,fr283],[-13733059365,59198447960,3351884640,554818943,6000,3647311320,67519018460,6206777255,2059249680,2701042860,396442740,22513959240,279895657,27413424840,20080538700,25140885420,60]⟩,⟨[fr20,fr21,fr2,fr23,fr42,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr283],[-915537291,1676059028,4143105044,223458976,38953348,400,3052055400,1888908432,2374829856,137283312,180069524,26429516,1500930616,16694292,1827561656,1338702580,4]⟩,⟨[fr20,fr1,fr2,fr23,fr48,fr6,fr7,fr24,fr35,fr11,fr12,fr25,fr26,fr65,fr14,fr37,fr283],[-13733059365,27082359325,37005690240,3351884640,554818943,2433420540,6000,24522893390,51533037995,9136800170,2059249680,2701042860,396442740,279895657,27413424840,25140885420,60]⟩,⟨[fr20,fr22,fr2,fr23,fr42,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr283],[-915537291,1676059028,4143105044,223458976,38953348,400,3052055400,1888908432,698770828,137283312,180069524,26429516,1500930616,16694292,1827561656,1338702580,4]⟩,⟨[fr20,fr22,fr2,fr23,fr49,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr283],[-915537291,1676059028,4143105044,223458976,38953348,400,3052055400,1888908432,698770828,137283312,180069524,26429516,1500930616,16694292,1827561656,1338702580,4]⟩,⟨[fr20,fr1,fr2,fr23,fr50,fr7,fr35,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr37,fr41,fr283],[-4577686455,5524324150,11751210140,1117294880,29200997,2000,16934337690,686416560,900347620,132147580,1980328930,103032218,9137808280,1169188750,8380295140,3746470600,20]⟩,⟨[fr20,fr1,fr2,fr23,fr51,fr7,fr35,fr12,fr25,fr26,fr27,fr65,fr14,fr29,fr37,fr41,fr283],[-183107458200,197612168400,493409203200,44691795200,554818943,80000,690805966220,27456662400,36013904800,5285903200,102573954800,4471700684,365512331200,70128347600,335211805600,159787162980,800]⟩,⟨[fr20,fr66,fr1,fr67,fr2,fr23,fr7,fr24,fr35,fr39,fr12,fr25,fr26,fr68,fr69,fr14,fr283],[-37672202885,995027692,19138667544,13270657632,235931842748,6927228256,12400,309195053020,20836400120,98601502568,4255782672,5582155244,819314996,2455125988,4791434836,56654411336,124]⟩,⟨[fr20,fr66,fr1,fr22,fr2,fr23,fr7,fr70,fr24,fr35,fr11,fr12,fr25,fr26,fr71,fr14,fr283],[-581651451,111295280,1554958592,2455125988,3809219204,223458976,400,111295280,6273267864,1001721520,432512024,137283312,180069524,26429516,162228036,1827561656,4]⟩,⟨[fr20,fr66,fr1,fr22,fr67,fr2,fr23,fr24,fr35,fr39,fr12,fr16,fr26,fr17,fr68,fr14,fr283],[-906107523,70738271,887860597,1197858709,273523316,5755955636,223458976,7848800775,1019907371,1441866473,137283312,400,26429516,180069524,40557009,1827561656,4]⟩,⟨[fr73,fr66,fr1,fr21,fr67,fr2,fr23,fr7,fr24,fr35,fr39,fr12,fr74,fr75,fr68,fr14,fr283],[-906107523,70738271,887860597,1197858709,273523316,5755955636,223458976,400,7848800775,1019907371,2639725182,137283312,180069524,26429516,40557009,1827561656,4]⟩,⟨[fr73,fr1,fr21,fr2,fr23,fr7,fr24,fr35,fr39,fr12,fr74,fr75,fr68,fr76,fr77,fr14,fr283],[-3001275653,3894436713,5291294631,15626727012,670376928,1200,23602980933,1772288583,9348085618,411849936,540208572,79288548,121671027,70738271,1669429200,5482684968,12]⟩,⟨[fr73,fr1,fr21,fr23,fr5,fr6,fr7,fr11,fr12,fr74,fr75,fr76,fr14,fr30,fr31,fr54,fr283],[-1428705389,1416681324,2349297639,167594232,257538768,121671027,300,581966724,102962484,135052143,19822137,27823820,1370671242,3107328783,3524686083,201506744,3]⟩,⟨[fr73,fr22,fr2,fr23,fr7,fr24,fr35,fr39,fr12,fr74,fr75,fr27,fr36,fr14,fr29,fr30,fr283],[-915537291,1676059028,5812534244,223458976,400,5277961000,775955632,615299368,137283312,180069524,26429516,1500930616,55647640,1827561656,1338702580,556476400,4]⟩,⟨[fr73,fr1,fr21,fr2,fr23,fr6,fr7,fr24,fr11,fr12,fr74,fr75,fr46,fr14,fr30,fr54,fr283],[-915537291,3001861232,563106228,1360723044,223458976,162228036,400,2378061064,3001861232,137283312,180069524,26429516,55647640,1827561656,1669429200,271544372,4]⟩,⟨[fr73,fr21,fr22,fr34,fr2,fr23,fr7,fr24,fr35,fr12,fr74,fr75,fr27,fr55,fr14,fr29,fr283],[-915537291,1054129832,621929196,834714600,4143105044,223458976,400,3052055400,1054193832,137283312,180069524,26429516,1500930616,55647640,1827561656,1338702580,4]⟩,⟨[fr73,fr1,fr21,fr23,fr5,fr6,fr7,fr11,fr12,fr74,fr75,fr76,fr62,fr14,fr30,fr54,fr283],[-66502340435,141668132400,234929763900,16759423200,131494459290,12167102700,30000,58196672400,10296248400,13505214300,1982213700,432591278,3524686083,137067124200,275486017470,14276197595,300]⟩,⟨[fr73,fr1,fr21,fr2,fr23,fr5,fr6,fr7,fr11,fr12,fr74,fr75,fr65,fr14,fr30,fr54,fr283],[-915537291,1888908432,2636856364,247770244,223458976,960797336,162228036,400,775955632,137283312,180069524,26429516,55647640,1827561656,3895334800,423699836,4]⟩,⟨[fr66,fr1,fr21,fr2,fr23,fr7,fr70,fr24,fr35,fr12,fr79,fr74,fr80,fr68,fr14,fr64,fr283],[70738271,1298145571,1197858709,2705945480,223458976,400,273523316,2295827095,609622397,137283312,26429516,180069524,906107523,40557009,1827561656,3050010156,4]⟩,⟨[fr1,fr21,fr2,fr23,fr7,fr24,fr35,fr39,fr12,fr79,fr74,fr80,fr68,fr76,fr77,fr14,fr283],[3894436713,5291294631,15626727012,670376928,1200,23602980933,1772288583,9348085618,411849936,79288548,540208572,3001275653,121671027,70738271,1669429200,5482684968,12]⟩,⟨[fr1,fr21,fr23,fr5,fr6,fr7,fr11,fr12,fr79,fr74,fr80,fr76,fr14,fr30,fr31,fr54,fr283],[1416681324,2349297639,167594232,257538768,121671027,300,581966724,102962484,19822137,135052143,1428705389,27823820,1370671242,3107328783,3524686083,201506744,3]⟩,⟨[fr22,fr2,fr23,fr7,fr24,fr35,fr39,fr12,fr79,fr74,fr27,fr80,fr36,fr14,fr29,fr30,fr283],[1676059028,5812534244,223458976,400,5277961000,775955632,615299368,137283312,26429516,180069524,1500930616,915537291,55647640,1827561656,1338702580,556476400,4]⟩,⟨[fr1,fr21,fr2,fr23,fr6,fr7,fr24,fr11,fr12,fr79,fr74,fr80,fr46,fr14,fr30,fr54,fr283],[3001861232,563106228,1360723044,223458976,162228036,400,2378061064,3001861232,137283312,26429516,180069524,915537291,55647640,1827561656,1669429200,271544372,4]⟩]
private theorem frk16004:FQ.allOk 16 frc16004=true:=by decide +kernel
@[reducible] private noncomputable def frc16005:List FQ.C:=[⟨[fr21,fr22,fr34,fr2,fr23,fr7,fr24,fr35,fr12,fr79,fr74,fr27,fr80,fr55,fr14,fr29,fr283],[1054129832,621929196,834714600,4143105044,223458976,400,3052055400,1054193832,137283312,26429516,180069524,1500930616,915537291,55647640,1827561656,1338702580,4]⟩,⟨[fr1,fr21,fr23,fr5,fr6,fr7,fr11,fr12,fr79,fr74,fr80,fr76,fr62,fr14,fr30,fr54,fr283],[141668132400,234929763900,16759423200,131494459290,12167102700,30000,58196672400,10296248400,1982213700,13505214300,66502340435,432591278,3524686083,137067124200,275486017470,14276197595,300]⟩,⟨[fr1,fr21,fr2,fr23,fr5,fr6,fr7,fr11,fr12,fr79,fr74,fr80,fr65,fr14,fr30,fr54,fr283],[1888908432,2636856364,247770244,223458976,960797336,162228036,400,775955632,137283312,26429516,180069524,915537291,55647640,1827561656,3895334800,423699836,4]⟩,⟨[fr89,fr91,fr109,fr81,fr92,fr96,fr5,fr8,fr13,fr16,fr97,fr27,fr93,fr94,fr14,fr204,fr284],[79288548,2473675844,3681493980,7154443792,670376928,78210395,1667623440,1200,333885840,16734084952,540208572,486684108,11479259540,411849936,3009009124,877771688,12]⟩,⟨[fr20,fr91,fr109,fr81,fr92,fr5,fr8,fr13,fr16,fr102,fr97,fr27,fr93,fr94,fr14,fr204,fr284],[159655249,2473675844,3681493980,7154443792,670376928,1667623440,1200,333885840,16734084952,79288548,540208572,486684108,11479259540,411849936,3009009124,877771688,12]⟩,⟨[fr20,fr105,fr91,fr109,fr81,fr92,fr5,fr8,fr13,fr102,fr97,fr106,fr27,fr93,fr14,fr204,fr284],[159655249,-411849936,2473675844,3681493980,7154443792,670376928,1667623440,1200,333885840,79288548,540208572,16734084952,486684108,11479259540,3009009124,877771688,12]⟩,⟨[fr20,fr107,fr91,fr109,fr81,fr92,fr5,fr8,fr13,fr102,fr97,fr108,fr27,fr93,fr14,fr204,fr284],[159655249,-16596801640,2473675844,3681493980,7154443792,670376928,1667623440,1200,333885840,79288548,540208572,137283312,486684108,11479259540,3009009124,877771688,12]⟩,⟨[fr20,fr91,fr109,fr81,fr92,fr5,fr8,fr13,fr102,fr97,fr27,fr110,fr111,fr93,fr14,fr204,fr284],[159655249,2473675844,3681493980,7154443792,670376928,1667623440,1200,333885840,79288548,540208572,486684108,16322235016,411849936,11479259540,3009009124,877771688,12]⟩,⟨[fr109,fr81,fr5,fr8,fr9,fr13,fr16,fr97,fr115,fr27,fr116,fr94,fr14,fr117,fr204,fr285,fr284],[3691167242,5181908502,9589147268,800,446917952,222590560,3090937634,360139048,258279917,324456072,52859032,274566624,2418285390,7240560386,172901818,1236837922,8]⟩,⟨[fr143,fr91,fr5,fr6,fr8,fr11,fr39,fr12,fr13,fr146,fr286,fr127,fr150,fr147,fr141,fr14,fr284],[3318142032,1077182673,1542393924,243342054,600,1558498806,1840746990,205924968,166942920,2708984443,3030645327,159655249,335188464,270104286,39644274,1664159811,6]⟩,⟨[fr193,fr143,fr91,fr109,fr92,fr5,fr8,fr12,fr13,fr125,fr74,fr291,fr292,fr14,fr154,fr293,fr284],[-153591448,1106047344,51877995,3247594878,111729488,5545962336,200,68641656,55647640,90034762,13214758,2634012548,81114018,861902833,1338702580,1081203937,2]⟩,⟨[fr193,fr143,fr294,fr91,fr109,fr92,fr59,fr8,fr24,fr12,fr13,fr125,fr74,fr291,fr292,fr154,fr284],[4871950689,11060473440,27635151644,13334510288,6844488104,1117294880,4196702008,2000,25631460676,686416560,556476400,900347620,132147580,708664804,811140180,13387025800,20]⟩,⟨[fr215,fr143,fr296,fr91,fr109,fr92,fr59,fr6,fr8,fr24,fr12,fr13,fr17,fr135,fr297,fr154,fr284],[-1186669093,6636284064,16864556908,7858973212,3681493980,670376928,2376288244,486684108,1200,14386745680,411849936,333885840,79288548,540208572,16155892104,9005583696,12]⟩,⟨[fr318,fr319,fr22,fr2,fr320,fr7,fr24,fr39,fr12,fr13,fr321,fr322,fr27,fr77,fr14,fr29,fr315],[-1597592579,707378391,29341459173,8385198038,100765520,200,42670842145,10507317211,119485564,55436774,71160162,24619192,707378391,707378391,973347828,629919353,2]⟩,⟨[fr318,fr1,fr22,fr81,fr320,fr6,fr7,fr11,fr39,fr12,fr321,fr322,fr76,fr14,fr30,fr31,fr315],[-2917987337,2581167126,4422839892,737865168,302296560,232377114,600,1655929074,7102573342,358456692,213480486,73857576,55436774,2920043484,6428897214,7260448824,6]⟩,⟨[fr318,fr34,fr2,fr320,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr36,fr14,fr29,fr37,fr315],[-460019667,321364177,2331788994,100765520,200,668197144,1824481573,3885121711,119485564,71160162,24619192,707378391,27718387,973347828,629919353,919912224,2]⟩,⟨[fr318,fr22,fr2,fr320,fr38,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr30,fr315],[-460019667,919912224,2974517348,100765520,27718387,200,2873566076,306021302,5775177480,119485564,71160162,24619192,707378391,973347828,629919353,277183870,2]⟩,⟨[fr318,fr1,fr22,fr2,fr320,fr52,fr6,fr7,fr35,fr11,fr39,fr12,fr321,fr322,fr14,fr30,fr315],[-460019667,780687922,365544484,757046388,100765520,27718387,77459038,200,634068860,146619062,3784026702,119485564,71160162,24619192,973347828,831551610,2]⟩,⟨[fr318,fr22,fr34,fr2,fr320,fr42,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr315],[-460019667,919912224,415775805,2142965738,100765520,27718387,200,1764830596,444613237,4943625870,119485564,71160162,24619192,707378391,973347828,629919353,2]⟩,⟨[fr318,fr22,fr2,fr320,fr43,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr30,fr315],[-2760118002,5519473344,11194691208,604593120,27718387,1200,7262777136,5162334252,25226813300,716913384,426960972,147715152,4244270346,5840086968,3779516118,1108735480,12]⟩,⟨[fr318,fr22,fr2,fr320,fr44,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr30,fr315],[-5520236004,11038946688,24606853376,1209186240,27718387,2400,18960496192,10324668504,52671097560,1433826768,853921944,295430304,8488540692,11680173936,7559032236,1108735480,24]⟩,⟨[fr318,fr1,fr2,fr320,fr5,fr6,fr7,fr35,fr11,fr39,fr12,fr321,fr322,fr46,fr14,fr37,fr315],[-460019667,963460164,757046388,100765520,466007126,77459038,200,2114399838,512163546,3273839269,119485564,71160162,24619192,27718387,973347828,831551610,2]⟩,⟨[fr318,fr22,fr2,fr320,fr40,fr52,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr30,fr315],[-11500491675,16945491320,34539918140,2519138000,390343961,302615714,5000,27562040330,90697227940,2987139100,1779004050,615479800,17684459775,24333695700,15747983825,12981911030,50]⟩,⟨[fr318,fr22,fr2,fr320,fr42,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr46,fr14,fr29,fr315],[-920039334,1285456708,3731563736,201531040,27718387,400,1866557972,2275145824,8085556585,238971128,142320324,49238384,1414756782,27718387,1946695656,1259838706,4]⟩]
private theorem frk16005:FQ.allOk 16 frc16005=true:=by decide +kernel
@[reducible] private noncomputable def frc16006:List FQ.C:=[⟨[fr318,fr22,fr34,fr2,fr320,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr55,fr14,fr29,fr315],[-460019667,919912224,415775805,2142965738,100765520,200,1764830596,444613237,3696298455,119485564,71160162,24619192,707378391,27718387,973347828,629919353,2]⟩,⟨[fr318,fr2,fr320,fr45,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr62,fr14,fr29,fr37,fr315],[-18400786680,80416992680,4030620800,787371303,8000,7446035140,85833830000,177982009995,4779422560,2846406480,984767680,28295135640,321364177,38933913120,25196774120,33582847190,80]⟩,⟨[fr318,fr22,fr2,fr320,fr52,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr30,fr151,fr315],[-460019667,365544484,757046388,100765520,27718387,200,1414756782,3003338780,119485564,71160162,24619192,707378391,973347828,629919353,831551610,1561375844,2]⟩,⟨[fr318,fr22,fr2,fr320,fr42,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr62,fr14,fr29,fr315],[-5060216337,9287482854,22741071508,1108420720,221747096,2200,16918481726,9464279462,49806350715,1314341204,782761782,270811112,7781162301,83155161,10706826108,6929112883,22]⟩,⟨[fr318,fr2,fr320,fr48,fr63,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr37,fr151,fr315],[-9200393340,24461070280,2015310400,233003563,321364177,4000,47576986260,69386918120,2389711280,1423203240,492383840,14147567820,19466956560,12598387060,11970960940,19898121520,40]⟩,⟨[fr318,fr22,fr2,fr320,fr49,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr62,fr14,fr29,fr315],[-5060216337,9287482854,22741071508,1108420720,221747096,2200,16918481726,9464279462,49806350715,1314341204,782761782,270811112,7781162301,83155161,10706826108,6929112883,22]⟩,⟨[fr318,fr2,fr320,fr50,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr62,fr14,fr29,fr37,fr151,fr315],[-115004916750,290015952440,25191380000,787371303,50000,630945993860,812202253200,29871391000,17790040500,6154798000,176844597750,2205368932,243336957000,157479838250,207924366680,280221371120,500]⟩,⟨[fr318,fr22,fr2,fr320,fr40,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr30,fr315],[-460019667,919912224,1865781868,100765520,27718387,200,1210462856,860389042,4112074260,119485564,71160162,24619192,707378391,973347828,629919353,277183870,2]⟩,⟨[fr318,fr2,fr320,fr51,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr62,fr14,fr29,fr37,fr151,fr315],[-239210226840,635987827280,52398070400,787371303,104000,1304808902720,1711427083140,62132493280,37003284240,12801979840,367836763320,4965105604,506140870560,327558063560,428703300440,517351159520,1040]⟩,⟨[fr318,fr320,fr45,fr5,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr30,fr151,fr323,fr315],[-460019667,100765520,27718387,2054605124,200,3280538650,2800660132,119485564,71160162,24619192,707378391,973347828,629919353,277183870,3995380844,2974517348,2]⟩,⟨[fr318,fr320,fr48,fr5,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr30,fr151,fr323,fr315],[-460019667,100765520,27718387,945869644,200,2726170910,2246292392,119485564,71160162,24619192,707378391,973347828,629919353,277183870,3441013104,1865781868,2]⟩,⟨[fr318,fr320,fr49,fr5,fr7,fr70,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr151,fr323,fr315],[-460019667,100765520,27718387,1223053514,200,831551610,2171803170,2800660132,119485564,71160162,24619192,707378391,973347828,629919353,3441013104,2974517348,2]⟩,⟨[fr318,fr320,fr50,fr5,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr30,fr151,fr323,fr315],[-2760118002,604593120,27718387,5675217864,1200,16357025460,14032122092,716913384,426960972,147715152,4244270346,5840086968,3779516118,1108735480,20646078624,11194691208,12]⟩,⟨[fr318,fr320,fr51,fr5,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr14,fr29,fr30,fr151,fr323,fr315],[-5520236004,1209186240,27718387,13567906688,2400,34931521880,28064244184,1433826768,853921944,295430304,8488540692,11680173936,7559032236,1108735480,41292157248,24606853376,24]⟩,⟨[fr318,fr324,fr159,fr320,fr5,fr6,fr7,fr39,fr12,fr325,fr321,fr322,fr76,fr62,fr14,fr154,fr315],[-33622252295,142571308290,258075982800,7557414000,86453677170,5809427850,15000,116060342410,8961417300,349671794730,5337012150,1846439400,175844546,1815112206,73001087100,106106758650,150]⟩,⟨[fr318,fr2,fr320,fr45,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr65,fr14,fr29,fr37,fr315],[-13800590010,57099102740,3022965600,510187433,6000,764063700,70802656040,126657518735,3584566920,2134804860,738575760,21221351730,321364177,29200434840,18897580590,27597366720,60]⟩,⟨[fr318,fr22,fr2,fr320,fr42,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr65,fr14,fr29,fr315],[-4600196670,9199122240,21429657380,1007655200,194028709,2000,17648305960,8603890420,45694276455,1194855640,711601620,246191920,7073783910,83155161,9733478280,6299193530,20]⟩,⟨[fr318,fr2,fr320,fr48,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr65,fr14,fr29,fr37,fr151,fr315],[-13800590010,36691605420,3022965600,510187433,6000,81006404700,96046272755,3584566920,2134804860,738575760,21221351730,321364177,29200434840,18897580590,27597366720,29847182280,60]⟩,⟨[fr318,fr22,fr2,fr320,fr49,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr27,fr65,fr14,fr29,fr315],[-4600196670,9199122240,21429657380,1007655200,194028709,2000,17648305960,8603890420,45694276455,1194855640,711601620,246191920,7073783910,83155161,9733478280,6299193530,20]⟩,⟨[fr318,fr2,fr320,fr50,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr65,fr14,fr29,fr37,fr151,fr315],[-87403736730,222176419000,19145448800,510187433,38000,513040563100,604041498840,22702257160,13520430780,4677646480,134401894290,2205368932,184936087320,119684677070,174783322560,209439651760,380]⟩,⟨[fr318,fr2,fr320,fr51,fr7,fr35,fr39,fr12,fr321,fr322,fr27,fr65,fr14,fr29,fr37,fr151,fr315],[-184007866800,489221405600,40306208000,510187433,80000,1080085396000,1284018219620,47794225600,28464064800,9847676800,282951356400,4965105604,389339131200,251967741200,367964889600,397962430400,800]⟩,⟨[fr318,fr324,fr159,fr320,fr5,fr6,fr7,fr39,fr12,fr325,fr321,fr322,fr65,fr14,fr154,fr152,fr315],[-460019667,1940287090,3441013104,100765520,1223053514,77459038,200,1553332717,119485564,4943641870,71160162,24619192,27718387,973347828,1414756782,202678648,2]⟩,⟨[fr318,fr1,fr2,fr320,fr7,fr24,fr35,fr39,fr12,fr321,fr322,fr68,fr77,fr326,fr14,fr327,fr315],[-839846125,574482579,4493823180,100765520,200,6695598414,285906463,6760230411,119485564,71160162,24619192,55436774,277183870,144288058,973347828,410570352,2]⟩,⟨[fr66,fr328,fr2,fr320,fr5,fr7,fr70,fr35,fr39,fr12,fr321,fr322,fr286,fr68,fr14,fr151,fr315],[72144029,3589019368,2223308376,201531040,952585986,400,265791624,545237881,5318581564,238971128,142320324,49238384,1221109187,38729519,1946695656,2435409456,4]⟩]
private theorem frk16006:FQ.allOk 16 frc16006=true:=by decide +kernel
@[reducible] private noncomputable def frc16007:List FQ.C:=[⟨[fr318,fr66,fr1,fr22,fr2,fr320,fr7,fr70,fr24,fr35,fr39,fr12,fr321,fr322,fr329,fr14,fr315],[-293709345,55436774,629919353,1307969642,1976655416,100765520,200,55436774,3080106076,563090333,4076752325,119485564,71160162,24619192,77459038,973347828,2]⟩,⟨[fr318,fr66,fr1,fr22,fr67,fr2,fr320,fr24,fr35,fr39,fr12,fr316,fr322,fr317,fr28,fr14,fr315],[-7358860432,1098105462,15794677419,38052748676,1098105462,49298746896,2418372480,86753388272,9119521221,100145308545,2867653536,4800,590860608,1707843888,77459038,23360347872,48]⟩,⟨[fr330,fr1,fr22,fr320,fr7,fr35,fr39,fr12,fr331,fr332,fr27,fr28,fr14,fr29,fr30,fr31,fr315],[-2917987337,815783911,8691471490,302296560,600,102279995,5060006257,358456692,213480486,73857576,1638971906,55436774,2920043484,2737077368,7260448824,7260448824,6]⟩,⟨[fr330,fr22,fr2,fr320,fr7,fr24,fr35,fr39,fr12,fr331,fr332,fr27,fr36,fr14,fr29,fr30,fr315],[-460019667,919912224,2974517348,100765520,200,2873566076,306021302,4527850065,119485564,71160162,24619192,707378391,27718387,973347828,629919353,277183870,2]⟩,⟨[fr330,fr1,fr22,fr2,fr320,fr6,fr7,fr35,fr11,fr39,fr12,fr331,fr332,fr46,fr14,fr30,fr315],[-460019667,780687922,365544484,757046388,100765520,77459038,200,634068860,146619062,3091067027,119485564,71160162,24619192,27718387,973347828,831551610,2]⟩,⟨[fr330,fr22,fr34,fr2,fr320,fr7,fr24,fr35,fr39,fr12,fr331,fr332,fr27,fr55,fr14,fr29,fr315],[-460019667,919912224,415775805,2142965738,100765520,200,1764830596,444613237,3696298455,119485564,71160162,24619192,707378391,27718387,973347828,629919353,2]⟩,⟨[fr330,fr1,fr22,fr81,fr320,fr6,fr7,fr11,fr39,fr12,fr331,fr332,fr28,fr62,fr14,fr30,fr315],[-33622252295,59253841770,69657661162,69910638098,7557414000,1589158746,15000,80201428436,174434961450,8961417300,5337012150,1846439400,175844546,1815112206,73001087100,145208976480,150]⟩,⟨[fr330,fr1,fr22,fr81,fr2,fr320,fr6,fr7,fr11,fr39,fr12,fr331,fr332,fr65,fr14,fr30,fr315],[-460019667,860389042,919912224,394965500,202678648,100765520,77459038,200,700986802,2616400407,119485564,71160162,24619192,27718387,973347828,1940287090,2]⟩,⟨[fr330,fr66,fr1,fr22,fr2,fr320,fr7,fr70,fr24,fr35,fr39,fr12,fr331,fr332,fr68,fr14,fr315],[-897254842,72144029,1221109187,1415324195,5812327744,201531040,400,265791624,8600171849,545237881,10128710119,238971128,142320324,49238384,38729519,1946695656,4]⟩,⟨[fr66,fr1,fr22,fr67,fr2,fr320,fr7,fr24,fr35,fr39,fr12,fr334,fr331,fr335,fr68,fr14,fr315],[72144029,822421751,1415324195,265791624,5812327744,201531040,400,8068588601,943925317,9730022683,238971128,49238384,142320324,897254842,38729519,1946695656,4]⟩,⟨[fr1,fr22,fr67,fr2,fr320,fr6,fr7,fr70,fr24,fr39,fr12,fr334,fr331,fr335,fr76,fr14,fr315],[918063906,5254391502,802714178,7260448824,302296560,232377114,600,28837432,12091091828,12699918946,358456692,73857576,213480486,1102875131,55436774,2920043484,6]⟩,⟨[fr340,fr91,fr109,fr81,fr342,fr96,fr5,fr8,fr13,fr316,fr345,fr27,fr93,fr343,fr14,fr204,fr344],[73857576,1311414128,4244252346,833130454,302296560,114373055,3227416920,600,166310322,8315074348,213480486,232377114,5555684474,358456692,1608629356,2946385664,6]⟩,⟨[fr318,fr91,fr109,fr81,fr342,fr5,fr8,fr13,fr316,fr346,fr345,fr27,fr93,fr343,fr14,fr204,fr344],[107199673,1311414128,4244252346,833130454,302296560,3227416920,600,166310322,8315074348,73857576,213480486,232377114,5555684474,358456692,1608629356,2946385664,6]⟩,⟨[fr318,fr105,fr91,fr109,fr81,fr342,fr5,fr8,fr13,fr346,fr345,fr349,fr27,fr93,fr14,fr204,fr344],[107199673,-358456692,1311414128,4244252346,833130454,302296560,3227416920,600,166310322,73857576,213480486,8315074348,232377114,5555684474,1608629356,2946385664,6]⟩,⟨[fr318,fr350,fr91,fr109,fr81,fr342,fr5,fr8,fr13,fr346,fr345,fr108,fr27,fr93,fr14,fr204,fr344],[107199673,-8195588784,1311414128,4244252346,833130454,302296560,3227416920,600,166310322,73857576,213480486,119485564,232377114,5555684474,1608629356,2946385664,6]⟩,⟨[fr318,fr91,fr109,fr81,fr342,fr5,fr8,fr13,fr346,fr345,fr27,fr351,fr352,fr93,fr14,fr204,fr344],[107199673,1311414128,4244252346,833130454,302296560,3227416920,600,166310322,73857576,213480486,232377114,7956617656,358456692,5555684474,1608629356,2946385664,6]⟩,⟨[fr109,fr81,fr5,fr8,fr9,fr13,fr316,fr345,fr355,fr27,fr356,fr343,fr14,fr117,fr204,fr285,fr344],[1742604314,386994662,3146269486,200,100765520,55436774,810512114,71160162,92766607,77459038,24619192,119485564,645494296,1742610314,872844044,327853532,2]⟩,⟨[fr377,fr91,fr109,fr3,fr5,fr6,fr8,fr35,fr39,fr12,fr13,fr127,fr382,fr380,fr375,fr14,fr344],[1577375646,548507391,2538691400,2122135173,2578781078,116188557,300,655707064,1705569946,179228346,83155161,107199673,151148280,106740243,36928788,911514351,3]⟩,⟨[fr394,fr377,fr396,fr91,fr109,fr342,fr59,fr6,fr8,fr24,fr12,fr13,fr363,fr331,fr397,fr154,fr344],[-1517555779,6309502584,18039189448,9550648756,8488504692,604593120,3710561788,464754228,1200,26045021092,716913384,332620644,426960972,147715152,20783461500,8488540692,12]⟩,⟨[fr394,fr377,fr398,fr396,fr342,fr5,fr6,fr8,fr39,fr12,fr13,fr363,fr331,fr14,fr151,fr154,fr344],[145017735,1051583764,1311414128,1414756782,100765520,2387225768,77459038,200,1414750782,119485564,55436774,71160162,24619192,973347828,3441013104,1414756782,2]⟩,⟨[fr403,fr377,fr91,fr109,fr342,fr5,fr6,fr8,fr39,fr12,fr13,fr317,fr369,fr412,fr14,fr154,fr344],[107199673,3154751292,1311414128,5077382800,302296560,9616231848,232377114,600,4722554020,358456692,166310322,73857576,213480486,5555684474,1608629356,4244270346,6]⟩,⟨[fr403,fr377,fr416,fr91,fr81,fr342,fr5,fr8,fr39,fr12,fr13,fr156,fr196,fr317,fr369,fr14,fr344],[107199673,3154751292,5555684474,1311414128,5077382800,302296560,4538849048,600,4244252346,358456692,166310322,833112454,232377114,73857576,213480486,1608629356,6]⟩]
private theorem frk16007:FQ.allOk 16 frc16007=true:=by decide +kernel
@[reducible] private noncomputable def frc17000:List FQ.C:=[⟨[fr89,fr90,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr13,fr16,fr101,fr94,fr14,fr54,fr95],[157475400,1408535520,17342213076,11883122382,7600434590,1673463180,12319467636,1217821380,3000,9741778486,3255367058,835476960,18838135812,1364772681,715874070,1608233088,41107827840,30]⟩,⟨[fr89,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr13,fr16,fr97,fr101,fr94,fr14,fr54,fr95],[157475400,17342213076,11883122382,7600434590,1673463180,12319467636,1217821380,3000,9741778486,3255367058,835476960,18838135812,1408535520,2773308201,715874070,1608233088,41107827840,30]⟩,⟨[fr20,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr13,fr16,fr102,fr97,fr94,fr14,fr54,fr95],[3245734401,17342213076,11883122382,7600434590,1673463180,12319467636,1217821380,3000,9741778486,3255367058,835476960,18838135812,157475400,1408535520,715874070,1608233088,41107827840,30]⟩,⟨[fr20,fr105,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr13,fr102,fr97,fr106,fr14,fr54,fr95],[3245734401,-715874070,17342213076,11883122382,7600434590,1673463180,12319467636,1217821380,3000,9741778486,3255367058,835476960,157475400,1408535520,18838135812,1608233088,41107827840,30]⟩,⟨[fr20,fr107,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr13,fr102,fr97,fr108,fr14,fr54,fr95],[3245734401,-18599511122,17342213076,11883122382,7600434590,1673463180,12319467636,1217821380,3000,9741778486,3255367058,835476960,157475400,1408535520,238624690,1608233088,41107827840,30]⟩,⟨[fr20,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr13,fr102,fr97,fr110,fr111,fr14,fr54,fr95],[3245734401,17342213076,11883122382,7600434590,1673463180,12319467636,1217821380,3000,9741778486,3255367058,835476960,157475400,1408535520,18122261742,715874070,1608233088,41107827840,30]⟩,⟨[fr120,fr114,fr22,fr99,fr81,fr92,fr5,fr6,fr8,fr97,fr80,fr116,fr94,fr14,fr117,fr54,fr121,fr95],[27849232,120436853,1024906907,27849232,676495763,55782106,1364437795,40594046,100,46951184,161306897,5249180,23862469,449711849,528209678,1221974843,944429253,1]⟩,⟨[fr120,fr114,fr22,fr99,fr81,fr92,fr5,fr6,fr8,fr122,fr97,fr123,fr94,fr14,fr117,fr54,fr121,fr95],[27849232,120436853,1024906907,27849232,676495763,55782106,1364437795,40594046,100,5249180,46951184,145559357,23862469,449711849,528209678,1221974843,944429253,1]⟩,⟨[fr120,fr114,fr22,fr99,fr81,fr92,fr59,fr6,fr8,fr102,fr97,fr124,fr94,fr14,fr117,fr54,fr121,fr95],[27849232,120436853,1024906907,27849232,676495763,55782106,1364437795,40594046,100,5249180,46951184,145559357,23862469,1814149644,528209678,1221974843,944429253,1]⟩,⟨[fr91,fr109,fr81,fr5,fr8,fr9,fr12,fr13,fr16,fr125,fr126,fr27,fr127,fr130,fr14,fr131,fr54,fr95],[179721786,236745243,678855367,45629358,100,55782106,23862469,27849232,1374840417,46951184,5249180,40594046,23691037,481728141,269990063,481728141,1607006171,1]⟩,⟨[fr91,fr109,fr81,fr5,fr8,fr12,fr13,fr16,fr135,fr136,fr137,fr27,fr127,fr130,fr14,fr139,fr54,fr95],[179721786,236745243,678855367,45629358,100,23862469,27849232,1374840417,46951184,55782106,5249180,40594046,23691037,481728141,269990063,481728141,1607006171,1]⟩,⟨[fr143,fr91,fr109,fr81,fr5,fr8,fr12,fr13,fr135,fr136,fr27,fr127,fr141,fr130,fr14,fr144,fr54,fr95],[552072147,179721786,236745243,678855367,45629358,100,23862469,27849232,46951184,55782106,40594046,23691037,5249180,481728141,269990063,481728141,1607006171,1]⟩,⟨[fr143,fr149,fr22,fr3,fr8,fr12,fr13,fr156,fr157,fr150,fr147,fr141,fr158,fr14,fr151,fr86,fr54,fr95],[1104144294,907530254,172473512,1114146458,200,47724938,35401441,2235328088,101485115,111564212,93902368,10498360,20297023,899423698,3286030292,2438298318,1524890283,2]⟩,⟨[fr143,fr159,fr91,fr22,fr6,fr8,fr12,fr13,fr127,fr150,fr147,fr141,fr130,fr14,fr144,fr154,fr54,fr95],[552072147,724484725,179721786,191115885,40594046,100,23862469,27849232,23691037,55782106,46951184,5249180,481728141,269990063,481728141,760043459,1370260928,1]⟩,⟨[fr73,fr184,fr91,fr99,fr185,fr186,fr59,fr8,fr9,fr24,fr12,fr13,fr16,fr97,fr187,fr27,fr54,fr95],[5218836425,-24953906570,2536056430,9503975138,3374041318,15449931432,14548021636,4200,2342848452,8819346702,1002223698,1169667744,26720782966,1971949728,220465560,1704949932,42101027544,42]⟩,⟨[fr193,fr143,fr184,fr195,fr92,fr5,fr6,fr8,fr12,fr13,fr125,fr74,fr14,fr197,fr151,fr154,fr54,fr95],[-89860893,1772549085,610238469,1980520397,55782106,1202857080,40594046,100,23862469,27849232,46951184,5249180,449711849,610238469,1729251902,760043459,1370260928,1]⟩,⟨[fr193,fr184,fr91,fr92,fr5,fr6,fr8,fr12,fr13,fr16,fr198,fr125,fr74,fr14,fr151,fr154,fr54,fr95],[1081911467,-5780737692,3961040794,557821060,4106489212,405940460,1000,238624690,278492320,6040753914,5780737692,469511840,52491800,536077696,1448355844,7600434590,13702609280,10]⟩,⟨[fr193,fr143,fr211,fr159,fr184,fr212,fr92,fr5,fr6,fr8,fr12,fr13,fr125,fr74,fr14,fr154,fr54,fr95],[-89860893,1772549085,610238469,1729251902,610238469,1980520397,55782106,1202857080,40594046,100,23862469,27849232,46951184,5249180,449711849,760043459,1370260928,1]⟩,⟨[fr193,fr184,fr91,fr81,fr92,fr5,fr8,fr12,fr13,fr16,fr196,fr157,fr125,fr74,fr14,fr204,fr54,fr95],[1081911467,-5780737692,3961040794,1448355844,557821060,4106489212,1000,238624690,278492320,6040753914,405940460,5780737692,469511840,52491800,536077696,6152078746,13702609280,10]⟩,⟨[fr213,fr184,fr91,fr99,fr186,fr5,fr59,fr8,fr9,fr24,fr12,fr13,fr16,fr214,fr25,fr27,fr54,fr95],[3245734401,-17342213076,1329462976,6788553670,10553659406,3374041318,8945426318,3000,1673463180,2443486138,715874070,835476960,18122261742,1408535520,157475400,1217821380,30554168434,30]⟩,⟨[fr215,fr184,fr99,fr186,fr92,fr59,fr6,fr8,fr100,fr12,fr13,fr16,fr17,fr135,fr216,fr154,fr54,fr95],[933681785,-5033505822,613463784,3305137858,446256848,3012580924,324752368,800,1114904180,190899752,222793856,5650434468,41993440,375609472,681526114,4239956320,8338475680,8]⟩,⟨[fr215,fr143,fr184,fr91,fr81,fr186,fr92,fr5,fr6,fr8,fr12,fr13,fr17,fr135,fr217,fr154,fr54,fr95],[170531587,730494432,-738897078,321053240,2677206336,738897078,223128424,2691527684,162376184,400,95449876,111396928,20996720,187804736,2622329998,362967500,2119816636,4]⟩,⟨[fr215,fr184,fr91,fr81,fr92,fr5,fr8,fr12,fr13,fr16,fr196,fr157,fr17,fr135,fr14,fr204,fr54,fr95],[1081911467,-5780737692,3961040794,1448355844,557821060,4106489212,1000,238624690,278492320,6040753914,405940460,5780737692,52491800,469511840,536077696,6152078746,13702609280,10]⟩,⟨[fr218,fr143,fr184,fr219,fr120,fr99,fr8,fr9,fr100,fr12,fr220,fr122,fr158,fr221,fr14,fr151,fr54,fr95],[-26221175934,137735908146,162870758262,57766808961,313796835,16411277368,7800,4351004268,3624404393,1861272582,3662192352,409436040,1858443261,4267437456,35077524222,118470370988,39507530283,78]⟩]
private theorem frk17000:FQ.allOk 17 frc17000=true:=by decide +kernel
@[reducible] private noncomputable def frc17001:List FQ.C:=[⟨[fr218,fr143,fr184,fr219,fr120,fr22,fr99,fr8,fr9,fr24,fr12,fr220,fr122,fr222,fr14,fr54,fr223,fr95],[-436678071,2247781885,2077963508,891090393,83547696,2410002766,678855367,300,167346318,922399431,71587407,140853552,15747540,121782138,1349135547,3136144695,755324251,3]⟩,⟨[fr218,fr143,fr184,fr22,fr224,fr8,fr9,fr24,fr12,fr220,fr122,fr27,fr225,fr226,fr14,fr29,fr227,fr95],[-66605588400,354418126530,168927981060,329752651222,56309537020,3000,1673463180,326583776592,715874070,1408535520,157475400,11400651885,48708682430,6390976161,13491355470,10182830505,11946475362,30]⟩,⟨[fr218,fr143,fr184,fr228,fr99,fr6,fr8,fr9,fr11,fr12,fr220,fr122,fr225,fr226,fr14,fr54,fr223,fr95],[-21719111423,109855897667,-6076023410,5782709458,117577763727,8971284166,22100,12327845426,184763686742,5273605649,10376211664,1160068780,109641886247,185985407,99386318629,83543892594,38736255092,221]⟩,⟨[fr218,fr143,fr184,fr219,fr8,fr9,fr100,fr12,fr229,fr220,fr122,fr27,fr230,fr14,fr29,fr151,fr54,fr95],[-2749284636,14338180084,17348585148,6745963994,1200,669385272,1218352914,286349628,3068898903,563414208,62990160,4560260754,167095392,5396542188,4073132202,27161829567,25587679531,12]⟩,⟨[fr218,fr143,fr184,fr219,fr109,fr8,fr9,fr24,fr12,fr220,fr122,fr27,fr236,fr237,fr14,fr29,fr54,fr95],[-736706426,3874989054,5525487056,2070032338,4974050598,200,111564212,1515546794,47724938,93902368,10498360,760043459,963102278,55698464,899423698,678855367,2453499278,2]⟩,⟨[fr218,fr143,fr184,fr219,fr22,fr109,fr8,fr9,fr24,fr12,fr220,fr122,fr27,fr236,fr237,fr14,fr29,fr95],[-736706426,3874989054,5525487056,2070032338,2453499278,2520551320,200,111564212,1515546794,47724938,93902368,10498360,760043459,963102278,55698464,899423698,678855367,2]⟩,⟨[fr143,fr184,fr219,fr120,fr22,fr99,fr81,fr92,fr8,fr12,fr97,fr238,fr124,fr158,fr14,fr54,fr223,fr95],[21280748142,21126357374,7727316313,318612969,7280892718,3287570569,1991338485,1004077908,1800,429524442,845121312,94485240,4081454082,182673207,8094813282,15705401387,4641683116,18]⟩,⟨[fr143,fr184,fr22,fr92,fr8,fr24,fr12,fr97,fr238,fr27,fr124,fr225,fr226,fr14,fr29,fr54,fr223,fr95],[7169090042,1928328580,2459722446,334692636,600,9105696470,143174814,281707104,31495080,2280130377,1374642318,1092851620,83547696,2698271094,2036566101,6035862328,3982158454,6]⟩,⟨[fr143,fr184,fr219,fr109,fr92,fr8,fr12,fr97,fr238,fr27,fr239,fr124,fr230,fr14,fr29,fr54,fr223,fr95],[14338180084,771885630,814279850,4919444892,669385272,1200,286349628,563414208,62990160,4560260754,2356665615,2749284636,167095392,5396542188,4073132202,22518780628,4793371443,12]⟩,⟨[fr143,fr184,fr219,fr22,fr109,fr92,fr8,fr24,fr12,fr97,fr238,fr27,fr124,fr236,fr237,fr14,fr29,fr95],[3874989054,5525487056,2070032338,2453499278,2520551320,111564212,200,1515546794,47724938,93902368,10498360,760043459,736706426,963102278,55698464,899423698,678855367,2]⟩,⟨[fr143,fr184,fr219,fr109,fr92,fr8,fr24,fr12,fr97,fr238,fr27,fr124,fr236,fr237,fr14,fr29,fr54,fr95],[3874989054,5525487056,2070032338,4974050598,111564212,200,1515546794,47724938,93902368,10498360,760043459,736706426,963102278,55698464,899423698,678855367,2453499278,2]⟩,⟨[fr143,fr184,fr219,fr120,fr22,fr99,fr81,fr92,fr8,fr12,fr102,fr97,fr240,fr158,fr14,fr54,fr223,fr95],[21280748142,21126357374,7727316313,318612969,7280892718,3287570569,1991338485,1004077908,1800,429524442,94485240,845121312,4081454082,182673207,8094813282,15705401387,4641683116,18]⟩,⟨[fr143,fr184,fr22,fr92,fr8,fr24,fr12,fr102,fr97,fr27,fr240,fr225,fr226,fr14,fr29,fr54,fr223,fr95],[7169090042,1928328580,2459722446,334692636,600,9105696470,143174814,31495080,281707104,2280130377,1374642318,1092851620,83547696,2698271094,2036566101,6035862328,3982158454,6]⟩,⟨[fr143,fr184,fr219,fr109,fr92,fr8,fr12,fr102,fr97,fr27,fr239,fr240,fr230,fr14,fr29,fr54,fr223,fr95],[14338180084,771885630,814279850,4919444892,669385272,1200,286349628,62990160,563414208,4560260754,2356665615,2749284636,167095392,5396542188,4073132202,22518780628,4793371443,12]⟩,⟨[fr143,fr184,fr219,fr109,fr92,fr8,fr24,fr12,fr102,fr97,fr27,fr240,fr236,fr237,fr14,fr29,fr54,fr95],[3874989054,5525487056,2070032338,4974050598,111564212,200,1515546794,47724938,10498360,93902368,760043459,736706426,963102278,55698464,899423698,678855367,2453499278,2]⟩,⟨[fr241,fr184,fr105,fr91,fr99,fr186,fr92,fr5,fr59,fr8,fr24,fr13,fr214,fr25,fr27,fr242,fr54,fr95],[-18838135812,-17342213076,-715874070,1329462976,6788553670,10553659406,1673463180,3374041318,8945426318,3000,2443486138,835476960,1408535520,157475400,1217821380,3245734401,30554168434,30]⟩,⟨[fr243,fr241,fr184,fr105,fr91,fr99,fr186,fr5,fr59,fr8,fr9,fr24,fr13,fr214,fr25,fr27,fr54,fr95],[3245734401,-18838135812,-17342213076,-715874070,1329462976,6788553670,10553659406,3374041318,8945426318,3000,1673463180,2443486138,835476960,1408535520,157475400,1217821380,30554168434,30]⟩,⟨[fr241,fr184,fr105,fr219,fr120,fr92,fr8,fr214,fr25,fr248,fr249,fr158,fr250,fr251,fr151,fr154,fr252,fr95],[1915387487020,1981977813312,-19376324828,619368599535,16575160417,45295070072,81200,38124361408,4262334160,320711074530,369411259294,21459370858,52875118080,365166021388,1404152544424,508311816288,15420954891,812]⟩,⟨[fr241,fr184,fr105,fr219,fr253,fr92,fr8,fr214,fr25,fr248,fr249,fr158,fr250,fr14,fr151,fr154,fr54,fr95],[6703998452,6843577167,-71587407,2141946229,1193021961,167346318,300,140853552,15747540,1105059639,1444653417,83547696,212408646,2542157508,5187755706,1869470709,106444658,3]⟩,⟨[fr241,fr184,fr105,fr219,fr120,fr92,fr5,fr8,fr214,fr25,fr248,fr249,fr158,fr251,fr151,fr154,fr54,fr95],[3147678504,2863115610,-47724938,908743018,35401441,111564212,455721237,200,93902368,10498360,453494898,1246313806,20297023,899423698,3458503804,1317116688,448578476,2]⟩,⟨[fr241,fr184,fr105,fr219,fr253,fr254,fr92,fr8,fr214,fr25,fr248,fr249,fr158,fr14,fr151,fr154,fr54,fr95],[8451795164,7314894954,-143174814,2336813203,3129474183,106204323,334692636,600,281707104,31495080,1148076048,3951350064,60891069,5827745277,10375511412,3951350064,1628946956,6]⟩,⟨[fr241,fr184,fr105,fr219,fr120,fr263,fr264,fr92,fr8,fr214,fr25,fr249,fr251,fr151,fr154,fr54,fr265,fr95],[860320868,415709489,-23862469,124826947,41228648,689272756,40594046,55782106,100,46951184,5249180,677586163,449711849,1729251902,760043459,526619170,13379416,1]⟩,⟨[fr241,fr184,fr105,fr219,fr120,fr253,fr263,fr92,fr8,fr214,fr25,fr249,fr158,fr14,fr151,fr154,fr54,fr95],[1938358776,1049136018,-47724938,304083154,35401441,1370277131,1813979592,111564212,200,93902368,10498360,1246313806,20297023,2269700829,3458503804,1317116688,1053238340,2]⟩,⟨[fr241,fr184,fr105,fr219,fr120,fr266,fr264,fr92,fr8,fr214,fr25,fr248,fr249,fr14,fr151,fr154,fr54,fr95],[44802590644,32741439030,-1002223698,10716273473,592618611,577049133,1704949932,2342848452,4200,1971949728,220465560,4959394728,30736588056,18887897658,72628579884,31921825278,15505478836,42]⟩]
private theorem frk17001:FQ.allOk 17 frc17001=true:=by decide +kernel
@[reducible] private noncomputable def frc17002:List FQ.C:=[⟨[fr241,fr184,fr105,fr120,fr22,fr109,fr92,fr8,fr214,fr25,fr248,fr269,fr239,fr158,fr14,fr151,fr204,fr95],[17555878556,684432780,-238624690,177007205,826432613,1392079692,557821060,1000,469511840,52491800,2267474490,8957798084,2726229054,101485115,4497118490,15074006715,6585583440,10]⟩,⟨[fr241,fr184,fr105,fr219,fr92,fr8,fr214,fr25,fr248,fr249,fr27,fr226,fr14,fr29,fr270,fr151,fr223,fr95],[7880088950,4257276149,-95449876,686825515,223128424,400,187804736,20996720,916428212,4794218197,1520086918,55698464,1798847396,1357710734,1639814964,5270542460,411616287,4]⟩,⟨[fr241,fr184,fr105,fr22,fr92,fr224,fr8,fr24,fr214,fr25,fr248,fr27,fr226,fr14,fr29,fr54,fr271,fr95],[117900750820,56309327020,-238624690,77445095454,557821060,35006073150,1000,60152576434,469511840,52491800,22201862800,3800217295,2130325387,4497118490,3394276835,48708682430,3982158454,10]⟩,⟨[fr241,fr184,fr105,fr272,fr273,fr22,fr92,fr8,fr214,fr25,fr248,fr27,fr225,fr14,fr29,fr151,fr54,fr95],[2570038108,-299609980,-143174814,4260650774,167095392,704939108,334692636,600,281707104,31495080,539165358,2280130377,3961040794,2698271094,2036566101,5709531510,299483980,6]⟩,⟨[fr241,fr211,fr159,fr184,fr105,fr22,fr92,fr6,fr8,fr214,fr25,fr248,fr226,fr14,fr154,fr54,fr223,fr95],[3512957614,546425810,-5645699855,964164290,-71587407,683435413,167346318,121782138,300,140853552,15747540,687321159,41773848,1349135547,2280130377,4110782784,2537505037,3]⟩,⟨[fr241,fr184,fr105,fr219,fr276,fr92,fr5,fr8,fr100,fr214,fr25,fr27,fr230,fr251,fr29,fr151,fr54,fr95],[1120067460,1058574434,-47724938,513375191,1832856424,111564212,1709313821,200,203058819,93902368,10498360,760043459,27849232,899423698,678855367,4015488444,3341115945,2]⟩,⟨[fr241,fr184,fr105,fr219,fr109,fr92,fr8,fr24,fr214,fr25,fr248,fr27,fr236,fr237,fr14,fr29,fr54,fr95],[3827264116,5525487056,-47724938,2070032338,4974050598,111564212,200,1515546794,93902368,10498360,736706426,760043459,963102278,55698464,899423698,678855367,2453499278,2]⟩,⟨[fr241,fr184,fr105,fr219,fr22,fr109,fr92,fr8,fr24,fr214,fr25,fr248,fr27,fr236,fr237,fr14,fr29,fr95],[3827264116,5525487056,-47724938,2070032338,2453499278,2520551320,111564212,200,1515546794,93902368,10498360,736706426,760043459,963102278,55698464,899423698,678855367,2]⟩,⟨[fr107,fr184,fr91,fr99,fr186,fr92,fr5,fr59,fr8,fr24,fr13,fr214,fr25,fr108,fr27,fr280,fr54,fr95],[-18599511122,-17342213076,1329462976,6788553670,10553659406,1673463180,3374041318,8945426318,3000,2443486138,835476960,1408535520,157475400,238624690,1217821380,3245734401,30554168434,30]⟩,⟨[fr281,fr107,fr184,fr219,fr91,fr99,fr186,fr5,fr59,fr8,fr9,fr13,fr214,fr25,fr108,fr27,fr54,fr95],[7056716721,-40729248872,-37223036334,1221743069,2457665301,16292528808,24595736733,9563790846,19269885639,7200,4016311632,2005144704,3380485248,377940960,572699256,2922771312,72841307014,72]⟩,⟨[fr107,fr184,fr219,fr120,fr22,fr99,fr92,fr6,fr8,fr100,fr214,fr25,fr282,fr108,fr14,fr54,fr223,fr95],[15400398629,16552919602,7241220274,584833872,17873606885,5320304213,1171424226,852474966,2100,435270879,985974864,110232780,3056746497,167037283,9443948829,20949425342,3280094711,21]⟩,⟨[fr184,fr219,fr91,fr99,fr186,fr92,fr5,fr8,fr13,fr214,fr25,fr27,fr110,fr111,fr14,fr54,fr223,fr95],[-2998723150,1975406961,819221767,5430842936,3494101097,1338770544,9611225495,2400,668381568,1126828416,125980320,974257104,649342616,572699256,2985660415,27416754214,4704477814,24]⟩,⟨[fr120,fr89,fr90,fr22,fr109,fr99,fr81,fr92,fr5,fr6,fr8,fr13,fr16,fr93,fr94,fr14,fr86,fr284],[1,13214758,90034762,2577431847,613582331,1,264092679,111729488,2855369049,81114018,200,55647639,1964455536,1500930612,68641656,913780828,1236837934,2]⟩,⟨[fr89,fr90,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr16,fr101,fr94,fr14,fr284],[79288548,540208572,6887555724,4769527752,3001861232,670376928,4873685184,486684108,1200,3885694492,1349331092,3681493980,333885840,7550677320,529506987,411849936,713157216,12]⟩,⟨[fr89,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr16,fr97,fr101,fr94,fr14,fr284],[79288548,6887555724,4769527752,3001861232,670376928,4873685184,486684108,1200,3885694492,1349331092,3681493980,333885840,7550677320,540208572,1069715559,411849936,713157216,12]⟩,⟨[fr20,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr16,fr102,fr97,fr94,fr14,fr284],[1307581203,6887555724,4769527752,3001861232,670376928,4873685184,486684108,1200,3885694492,1349331092,3681493980,333885840,7550677320,79288548,540208572,411849936,713157216,12]⟩,⟨[fr20,fr105,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr102,fr97,fr106,fr14,fr284],[1307581203,-411849936,6887555724,4769527752,3001861232,670376928,4873685184,486684108,1200,3885694492,1349331092,3681493980,333885840,79288548,540208572,7550677320,713157216,12]⟩,⟨[fr20,fr107,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr102,fr97,fr108,fr14,fr284],[1307581203,-7413394008,6887555724,4769527752,3001861232,670376928,4873685184,486684108,1200,3885694492,1349331092,3681493980,333885840,79288548,540208572,137283312,713157216,12]⟩,⟨[fr20,fr98,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr102,fr97,fr110,fr111,fr14,fr284],[1307581203,6887555724,4769527752,3001861232,670376928,4873685184,486684108,1200,3885694492,1349331092,3681493980,333885840,79288548,540208572,7138827384,411849936,713157216,12]⟩,⟨[fr120,fr114,fr22,fr109,fr99,fr81,fr92,fr5,fr6,fr8,fr97,fr80,fr116,fr94,fr14,fr117,fr121,fr284],[111295280,481868736,2310614368,1820328676,111295280,2667975392,223458976,5485036260,162228036,400,180069524,660939999,26429516,137283312,1827561656,2074811376,3809219204,4]⟩,⟨[fr120,fr114,fr22,fr109,fr99,fr81,fr92,fr5,fr6,fr8,fr122,fr97,fr123,fr94,fr14,fr117,fr121,fr284],[111295280,481868736,2310614368,1820328676,111295280,2667975392,223458976,5485036260,162228036,400,26429516,180069524,581651451,137283312,1827561656,2074811376,3809219204,4]⟩,⟨[fr120,fr114,fr22,fr109,fr99,fr81,fr92,fr5,fr6,fr8,fr102,fr97,fr124,fr94,fr14,fr117,fr121,fr284],[111295280,481868736,2310614368,1820328676,111295280,2667975392,223458976,5485036260,162228036,400,26429516,180069524,581651451,137283312,1827561656,2074811376,3809219204,4]⟩,⟨[fr91,fr109,fr81,fr5,fr8,fr9,fr39,fr12,fr13,fr16,fr125,fr126,fr27,fr127,fr130,fr14,fr131,fr284],[1077182673,1401861146,4016107740,235270627,600,335188464,438885844,205924968,166942920,8161117508,270104286,39644274,243342054,159655249,2869814885,1664159811,2869814885,6]⟩,⟨[fr91,fr109,fr81,fr5,fr8,fr12,fr13,fr16,fr135,fr136,fr137,fr27,fr127,fr130,fr14,fr139,fr204,fr284],[1077182673,1840746990,3577221896,674156471,600,205924968,166942920,8161117508,270104286,335188464,39644274,243342054,159655249,2869814885,1664159811,2869814885,438885844,6]⟩]
private theorem frk17002:FQ.allOk 17 frc17002=true:=by decide +kernel
@[reducible] private noncomputable def frc17003:List FQ.C:=[⟨[fr143,fr91,fr109,fr81,fr5,fr8,fr39,fr12,fr13,fr135,fr136,fr27,fr127,fr141,fr130,fr14,fr144,fr284],[3318142032,1077182673,1401861146,4016107740,235270627,600,438885844,205924968,166942920,270104286,335188464,243342054,159655249,39644274,2869814885,1664159811,2869814885,6]⟩,⟨[fr73,fr184,fr91,fr109,fr99,fr185,fr59,fr6,fr8,fr9,fr100,fr24,fr12,fr13,fr16,fr97,fr187,fr284],[2852303933,-8432278454,7858973212,3681493980,3001861232,7723613650,2376288244,486684108,1200,670376928,5430417222,17388606912,411849936,333885840,10228272844,540208572,79288548,12]⟩,⟨[fr193,fr184,fr155,fr194,fr22,fr109,fr99,fr92,fr8,fr100,fr12,fr13,fr16,fr125,fr74,fr27,fr14,fr284],[475943043,-1125697962,8116494169,2980954845,3592935502,920373495,669351290,167594232,300,456346672,102962484,83471460,592324908,135052143,19822137,121671027,1370671242,3]⟩,⟨[fr193,fr143,fr184,fr109,fr92,fr5,fr6,fr8,fr39,fr12,fr13,fr125,fr74,fr291,fr14,fr197,fr154,fr284],[-359060891,7159446376,2473675844,6910213716,223458976,11714460612,162228036,400,2266163864,137283312,111295280,180069524,26429516,7949212920,1827561656,2473675844,3001861232,4]⟩,⟨[fr193,fr184,fr91,fr109,fr92,fr5,fr6,fr8,fr39,fr12,fr13,fr16,fr198,fr125,fr74,fr14,fr154,fr284],[435860401,-2295851908,1589842584,550843380,223458976,2175405108,162228036,400,676321280,137283312,111295280,2379609128,2295851908,180069524,26429516,237719072,3001861232,4]⟩,⟨[fr193,fr184,fr91,fr81,fr92,fr5,fr8,fr39,fr12,fr13,fr16,fr196,fr157,fr125,fr74,fr14,fr204,fr284],[435860401,-2295851908,1589842584,550843380,223458976,1624561728,400,1227164660,137283312,111295280,2379609128,162228036,2295851908,180069524,26429516,237719072,2451017852,4]⟩,⟨[fr213,fr184,fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr24,fr39,fr12,fr13,fr16,fr214,fr25,fr14,fr284],[1307581203,-6887555724,4769527752,3001861232,4873685184,486684108,1200,670376928,3885694492,1349331092,3681493980,411849936,333885840,7138827384,540208572,79288548,713157216,12]⟩,⟨[fr215,fr184,fr91,fr109,fr99,fr92,fr59,fr6,fr8,fr100,fr24,fr12,fr13,fr16,fr17,fr135,fr295,fr284],[2852303933,-16155892104,7858973212,3681493980,3001861232,670376928,2376288244,486684108,1200,13154030872,17388606912,411849936,333885840,25675500144,79288548,540208572,15447227300,12]⟩,⟨[fr215,fr143,fr184,fr296,fr92,fr5,fr6,fr8,fr39,fr12,fr13,fr17,fr135,fr14,fr270,fr151,fr154,fr284],[-359060891,7159446376,2473675844,7949212920,223458976,4804246896,162228036,400,1227164660,137283312,111295280,26429516,180069524,1827561656,2473675844,6910213716,3001861232,4]⟩,⟨[fr215,fr184,fr272,fr298,fr92,fr5,fr6,fr8,fr39,fr12,fr13,fr16,fr17,fr135,fr14,fr151,fr154,fr284],[158647681,-375232654,375232654,993651615,55864744,1201061724,40557009,100,306791165,34320828,27823820,197441636,6607379,45017381,456890414,1727553429,750465308,1]⟩,⟨[fr215,fr184,fr91,fr92,fr5,fr8,fr39,fr12,fr13,fr16,fr196,fr157,fr17,fr135,fr14,fr151,fr204,fr284],[435860401,-2295851908,1589842584,223458976,1624561728,400,1227164660,137283312,111295280,2379609128,162228036,2295851908,26429516,180069524,237719072,550843380,3001861232,4]⟩,⟨[fr215,fr211,fr159,fr184,fr91,fr109,fr92,fr5,fr6,fr8,fr12,fr13,fr16,fr17,fr135,fr14,fr154,fr284],[435860401,-2295851908,-676321280,-2295851908,1589842584,1227164660,223458976,2851726388,162228036,400,137283312,111295280,2379609128,26429516,180069524,237719072,3001861232,4]⟩,⟨[fr218,fr143,fr184,fr219,fr109,fr99,fr8,fr9,fr100,fr12,fr220,fr122,fr158,fr221,fr299,fr14,fr223,fr284],[-30912287511,105220055178,164518875623,67567921129,17289306232,17183702200,8400,4692638496,32687189964,2882949552,3781460004,555019836,2337200880,5942014764,87735077157,38378794776,27660369901,84]⟩,⟨[fr218,fr143,fr184,fr219,fr120,fr22,fr109,fr99,fr8,fr9,fr100,fr12,fr220,fr122,fr222,fr14,fr223,fr284],[-12214680471,63989535736,66287927572,28760076964,2337200880,14682213364,56867735704,18741836120,8400,4692638496,3587668080,2882949552,3781460004,555019836,3406788756,38378794776,13705675712,84]⟩,⟨[fr218,fr143,fr184,fr219,fr5,fr8,fr9,fr39,fr12,fr220,fr122,fr300,fr158,fr301,fr14,fr151,fr154,fr284],[-4416041073,27164974952,27454177932,8594916244,4654512276,1200,670376928,19612564720,411849936,540208572,79288548,5666725296,333885840,848859252,5482684968,20730641148,7364443800,12]⟩,⟨[fr218,fr143,fr184,fr120,fr109,fr8,fr9,fr24,fr12,fr220,fr122,fr300,fr239,fr158,fr14,fr302,fr154,fr284],[-38851993059,158290722608,2188186528,565906168,133807214644,3200,1787671808,78525504916,1098266496,1440556192,211436128,53692914812,34054398012,324456072,14620493248,126412531500,20770329136,32]⟩,⟨[fr218,fr143,fr184,fr120,fr303,fr5,fr8,fr9,fr39,fr12,fr220,fr122,fr300,fr158,fr14,fr151,fr154,fr284],[464500557,2759141320,273523316,70738271,5482432320,4558096927,400,223458976,3955502576,137283312,180069524,26429516,2454814600,40557009,1827561656,6910213716,2596291142,4]⟩,⟨[fr218,fr143,fr184,fr219,fr120,fr109,fr8,fr9,fr12,fr157,fr220,fr122,fr158,fr304,fr14,fr151,fr204,fr284],[-7248860184,31878191108,46047645088,19478464143,565906168,21970617013,3200,1787671808,1098266496,14575933869,1440556192,211436128,324456072,9513350938,14620493248,33311092715,20770329136,32]⟩,⟨[fr218,fr143,fr184,fr120,fr109,fr8,fr9,fr39,fr12,fr220,fr122,fr305,fr239,fr158,fr14,fr151,fr204,fr284],[-906107523,7145087176,273523316,70738271,924335393,400,223458976,6320626575,137283312,180069524,26429516,3551301064,1096486464,40557009,1827561656,5985878323,2596291142,4]⟩,⟨[fr218,fr219,fr228,fr8,fr9,fr100,fr24,fr12,fr16,fr220,fr122,fr27,fr225,fr299,fr14,fr29,fr223,fr284],[-3949669801,6416492152,1224248080,4400,2458048736,25636281572,13668970912,1510116432,1332927040,1980764764,290724676,16510236776,6386805116,32688913644,20103178216,14725728380,20823629168,44]⟩,⟨[fr218,fr143,fr184,fr109,fr224,fr5,fr8,fr9,fr12,fr220,fr122,fr300,fr27,fr225,fr226,fr14,fr29,fr284],[-915537291,7468152532,2628028922,5961678560,1123017366,6531654264,400,223458976,137283312,180069524,26429516,3960460954,1500930616,948535156,55647640,1827561656,1338702580,4]⟩,⟨[fr218,fr143,fr184,fr219,fr8,fr9,fr100,fr12,fr229,fr220,fr122,fr27,fr230,fr14,fr29,fr151,fr54,fr284],[-2746611873,14483535688,17437602732,6756988460,1200,670376928,1163933448,411849936,3096055266,540208572,79288548,4502791848,166942920,5482684968,4016107740,27165554814,5527400158,12]⟩,⟨[fr218,fr143,fr184,fr219,fr109,fr8,fr9,fr24,fr39,fr12,fr220,fr122,fr27,fr236,fr237,fr14,fr29,fr284],[-4416041073,23387158088,33120903228,12372733108,29717061276,1200,670376928,8986420128,5359324708,411849936,540208572,79288548,4502791848,5666725296,333885840,5482684968,4016107740,12]⟩,⟨[fr143,fr184,fr219,fr120,fr109,fr99,fr92,fr5,fr8,fr39,fr12,fr97,fr238,fr124,fr158,fr14,fr223,fr284],[14332659400,15096005392,5623908862,212214813,9446903942,2596291142,670376928,4077606621,1200,679068848,411849936,540208572,79288548,2718322569,121671027,5482684968,2171861516,12]⟩]
private theorem frk17003:FQ.allOk 17 frc17003=true:=by decide +kernel
@[reducible] private noncomputable def frc17004:List FQ.C:=[⟨[fr143,fr184,fr109,fr92,fr224,fr8,fr24,fr39,fr12,fr97,fr238,fr27,fr124,fr226,fr14,fr29,fr223,fr284],[14483535688,3923625812,519783860,670376928,2254196612,1200,11472830344,907513508,411849936,540208572,79288548,4502791848,2746611873,166942920,5482684968,4016107740,7920921908,12]⟩,⟨[fr143,fr184,fr219,fr109,fr92,fr8,fr12,fr97,fr238,fr27,fr239,fr124,fr230,fr14,fr29,fr54,fr223,fr284],[14483535688,514953516,728127572,5028177084,670376928,1200,411849936,540208572,79288548,4502791848,2432463720,2746611873,166942920,5482684968,4016107740,2431344892,4760330616,12]⟩,⟨[fr143,fr184,fr219,fr109,fr92,fr8,fr24,fr39,fr12,fr97,fr238,fr27,fr124,fr236,fr237,fr14,fr29,fr284],[23387158088,33120903228,12372733108,29717061276,670376928,1200,8986420128,5359324708,411849936,540208572,79288548,4502791848,4416041073,5666725296,333885840,5482684968,4016107740,12]⟩,⟨[fr143,fr184,fr219,fr120,fr109,fr99,fr92,fr5,fr8,fr39,fr12,fr102,fr97,fr240,fr158,fr14,fr223,fr284],[14332659400,15096005392,5623908862,212214813,9446903942,2596291142,670376928,4077606621,1200,679068848,411849936,79288548,540208572,2718322569,121671027,5482684968,2171861516,12]⟩,⟨[fr143,fr184,fr109,fr92,fr224,fr8,fr24,fr39,fr12,fr102,fr97,fr27,fr240,fr226,fr14,fr29,fr223,fr284],[14483535688,3923625812,519783860,670376928,2254196612,1200,11472830344,907513508,411849936,79288548,540208572,4502791848,2746611873,166942920,5482684968,4016107740,7920921908,12]⟩,⟨[fr143,fr184,fr219,fr109,fr92,fr8,fr12,fr102,fr97,fr27,fr239,fr240,fr230,fr14,fr29,fr54,fr223,fr284],[14483535688,514953516,728127572,5028177084,670376928,1200,411849936,79288548,540208572,4502791848,2432463720,2746611873,166942920,5482684968,4016107740,2431344892,4760330616,12]⟩,⟨[fr143,fr184,fr219,fr109,fr92,fr8,fr24,fr39,fr12,fr102,fr97,fr27,fr240,fr236,fr237,fr14,fr29,fr284],[23387158088,33120903228,12372733108,29717061276,670376928,1200,8986420128,5359324708,411849936,79288548,540208572,4502791848,4416041073,5666725296,333885840,5482684968,4016107740,12]⟩,⟨[fr241,fr184,fr105,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr214,fr25,fr242,fr14,fr284],[-7550677320,-6887555724,-411849936,4769527752,3001861232,670376928,4873685184,486684108,1200,3885694492,1349331092,3681493980,333885840,540208572,79288548,1307581203,713157216,12]⟩,⟨[fr243,fr241,fr184,fr105,fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr24,fr39,fr13,fr214,fr25,fr14,fr284],[1307581203,-7550677320,-6887555724,-411849936,4769527752,3001861232,4873685184,486684108,1200,670376928,3885694492,1349331092,3681493980,333885840,540208572,79288548,713157216,12]⟩,⟨[fr241,fr184,fr105,fr219,fr120,fr109,fr99,fr92,fr8,fr24,fr214,fr25,fr248,fr158,fr314,fr14,fr223,fr284],[46169886918,46113995161,-1647399744,17738959979,848859252,21477189284,10385164568,2681507712,4800,40769679144,2160834288,317154192,10873290276,486684108,14270026407,21930739872,22957472471,48]⟩,⟨[fr241,fr184,fr105,fr219,fr120,fr109,fr99,fr81,fr92,fr5,fr8,fr214,fr25,fr248,fr269,fr158,fr14,fr284],[63168712000,63315511996,-1510116432,21571309282,778120981,56267492966,4407172326,15337685584,2458048736,41692631317,4400,1980764764,290724676,9967182753,18188615948,446127099,20103178216,44]⟩,⟨[fr241,fr184,fr105,fr109,fr92,fr224,fr8,fr24,fr39,fr214,fr25,fr248,fr27,fr226,fr14,fr29,fr223,fr284],[14071685752,3923625812,-411849936,519783860,670376928,2254196612,1200,11472830344,907513508,540208572,79288548,2746611873,4502791848,166942920,5482684968,4016107740,7920921908,12]⟩,⟨[fr241,fr184,fr105,fr219,fr92,fr8,fr100,fr229,fr214,fr25,fr248,fr27,fr230,fr14,fr29,fr151,fr54,fr284],[14071685752,17437602732,-411849936,6756988460,670376928,1200,1163933448,3096055266,540208572,79288548,2746611873,4502791848,166942920,5482684968,4016107740,27165554814,5527400158,12]⟩,⟨[fr241,fr184,fr105,fr219,fr109,fr92,fr8,fr24,fr39,fr214,fr25,fr248,fr27,fr236,fr237,fr14,fr29,fr284],[22975308152,33120903228,-411849936,12372733108,29717061276,670376928,1200,8986420128,5359324708,540208572,79288548,4416041073,4502791848,5666725296,333885840,5482684968,4016107740,12]⟩,⟨[fr107,fr184,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr214,fr25,fr108,fr280,fr14,fr284],[-7413394008,-6887555724,4769527752,3001861232,670376928,4873685184,486684108,1200,3885694492,1349331092,3681493980,333885840,540208572,79288548,137283312,1307581203,713157216,12]⟩,⟨[fr107,fr184,fr219,fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr39,fr13,fr214,fr25,fr108,fr14,fr223,fr284],[-879255184,-2639796278,2080774377,4308730692,6003722464,9410037595,973368216,2400,1340753856,2878396945,9443762337,667771680,1080417144,158577096,274566624,6656639244,4555659266,24]⟩,⟨[fr107,fr184,fr219,fr120,fr22,fr109,fr99,fr92,fr6,fr8,fr100,fr214,fr25,fr282,fr108,fr14,fr223,fr284],[62067569368,66936839716,29084533036,2337200880,14682213364,57192191776,21013028624,4692638496,3406788756,8400,1640931648,3781460004,555019836,12214680471,960983184,38378794776,13056763568,84]⟩,⟨[fr184,fr91,fr99,fr92,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr214,fr25,fr110,fr111,fr14,fr223,fr284],[-1700336258,1077182673,1500930616,335188464,2872702993,243342054,600,199405642,4161548754,1840746990,166942920,270104286,39644274,82530484,205924968,1664159811,2179302005,6]⟩,⟨[fr120,fr340,fr341,fr22,fr109,fr99,fr81,fr342,fr5,fr6,fr8,fr13,fr316,fr93,fr343,fr14,fr86,fr344],[3,24619192,71160162,1922919707,1414750785,3,103342609,100765520,2998725233,77459038,200,55436771,1897415340,1414756770,119485564,973347828,1311414164,2]⟩,⟨[fr340,fr341,fr98,fr91,fr109,fr99,fr342,fr5,fr6,fr8,fr24,fr11,fr13,fr316,fr101,fr343,fr14,fr344],[61547980,177900405,2777842237,2018792519,3536876955,2777842237,251913800,5467356337,193647595,500,5787356508,4796634756,138591935,3225438974,189762422,298713910,414577051,5]⟩,⟨[fr340,fr98,fr91,fr99,fr342,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr316,fr345,fr101,fr343,fr14,fr344],[61547980,2777842237,2018792519,1178963985,251913800,1930479382,193647595,500,1598878252,651601301,3536876955,138591935,3225438974,177900405,367662827,298713910,414577051,5]⟩,⟨[fr318,fr98,fr91,fr99,fr342,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr316,fr346,fr345,fr343,fr14,fr344],[552306767,2777842237,2018792519,1178963985,251913800,1930479382,193647595,500,1598878252,651601301,3536876955,138591935,3225438974,61547980,177900405,298713910,414577051,5]⟩,⟨[fr318,fr105,fr98,fr91,fr99,fr342,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr346,fr345,fr349,fr14,fr344],[552306767,-298713910,2777842237,2018792519,1178963985,251913800,1930479382,193647595,500,1598878252,651601301,3536876955,138591935,61547980,177900405,3225438974,414577051,5]⟩,⟨[fr318,fr350,fr98,fr91,fr99,fr342,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr346,fr345,fr108,fr14,fr344],[1656920301,-9377603012,8333526711,6056377557,3536891955,755741400,5791438146,580942785,1500,4796634756,1954803903,10610630865,415775805,184643940,533701215,298713910,1243731153,15]⟩]
private theorem frk17004:FQ.allOk 17 frc17004=true:=by decide +kernel
@[reducible] private noncomputable def frc17005:List FQ.C:=[⟨[fr318,fr98,fr91,fr99,fr342,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr346,fr345,fr351,fr352,fr14,fr344],[552306767,2777842237,2018792519,1178963985,251913800,1930479382,193647595,500,1598878252,651601301,3536876955,138591935,61547980,177900405,2926725064,298713910,414577051,5]⟩,⟨[fr120,fr359,fr22,fr109,fr99,fr81,fr342,fr5,fr6,fr8,fr345,fr335,fr356,fr343,fr14,fr117,fr121,fr344],[55436774,260911486,406030828,1731099042,55436774,1248446460,100765520,2805815644,77459038,200,71160162,367566921,24619192,119485564,973347828,932098200,1976655416,2]⟩,⟨[fr120,fr359,fr22,fr109,fr99,fr81,fr342,fr5,fr6,fr8,fr360,fr345,fr361,fr343,fr14,fr117,fr121,fr344],[55436774,260911486,406030828,1731099042,55436774,1248446460,100765520,2805815644,77459038,200,24619192,71160162,293709345,119485564,973347828,932098200,1976655416,2]⟩,⟨[fr120,fr359,fr22,fr109,fr99,fr81,fr342,fr5,fr6,fr8,fr346,fr345,fr362,fr343,fr14,fr117,fr121,fr344],[55436774,260911486,406030828,1731099042,55436774,1248446460,100765520,2805815644,77459038,200,24619192,71160162,293709345,119485564,973347828,932098200,1976655416,2]⟩,⟨[fr91,fr109,fr81,fr5,fr8,fr9,fr12,fr13,fr316,fr363,fr364,fr27,fr127,fr130,fr14,fr366,fr204,fr344],[1097014782,4244252346,833130454,3013017574,600,302296560,358456692,166310322,7956617656,213480486,73857576,232377114,214399346,2777842237,1823028702,2777842237,2946385664,6]⟩,⟨[fr91,fr109,fr81,fr5,fr8,fr12,fr13,fr316,fr369,fr370,fr371,fr27,fr127,fr130,fr14,fr373,fr204,fr344],[1097014782,4244252346,833130454,3013017574,600,358456692,166310322,7956617656,213480486,302296560,73857576,232377114,214399346,2777842237,1823028702,2777842237,2946385664,6]⟩,⟨[fr377,fr91,fr109,fr81,fr5,fr8,fr12,fr13,fr369,fr370,fr27,fr127,fr375,fr130,fr14,fr378,fr204,fr344],[3154751292,1097014782,4244252346,833130454,3013017574,600,358456692,166310322,213480486,302296560,232377114,214399346,73857576,2777842237,1823028702,2777842237,2946385664,6]⟩,⟨[fr330,fr184,fr91,fr109,fr99,fr185,fr59,fr6,fr8,fr9,fr100,fr24,fr12,fr13,fr316,fr345,fr393,fr344],[919577399,-2254898681,2387662189,2122126173,707378391,2940966694,927640447,116188557,300,151148280,1547520290,7218633664,179228346,83155161,2932421716,106740243,36928788,3]⟩,⟨[fr394,fr184,fr91,fr109,fr99,fr342,fr59,fr6,fr8,fr100,fr24,fr12,fr13,fr316,fr363,fr331,fr395,fr344],[919577399,-5195865375,2387662189,2122126173,707378391,151148280,927640447,116188557,300,4488486984,7218633664,179228346,83155161,8814355104,106740243,36928788,5881933388,3]⟩,⟨[fr394,fr211,fr159,fr184,fr91,fr109,fr342,fr5,fr6,fr8,fr12,fr13,fr316,fr363,fr331,fr14,fr154,fr344],[552306767,-2777842237,-3009514271,-2777842237,2018792519,3536876955,251913800,5467356337,193647595,500,298713910,138591935,2926725064,177900405,61547980,414577051,3536891955,5]⟩,⟨[fr394,fr184,fr91,fr81,fr342,fr5,fr8,fr39,fr12,fr13,fr196,fr157,fr316,fr363,fr331,fr14,fr204,fr344],[552306767,-2777842237,2018792519,527362684,251913800,1930479382,500,3536876955,298713910,138591935,193647595,2777842237,2926725064,177900405,61547980,414577051,3009529271,5]⟩,⟨[fr399,fr184,fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr24,fr39,fr12,fr13,fr316,fr400,fr321,fr14,fr344],[552306767,-2777842237,2018792519,1178963985,1930479382,193647595,500,251913800,1598878252,651601301,3536876955,298713910,138591935,2926725064,177900405,61547980,414577051,5]⟩,⟨[fr420,fr377,fr184,fr421,fr5,fr8,fr9,fr12,fr422,fr360,fr158,fr423,fr424,fr14,fr270,fr151,fr154,fr344],[-737203537,10326824900,4637620568,11273197090,5048190920,200,100765520,119485564,71160162,24619192,55436774,144288058,1691934652,973347828,4360436698,3441013104,1148965158,2]⟩,⟨[fr420,fr377,fr184,fr219,fr272,fr421,fr8,fr9,fr12,fr422,fr360,fr158,fr423,fr424,fr14,fr151,fr154,fr344],[-2211610611,10787711020,13912861704,5048190920,2063262666,8578636670,600,302296560,358456692,213480486,73857576,166310322,432864174,10123994876,2920043484,10323039312,3446895474,6]⟩,⟨[fr420,fr184,fr120,fr99,fr5,fr8,fr9,fr100,fr11,fr12,fr316,fr422,fr360,fr426,fr424,fr14,fr427,fr344],[-293709345,-4639852658,55436774,3441013104,668685774,200,100765520,1254276328,9063200606,119485564,8228121552,71160162,24619192,77459038,1470187556,973347828,6616508074,2]⟩,⟨[fr377,fr184,fr219,fr441,fr442,fr8,fr9,fr12,fr422,fr360,fr158,fr250,fr424,fr251,fr151,fr154,fr54,fr344],[8430466004,9448083927,3010769374,4423221222,6914874297,300,151148280,179228346,106740243,36928788,83155161,216432087,5624290734,1460021742,5161519656,1723447737,75619382,3]⟩,⟨[fr420,fr377,fr184,fr253,fr441,fr442,fr109,fr8,fr9,fr12,fr422,fr360,fr158,fr250,fr14,fr151,fr154,fr344],[284001449,802975752,138591935,3370062786,2610412870,430194521,845967326,100,50382760,59742782,35580081,12309596,27718387,72144029,3856736700,874539226,574482579,1]⟩,⟨[fr420,fr184,fr120,fr272,fr441,fr8,fr9,fr12,fr316,fr422,fr360,fr158,fr424,fr14,fr151,fr154,fr452,fr344],[310540984993,-550079349156,53067747584,651171700300,2413648970372,99200,49979697920,59264839744,578573151368,35295440352,12211119232,9604920712,802808739016,482780522688,1706742499584,605670156752,35176028392,992]⟩,⟨[fr420,fr184,fr120,fr272,fr441,fr8,fr9,fr12,fr316,fr422,fr360,fr453,fr424,fr251,fr151,fr154,fr265,fr344],[17560250093,-38816506848,3360573596,42177080444,119797227968,6200,3123731120,3704052484,45033917012,2205965022,763194952,2401230178,47217847838,30173782668,106671406224,39054999886,1642033602,62]⟩,⟨[fr420,fr377,fr253,fr272,fr454,fr441,fr442,fr109,fr8,fr9,fr12,fr422,fr360,fr158,fr14,fr151,fr154,fr344],[997413861,2103167528,9656617607,193647595,72144029,7001522580,2054923184,3023149159,400,201531040,238971128,142320324,49238384,38729519,11603313263,3858877049,2442218374,4]⟩,⟨[fr377,fr184,fr219,fr272,fr266,fr441,fr442,fr8,fr9,fr12,fr422,fr360,fr453,fr424,fr251,fr151,fr154,fr344],[1430360922,3287066234,1680286798,1753794160,83155161,1097014782,2416959824,300,151148280,179228346,106740243,36928788,116188557,3802412971,1460021742,5161519656,1889758059,3]⟩,⟨[fr420,fr377,fr253,fr272,fr266,fr441,fr442,fr109,fr8,fr9,fr12,fr422,fr360,fr158,fr14,fr151,fr154,fr344],[997413861,2103167528,9656617607,193647595,72144029,7001522580,2054923184,3023149159,400,201531040,238971128,142320324,49238384,38729519,11603313263,3858877049,2442218374,4]⟩,⟨[fr420,fr377,fr184,fr120,fr460,fr109,fr8,fr9,fr12,fr422,fr360,fr158,fr14,fr461,fr151,fr154,fr462,fr344],[548547840939,2002668523352,574391253492,226003749892,7383172060348,1723168888476,162400,81821602240,97022277968,57782051544,19990783904,69677500720,790358436336,215813264024,1070933751972,452007499784,250666590124,1624]⟩,⟨[fr420,fr377,fr184,fr120,fr460,fr109,fr8,fr9,fr12,fr422,fr360,fr470,fr158,fr14,fr151,fr154,fr462,fr344],[92011217223,415569915752,73182236084,48395343924,1140726613692,651171700300,51200,25795973120,30588304384,18217001472,6302513152,215813264024,4957378432,249177043968,229727654324,312603951872,39160908212,512]⟩]
private theorem frk17005:FQ.allOk 17 frc17005=true:=by decide +kernel
@[reducible] private noncomputable def frc17006:List FQ.C:=[⟨[fr420,fr377,fr184,fr471,fr109,fr8,fr9,fr24,fr12,fr422,fr360,fr470,fr239,fr158,fr14,fr468,fr154,fr344],[-57012010575,213505077440,1549180760,577152232,188908972036,3200,1612248320,133852762372,1911769024,1138562592,393907072,67933090916,48395343924,309836152,15573565248,203953105212,19537746992,32]⟩,⟨[fr420,fr377,fr184,fr120,fr460,fr5,fr8,fr9,fr39,fr12,fr422,fr360,fr470,fr158,fr14,fr151,fr154,fr344],[489379188,2634750776,265791624,72144029,5546536120,4397003549,400,201531040,5393223504,238971128,142320324,49238384,2297930316,38729519,1946695656,6882026208,2442218374,4]⟩,⟨[fr420,fr377,fr184,fr120,fr479,fr404,fr22,fr8,fr9,fr12,fr422,fr360,fr239,fr158,fr14,fr151,fr204,fr344],[-897254842,7071979672,265791624,72144029,5313907636,3407237540,1149532571,400,201531040,238971128,142320324,49238384,1109307224,38729519,1946695656,5732493637,2442218374,4]⟩,⟨[fr420,fr377,fr184,fr120,fr404,fr460,fr5,fr8,fr9,fr39,fr12,fr422,fr360,fr158,fr14,fr151,fr204,fr344],[489379188,2634750776,265791624,72144029,2297930316,5546536120,4397003549,400,201531040,3095293188,238971128,142320324,49238384,38729519,1946695656,6882026208,2442218374,4]⟩,⟨[fr420,fr377,fr184,fr273,fr421,fr8,fr9,fr12,fr422,fr360,fr27,fr225,fr424,fr14,fr29,fr151,fr468,fr344],[-451788707,3438809532,1193612884,55436774,6410346216,200,100765520,119485564,71160162,24619192,707378391,1193612884,3801976550,973347828,629919353,2247400220,1075811640,2]⟩,⟨[fr420,fr377,fr421,fr460,fr5,fr8,fr9,fr100,fr12,fr422,fr360,fr27,fr226,fr424,fr14,fr29,fr151,fr344],[145017735,1051583764,1720772084,2420149608,1223053514,200,100765520,277183870,119485564,71160162,24619192,707378391,27718387,1414750782,973347828,629919353,3441013104,2]⟩,⟨[fr420,fr377,fr184,fr109,fr224,fr5,fr8,fr9,fr12,fr422,fr360,fr470,fr27,fr225,fr226,fr14,fr29,fr344],[-460019667,3748917242,1348666739,3149544784,780014549,3789661658,200,100765520,119485564,71160162,24619192,1931871911,707378391,291468320,27718387,973347828,629919353,2]⟩,⟨[fr420,fr377,fr184,fr460,fr5,fr8,fr9,fr100,fr12,fr422,fr360,fr27,fr489,fr230,fr251,fr29,fr151,fr344],[3588289355,305496568,-4053586772,29073786764,28889216992,1600,806124160,612054604,955884512,569281296,196953536,5659027128,1224061208,221747096,7786782624,5039354824,33187107960,16]⟩,⟨[fr420,fr377,fr184,fr219,fr109,fr8,fr9,fr24,fr39,fr12,fr422,fr360,fr27,fr236,fr237,fr14,fr29,fr344],[-737203537,3939316608,5498009610,2027071594,4858161268,200,100765520,1417148164,1661521110,119485564,71160162,24619192,707378391,860389042,55436774,973347828,629919353,2]⟩,⟨[fr377,fr184,fr219,fr109,fr99,fr342,fr8,fr100,fr12,fr345,fr490,fr362,fr158,fr491,fr424,fr14,fr223,fr344],[30325832530,56983907415,24591038749,11041223904,5361837404,1410717280,2800,15307945608,1672797896,996242268,344668688,10320849518,776114836,2020032812,37236899973,13626869592,7942780537,28]⟩,⟨[fr377,fr184,fr219,fr120,fr109,fr99,fr342,fr8,fr100,fr12,fr345,fr490,fr492,fr362,fr424,fr14,fr223,fr344],[28608251112,35762934038,16250219002,1164172254,40455085450,8818870942,2116075920,4200,5333024280,2509196844,1494363402,517003032,1626639798,6167896245,6669072228,20440304388,5746829698,42]⟩,⟨[fr377,fr184,fr219,fr120,fr109,fr342,fr8,fr39,fr12,fr345,fr490,fr470,fr362,fr158,fr14,fr151,fr154,fr344],[18997324568,17436983232,5546536120,216432087,3448597713,604593120,1200,18277608919,716913384,426960972,147715152,6893790948,2691764526,116188557,5840086968,17197480911,7326655122,12]⟩,⟨[fr377,fr184,fr120,fr109,fr342,fr8,fr24,fr12,fr345,fr490,fr470,fr239,fr362,fr158,fr14,fr192,fr204,fr344],[177721639056,2126332992,577152232,160628512668,1612248320,3200,105572303004,1911769024,1138562592,393907072,57544350740,39160908212,45036101761,309836152,15573565248,151432252100,19537746992,32]⟩,⟨[fr493,fr377,fr184,fr120,fr194,fr342,fr5,fr8,fr39,fr12,fr157,fr345,fr490,fr158,fr14,fr151,fr204,fr344],[1553240955,673640920,-1766347068,144288058,13391002556,403062080,8794007098,800,6190586376,477942256,2297930316,284640648,98476768,77459038,3893391312,13764052416,4884436748,8]⟩,⟨[fr377,fr184,fr109,fr342,fr224,fr8,fr24,fr39,fr12,fr345,fr490,fr27,fr362,fr226,fr14,fr29,fr223,fr344],[7383007904,2114128306,194583280,302296560,1282576696,600,5326519256,2767092370,358456692,213480486,73857576,2122135173,1380059001,83155161,2920043484,1889758059,3863743822,6]⟩,⟨[fr377,fr219,fr109,fr342,fr5,fr8,fr12,fr229,fr345,fr490,fr27,fr239,fr362,fr230,fr14,fr29,fr223,fr344],[14766015808,554367740,6397205135,604593120,1764562797,1200,716913384,443415503,426960972,147715152,4244270346,2668496046,2760118002,166310322,5840086968,3779516118,4504623858,12]⟩,⟨[fr377,fr184,fr219,fr109,fr342,fr8,fr24,fr39,fr12,fr345,fr490,fr27,fr362,fr236,fr237,fr14,fr29,fr344],[3939316608,5498009610,2027071594,4858161268,100765520,200,1417148164,1661521110,119485564,71160162,24619192,707378391,737203537,860389042,55436774,973347828,629919353,2]⟩,⟨[fr377,fr184,fr219,fr120,fr109,fr99,fr342,fr5,fr8,fr39,fr12,fr346,fr345,fr494,fr158,fr14,fr223,fr344],[14401463936,15427629032,5690824178,216432087,10166443450,2442218374,604593120,4275627363,1200,4810260292,716913384,147715152,426960972,2691764526,116188557,5840086968,2009354200,12]⟩,⟨[fr377,fr184,fr109,fr342,fr224,fr8,fr24,fr39,fr12,fr346,fr345,fr27,fr494,fr226,fr14,fr29,fr223,fr344],[7383007904,2114128306,194583280,302296560,1282576696,600,5326519256,2767092370,358456692,73857576,213480486,2122135173,1380059001,83155161,2920043484,1889758059,3863743822,6]⟩,⟨[fr377,fr219,fr109,fr342,fr5,fr8,fr12,fr229,fr346,fr345,fr27,fr239,fr494,fr230,fr14,fr29,fr223,fr344],[14766015808,554367740,6397205135,604593120,1764562797,1200,716913384,443415503,147715152,426960972,4244270346,2668496046,2760118002,166310322,5840086968,3779516118,4504623858,12]⟩,⟨[fr377,fr184,fr219,fr109,fr342,fr8,fr24,fr39,fr12,fr346,fr345,fr27,fr494,fr236,fr237,fr14,fr29,fr344],[3939316608,5498009610,2027071594,4858161268,100765520,200,1417148164,1661521110,119485564,24619192,71160162,707378391,737203537,860389042,55436774,973347828,629919353,2]⟩,⟨[fr495,fr184,fr105,fr91,fr99,fr342,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr400,fr321,fr496,fr14,fr344],[-3225438974,-2777842237,-298713910,2018792519,1178963985,251913800,1930479382,193647595,500,1598878252,651601301,3536876955,138591935,177900405,61547980,552306767,414577051,5]⟩,⟨[fr497,fr495,fr184,fr105,fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr24,fr39,fr13,fr400,fr321,fr14,fr344],[552306767,-3225438974,-2777842237,-298713910,2018792519,1178963985,1930479382,193647595,500,251913800,1598878252,651601301,3536876955,138591935,177900405,61547980,414577051,5]⟩,⟨[fr495,fr184,fr105,fr219,fr120,fr109,fr99,fr342,fr5,fr8,fr39,fr400,fr321,fr498,fr158,fr14,fr223,fr344],[13684550552,15427629032,-716913384,5690824178,216432087,10166443450,2442218374,604593120,4275627363,1200,4810260292,426960972,147715152,2691764526,116188557,5840086968,2009354200,12]⟩]
private theorem frk17006:FQ.allOk 17 frc17006=true:=by decide +kernel
@[reducible] private noncomputable def frc17007:List FQ.C:=[⟨[fr495,fr184,fr105,fr109,fr342,fr224,fr8,fr24,fr39,fr400,fr321,fr498,fr27,fr226,fr14,fr29,fr223,fr344],[7024551212,2114128306,-358456692,194583280,302296560,1282576696,600,5326519256,2767092370,213480486,73857576,1380059001,2122135173,83155161,2920043484,1889758059,3863743822,6]⟩,⟨[fr495,fr105,fr219,fr109,fr342,fr5,fr8,fr229,fr400,fr321,fr498,fr27,fr239,fr230,fr14,fr29,fr223,fr344],[14049102424,-716913384,554367740,6397205135,604593120,1764562797,1200,443415503,426960972,147715152,2760118002,4244270346,2668496046,166310322,5840086968,3779516118,4504623858,12]⟩,⟨[fr495,fr184,fr105,fr219,fr109,fr342,fr8,fr24,fr39,fr400,fr321,fr498,fr27,fr236,fr237,fr14,fr29,fr344],[3819831044,5498009610,-119485564,2027071594,4858161268,100765520,200,1417148164,1661521110,71160162,24619192,737203537,707378391,860389042,55436774,973347828,629919353,2]⟩,⟨[fr350,fr184,fr91,fr99,fr342,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr400,fr321,fr108,fr499,fr14,fr344],[-9377603012,-8333526711,6056377557,3536891955,755741400,5791438146,580942785,1500,4796634756,1954803903,10610630865,415775805,533701215,184643940,298713910,1656920301,1243731153,15]⟩,⟨[fr350,fr184,fr219,fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr39,fr13,fr400,fr321,fr108,fr14,fr223,fr344],[-865111584,-1947431250,2158342435,4388059128,5659027128,8875340253,929508456,2400,1209186240,2763431427,19135351819,665241288,853921944,295430304,477942256,7292114808,4520223402,24]⟩,⟨[fr350,fr184,fr219,fr120,fr109,fr99,fr342,fr6,fr8,fr11,fr39,fr400,fr321,fr500,fr108,fr14,fr223,fr344],[4483071624,5045369246,2130861758,166310322,5271124954,1513526350,302296560,232377114,600,296308704,1270299472,213480486,73857576,881128035,119485564,2920043484,884597002,6]⟩,⟨[fr184,fr91,fr99,fr342,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr400,fr321,fr352,fr343,fr14,fr223,fr344],[-783014515,548507391,707378391,151148280,1379210336,116188557,300,75636124,2158342435,2122126173,83155161,106740243,36928788,167881730,11346616,911514351,1104613534,3]⟩]
private theorem frk17007:FQ.allOk 17 frc17007=true:=by decide +kernel
@[reducible] private noncomputable def frc18000:List FQ.C:=[⟨[fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr24,fr12,fr13,fr16,fr125,fr126,fr127,fr128,fr14,fr129,fr54,fr95],[5391653580,7600434590,5827998834,1217821380,3000,1673463180,9741778486,3255367058,715874070,835476960,18122261742,1408535520,157475400,6491468802,4335553269,8099701890,4335553269,41107827840,30]⟩,⟨[fr91,fr99,fr5,fr6,fr8,fr100,fr24,fr12,fr13,fr16,fr135,fr136,fr137,fr127,fr128,fr14,fr138,fr54,fr95],[5391653580,7600434590,5827998834,1217821380,3000,9741778486,3255367058,715874070,835476960,18122261742,1408535520,1673463180,157475400,6491468802,4335553269,8099701890,4335553269,41107827840,30]⟩,⟨[fr91,fr99,fr5,fr6,fr8,fr100,fr24,fr12,fr13,fr16,fr135,fr136,fr127,fr128,fr141,fr14,fr142,fr54,fr95],[5391653580,7600434590,5827998834,1217821380,3000,9741778486,3255367058,715874070,835476960,18122261742,1408535520,1673463180,6491468802,4335553269,157475400,8099701890,4335553269,41107827840,30]⟩,⟨[fr143,fr91,fr99,fr3,fr5,fr6,fr8,fr11,fr12,fr13,fr146,fr127,fr128,fr147,fr141,fr148,fr14,fr54,fr95],[317445897,539165358,669385272,1182275295,465360624,121782138,300,910300734,71587407,83547696,592451431,294201535,167346318,140853552,15747540,167346318,809970189,2928507489,3]⟩,⟨[fr171,fr169,fr91,fr109,fr81,fr6,fr8,fr13,fr106,fr27,fr127,fr130,fr172,fr94,fr173,fr14,fr144,fr54,fr95],[46951184,5249180,179721786,191115885,724484725,22814679,100,27849232,133518378,17779367,23691037,465980601,15747540,23862469,55782106,269990063,316296127,1561376813,1]⟩,⟨[fr171,fr169,fr91,fr81,fr3,fr5,fr8,fr13,fr106,fr146,fr27,fr127,fr175,fr176,fr172,fr94,fr14,fr54,fr95],[46951184,5249180,179721786,136462980,542392387,198452930,100,27849232,133518378,389568815,40594046,23691037,55782106,93902368,15747540,23862469,269990063,827868541,1]⟩,⟨[fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr24,fr39,fr12,fr13,fr16,fr125,fr126,fr127,fr128,fr14,fr129,fr284],[2154365346,3001861232,2258522778,486684108,1200,670376928,3885694492,1349331092,3681493980,411849936,333885840,7138827384,540208572,79288548,2615162406,1721888931,3328319622,1721888931,12]⟩,⟨[fr91,fr99,fr5,fr6,fr8,fr100,fr24,fr39,fr12,fr13,fr16,fr135,fr136,fr137,fr127,fr128,fr14,fr138,fr284],[2154365346,3001861232,2258522778,486684108,1200,3885694492,1349331092,3681493980,411849936,333885840,7138827384,540208572,670376928,79288548,2615162406,1721888931,3328319622,1721888931,12]⟩,⟨[fr91,fr99,fr5,fr6,fr8,fr100,fr24,fr39,fr12,fr13,fr16,fr135,fr136,fr127,fr128,fr141,fr14,fr142,fr284],[2154365346,3001861232,2258522778,486684108,1200,3885694492,1349331092,3681493980,411849936,333885840,7138827384,540208572,670376928,2615162406,1721888931,79288548,3328319622,1721888931,12]⟩,⟨[fr143,fr91,fr99,fr5,fr6,fr8,fr11,fr39,fr12,fr13,fr146,fr286,fr127,fr128,fr147,fr141,fr148,fr14,fr284],[212211440,359060891,446917952,290672332,81114018,200,1413335506,613582330,68641656,55647640,381590537,786756133,202191067,111729488,90034762,13214758,111729488,554719937,2]⟩,⟨[fr171,fr169,fr91,fr109,fr81,fr5,fr8,fr13,fr106,fr27,fr127,fr130,fr172,fr94,fr173,fr14,fr144,fr204,fr284],[270104286,39644274,1077182673,1840746990,3577221896,674156471,600,166942920,865102368,243342054,159655249,2750882063,118932822,205924968,335188464,1664159811,1875485027,438885844,6]⟩,⟨[fr171,fr169,fr91,fr5,fr6,fr8,fr39,fr13,fr106,fr146,fr286,fr127,fr175,fr176,fr130,fr172,fr94,fr14,fr284],[540208572,79288548,2154365346,3084787848,486684108,1200,3681493980,333885840,1730204736,5417968886,4502791848,319310498,670376928,539033385,541383759,237865644,411849936,3328319622,12]⟩,⟨[fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr24,fr39,fr12,fr13,fr316,fr363,fr364,fr127,fr128,fr14,fr365,fr344],[3656715940,4715855940,3303463392,774590380,2000,1007655200,6395513008,2606405204,14147507820,1194855640,554367740,11706900256,711601620,246191920,4418454136,2777842237,6076762340,2777842237,20]⟩,⟨[fr91,fr99,fr5,fr6,fr8,fr100,fr24,fr39,fr12,fr13,fr316,fr369,fr370,fr371,fr127,fr128,fr14,fr372,fr344],[3656715940,4715855940,3303463392,774590380,2000,6395513008,2606405204,14147507820,1194855640,554367740,11706900256,711601620,1007655200,246191920,4418454136,2777842237,6076762340,2777842237,20]⟩,⟨[fr91,fr99,fr5,fr6,fr8,fr100,fr24,fr39,fr12,fr13,fr316,fr369,fr370,fr127,fr128,fr375,fr14,fr376,fr344],[3656715940,4715855940,3303463392,774590380,2000,6395513008,2606405204,14147507820,1194855640,554367740,11706900256,711601620,1007655200,4418454136,2777842237,246191920,6076762340,2777842237,20]⟩,⟨[fr377,fr91,fr109,fr5,fr6,fr8,fr100,fr35,fr39,fr12,fr13,fr286,fr127,fr128,fr380,fr375,fr381,fr14,fr344],[736378812,1097014782,3465134480,4458262769,232377114,600,1209186240,1418238901,779117866,358456692,166310322,2122135173,617461426,302296560,213480486,73857576,302296560,1823028702,6]⟩,⟨[fr388,fr386,fr91,fr109,fr81,fr5,fr8,fr39,fr13,fr349,fr27,fr127,fr130,fr172,fr343,fr389,fr14,fr378,fr344],[213480486,73857576,1097014782,1297866682,3779516118,66631910,600,2946385664,166310322,1007026440,232377114,214399346,2556269509,221572728,358456692,302296560,1823028702,1827011977,6]⟩,⟨[fr388,fr386,fr91,fr109,fr3,fr5,fr6,fr8,fr35,fr39,fr13,fr349,fr127,fr175,fr130,fr172,fr343,fr14,fr344],[106740243,36928788,548507391,2538691400,2122135173,1930247378,116188557,300,7173364,1705569946,83155161,503513220,107199673,151148280,213480486,110786364,179228346,911514351,3]⟩,⟨[fr403,fr184,fr404,fr99,fr186,fr342,fr405,fr59,fr6,fr8,fr12,fr13,fr316,fr317,fr369,fr406,fr407,fr154,fr344],[474471805,-2418032138,4183524448,160879016,1680286798,201531040,576866324,1413877940,154918076,400,238971128,110873548,2732896748,49238384,142320324,576866324,4509788362,2346876516,4]⟩,⟨[fr420,fr377,fr184,fr109,fr8,fr9,fr24,fr12,fr422,fr360,fr466,fr239,fr158,fr467,fr406,fr14,fr468,fr154,fr344],[-8268371287,29942752136,-5105459652,24741406800,800,403062080,10977354384,477942256,284640648,98476768,6214195132,8986834096,221747096,577152232,6214195132,3893391312,21278228556,4595860632,8]⟩,⟨[fr420,fr377,fr184,fr120,fr109,fr8,fr9,fr12,fr422,fr360,fr466,fr469,fr239,fr406,fr14,fr151,fr468,fr154,fr344],[-1357490337,5992342224,-2858951194,166310322,8688309328,600,302296560,358456692,213480486,73857576,3025261516,232377114,2138873330,3025261516,2920043484,1634729984,1905449208,3779516118,6]⟩]
private theorem frk18000:FQ.allOk 18 frc18000=true:=by decide +kernel
@[reducible] private noncomputable def frc19000:List FQ.C:=[⟨[fr163,fr164,fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr24,fr13,fr106,fr127,fr128,fr165,fr94,fr148,fr14,fr54,fr95],[1408535520,157475400,5391653580,7600434590,5827998834,1217821380,3000,627407151,9741778486,3255367058,835476960,18838135812,6491468802,3863127069,472426200,715874070,1046056029,8099701890,41107827840,30]⟩,⟨[fr163,fr164,fr91,fr99,fr5,fr6,fr8,fr100,fr24,fr13,fr106,fr127,fr128,fr166,fr94,fr148,fr167,fr14,fr54,fr95],[140853552,15747540,539165358,760043459,511096209,121782138,300,866622337,182129357,83547696,2027220930,613295043,406666449,89629593,71587407,124959345,42386973,809970189,4110782784,3]⟩,⟨[fr168,fr169,fr91,fr109,fr99,fr5,fr6,fr8,fr11,fr13,fr106,fr127,fr128,fr166,fr94,fr148,fr14,fr170,fr54,fr95],[140853552,15747540,539165358,743971742,858355752,742861255,121782138,300,294936879,83547696,1258910886,357191695,214588938,729887963,71587407,167346318,809970189,448180859,4854754526,3]⟩,⟨[fr168,fr169,fr91,fr99,fr3,fr5,fr6,fr8,fr11,fr13,fr106,fr146,fr127,fr128,fr174,fr94,fr148,fr14,fr54,fr95],[140853552,15747540,539165358,858355752,1087790055,370875384,121782138,300,1382726934,83547696,1258910886,371985871,357191695,214588938,281707104,71587407,167346318,809970189,3022992729,3]⟩,⟨[fr149,fr163,fr164,fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr24,fr39,fr13,fr106,fr128,fr165,fr94,fr148,fr14,fr284],[5230324812,540208572,79288548,4769527752,3001861232,4873685184,486684108,1200,266770785,3885694492,1349331092,3681493980,333885840,7550677320,1484023287,237865644,411849936,403606143,713157216,12]⟩,⟨[fr163,fr164,fr91,fr99,fr5,fr6,fr8,fr100,fr24,fr39,fr13,fr106,fr127,fr128,fr166,fr94,fr148,fr167,fr14,fr284],[1890730002,277509918,7540278711,10506514312,6837746583,1703394378,4200,11999306012,2588492542,12885228930,1168600440,28561536900,8619526851,5626455081,1333853925,1441474776,1844995077,501324171,11649118677,42]⟩,⟨[fr168,fr169,fr91,fr109,fr99,fr5,fr6,fr8,fr11,fr39,fr13,fr106,fr127,fr128,fr166,fr94,fr148,fr14,fr170,fr284],[90034762,13214758,359060891,393167850,605495048,407967709,81114018,200,315554528,220414480,55647640,893862504,255050099,151373762,452025755,68641656,111729488,554719937,271956231,2]⟩,⟨[fr168,fr169,fr91,fr109,fr99,fr3,fr5,fr6,fr8,fr100,fr39,fr13,fr106,fr127,fr128,fr166,fr94,fr148,fr14,fr284],[270104286,39644274,1077182673,2038970540,957018154,1631737386,2083370117,243342054,600,859466990,1433513836,166942920,2681587512,765150297,454121286,540208572,205924968,335188464,1664159811,6]⟩,⟨[fr149,fr383,fr384,fr91,fr99,fr5,fr6,fr8,fr9,fr100,fr24,fr39,fr13,fr349,fr128,fr165,fr343,fr381,fr14,fr344],[8836908272,711601620,246191920,8075170076,4715855940,7721917528,774590380,2000,391591963,6395513008,2606405204,14147507820,554367740,12901755896,2039266477,738575760,1194855640,616063237,1658308204,20]⟩,⟨[fr383,fr384,fr91,fr99,fr5,fr6,fr8,fr100,fr39,fr13,fr349,fr286,fr127,fr128,fr166,fr343,fr381,fr14,fr86,fr344],[925082106,320049496,4664431631,5386171192,3061858883,1006967494,2600,7254292696,18391760166,720678062,17004245128,1027363204,5172318159,3160115972,960148488,1553312332,1309951760,7989090133,178598182,26]⟩,⟨[fr385,fr386,fr91,fr109,fr99,fr5,fr6,fr8,fr11,fr39,fr13,fr349,fr127,fr128,fr166,fr343,fr381,fr14,fr387,fr344],[213480486,73857576,1097014782,187936112,2095477152,353686108,232377114,600,2042161110,4056316234,166310322,3102503592,912891730,523869288,1031611277,358456692,302296560,1823028702,604650305,6]⟩,⟨[fr149,fr385,fr386,fr91,fr109,fr99,fr3,fr5,fr6,fr8,fr100,fr39,fr13,fr349,fr128,fr166,fr343,fr381,fr14,fr344],[2738675190,320220729,110786364,3014859768,1907635028,1517484868,1813950915,3525597617,348565671,900,1625730860,6272694406,249465483,4653755388,785803932,640441458,537685038,453444840,1365205458,9]⟩]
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
theorem cashG128x68p30fd66c929:MixRules62 .psi 128 ⟨1652568929,1202857080,-1729251902,359443572,1010838356,-1370265928,-250794897,0,23862469,5000,27849232,40594046,-552072147,100,55782106,0,5249180⟩ 46951184:=by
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
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 0 z0x0 ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 z0x1 ut rb h.bi d0x0 h.limit d2x1 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 1 z0x0 ez d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 3 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 d2x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 5 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 ezr erz h.q.hL d5x1 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 9 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 10 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 13 z0x0 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d1x1 z0x1 d2x3 h.bi d3x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 ez h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (FQ.f8 frk8000 0 z0x0 d3x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 18 z0x0 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 ez erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 20 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 21 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 22 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 ezr erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 1 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 3 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 hz.hw ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 4 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 5 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 1 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 7 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 3 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 21 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 22 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 ezr erz h.q.hL d3x1 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc d1x1 z0x1 d2x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 12 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 13 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 2 z0x0 ez h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 d1x2 ut rb h.bi d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (66) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 14 z0x0 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 d3x0 h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 15 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr un h.q.hc d2x1 z0x1 d3x0 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 d1x1 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 1 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 z0x0 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 18 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 19 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 21 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 23 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 0 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 2 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 z0x0 d1x1 h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 2 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d3x1 z0x0 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 3 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 4 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 5 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 6 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 8 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 3 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 4 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos d0x1 d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 5 ez d0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut z0x1 d0x0 h.bi uk ζ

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 9 z0x1 d1x1 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg d0x0 cm h.bi uk h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 10 z0x1 h.so h.q.hv.2 uv h.q.hL d1x0 h.pay.pole.1 h.cz h.pay.pos hg d1x2 ut d0x0 cm h.bi h.q.he.2 ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 0 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg z0x0 cm h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 1 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg d1x2 z0x0 cm h.bi h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 11 z0x0 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg z0x1 d2x2 ut d0x0 cm h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 12 z0x0 d2x1 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d1x0 ut d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 13 z0x0 d2x0 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d2x1 ut d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 14 z0x0 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d0x0 h.bi h.q.he.2 ζ
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 2 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg z0x1 d2x2 cm h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 3 z0x0 d2x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d1x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 4 z0x0 d2x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d2x1 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 5 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi h.q.he.2 ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 15 her h.so h.q.hv.2 uv h.q.hi h.pay.pole.1 h.cz d0x1 h.pay.pos d1x2 z0x0 z0x2 cm h.bi gr h.q.he.2 ζ
    ·exact False.elim (FQ.f3 frk3000 2 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 frk3000 2 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 6 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz d1x1 d0x0 z0x2 cm h.bi gr h.q.he.2 hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 7 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x2 d0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz z0x1 d0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ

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
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 0 h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x1 wax1 hs d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 9 h.so ie uv h.q.hi h.cz hL h.q.hc h.pay.pos hg d3x1 wax1 ut hs d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 0 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 1 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 10 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 1 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 2 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 11 g0x0 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 3 g0x0 h.so av ue h.q.hi h.pay.pole.1 h.cz un h.q.hc h.pay.pos rv hs d0x0 d2x2 wax2 lmu2 h.bi h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 16 g0x0 hk ue h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax0 d2x2 wax2 h.bi d3x0 uk re d4x0 ζ
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 17 g0x0 d4x0 h.so h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hs wax0 d2x2 wax2 d6x0 h.bi d5x0 h.q.he.2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 18 g0x0 hk d6x0 h.so h.pay.pole.1 h.cz h.q.hc h.pay.pos wax0 d2x2 wax2 h.bi d3x0 d5x0 h.q.he.2 re ζ
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d5x1 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 g0x0 hk h.q.hv.2 ue h.cz h.q.hc h.pay.pos d5x0 d5x2 wax0 d2x2 wax2 d6x1 h.bi d3x0 uk h.q.he.2 ζ
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 13 g0x0 d3x0 h.so h.q.hv.2 h.pay.pole.1 h.cz h.q.hc h.pay.pos hs wax0 d2x2 wax2 d0x0 h.bi d4x0 d3x5 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 frk2000 3 vr d5x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 19 g0x0 d3x0 h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d5x0 hs wax0 d2x2 wax2 h.bi d3x5 h.q.he.2 ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 0 y2 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 1 y2 y h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 lmu h.bi h.q.he.2 ζ
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 2 y2 y h.so ie av h.q.hi h.pay.pole.1 h.cz un h.pay.pos g0x0 hs d2x0 d0x0 cm lmu h.bi d1x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 4 y2 y h.so ie uv h.pay.pole.1 h.cz h.pay.pos g0x0 ut hs d0x0 d2x0 cm lmu2 h.bi d1x0 h.q.he.2 ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 3 y2 y h.so av ue h.q.hi h.pay.pole.1 h.cz un h.pay.pos g0x0 rv hs d2x0 d1x1 cm lmu h.bi h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 5 y2 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ut hs d1x0 d1x1 d2x0 cm h.bi h.q.he.2 ζ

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
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 14 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (115) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 0 wax0 high.eq h.so h.b0 h.q.hv.1 h.q.ha hg d3x0 d2x0)
      ·rcases step53 r (114) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 1 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d4x0)
       ·rcases step53 k (69) with d5x0|d5x0
        ·exact False.elim (FQ.f6 frk6000 0 wax0 d4x0 h.so h.q.hv.2 h.b0 h.q.hv.1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 20 d0x0 g0x0 d3x0 d4x0 d5x0 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.pay.pos d0x1 wax1 h.bi d1x0 h.q.he.2 ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 wax0 g0x0 d2x0 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos d4x0 d0x1 wax1 h.bi d3x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 15 wax0 g0x0 high.eq d2x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d0x1 wax1 h.bi d4x0 d3x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 16 wax0 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg d4x1 d0x1 wax1 h.bi d3x0 d1x0 h.q.he.2 ζ
       ·exact False.elim (FQ.f9 frk9000 0 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 hg d4x2 h.q.he.2)
      ·rcases step53 r (116) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 wax0 high.eq d3x1 hg d3x3 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 17 wax0 g0x0 d3x1 d3x0 high.eq d4x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d0x1 wax1 h.bi d1x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 18 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos hg d1x1 d1x2 d0x1 wax1 h.bi um h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 19 wax0 high.eq h.so av la h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x3 wax3 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 20 wax0 high.eq av la h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hc h.pay.pos hg wax2 d0x2 d2x0 d1x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 21 wax0 g0x0 high.eq h.so uv la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 d0x2 d2x0 d1x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 22 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos hg d1x1 d1x2 wax2 d0x2 h.bi um h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.modT (by decide) (46) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 23 wax0 g0x0 high.eq lm h.pay.floor av h.cz wax1 h.q.ha h.q.hc d2x2 wax2 d1x1 d4x0 h.bi d3x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 0 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d4x0 h.bi h.q.he.2 high.w2 ζ
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d3x4)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 1 wax0 g0x0 high.eq h.q.hv.2 d0x1 h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x2 d0x3 h.bi d0x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 2 wax0 g0x0 high.eq d2x0 av h.pay.pole.1 h.cz wax1 un h.q.hc d1x2 wax2 d0x2 d0x3 h.bi h.q.he.2 high.w2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 3 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc d0x1 d1x2 wax2 ut d0x3 h.bi d0x0 d2x0 h.q.he.2 ζ
     ·exact False.elim (FQ.f6 frk6000 1 d2x0 d2x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 4 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 5 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 6 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc d2x1 y7 wax0 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 7 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 8 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 d2x1 ge8 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 12 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 13 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 15 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 16 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz d0x1 h.q.hv.1 h.pay.pos y2 y ut h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 3 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d4x0 h.q.he.2)
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 T (99) with d6x0|d6x0
         ·rcases splitGap53 h.modT (by decide) (24) with d7x0|d7x0
          ·rcases step53 p (30) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 17 g0x0 high.eq g0x1 lm h.pay.floor h.q.hL h.cz y2 y d0x0 d4x0 d2x1 d7x0 d9x0 d3x0 d5x0 d8x0 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 18 g0x0 high.eq g0x1 lm d9x0 h.q.hL h.cz y2 y d0x0 d4x0 d2x1 d7x0 h.bi d3x0 d5x0 h.q.he.2 ζ
           ·rcases step53 b (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 19 g0x0 high.eq g0x1 lm h.pay.floor h.q.hL h.q.hi h.cz y2 y d0x0 d4x0 d2x1 d9x0 d3x0 d5x0 h.q.he.2 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 20 g0x0 high.eq g0x1 lm d9x0 d8x0 h.q.hL h.cz y2 y d0x0 d4x0 d2x1 h.bi d3x0 d5x0 h.q.he.2 ζ
          ·exact False.elim (FQ.f2 frk2000 4 un d7x0 d6x0)
         ·rcases step53 k (180) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 4 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d0x0 d7x0)
          ·rcases step53 p (27) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 21 g0x0 high.eq g0x1 lm h.pay.floor d7x0 d6x0 h.q.hL h.cz y2 y d4x0 d9x0 d3x0 d5x0 h.q.he.2 d8x0 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 22 g0x0 high.eq g0x1 lm h.pay.floor d9x0 d7x0 h.q.hL h.cz y2 y d4x0 d2x1 h.bi d3x0 d5x0 h.q.he.2 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 23 g0x0 high.eq g0x1 lm h.pay.floor d8x0 d6x0 h.q.hL h.cz y2 y d0x0 d4x0 h.bi d3x0 d5x0 h.q.he.2 ζ
        ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 5 g0x0 lm h.q.hv.2 h.q.hv.1 d5x2 d6x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 0 g0x0 high.eq g0x1 h.pay.floor h.q.hv.2 ie h.q.hL h.cz y2 y d0x0 d6x0 high.w5 d2x1 h.bi d3x0 um ζ
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d3x4)
    ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 3 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d2x0 h.q.he.2)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 1 g0x0 high.eq g0x1 lm h.q.hL h.cz y2 y d0x0 d2x0 ut d1x3 h.bi d1x0 d4x0 d3x0 high.w2 ζ
       ·rcases step53 p (158) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 2 g0x0 high.eq g0x1 h.q.hv.2 h.q.hL d1x1 h.cz h.q.hv.1 y2 y d0x0 ut d1x3 h.bi d1x0 h.q.he.2 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 3 g0x0 high.eq g0x1 d4x0 d5x0 h.q.hv.2 h.q.hL h.cz y2 y d0x0 ut d1x2 h.bi d1x0 d3x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 4 g0x0 d3x1 d3x0 high.eq g0x1 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz y2 y d0x0 d1x3 h.bi d3x5 h.q.he.2 high.w2 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (181) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 6 high.eq g0x0 lm d1x1 d0x0 d4x0 d2x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 5 g0x0 high.eq g0x1 lm d5x0 h.q.hL h.q.hi h.cz h.q.ha y2 y ut d1x3 d3x0 d1x0 d2x0 h.q.he.2 ζ
       ·exact False.elim (FQ.f3 frk3000 3 d4x0 d1x1 d2x0 h.q.he.2)
      ·exact False.elim (FQ.f4 frk4000 0 d3x0 d1x1 h.bi d2x0 h.q.he.2)
     ·exact False.elim (FQ.f6 frk6000 1 d2x0 d2x1 h.q.hi d1x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 6 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 7 g0x0 high.eq g0x1 lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 8 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y g0x1 ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 9 d0x0 g0x0 high.eq lm h.so av la h.q.hi h.b0 h.cz d0x1 h.pay.pos y2 y g0x1 ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 10 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha y2 y d0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 11 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos y2 y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
theorem cashG128x68p242da2a7b7:MixRules62 .psi 128 ⟨1657952138,1201061724,-1727553429,359060891,1009823378,-1368868269,-259358070,0,34320828,1675659434,27823820,40557009,-553023672,100,55864744,0,6607379⟩ 45017381:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 6 z0x0 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz z0x1 z0x3 d0x3 un h.q.hc h.pay.pos h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 7 z0x0 ezr erz ue kwz h.q.hi h.pay.pole.1 z0x1 z0x3 un h.q.hc h.pay.pos d0x3 d0x4 h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 22 z0x0 ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 z0x1 ut rb h.bi d0x0 h.limit d2x1 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 23 z0x0 ez d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 1 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 z0x0 h.q.hv.2 d2x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 3 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.hc d1x1 z0x1 d2x3 h.bi d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 z0x0 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 8 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d1x1 z0x1 d2x3 h.bi d3x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 z0x0 ez h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (FQ.f8 frk8000 0 z0x0 d3x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 12 z0x0 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 z0x0 ez erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 14 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 16 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 17 z0x0 ezr erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 19 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 hz.hw ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 22 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 0 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 19 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 1 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 1 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 2 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 16 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 z0x0 ezr erz h.q.hL d3x1 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc d1x1 z0x1 d2x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 6 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 7 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut h.bi d0x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 8 z0x0 ez h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 d1x2 ut rb h.bi d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (66) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 8 z0x0 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 d3x0 h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr un h.q.hc d2x1 z0x1 d3x0 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 d1x1 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 1 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 11 z0x0 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 13 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 15 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 16 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 17 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 18 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 2 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 19 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 z0x0 d1x1 h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 20 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d3x1 z0x0 d2x1 d0x0 az h.bi ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 22 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 2 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 10 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos d0x1 d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 11 ez d0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut z0x1 d0x0 h.bi uk ζ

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 12 h.pay.floor z0x1 d1x1 h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg d0x0 cm h.bi uk ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 3 z0x1 h.so ie uv h.q.hL d1x0 h.q.hi h.cz h.pay.pos hg d1x2 ut d0x0 cm h.bi um ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 13 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x0 cm h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 14 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg d1x2 z0x0 cm h.bi ζ
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 4 z0x0 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos hg z0x1 d2x2 ut d0x0 cm h.bi um ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 5 z0x0 d2x1 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos z0x1 d3x2 d1x0 ut d0x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 6 z0x0 d2x0 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos z0x1 d3x2 d2x1 ut d0x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 7 z0x0 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d0x0 h.bi um ζ
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 15 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x1 d2x2 cm h.bi ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 16 z0x0 d2x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d1x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 17 z0x0 d2x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 18 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 8 ie uv h.q.hi h.cz d0x1 h.pay.pos hg d1x2 z0x0 ut z0x2 cm h.bi gr um ef ζ
    ·exact False.elim (FQ.f3 frk3000 2 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 frk3000 2 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 19 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz d1x1 d0x0 z0x2 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 20 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x2 d0x1 z0x0 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 21 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x1 d0x1 z0x0 cm h.bi gr hw ζ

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
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 6 h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x1 wax1 hs d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 22 h.so ie uv h.q.hi h.cz hL h.q.he.1 h.q.hc h.pay.pos hg d3x1 wax1 ut hs d0x0 h.bi d3x0 ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 0 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 7 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 23 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 um ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 1 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 8 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 0 g0x0 h.so ie uv h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 9 g0x0 h.so av h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.pay.pos rv ur hs d0x0 d2x2 wax2 lmu2 h.bi ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 9 g0x0 h.so h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.pay.pos rv ur hs wax0 d2x2 wax2 h.bi ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 4 hk y2 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 d0x0 d1x0 cm lmu2 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 5 y2 y h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 lmu h.bi ζ
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 6 y2 y h.so ie av h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos g0x0 hs d2x0 d0x0 cm lmu h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 10 y2 y h.so ie uv h.q.hi h.cz h.pay.pos g0x0 ut hs d0x0 d2x0 cm lmu2 h.bi d1x0 um ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 7 y2 y h.so ie av ue h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 hs d2x0 d0x0 cm lmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 11 y2 y h.so h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos g0x0 rv ur hs d1x0 d1x1 d0x0 d2x0 cm h.bi ζ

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
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 1 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
    ·rcases step53 k (69) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 7 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0)
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 8 wax0 high.eq la h.b0 h.q.hv.1 h.q.ha hg d1x0 d3x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 2 wax0 high.eq d3x0 d2x0 h.q.hv.2 ie av h.q.hL h.cz h.q.ha h.q.hc h.pay.pos hg d0x1 wax1 ut h.bi ζ
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 5 d3x0 d4x0 d2x0)
       ·rcases step53 w (141) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 10 wax0 g0x0 h.so ie h.q.hL h.q.hi h.cz h.q.hc h.pay.pos d0x1 wax1 d1x0 d4x0 h.bi d2x0 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 11 wax0 g0x0 d5x0 h.so ie h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos d0x1 wax1 d1x0 d4x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 3 wax0 g0x0 high.eq ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos d0x1 wax1 d1x0 h.bi d3x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 4 wax0 high.eq h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos hg d3x1 d0x1 wax1 h.bi d2x0 ζ
      ·exact False.elim (FQ.f9 frk9000 0 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 hg d3x2 h.q.he.2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 5 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos hg d2x1 d2x2 d0x1 wax1 h.bi um ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 6 wax0 high.eq h.so av h.q.hi h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d0x3 wax3 h.bi ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 7 wax0 high.eq h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 d0x2 d1x0 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 8 wax0 g0x0 high.eq d1x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 h.bi d4x0 d2x0 d3x0 ζ
       ·rcases step53 k (83) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 12 wax0 g0x0 d1x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos wax2 d0x2 d5x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 9 wax0 high.eq d4x0 d5x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos hg wax2 d0x2 h.bi d2x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 10 wax0 high.eq h.so h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos hg d3x1 d3x2 wax2 d0x2 h.bi d2x0 um ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 11 wax0 d2x1 d2x0 high.eq h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 d0x2 h.bi d2x5 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (46) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 12 wax0 g0x0 high.eq lm ie av h.cz wax1 h.q.ha h.q.hc d2x2 wax2 d1x1 d4x0 d3x0 h.bi high.w2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 13 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.cz wax1 h.q.ha h.q.hc d2x2 wax2 d4x0 h.bi high.w2 ζ
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (42) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 14 wax0 g0x0 high.eq lm h.q.hi h.cz wax1 h.q.he.1 h.q.hc d2x2 wax2 d3x0 d1x1 d6x0 h.bi d4x0 d5x0 ζ
         ·rcases step53 k (106) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 15 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d3x0 high.w5 d1x1 h.bi d7x0 d5x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 16 wax0 g0x0 high.eq h.pay.floor d7x0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d2x2 wax2 d3x0 d1x1 h.bi d4x0 d5x0 ζ
        ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 17 wax0 g0x0 high.eq lm h.pay.floor ie h.cz wax1 h.q.hc d5x2 d2x2 wax2 d1x1 d6x0 h.bi d4x0 um ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 18 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.he.1 h.q.hc d2x2 wax2 d6x0 high.w5 d1x1 h.bi d4x0 um ζ
       ·exact False.elim (FQ.f1 frk1000 0 d0x0 d4x4)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 9 wax0 high.eq g0x0 h.q.hv.2 d0x1 h.q.hv.1 d0x3 d2x0 h.q.he.2 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 19 wax0 lm d3x0 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc hg d1x2 wax2 ut d0x2 d2x0 h.bi d0x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 20 wax0 g0x0 high.eq ie d0x1 h.q.hi h.cz wax1 h.q.hc d1x2 wax2 d2x0 ut d0x2 d0x3 h.bi d0x0 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 21 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc d0x1 d1x2 wax2 ut d0x3 h.bi d0x0 d2x0 h.q.he.2 ζ
     ·exact False.elim (FQ.f6 frk6000 1 d2x0 d2x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 22 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 22 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 23 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc d2x1 y7 wax0 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 0 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 1 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 2 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 2 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 3 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 d2x1 ge8 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 4 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 5 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 6 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 6 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 7 g0x0 high.eq g0x1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y d0x0 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 8 d0x0 g0x0 high.eq g0x1 h.so av h.q.hi h.pay.pole.1 h.cz d0x1 h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y h.bi ζ
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 9 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.cz h.q.hv.1 y2 y d0x0 d2x1 d3x0 h.bi high.w2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 10 g0x0 high.eq g0x1 lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz y2 y d0x0 d3x0 d2x1 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 11 g0x0 high.eq g0x1 ie h.q.hL d1x1 h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x3 h.bi d1x0 high.w2 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 12 g0x0 high.eq g0x1 lm h.q.hL h.cz h.q.ha d1x1 y2 y d0x0 ut d1x3 h.bi d1x0 d2x0 h.q.he.2 ζ
     ·exact False.elim (FQ.f6 frk6000 1 d2x0 d2x1 h.q.hi d1x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 13 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 13 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 14 g0x0 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 d0x0 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 15 g0x0 high.eq lm h.so av h.q.hi h.pay.pole.1 h.cz d0x1 h.q.ha h.q.he.1 h.pay.pos y2 y g0x1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 16 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.pay.pole.1 h.cz h.q.ha y2 y d0x0 g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 17 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x0 g0x1 h.bi high.w2 ζ
theorem cashG64x68pc8befe29c4:MixRules62 .psi 64 ⟨1680286798,1193612884,-1720506552,365671594,997413861,707370391,-290035470,0,59742782,5000,27718387,38729519,-525791882,100,50382760,0,12309596⟩ 35580081:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 ezr erz kwz h.q.hi h.pay.pole.1 h.cz z0x1 z0x3 d0x3 h.q.hr h.q.he.1 h.q.hc h.pay.pos h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 ezr erz kwz h.q.hi h.pay.pole.1 z0x1 z0x3 h.q.hr h.q.he.1 h.q.hc h.pay.pos d0x3 d0x4 h.bi uk ζ
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 13 z0x0 d2x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 ut az h.bi d1x0 ζ
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 14 z0x0 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc d0x1 z0x1 d2x0 h.bi h.limit d3x1 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 15 z0x0 d3x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 17 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 h.bi h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 18 z0x0 h.q.hv.2 d3x2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 21 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 d3x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 22 z0x0 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 0 z0x0 h.q.hv.2 d3x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d1x0)
         ·exact False.elim (FQ.f3 frk3000 0 d3x1 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 1 z0x0 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d7x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 2 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 3 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 4 z0x0 erz h.q.hL d6x1 d6x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 d7x0 d4x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 2 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 3 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 5 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 6 z0x0 erz h.q.hL d6x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d7x0 d4x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 7 z0x0 h.q.hv.2 erz h.q.hL d7x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 3 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 8 z0x0 erz h.q.hL d6x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d7x0 d4x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 7 z0x0 h.q.hv.2 erz h.q.hL d7x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 3 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d1x0)
         ·exact False.elim (FQ.f3 frk3000 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 9 z0x0 h.q.hL d6x0 h.q.hi h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 d5x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 10 z0x0 h.q.hL d6x1 h.q.hi h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 d5x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 11 z0x0 h.q.hL d6x0 h.q.hi h.cz h.q.ha h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 d4x0 d5x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hL d6x0 h.q.hi h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 d5x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 13 z0x0 h.q.hL d6x0 h.q.hi h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 d5x0 ζ
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 14 z0x0 d4x1 d4x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr d0x1 z0x1 d2x0 d3x3 h.bi d4x5 ζ
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d1x0)
         ·exact False.elim (FQ.f3 frk3000 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 2 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d1x0)
         ·exact False.elim (FQ.f3 frk3000 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 erz h.q.hL d5x1 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d6x0 d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 2 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d1x0)
         ·exact False.elim (FQ.f3 frk3000 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 z0x0 erz h.q.hL d5x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d6x0 d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 7 z0x0 h.q.hv.2 erz h.q.hL d6x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d1x0)
         ·exact False.elim (FQ.f3 frk3000 0 d3x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 20 z0x0 erz h.q.hL d5x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d6x0 d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 2 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 d4x1 d4x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr d0x1 z0x1 d3x3 h.bi d4x5 vw ζ
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases splitGap53 h.modT (by decide) (34) with d3x0|d3x0
      ·rcases step53 k (15) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 22 z0x0 ezr erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d2x1 az d3x0 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 h.pay.floor d4x0 erz h.q.hL h.q.hi h.cz h.q.ha h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ur d2x1 h.bi d1x1 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d3x0 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 1 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d0x2 rb h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 ezr h.q.hv.2 h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut rb h.bi d0x0 h.limit d2x1 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 3 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 4 z0x0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d1x1 z0x1 d2x3 h.bi h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 5 z0x0 h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 6 z0x0 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc d1x1 z0x1 rb d2x3 h.bi h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 ezr h.q.hv.2 uv erz h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc d1x1 z0x1 d2x3 h.bi h.limit ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 8 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 5 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 9 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 z0x0 d1x1 h.bi ζ
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 10 ezr h.q.hv.2 av erz h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc z0x1 d1x1 z0x0 d0x0 h.bi ζ
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 14 h.q.hv.2 uv h.q.hL kwz h.cz h.q.he.1 h.q.hc h.pay.pos d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 h.q.hv.2 uv h.q.hL kwz h.q.he.1 h.q.hc h.pay.pos d0x1 d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 16 d0x1 h.q.hv.2 uv h.q.hL kwz h.cz h.q.he.1 h.q.hc h.pay.pos kz ut z0x1 d0x0 h.bi uk ζ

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 18 h.pay.floor z0x1 d1x1 h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg d0x0 cm h.bi uk ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 11 z0x1 h.so ie uv h.q.hL d1x0 h.q.hi h.cz h.pay.pos hg d1x2 ut d0x0 cm h.bi um ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 19 z0x1 d1x1 d0x0 h.so ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.pay.pos hg z0x0 cm h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 20 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg d1x2 z0x0 cm h.bi ζ
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 12 z0x0 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos hg z0x1 d1x2 ut d2x0 cm h.bi um ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 21 z0x0 d2x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x1 d1x2 cm h.bi ζ
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 2 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 13 z0x0 d2x1 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos z0x1 d3x2 d0x0 ut d1x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 14 z0x0 d2x0 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos z0x1 d3x2 d2x1 ut d1x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 15 z0x0 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d1x0 h.bi um ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 2 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 22 z0x0 d2x1 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d0x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 23 z0x0 d2x0 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 0 z0x0 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 4 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 ie uv h.q.hi h.cz d0x1 h.pay.pos hg d1x2 z0x0 ut z0x2 cm h.bi gr um ef ζ
    ·exact False.elim (FQ.f3 frk3000 5 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 frk3000 5 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 1 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz d1x1 d0x0 z0x2 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 2 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x2 d0x1 z0x0 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 3 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x1 d0x1 z0x0 cm h.bi gr hw ζ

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
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 12 h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x1 wax1 hs d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 4 h.so ie uv h.q.hi h.cz hL h.q.hc h.pay.pos hg d3x1 wax1 ut hs d0x0 h.bi d3x0 um ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 6 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 13 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 5 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 um ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 7 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 14 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 6 g0x0 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 um ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 8 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 15 g0x0 h.so ie h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr h.q.he.1 h.q.hc h.pay.pos ur hs d0x0 d2x2 wax2 lmu2 h.bi ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 17 g0x0 h.so ie ue h.q.hi h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.q.hc h.pay.pos hs wax0 d2x2 wax2 h.bi ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 8 hk y2 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 d0x0 d1x0 cm lmu2 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 9 y2 y h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 ur hs d0x0 d1x0 cm lmu2 h.bi uk ζ
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 10 y2 y h.so ie av h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos g0x0 hs d2x0 d0x0 cm lmu h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 16 y2 y h.so ie uv h.q.hi h.cz h.q.he.1 h.pay.pos g0x0 ut hs d0x0 d2x0 cm lmu2 h.bi d1x0 ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 11 hk y2 y h.so ie av ue h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 d2x0 d0x0 cm lmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 17 y2 y h.so ie ue h.q.hi h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.pay.pos g0x0 hs d1x0 d0x0 d2x0 cm h.bi ζ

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
   ·exact False.elim (FQ.f8 frk8000 6 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 7 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 7 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (57) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 8 wax0 high.eq h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d0x1 wax1 d1x0 ζ
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (35) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 18 wax0 g0x0 d1x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos d0x1 wax1 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 19 wax0 g0x0 d4x0 d1x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos d0x1 wax1 h.bi d3x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 9 wax0 d3x1 d3x0 high.eq h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg d0x1 wax1 h.bi d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 10 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d2x1 d2x2 hg d0x1 wax1 h.bi um ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 11 wax0 high.eq h.so av h.q.hi h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d0x3 wax3 h.bi ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exact False.elim (FQ.f8 frk8000 8 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 18 wax0 high.eq d2x0 av la h.q.hL yn h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 d0x2 ya d1x0 d3x0 ζ
      ·exact False.elim (FQ.f9 frk9000 1 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 d3x2 hg d1x0 h.q.he.2)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 20 wax0 g0x0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d1x0 h.bi d2x0 ζ
     ·rcases step53 r (46) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 10 wax0 high.eq h.so ie h.b0 h.q.hv.1 d2x2 hg d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 21 wax0 g0x0 d3x0 h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d2x0 d2x1 wax2 d0x2 h.bi ζ
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (23) with d4x0|d4x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exact False.elim (FQ.f6 frk6000 2 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d5x0)
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 a (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 12 d0x0 g0x0 high.eq d5x0 h.q.hi h.cz wax1 h.q.hc d0x2 wax2 d2x1 d4x0 d3x0 h.bi d8x0 d6x0 d7x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 13 wax0 g0x0 high.eq lm d8x0 d5x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 d4x0 d3x0 h.bi d6x0 d7x0 ζ
          ·exact False.elim (FQ.f6 frk6000 3 lm h.q.hv.2 h.q.hv.1 d7x2 hg d3x0 h.q.he.2)
         ·exact False.elim (FQ.f1 frk1000 0 d1x0 d6x4)
       ·rcases step53 w (85) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 14 wax0 high.eq h.pay.floor av h.q.hi h.cz wax1 h.q.ha un h.q.hc hg d0x2 wax2 d4x0 d3x0 h.bi d5x0 ζ
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases splitGap53 h.modT (by decide) (24) with d8x0|d8x0
           ·rcases step53 p (26) with d9x0|d9x0
            ·exact False.elim (FQ.f11 frk11000 11 wax0 high.eq g0x0 lm d5x0 ie h.q.hv.1 un d2x1 d3x0 d8x0 d9x0)
            ·rcases step53 k (52) with d10x0|d10x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 12 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d10x0)
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 15 g0x0 high.eq lm d10x0 d5x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 d8x0 d3x0 d11x0 d6x0 d7x0 h.q.he.2 ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 16 d0x0 g0x0 high.eq d11x0 d10x0 d5x0 ie h.cz wax1 h.q.hc d0x2 wax2 d2x1 d8x0 h.bi d6x0 d7x0 ζ
           ·rcases step53 p (14) with d9x0|d9x0
            ·rcases step53 a (0) with d10x0|d10x0
             ·exact False.elim (FQ.f7 frk7000 0 high.eq g0x0 lm d5x0 h.q.hv.2 ie h.q.hv.1 d10x0)
             ·rcases step53 k (52) with d11x0|d11x0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 12 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d11x0)
              ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 13 wax0 high.eq g0x0 h.pay.floor d11x0 h.q.hv.2 h.q.hv.1 d3x0 h.q.he.2 d9x0)
            ·rcases step53 a (0) with d10x0|d10x0
             ·exact False.elim (FQ.f7 frk7000 0 high.eq g0x0 lm d5x0 h.q.hv.2 ie h.q.hv.1 d10x0)
             ·rcases step53 p (18) with d11x0|d11x0
              ·rcases step53 k (52) with d12x0|d12x0
               ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 12 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d12x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 17 wax0 high.eq h.pay.floor d10x0 d12x0 h.cz wax1 h.q.hc hg d0x2 wax2 d2x1 d3x0 h.bi d6x0 d7x0 d11x0 ζ
              ·rcases step53 k (52) with d12x0|d12x0
               ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 12 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d12x0)
               ·rcases step53 p (27) with d13x0|d13x0
                ·rcases step53 b (0) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 18 wax0 high.eq h.pay.floor d10x0 d12x0 h.cz wax1 h.q.hc hg d0x2 wax2 d8x0 d3x0 d14x0 d6x0 d7x0 d13x0 ζ
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 19 d0x0 g0x0 d14x0 d10x0 d11x0 d12x0 d5x0 ie h.cz wax1 h.q.hc d0x2 wax2 d2x1 h.bi d6x0 d7x0 ζ
                ·rcases step53 b (0) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 20 g0x0 high.eq lm d10x0 d13x0 d12x0 d5x0 h.cz wax1 h.q.hc d0x2 wax2 d8x0 d3x0 d14x0 d6x0 d7x0 ζ
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 21 d0x0 g0x0 d14x0 d10x0 d13x0 d12x0 d5x0 ie h.cz wax1 h.q.hc d0x2 wax2 d2x1 h.bi d6x0 d7x0 ζ
          ·exact False.elim (FQ.f6 frk6000 3 lm h.q.hv.2 h.q.hv.1 d7x2 hg d3x0 h.q.he.2)
         ·exact False.elim (FQ.f2 frk2000 9 un d4x0 d6x4)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 p (48) with d6x0|d6x0
         ·rcases step53 T (84) with d7x0|d7x0
          ·rcases step53 k (53) with d8x0|d8x0
           ·exact False.elim (FQ.f11 frk11000 14 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 d2x1 d8x0 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 22 wax0 g0x0 high.eq h.pay.floor d8x0 ie h.cz wax1 h.q.hc d0x2 wax2 d2x1 h.bi d7x0 d4x0 d5x0 d6x0 ζ
          ·rcases step53 k (53) with d8x0|d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
            ·exact False.elim (FQ.f9 frk9000 2 wax0 high.eq g0x0 lm ie h.q.hv.1 d3x0 d9x0 d8x0 ay)
            ·rcases splitGap53 h.modT (by decide) (22) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 19 wax0 g0x0 high.eq ie h.cz wax1 h.q.hv.1 h.q.hc d0x2 wax2 d9x0 high.w5 d2x1 d10x0 ya h.bi d8x0 d5x0 ζ
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 20 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hc d0x2 wax2 d9x0 d10x0 high.w5 ya h.bi d4x0 d8x0 d5x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 23 wax0 g0x0 high.eq h.pay.floor d8x0 ie h.cz wax1 h.q.hc d0x2 wax2 d3x0 d2x1 h.bi d4x0 d5x0 d6x0 ζ
         ·rcases step53 k (53) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 0 wax0 g0x0 high.eq d6x0 ie h.cz wax1 h.q.hv.1 h.q.hc d0x2 wax2 d3x0 high.w5 d2x1 h.bi d7x0 d5x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 1 wax0 g0x0 high.eq h.pay.floor d7x0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d3x0 d2x1 h.bi d4x0 d5x0 ζ
        ·rcases step53 k (53) with d6x0|d6x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
          ·exact False.elim (FQ.f9 frk9000 2 wax0 high.eq g0x0 lm ie h.q.hv.1 d3x0 d7x0 d6x0 ay)
          ·rcases step53 r (44) with d8x0|d8x0
           ·exact False.elim (FQ.f7 frk7000 1 lm ie h.q.hv.1 hg d7x0 d3x0 ya d8x0)
           ·rcases step53 e (0) with d9x0|d9x0
            ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 15 wax0 g0x0 d8x0 ie h.q.hv.1 high.w5 d6x0 d9x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 2 wax0 g0x0 high.eq h.pay.floor d9x0 d8x0 h.q.hv.2 h.cz wax1 h.q.hc d0x2 wax2 high.w5 d2x1 h.bi d4x0 um ζ
         ·rcases step53 r (44) with d7x0|d7x0
          ·exact False.elim (FQ.f5 frk5000 0 wax0 high.eq d6x0 d5x2 hg d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 wax0 g0x0 high.eq h.pay.floor d7x0 d6x0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d2x1 h.bi d4x0 um ζ
       ·exact False.elim (FQ.f1 frk1000 0 d1x0 d4x4)
    ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
     ·rcases step53 r (42) with d3x0|d3x0
      ·exact False.elim (FQ.f7 frk7000 2 high.eq lm h.q.hv.2 d1x1 h.q.hv.1 h.q.ha hg d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (158) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 16 wax0 high.eq g0x0 h.q.hv.2 d1x1 h.q.hv.1 d1x3 d2x0 h.q.he.2 d5x0)
        ·rcases step53 k (53) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 4 wax0 g0x0 high.eq d5x0 d3x0 h.cz wax1 h.q.hc d0x2 wax2 ut d1x2 d2x0 h.bi d1x0 d4x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 5 d0x0 g0x0 d3x0 d6x0 h.q.hi h.cz wax1 h.q.ha h.q.hc d0x2 wax2 ut d1x3 d2x0 h.bi d1x0 d4x0 ζ
       ·exact False.elim (FQ.f7 frk7000 3 d4x0 high.eq d4x1 h.q.hv.2 hg d2x0 h.q.he.2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 6 wax0 g0x0 high.eq ie d1x1 h.q.hi h.cz wax1 h.q.hc d0x2 wax2 d2x0 ut d1x2 d1x3 h.bi d1x0 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 k (53) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 17 wax0 high.eq g0x0 lm d1x1 d2x0 d4x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 wax0 g0x0 high.eq d4x0 h.q.hi h.cz wax1 h.q.ha h.q.hc d0x2 wax2 ut d1x2 d1x3 d3x0 d1x0 d2x0 ζ
      ·exact False.elim (FQ.f4 frk4000 0 d3x0 d1x1 h.bi d2x0 h.q.he.2)
     ·exact False.elim (FQ.f6 frk6000 1 d2x0 d2x1 h.q.hi d1x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 8 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d0x2 wax2 ut d1x1 d1x3 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 8 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d0x2 wax2 ut d1x1 d1x3 h.bi d1x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (55) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 g0x0 high.eq lm ie av h.q.hL h.cz h.q.ha h.q.hc d2x1 y7 wax0 d1x1 d4x0 d3x0 h.bi high.w2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 10 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.hc d2x1 y7 d4x0 wax0 d3x0 h.bi high.w2 ζ
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 11 g0x0 high.eq lm h.pay.floor ie h.q.hL h.cz h.q.he.1 h.q.hc d2x1 y7 d3x0 wax0 d1x1 h.bi d4x0 d5x0 ζ
         ·rcases step53 k (69) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 12 g0x0 high.eq h.pay.floor ie h.q.hL h.cz h.q.hv.1 h.q.hc d2x1 y7 d3x0 high.w5 wax0 d1x1 h.bi d6x0 um ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 13 eq7 g0x0 high.eq h.pay.floor d6x0 h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc d5x2 d2x1 y7 d1x1 h.bi d4x0 um ζ
        ·exact False.elim (FQ.f1 frk1000 0 d0x0 d4x4)
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 14 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 15 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc d0x1 d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 d2x1 ge8 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 18 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 19 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc d0x1 wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 21 g0x0 high.eq g0x1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y d0x0 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 22 d0x0 g0x0 high.eq g0x1 h.so av h.q.hi h.pay.pole.1 h.cz d0x1 h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y h.bi ζ
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 23 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 y2 y d0x0 d2x1 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 0 g0x0 high.eq g0x1 ie h.q.hL d1x1 h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x3 h.bi d1x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 1 g0x0 g0x1 lm ie h.q.hL h.q.hi h.cz d1x1 y2 y d0x0 ut high.w5 d1x3 h.bi d1x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 2 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 2 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 3 g0x0 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 d0x0 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 4 g0x0 high.eq lm h.so av h.q.hi h.pay.pole.1 h.cz d0x1 h.q.ha h.q.he.1 h.pay.pos y2 y g0x1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 5 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz un h.q.he.1 y2 y d0x0 g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 6 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 cm h.bi high.w2 ζ
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
