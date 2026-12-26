import ProximityPrize.SubmissionBinaryLower.FarkasCore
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
private noncomputable def fr2:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr3:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr4:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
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
private noncomputable def fr15:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1562889371 (.sub (.v 0) (.v 1))) (.mul 1232795705 (.v 1))) (.mul (-1697965266) (.v 2))) (.mul 362751892 (.v 3))) (.mul 1030821100 (.sub (.v 4) (.v 5)))) (.mul (-1393556992) (.v 6))) (.mul (-109560689) (.sub (.v 7) (.v 5)))) (.mul 234552576 (.v 8))) (.mul 28272478 (.v 9))) (.mul 42030433 (.v 10))) (.mul 100 (.v 11))) (.mul 58353341 (.v 12))) (.mul 23917947 (.v 13))) (.mul 13695086 (.v 14))) (.k 0)
private noncomputable def fr16:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr17:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr18:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr21:FQ.R:=.le (.k 512) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr22:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr23:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr24:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr25:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr26:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr27:FQ.R:=.le (.k (-512)) (.v 12)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr29:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr30:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr31:FQ.R:=.le (.k 512) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr32:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def fr33:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr34:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr35:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr36:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr37:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr38:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr39:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 258))
private noncomputable def fr40:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr42:FQ.R:=.le (.mul 4 (.add (.k 258) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr43:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr44:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr45:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr46:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr47:FQ.R:=.le (.add (.sub (.v 2) (.mul 2 (.v 1))) (.k 1)) (.v 0)
private noncomputable def fr48:FQ.R:=.le (.v 0) (.sub (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr49:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr50:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr51:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr52:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr54:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr61:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr62:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr63:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr67:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def fr68:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr69:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr70:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr72:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr73:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr74:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr75:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-512))
private noncomputable def fr76:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 63))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr78:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr79:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr80:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 512 (.k (-2)))
private noncomputable def fr81:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr82:FQ.R:=.le (.mul 512 (.add (.k (-2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr83:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr84:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr85:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr86:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr87:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr88:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-512))
private noncomputable def fr89:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr90:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr91:FQ.R:=.le (.v 7) (.k (-1))
private noncomputable def fr92:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr93:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr94:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr95:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr96:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr97:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr98:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def fr99:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr100:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def fr101:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 2))
private noncomputable def fr102:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr103:FQ.R:=.le (.mul 4 (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr104:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 3))
private noncomputable def fr105:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr106:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr107:FQ.R:=.le (.mul 4 (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr108:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def fr109:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def fr110:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 3))
private noncomputable def fr111:FQ.R:=.le (.mul 4 (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr112:FQ.R:=.le (.add (.v 16) (.mul 2 (.v 11))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr113:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr114:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr115:FQ.R:=.le (.k (-512)) (.v 13)
private noncomputable def fr116:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def fr117:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def fr118:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 512))) (.v 15)
private noncomputable def fr119:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr120:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def fr121:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1562889371 (.sub (.v 0) (.v 1))) (.mul 1232795705 (.v 1))) (.mul (-1697965266) (.v 2))) (.mul 362751892 (.v 3))) (.mul 1030821100 (.sub (.v 4) (.v 5)))) (.mul (-1393556992) (.v 6))) (.mul (-109560689) (.sub (.v 7) (.v 5)))) (.mul 234552576 (.v 8))) (.mul 1020054973 (.v 6))) (.mul 28272478 (.v 9))) (.mul 42030433 (.v 10))) (.mul (-716013786) (.v 11))) (.mul 100 (.v 12))) (.mul 58353341 (.v 13))) (.mul 23917947 (.v 14))) (.mul 13695086 (.v 15))) (.k 0)
private noncomputable def fr122:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr123:FQ.R:=.le (.sub (.add (.mul 2 (.v 11)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr125:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr126:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr127:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def fr128:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr129:FQ.R:=.le (.mul (-15) (.k 512)) (.v 15)
private noncomputable def fr130:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr131:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr132:FQ.R:=.le (.k (-512)) (.v 14)
private noncomputable def fr133:FQ.R:=.le (.mul (-10) (.k 512)) (.v 15)
private noncomputable def fr134:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr135:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def fr136:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr137:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def fr138:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def fr139:FQ.R:=.le (.mul 2 (.k 512)) (.v 13)
private noncomputable def fr140:FQ.R:=.le (.v 17) (.mul 2 (.k 512))
private noncomputable def fr141:FQ.R:=.le (.v 16) (.mul 2 (.k 512))
private noncomputable def fr142:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def fr143:FQ.R:=.le (.mul 6 (.k 512)) (.v 15)
private noncomputable def fr144:FQ.R:=.le (.v 17) (.mul 3 (.k 512))
private noncomputable def fr145:FQ.R:=.le (.v 16) (.mul 3 (.k 512))
private noncomputable def fr146:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def fr147:FQ.R:=.le (.mul 3 (.k 512)) (.v 14)
private noncomputable def fr148:FQ.R:=.le (.mul 30 (.k 512)) (.v 15)
private noncomputable def fr149:FQ.R:=.le (.mul 4 (.k 512)) (.v 13)
private noncomputable def fr150:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr151:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr152:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 5 (.v 17))) (.v 15)
private noncomputable def fr153:FQ.R:=.le (.mul 2 (.k 512)) (.v 11)
private noncomputable def fr154:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def fr155:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 512))) (.v 14)
private noncomputable def fr156:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 5 (.v 16))) (.v 15)
private noncomputable def fr157:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def fr158:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 512))) (.v 14)
private noncomputable def fr159:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 512))
private noncomputable def fr160:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def fr161:FQ.R:=.le (.mul 2 (.k 512)) (.v 0)
private noncomputable def fr162:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr163:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr164:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr165:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr166:FQ.R:=.eq (.v 11) (.mul 3 (.k 512))
private noncomputable def fr167:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr168:FQ.R:=.le (.mul 4 (.k 512)) (.v 8)
private noncomputable def fr169:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 512))
private noncomputable def fr170:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr171:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr172:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr173:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def fr174:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 512))
private noncomputable def fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 512))
private noncomputable def fr176:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr177:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr178:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr179:FQ.R:=.le (.mul 0 (.k 512)) (.v 15)
private noncomputable def fr180:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 512))
private noncomputable def fr181:FQ.R:=.le (.mul (-13) (.k 512)) (.v 15)
private noncomputable def fr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 512))
private noncomputable def fr183:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 512))
private noncomputable def fr184:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr185:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def fr186:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 178))
private noncomputable def fr187:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr188:FQ.R:=.le (.mul 2 (.add (.k 178) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr189:FQ.R:=.le (.v 4) (.k 358)
private noncomputable def fr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 512))
private noncomputable def fr191:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def fr192:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def fr193:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 512))
private noncomputable def fr194:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 1))
private noncomputable def fr195:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr196:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr197:FQ.R:=.le (.k 512) (.v 4)
private noncomputable def fr198:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 179))
private noncomputable def fr199:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr200:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr201:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr202:FQ.R:=.le (.mul 2 (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr203:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr204:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 512))
private noncomputable def fr205:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr206:FQ.R:=.le (.mul (-12) (.k 512)) (.v 15)
private noncomputable def fr207:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr208:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr209:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr210:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr211:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr212:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr213:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr214:FQ.R:=.le (.mul (-9) (.k 512)) (.v 15)
private noncomputable def fr215:FQ.R:=.le (.mul 7 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr216:FQ.R:=.le (.mul 8 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr217:FQ.R:=.eq (.v 11) (.mul 2 (.k 512))
private noncomputable def fr218:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def fr219:FQ.R:=.le (.mul 4 (.k 512)) (.v 11)
private noncomputable def fr220:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr221:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 336678728 (.sub (.v 0) (.v 1))) (.mul 3000 (.v 1))) (.mul (-539874901) (.v 2))) (.mul 96724126 (.v 3))) (.mul 340065584 (.sub (.v 4) (.v 5)))) (.mul (-141366857) (.v 6))) (.mul (-29303976) (.sub (.v 7) (.v 5)))) (.mul 60122042 (.v 8))) (.mul 10865626 (.v 9))) (.mul 16229704 (.v 10))) (.mul 100 (.v 11))) (.mul 21381814 (.v 12))) (.mul 11623815 (.v 13))) (.mul 3662997 (.v 14))) (.k 0)
private noncomputable def fr222:FQ.R:=.le (.v 3) (.k (-1))
private noncomputable def fr223:FQ.R:=.le (.add (.k (-1)) (.k 1)) (.v 3)
private noncomputable def fr224:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr225:FQ.R:=.le (.k 1024) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr226:FQ.R:=.le (.k (-1024)) (.v 12)
private noncomputable def fr227:FQ.R:=.le (.k 1024) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr228:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def fr229:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 514))
private noncomputable def fr230:FQ.R:=.le (.mul 4 (.add (.k 514) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr231:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-1024))
private noncomputable def fr232:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 127))
private noncomputable def fr233:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1024 (.k (-2)))
private noncomputable def fr234:FQ.R:=.le (.mul 1024 (.add (.k (-2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr235:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr236:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-1024))
private noncomputable def fr237:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 2))
private noncomputable def fr238:FQ.R:=.le (.k (-1024)) (.v 13)
private noncomputable def fr239:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def fr240:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def fr241:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 1024))) (.v 15)
private noncomputable def fr242:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def fr243:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 336678728 (.sub (.v 0) (.v 1))) (.mul 3000 (.v 1))) (.mul (-539874901) (.v 2))) (.mul 96724126 (.v 3))) (.mul 340065584 (.sub (.v 4) (.v 5)))) (.mul (-141366857) (.v 6))) (.mul (-29303976) (.sub (.v 7) (.v 5)))) (.mul 60122042 (.v 8))) (.mul 5000 (.v 6))) (.mul 10865626 (.v 9))) (.mul 16229704 (.v 10))) (.mul (-230282616) (.v 11))) (.mul 100 (.v 12))) (.mul 21381814 (.v 13))) (.mul 11623815 (.v 14))) (.mul 3662997 (.v 15))) (.k 0)
private noncomputable def fr244:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr245:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def fr246:FQ.R:=.le (.mul (-15) (.k 1024)) (.v 15)
private noncomputable def fr247:FQ.R:=.le (.k (-1024)) (.v 14)
private noncomputable def fr248:FQ.R:=.le (.mul (-10) (.k 1024)) (.v 15)
private noncomputable def fr249:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def fr250:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def fr251:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 15)
private noncomputable def fr252:FQ.R:=.le (.mul 2 (.k 1024)) (.v 13)
private noncomputable def fr253:FQ.R:=.le (.v 17) (.mul 2 (.k 1024))
private noncomputable def fr254:FQ.R:=.le (.v 16) (.mul 2 (.k 1024))
private noncomputable def fr255:FQ.R:=.le (.k 1024) (.v 14)
private noncomputable def fr256:FQ.R:=.le (.mul 6 (.k 1024)) (.v 15)
private noncomputable def fr257:FQ.R:=.le (.v 17) (.mul 3 (.k 1024))
private noncomputable def fr258:FQ.R:=.le (.v 16) (.mul 3 (.k 1024))
private noncomputable def fr259:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def fr260:FQ.R:=.le (.mul 3 (.k 1024)) (.v 14)
private noncomputable def fr261:FQ.R:=.le (.mul 30 (.k 1024)) (.v 15)
private noncomputable def fr262:FQ.R:=.le (.mul 4 (.k 1024)) (.v 13)
private noncomputable def fr263:FQ.R:=.le (.v 10) (.k 7)
private noncomputable def fr264:FQ.R:=.le (.add (.k 7) (.k 1)) (.v 1)
private noncomputable def fr265:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 1))
private noncomputable def fr266:FQ.R:=.le (.mul 4 (.add (.k 1) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr267:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 5 (.v 17))) (.v 15)
private noncomputable def fr268:FQ.R:=.le (.mul 2 (.k 1024)) (.v 11)
private noncomputable def fr269:FQ.R:=.le (.sub (.v 17) (.k 1024)) (.v 13)
private noncomputable def fr270:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 1024))) (.v 14)
private noncomputable def fr271:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 5 (.v 16))) (.v 15)
private noncomputable def fr272:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 13)
private noncomputable def fr273:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 1024))) (.v 14)
private noncomputable def fr274:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 1024))
private noncomputable def fr275:FQ.R:=.eq (.v 0) (.k 1024)
private noncomputable def fr276:FQ.R:=.le (.mul 2 (.k 1024)) (.v 0)
private noncomputable def fr277:FQ.R:=.eq (.v 11) (.mul 3 (.k 1024))
private noncomputable def fr278:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fr279:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr280:FQ.R:=.le (.add (.k 7) (.k 1)) (.v 10)
private noncomputable def fr281:FQ.R:=.le (.mul 4 (.k 1024)) (.v 8)
private noncomputable def fr282:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 1024))
private noncomputable def fr283:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def fr284:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 1024))
private noncomputable def fr285:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 1024))
private noncomputable def fr286:FQ.R:=.le (.mul 0 (.k 1024)) (.v 15)
private noncomputable def fr287:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 1024))
private noncomputable def fr288:FQ.R:=.le (.mul (-13) (.k 1024)) (.v 15)
private noncomputable def fr289:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 1024))
private noncomputable def fr290:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 1024))
private noncomputable def fr291:FQ.R:=.le (.v 4) (.k 716)
private noncomputable def fr292:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 1024))
private noncomputable def fr293:FQ.R:=.le (.add (.k 716) (.k 1)) (.v 4)
private noncomputable def fr294:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def fr295:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 1024))
private noncomputable def fr296:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 15)
private noncomputable def fr297:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr298:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 15)
private noncomputable def fr299:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr300:FQ.R:=.le (.mul 8 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr301:FQ.R:=.eq (.v 11) (.mul 2 (.k 1024))
private noncomputable def fr302:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)
private noncomputable def fr303:FQ.R:=.le (.mul 4 (.k 1024)) (.v 11)
private noncomputable def fr304:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1507417512 (.sub (.v 0) (.v 1))) (.mul 1251296145 (.v 1))) (.mul (-1715467362) (.v 2))) (.mul 342288099 (.v 3))) (.mul 1065687217 (.sub (.v 4) (.v 5)))) (.mul (-718932668) (.v 6))) (.mul (-45326947) (.sub (.v 7) (.v 5)))) (.mul 338442508 (.v 8))) (.mul 28534339 (.v 9))) (.mul 42612462 (.v 10))) (.mul 4394152 (.v 11))) (.mul 57799392 (.v 12))) (.mul 18802362 (.v 13))) (.k 0)
private noncomputable def fr305:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr306:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr307:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 512))
private noncomputable def fr308:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr309:FQ.R:=.le (.mul 4 (.add (.k 512) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr310:FQ.R:=.le (.v 1) (.k 2049)
private noncomputable def fr311:FQ.R:=.le (.add (.k 2049) (.k 1)) (.v 10)
private noncomputable def fr312:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr313:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr314:FQ.R:=.le (.mul 4 (.add (.k 512) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr315:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr316:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr317:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr318:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr319:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr320:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr321:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr322:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def fr323:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr324:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr325:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.v 14) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr326:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr327:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr328:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr329:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr330:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr331:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr332:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr333:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr334:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr335:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr336:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr337:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr338:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr339:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr340:FQ.R:=.le (.add (.v 15) (.mul 2 (.v 11))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr341:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr342:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 1024))) (.v 14)
private noncomputable def fr343:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1507417512 (.sub (.v 0) (.v 1))) (.mul 1251296145 (.v 1))) (.mul (-1715467362) (.v 2))) (.mul 342288099 (.v 3))) (.mul 1065687217 (.sub (.v 4) (.v 5)))) (.mul (-718932668) (.v 6))) (.mul (-45326947) (.sub (.v 7) (.v 5)))) (.mul 338442508 (.v 8))) (.mul 300850424 (.v 6))) (.mul 28534339 (.v 9))) (.mul 42612462 (.v 10))) (.mul (-795262416) (.v 11))) (.mul 4394152 (.v 12))) (.mul 57799392 (.v 13))) (.mul 18802362 (.v 14))) (.k 0)
private noncomputable def fr344:FQ.R:=.le (.mul (-15) (.k 1024)) (.v 14)
private noncomputable def fr345:FQ.R:=.le (.mul (-10) (.k 1024)) (.v 14)
private noncomputable def fr346:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr347:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr348:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr349:FQ.R:=.le (.v 15) (.k 1024)
private noncomputable def fr350:FQ.R:=.le (.v 15) (.mul 2 (.k 1024))
private noncomputable def fr351:FQ.R:=.le (.mul 6 (.k 1024)) (.v 14)
private noncomputable def fr352:FQ.R:=.le (.v 15) (.mul 3 (.k 1024))
private noncomputable def fr353:FQ.R:=.le (.mul 30 (.k 1024)) (.v 14)
private noncomputable def fr354:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 5 (.v 16))) (.v 14)
private noncomputable def fr355:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 5 (.v 15))) (.v 14)
private noncomputable def fr356:FQ.R:=.le (.sub (.v 15) (.k 1024)) (.v 13)
private noncomputable def fr357:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 11)) (.k 1024))
private noncomputable def fr358:FQ.R:=.le (.mul 4 (.v 11)) (.v 15)
private noncomputable def fr359:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 15)) (.v 4))
private noncomputable def fr360:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr361:FQ.R:=.le (.mul 0 (.k 1024)) (.v 14)
private noncomputable def fr362:FQ.R:=.le (.mul (-13) (.k 1024)) (.v 14)
private noncomputable def fr363:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 460))
private noncomputable def fr364:FQ.R:=.le (.mul 2 (.add (.k 460) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr365:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 14)
private noncomputable def fr366:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr367:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 14)
private noncomputable def fr368:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr369:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr370:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr371:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr372:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr373:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 14)
private noncomputable def fr374:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 14)
private noncomputable def fr375:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def fr376:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def fr377:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def fr378:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1630545684 (.sub (.v 0) (.v 1))) (.mul 1210231624 (.v 1))) (.mul (-1676618815) (.v 2))) (.mul 492780433 (.v 3))) (.mul 883226749 (.sub (.v 4) (.v 5)))) (.mul (-1375991182) (.v 6))) (.mul 405588424 (.v 7))) (.mul 27953100 (.v 8))) (.mul 82737355 (.v 9))) (.mul 202265692 (.v 10))) (.mul 54364509 (.v 11))) (.mul 31596451 (.v 12))) (.mul 33710932 (.v 13))) (.k 0)
private noncomputable def fr379:FQ.R:=.le (.k 128) (.v 10)
private noncomputable def fr380:FQ.R:=.le (.mul (-6) (.k 128)) (.v 13)
private noncomputable def fr381:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 128)
private noncomputable def fr382:FQ.R:=.le (.k (-128)) (.v 11)
private noncomputable def fr383:FQ.R:=.le (.mul (-2) (.k 128)) (.v 12)
private noncomputable def fr384:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fr385:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr386:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def fr387:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 15)))
private noncomputable def fr388:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fr389:FQ.R:=.le (.add (.sub (.v 1) (.mul 2 (.v 2))) (.k 1)) (.v 0)
private noncomputable def fr390:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul 2 (.v 2)))
private noncomputable def fr391:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 128)
private noncomputable def fr392:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 14))) (.mul 2 (.v 15))
private noncomputable def fr393:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr394:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def fr395:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr396:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 15)))))
private noncomputable def fr397:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr398:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 15))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr399:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 15))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr400:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr401:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 14))))) (.mul 2 (.v 8))
private noncomputable def fr402:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def fr403:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 14)))))
private noncomputable def fr404:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr405:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 14))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr406:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 14))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr407:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.v 14) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 15)))))
private noncomputable def fr408:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr409:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 128)
private noncomputable def fr410:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 14))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr411:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 14)))))
private noncomputable def fr412:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 14))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def fr413:FQ.R:=.le (.v 15) (.add (.v 4) (.v 0))
private noncomputable def fr414:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def fr415:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr416:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr417:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def fr418:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def fr419:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-128))
private noncomputable def fr420:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 15))
private noncomputable def fr421:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k (-128))
private noncomputable def fr422:FQ.R:=.le (.k (-128)) (.v 12)
private noncomputable def fr423:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def fr424:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr425:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fr426:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def fr427:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr428:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr429:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 14)))
private noncomputable def fr430:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 14))) (.k 1)) (.v 3)
private noncomputable def fr431:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul 2 (.v 5)))
private noncomputable def fr432:FQ.R:=.le (.v 9) (.k 10)
private noncomputable def fr433:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 9)
private noncomputable def fr434:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def fr435:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def fr436:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def fr437:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 128))
private noncomputable def fr438:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def fr439:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fr440:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def fr441:FQ.R:=.le (.sub (.v 10) (.k 128)) (.v 7)
private noncomputable def fr442:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1630545684 (.sub (.v 0) (.v 1))) (.mul 1210231624 (.v 1))) (.mul (-1676618815) (.v 2))) (.mul 492780433 (.v 3))) (.mul 883226749 (.sub (.v 4) (.v 5)))) (.mul (-1375991182) (.v 6))) (.mul 405588424 (.v 7))) (.mul 1075365550 (.v 6))) (.mul 27953100 (.v 8))) (.mul 82737355 (.v 9))) (.mul (-817905366) (.v 10))) (.mul 202265692 (.v 11))) (.mul 54364509 (.v 12))) (.mul 31596451 (.v 13))) (.mul 33710932 (.v 14))) (.k 0)
private noncomputable def fr443:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def fr444:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def fr445:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 16))
private noncomputable def fr446:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def fr447:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 15))
private noncomputable def fr448:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr449:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def fr450:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 128)
private noncomputable def fr451:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 128))
private noncomputable def fr452:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fr453:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fr454:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def fr455:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr456:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr457:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def fr458:FQ.R:=.le (.k (-128)) (.v 13)
private noncomputable def fr459:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fr460:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def fr461:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fr462:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def fr463:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr464:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fr465:FQ.R:=.le (.mul 0 (.k 128)) (.v 14)
private noncomputable def fr466:FQ.R:=.le (.mul 2 (.k 128)) (.v 12)
private noncomputable def fr467:FQ.R:=.le (.v 17) (.mul 2 (.k 128))
private noncomputable def fr468:FQ.R:=.le (.v 16) (.mul 2 (.k 128))
private noncomputable def fr469:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def fr470:FQ.R:=.le (.mul 7 (.k 128)) (.v 14)
private noncomputable def fr471:FQ.R:=.le (.v 17) (.mul 3 (.k 128))
private noncomputable def fr472:FQ.R:=.le (.v 16) (.mul 3 (.k 128))
private noncomputable def fr473:FQ.R:=.eq (.v 10) (.k 128)
private noncomputable def fr474:FQ.R:=.le (.mul 15 (.k 128)) (.v 14)
private noncomputable def fr475:FQ.R:=.le (.mul 3 (.k 128)) (.v 13)
private noncomputable def fr476:FQ.R:=.le (.mul 4 (.k 128)) (.v 12)
private noncomputable def fr477:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr478:FQ.R:=.le (.mul 2 (.k 128)) (.v 10)
private noncomputable def fr479:FQ.R:=.le (.mul 3 (.v 16)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr480:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 12)
private noncomputable def fr481:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 128))) (.v 13)
private noncomputable def fr482:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr483:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 12)
private noncomputable def fr484:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 128))) (.v 13)
private noncomputable def fr485:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 128))
private noncomputable def fr486:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fr487:FQ.R:=.le (.mul 2 (.k 128)) (.v 0)
private noncomputable def fr488:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def fr489:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def fr490:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def fr491:FQ.R:=.eq (.v 10) (.mul 3 (.k 128))
private noncomputable def fr492:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 7))
private noncomputable def fr493:FQ.R:=.le (.mul 4 (.k 128)) (.v 7)
private noncomputable def fr494:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 128))
private noncomputable def fr495:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def fr496:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fr497:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 128))
private noncomputable def fr498:FQ.R:=.eq (.v 15) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def fr499:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 15)
private noncomputable def fr500:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 15)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr501:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 3 (.k 128))
private noncomputable def fr502:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 4 (.k 128))
private noncomputable def fr503:FQ.R:=.le (.mul 3 (.k 128)) (.v 14)
private noncomputable def fr504:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 5 (.k 128))
private noncomputable def fr505:FQ.R:=.eq (.v 16) (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.v 4))
private noncomputable def fr506:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 16)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr507:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fr508:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fr509:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 5 (.k 128))
private noncomputable def fr510:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr511:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 128))
private noncomputable def fr512:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr513:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr514:FQ.R:=.le (.v 15) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr515:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def fr516:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def fr517:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def fr518:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 128))
private noncomputable def fr519:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr520:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 8)
private noncomputable def fr521:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 8))
private noncomputable def fr522:FQ.R:=.le (.v 16) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr523:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr524:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr525:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr526:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr527:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr528:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr529:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def fr530:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr531:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr532:FQ.R:=.eq (.v 10) (.mul 2 (.k 128))
private noncomputable def fr533:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def fr534:FQ.R:=.le (.mul 4 (.k 128)) (.v 10)
private noncomputable def fr535:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1314582838 (.sub (.v 0) (.v 1))) (.mul 795421664 (.v 1))) (.mul (-1286980293) (.v 2))) (.mul 380685263 (.v 3))) (.mul 673396329 (.sub (.v 4) (.v 5)))) (.mul (-1054065592) (.v 6))) (.mul 2832986 (.sub (.v 7) (.v 5)))) (.mul 335320407 (.v 8))) (.mul 22096229 (.v 9))) (.mul 63208986 (.v 10))) (.mul 165340445 (.v 11))) (.mul 39842895 (.v 12))) (.mul 18277291 (.v 13))) (.mul 27556724 (.v 14))) (.k 0)
private noncomputable def fr536:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr537:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fr538:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr539:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr540:FQ.R:=.le (.k (-64)) (.v 12)
private noncomputable def fr541:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fr542:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr543:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr544:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr545:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr546:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-64))
private noncomputable def fr547:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def fr548:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-64))
private noncomputable def fr549:FQ.R:=.le (.k (-64)) (.v 13)
private noncomputable def fr550:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr551:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def fr552:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def fr553:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def fr554:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr555:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr556:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr557:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr558:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fr559:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1314582838 (.sub (.v 0) (.v 1))) (.mul 795421664 (.v 1))) (.mul (-1286980293) (.v 2))) (.mul 380685263 (.v 3))) (.mul 673396329 (.sub (.v 4) (.v 5)))) (.mul (-1054065592) (.v 6))) (.mul 2832986 (.sub (.v 7) (.v 5)))) (.mul 335320407 (.v 8))) (.mul 768694958 (.v 6))) (.mul 22096229 (.v 9))) (.mul 63208986 (.v 10))) (.mul (-627548314) (.v 11))) (.mul 165340445 (.v 12))) (.mul 39842895 (.v 13))) (.mul 18277291 (.v 14))) (.mul 27556724 (.v 15))) (.k 0)
private noncomputable def fr560:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr561:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fr562:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr563:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr564:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr565:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr566:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr567:FQ.R:=.le (.k (-64)) (.v 14)
private noncomputable def fr568:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fr569:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr570:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr571:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def fr572:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr573:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr574:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr575:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr576:FQ.R:=.le (.mul 7 (.k 64)) (.v 15)
private noncomputable def fr577:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def fr578:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def fr579:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fr580:FQ.R:=.le (.mul 15 (.k 64)) (.v 15)
private noncomputable def fr581:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def fr582:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def fr583:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr584:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr585:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def fr586:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr587:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr588:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def fr589:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr590:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr591:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr592:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr593:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def fr594:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr595:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr596:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr597:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr598:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr599:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr600:FQ.R:=.le (.mul 3 (.k 64)) (.v 15)
private noncomputable def fr601:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr602:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr603:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr604:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr605:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr606:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr607:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr608:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr609:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr610:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr611:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def fr612:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def fr613:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr614:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr615:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr616:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr617:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 466400316 (.sub (.v 0) (.v 1))) (.mul 20939660 (.v 1))) (.mul (-568547085) (.v 2))) (.mul 192647041 (.v 3))) (.mul 260892369 (.sub (.v 4) (.v 5)))) (.mul (-437385501) (.v 6))) (.mul (-273752075) (.sub (.v 7) (.v 5)))) (.mul 2399376 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 93980740 (.v 11))) (.mul 10209092 (.v 12))) (.mul 10122906 (.v 10))) (.k 0)
private noncomputable def fr618:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr619:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr620:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr621:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr622:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr623:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr624:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr625:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr626:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr627:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr628:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr629:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr630:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr631:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr632:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr633:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr634:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def fr635:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 12))
private noncomputable def fr636:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def fr637:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def fr638:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def fr639:FQ.R:=.le (.k 64) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr640:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-64))
private noncomputable def fr641:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def fr642:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 466400316 (.sub (.v 0) (.v 1))) (.mul 20939660 (.v 1))) (.mul (-568547085) (.v 2))) (.mul 192647041 (.v 3))) (.mul 260892369 (.sub (.v 4) (.v 5)))) (.mul (-437385501) (.v 6))) (.mul (-273752075) (.sub (.v 7) (.v 5)))) (.mul 2399376 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 93980740 (.v 11))) (.mul 923095711 (.v 6))) (.mul 10209092 (.v 12))) (.mul 10122906 (.v 10))) (.mul 6000 (.v 13))) (.k 0)
private noncomputable def fr643:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 4))
private noncomputable def fr644:FQ.R:=.le (.add (.v 1) (.mul 3 (.v 3))) (.v 5)
private noncomputable def fr645:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def fr646:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr647:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul 2 (.k 21))
private noncomputable def fr648:FQ.R:=.le (.sub (.v 6) (.mul 2 (.v 3))) (.mul 4 (.k 0))
private noncomputable def fr649:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr650:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr651:FQ.R:=.le (.k 64) (.v 8)
private noncomputable def fr652:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 2))
private noncomputable def fr653:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 21))
private noncomputable def fr654:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr655:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr656:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr657:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 21))
private noncomputable def fr658:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr659:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr660:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr661:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr662:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 21))
private noncomputable def fr663:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fr664:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def fr665:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 21))
private noncomputable def fr666:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr667:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def fr668:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr669:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def fr670:FQ.R:=.le (.v 6) (.k 85)
private noncomputable def fr671:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 5)
private noncomputable def fr672:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr673:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr674:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr675:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr676:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr677:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr678:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr679:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr680:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr681:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 0)
private noncomputable def fr682:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 64 (.k 2))
private noncomputable def fr683:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def fr684:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def fr685:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr686:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr687:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr688:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 12)
private noncomputable def fr689:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 1))
private noncomputable def fr690:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr691:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def fr692:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 10)) (.v 7)) (.v 3))
private noncomputable def fr693:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 5))
private noncomputable def fr694:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 3)
private noncomputable def fr695:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr696:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def fr697:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 7)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr698:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 21))
private noncomputable def fr699:FQ.R:=.le (.v 8) (.k 99)
private noncomputable def fr700:FQ.R:=.le (.v 9) (.k 15)
private noncomputable def fr701:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr702:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr703:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr704:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def fr705:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fr706:FQ.R:=.le (.v 10) (.k 99)
private noncomputable def fr707:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 25))
private noncomputable def fr708:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr709:FQ.R:=.le (.add (.v 0) (.mul 3 (.v 1))) (.v 2)
private noncomputable def fr710:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr711:FQ.R:=.le (.sub (.v 3) (.mul 2 (.v 1))) (.mul 4 (.k 0))
private noncomputable def fr712:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr713:FQ.R:=.le (.v 1) (.k 3)
private noncomputable def fr714:FQ.R:=.le (.v 10) (.k 3)
private noncomputable def fr715:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr716:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fr717:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 2)
private noncomputable def fr718:FQ.R:=.le (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 64 (.k 2))
private noncomputable def fr719:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr720:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr721:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr722:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fr723:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr724:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def fr725:FQ.R:=.le (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5))
private noncomputable def fr726:FQ.R:=.eq (.v 5) (.mul 2 (.k 64))
private noncomputable def fr727:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def fr728:FQ.R:=.le (.mul 4 (.k 64)) (.v 5)
private noncomputable def fr729:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr730:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 2))
private noncomputable def fr731:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr732:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr733:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def fr734:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def fr735:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr736:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fr737:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr738:FQ.R:=.le (.v 4) (.k 52)
private noncomputable def fr739:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def fr740:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 26))
private noncomputable def fr741:FQ.R:=.le (.mul 2 (.add (.k 26) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr742:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr743:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr744:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr745:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr746:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr747:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 1))
private noncomputable def fr748:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr749:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fr750:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr751:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr752:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr753:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr754:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr755:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr756:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr757:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr758:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 22))
private noncomputable def fr759:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr760:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 0))) (.v 6)) (.v 4)) (.v 7)
private noncomputable def fr761:FQ.R:=.le (.v 6) (.k 4)
private noncomputable def fr762:FQ.R:=.le (.v 7) (.k 23)
private noncomputable def fr763:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 5)) (.v 9)
private noncomputable def fr764:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 5))
private noncomputable def fr765:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 10)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr766:FQ.R:=.le (.v 8) (.k 96)
private noncomputable def fr767:FQ.R:=.le (.v 9) (.k 13)
private noncomputable def fr768:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 7)
private noncomputable def fr769:FQ.R:=.le (.add (.k 96) (.k 1)) (.v 8)
private noncomputable def fr770:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 24))
private noncomputable def fr771:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr772:FQ.R:=.le (.v 7) (.k 10)
private noncomputable def fr773:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr774:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr775:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 8)
private noncomputable def fr776:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr777:FQ.R:=.le (.v 12) (.k 13)
private noncomputable def fr778:FQ.R:=.le (.v 7) (.k 88)
private noncomputable def fr779:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr780:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 4)
private noncomputable def fr781:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr782:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 22))
private noncomputable def fr783:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 22))
private noncomputable def fr784:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 23))
private noncomputable def fr785:FQ.R:=.le (.v 9) (.k 23)
private noncomputable def fr786:FQ.R:=.le (.mul 4 (.add (.k 23) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr787:FQ.R:=.le (.v 1) (.k 95)
private noncomputable def fr788:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 4)
private noncomputable def fr789:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 9)) (.v 6)) (.v 2))
private noncomputable def fr790:FQ.R:=.eq (.v 9) (.k 64)
private noncomputable def fr791:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 0))) (.v 6)) (.v 4)) (.v 8)
private noncomputable def fr792:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 2)
private noncomputable def fr793:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 1)
private noncomputable def fr794:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 2))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr795:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 4 (.v 7))) (.mul 10 (.v 3))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr796:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul 2 (.k 22))
private noncomputable def fr797:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 3))) (.mul 4 (.k 24))
private noncomputable def fr798:FQ.R:=.le (.v 8) (.k 17)
private noncomputable def fr799:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 12)
private noncomputable def fr800:FQ.R:=.le (.add (.k 95) (.k 1)) (.v 10)
private noncomputable def fr801:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 11)
private noncomputable def fr802:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fr803:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 2)
private noncomputable def fr804:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def fr805:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 12)
private noncomputable def fr806:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 12)
private noncomputable def fr807:FQ.R:=.le (.add (.k 95) (.k 1)) (.v 0)
private noncomputable def fr808:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 23))
private noncomputable def fr809:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 12)
private noncomputable def fr810:FQ.R:=.le (.mul 4 (.add (.k 23) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr811:FQ.R:=.le (.mul 4 (.add (.k 22) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr812:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr813:FQ.R:=.le (.v 12) (.k 47)
private noncomputable def fr814:FQ.R:=.le (.v 8) (.k 6)
private noncomputable def fr815:FQ.R:=.le (.add (.k 6) (.k 1)) (.v 7)
private noncomputable def fr816:FQ.R:=.le (.v 8) (.k 83)
private noncomputable def fr817:FQ.R:=.le (.v 9) (.k 47)
private noncomputable def fr818:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr819:FQ.R:=.le (.v 12) (.k 45)
private noncomputable def fr820:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 10)
private noncomputable def fr821:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr822:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr823:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr824:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr825:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fr826:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr827:FQ.R:=.le (.v 3) (.k 54)
private noncomputable def fr828:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr829:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def fr830:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 24))
private noncomputable def fr831:FQ.R:=.le (.mul 2 (.add (.k 24) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr832:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 6))
private noncomputable def fr833:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr834:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr835:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr836:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr837:FQ.R:=.le (.v 2) (.k 50)
private noncomputable def fr838:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def fr839:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr840:FQ.R:=.le (.v 8) (.k 14)
private noncomputable def fr841:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 6)
private noncomputable def fr842:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr843:FQ.R:=.le (.v 2) (.k 54)
private noncomputable def fr844:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 2)
private noncomputable def fr845:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 7))
private noncomputable def fr846:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 25))
private noncomputable def fr847:FQ.R:=.le (.v 7) (.k 74)
private noncomputable def fr848:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 8)
private noncomputable def fr849:FQ.R:=.le (.add (.k 74) (.k 1)) (.v 12)
private noncomputable def fr850:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 8))
private noncomputable def fr851:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr852:FQ.R:=.le (.v 7) (.k 93)
private noncomputable def fr853:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 4)
private noncomputable def fr854:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr855:FQ.R:=.le (.v 5) (.k 18)
private noncomputable def fr856:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 5)) (.v 3)) (.v 6)
private noncomputable def fr857:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 5)
private noncomputable def fr858:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr859:FQ.R:=.le (.v 6) (.k 52)
private noncomputable def fr860:FQ.R:=.le (.v 6) (.k 54)
private noncomputable def fr861:FQ.R:=.le (.v 1) (.k 55)
private noncomputable def fr862:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 8)
private noncomputable def fr863:FQ.R:=.le (.add (.k 55) (.k 1)) (.v 3)
private noncomputable def fr864:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 12)
private noncomputable def fr865:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def fr866:FQ.R:=.eq (.v 13) (.mul 2 (.k 64))
private noncomputable def fr867:FQ.R:=.eq (.v 13) (.mul 3 (.k 64))
private noncomputable def fr868:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def fr869:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1911556461 (.sub (.v 0) (.v 1))) (.mul 1807671952 (.v 1))) (.mul (-1698183330) (.v 2))) (.mul 461997758 (.v 3))) (.mul 940991410 (.sub (.v 4) (.v 5)))) (.mul 1402973168 (.v 6))) (.mul (-414035670) (.sub (.v 7) (.v 5)))) (.mul 156487125 (.v 8))) (.mul 25524905 (.v 9))) (.mul 37608918 (.v 10))) (.mul 100 (.v 11))) (.mul 29357377 (.v 12))) (.mul 25780519 (.v 13))) (.mul 42634210 (.v 14))) (.k 0)
private noncomputable def fr870:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def fr871:FQ.R:=.le (.mul 0 (.k 32)) (.v 14)
private noncomputable def fr872:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr873:FQ.R:=.le (.k (-32)) (.v 12)
private noncomputable def fr874:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def fr875:FQ.R:=.le (.mul (-3) (.k 32)) (.v 14)
private noncomputable def fr876:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 32)
private noncomputable def fr877:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr878:FQ.R:=.le (.add (.v 3) (.mul 2 (.v 5))) (.mul 2 (.v 6))
private noncomputable def fr879:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def fr880:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr881:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-32))
private noncomputable def fr882:FQ.R:=.le (.k (-32)) (.v 13)
private noncomputable def fr883:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def fr884:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr885:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def fr886:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr887:FQ.R:=.le (.sub (.v 11) (.k 32)) (.v 8)
private noncomputable def fr888:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1911556461 (.sub (.v 0) (.v 1))) (.mul 1807671952 (.v 1))) (.mul (-1698183330) (.v 2))) (.mul 461997758 (.v 3))) (.mul 940991410 (.sub (.v 4) (.v 5)))) (.mul 1402973168 (.v 6))) (.mul (-414035670) (.sub (.v 7) (.v 5)))) (.mul 156487125 (.v 8))) (.mul 5000 (.v 6))) (.mul 25524905 (.v 9))) (.mul 37608918 (.v 10))) (.mul (-450570322) (.v 11))) (.mul 100 (.v 12))) (.mul 29357377 (.v 13))) (.mul 25780519 (.v 14))) (.mul 42634210 (.v 15))) (.k 0)
private noncomputable def fr889:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def fr890:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr891:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def fr892:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr893:FQ.R:=.le (.k (-32)) (.v 14)
private noncomputable def fr894:FQ.R:=.le (.mul (-4) (.k 32)) (.v 15)
private noncomputable def fr895:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def fr896:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def fr897:FQ.R:=.le (.mul 1 (.k 32)) (.v 15)
private noncomputable def fr898:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def fr899:FQ.R:=.le (.v 17) (.mul 2 (.k 32))
private noncomputable def fr900:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def fr901:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def fr902:FQ.R:=.le (.mul 6 (.k 32)) (.v 15)
private noncomputable def fr903:FQ.R:=.le (.v 17) (.mul 3 (.k 32))
private noncomputable def fr904:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def fr905:FQ.R:=.eq (.v 11) (.k 32)
private noncomputable def fr906:FQ.R:=.le (.mul 3 (.k 32)) (.v 14)
private noncomputable def fr907:FQ.R:=.le (.mul 4 (.k 32)) (.v 13)
private noncomputable def fr908:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr909:FQ.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def fr910:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 13)
private noncomputable def fr911:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 32))) (.v 14)
private noncomputable def fr912:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr913:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def fr914:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 32))) (.v 14)
private noncomputable def fr915:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def fr916:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def fr917:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))
private noncomputable def fr918:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def fr919:FQ.R:=.le (.mul (-3) (.k 32)) (.v 15)
private noncomputable def fr920:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def fr921:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr922:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def fr923:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def fr924:FQ.R:=.le (.v 4) (.k 25)
private noncomputable def fr925:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 4)
private noncomputable def fr926:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr927:FQ.R:=.le (.v 3) (.k 19)
private noncomputable def fr928:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr929:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 3)
private noncomputable def fr930:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def fr931:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fr932:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr933:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr934:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fr935:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def fr936:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr937:FQ.R:=.le (.mul 0 (.k 32)) (.v 15)
private noncomputable def fr938:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr939:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr940:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def fr941:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fr942:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fr943:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def fr944:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr945:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 32))
private noncomputable def fr946:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr947:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 0)
private noncomputable def fr948:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr949:FQ.R:=.le (.k 32) (.v 3)
private noncomputable def fr950:FQ.R:=.le (.v 1) (.k 24)
private noncomputable def fr951:FQ.R:=.le (.add (.k 24) (.k 1)) (.v 4)
private noncomputable def fr952:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def fr953:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr954:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr955:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr956:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 26))
private noncomputable def fr957:FQ.R:=.le (.v 3) (.k 34)
private noncomputable def fr958:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 32))
private noncomputable def fr959:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 3)
private noncomputable def fr960:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 27))
private noncomputable def fr961:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr962:FQ.R:=.le (.v 1) (.k 110)
private noncomputable def fr963:FQ.R:=.le (.add (.k 110) (.k 1)) (.v 1)
private noncomputable def fr964:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 27))
private noncomputable def fr965:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr966:FQ.R:=.le (.mul 4 (.add (.k 26) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr967:FQ.R:=.le (.v 9) (.k 239)
private noncomputable def fr968:FQ.R:=.le (.add (.k 239) (.k 1)) (.v 9)
private noncomputable def fr969:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr970:FQ.R:=.eq (.v 11) (.mul 2 (.k 32))
private noncomputable def fr971:FQ.R:=.eq (.v 11) (.mul 3 (.k 32))
private noncomputable def fr972:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 32))
private noncomputable def fr973:FQ.R:=.le (.mul 17 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr974:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def fr975:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1897938076 (.sub (.v 0) (.v 1))) (.mul 1812213825 (.v 1))) (.mul (-1702480109) (.v 2))) (.mul 397649944 (.v 3))) (.mul 1008875006 (.sub (.v 4) (.v 5)))) (.mul (-1406508949) (.v 6))) (.mul (-459617478) (.sub (.v 7) (.v 5)))) (.mul 143788392 (.v 8))) (.mul 25589192 (.v 9))) (.mul 36738154 (.v 10))) (.mul 100 (.v 11))) (.mul 37028755 (.v 12))) (.mul 29727907 (.v 13))) (.k 0)
private noncomputable def fr976:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr977:FQ.R:=.le (.mul (-2) (.k 32)) (.v 12)
private noncomputable def fr978:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def fr979:FQ.R:=.le (.v 14) (.mul 2 (.v 4))
private noncomputable def fr980:FQ.R:=.le (.mul (-8) (.k 32)) (.v 13)
private noncomputable def fr981:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)
private noncomputable def fr982:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr983:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-32))
private noncomputable def fr984:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr985:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1897938076 (.sub (.v 0) (.v 1))) (.mul 1812213825 (.v 1))) (.mul (-1702480109) (.v 2))) (.mul 397649944 (.v 3))) (.mul 1008875006 (.sub (.v 4) (.v 5)))) (.mul (-1406508949) (.v 6))) (.mul (-459617478) (.sub (.v 7) (.v 5)))) (.mul 143788392 (.v 8))) (.mul 1272423880 (.v 6))) (.mul 25589192 (.v 9))) (.mul 36738154 (.v 10))) (.mul (-378631432) (.v 11))) (.mul 100 (.v 12))) (.mul 37028755 (.v 13))) (.mul 29727907 (.v 14))) (.k 0)
private noncomputable def fr986:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr987:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fr988:FQ.R:=.le (.mul (-12) (.k 32)) (.v 14)
private noncomputable def fr989:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 14)
private noncomputable def fr990:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr991:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def fr992:FQ.R:=.le (.mul 5 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr993:FQ.R:=.le (.mul (-5) (.k 32)) (.v 14)
private noncomputable def fr994:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def fr995:FQ.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def fr996:FQ.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def fr997:FQ.R:=.le (.k 32) (.v 13)
private noncomputable def fr998:FQ.R:=.le (.mul 9 (.k 32)) (.v 14)
private noncomputable def fr999:FQ.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def fr1000:FQ.R:=.le (.mul 3 (.k 32)) (.v 13)
private noncomputable def fr1001:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 16))) (.v 14)
private noncomputable def fr1002:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 32))) (.v 13)
private noncomputable def fr1003:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 15))) (.v 14)
private noncomputable def fr1004:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 32))) (.v 13)
private noncomputable def fr1005:FQ.R:=.le (.mul (-9) (.k 32)) (.v 14)
private noncomputable def fr1006:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 32))
private noncomputable def fr1007:FQ.R:=.le (.v 4) (.k 28)
private noncomputable def fr1008:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def fr1009:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 32))
private noncomputable def fr1010:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 14))
private noncomputable def fr1011:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 0)
private noncomputable def fr1012:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 12))
private noncomputable def fr1013:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr1014:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr1015:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr1016:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr1017:FQ.R:=.le (.mul (-8) (.k 32)) (.v 14)
private noncomputable def fr1018:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 30))
private noncomputable def fr1019:FQ.R:=.le (.mul 4 (.add (.k 30) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr1020:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 28))
private noncomputable def fr1021:FQ.R:=.le (.mul 4 (.add (.k 28) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr1022:FQ.R:=.le (.v 1) (.k 116)
private noncomputable def fr1023:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr1024:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def fr1025:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr1026:FQ.R:=.le (.v 2) (.k 22)
private noncomputable def fr1027:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 10)
private noncomputable def fr1028:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr1029:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr1030:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 8))
private noncomputable def fr1031:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr1032:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 6))
private noncomputable def fr1033:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 10))
private noncomputable def fr1034:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def fr1035:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 9)
private noncomputable def fr1036:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr1037:FQ.R:=.le (.v 2) (.k 21)
private noncomputable def fr1038:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 10))
private noncomputable def fr1039:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 32))
@[reducible] private noncomputable def frc1000:List FQ.C:=[⟨[fr24,fr25],[1,1]⟩,⟨[fr160,fr161],[1,1]⟩,⟨[fr486,fr487],[1,1]⟩,⟨[fr591,fr592],[1,1]⟩,⟨[fr807,fr25],[1,1]⟩]
private theorem frk1000:FQ.allOk 1 frc1000=true:=by decide +kernel
@[reducible] private noncomputable def frc2000:List FQ.C:=[⟨[fr92,fr93,fr25],[1,1,2]⟩,⟨[fr100,fr101,fr102],[1,1,2]⟩,⟨[fr106,fr107,fr108],[2,1,1]⟩,⟨[fr109,fr110,fr102],[1,1,2]⟩,⟨[fr264,fr265,fr102],[1,1,2]⟩,⟨[fr620,fr621,fr36],[1,1,1]⟩,⟨[fr5,fr712,fr713],[2,1,1]⟩,⟨[fr24,fr621,fr735],[1,1,1]⟩,⟨[fr5,fr786,fr787],[2,1,1]⟩,⟨[fr5,fr811,fr36],[2,1,1]⟩,⟨[fr5,fr961,fr962],[2,1,1]⟩,⟨[fr963,fr964,fr25],[1,1,2]⟩,⟨[fr1011,fr1012,fr1013],[1,1,1]⟩,⟨[fr106,fr1021,fr1022],[2,1,1]⟩,⟨[fr947,fr1038,fr1013],[1,1,1]⟩]
private theorem frk2000:FQ.allOk 2 frc2000=true:=by decide +kernel
@[reducible] private noncomputable def frc3000:List FQ.C:=[⟨[fr47,fr48],[1,1]⟩,⟨[fr389,fr390],[1,1]⟩,⟨[fr620,fr828,fr36,fr199],[2,1,1,3]⟩,⟨[fr5,fr828,fr36,fr83],[2,1,1,3]⟩]
private theorem frk3000:FQ.allOk 3 frc3000=true:=by decide +kernel
@[reducible] private noncomputable def frc4000:List FQ.C:=[⟨[fr709,fr5,fr710,fr711,fr199],[2,2,3,3,2]⟩,⟨[fr37,fr721,fr14,fr83,fr526],[2,1,2,1,3]⟩]
private theorem frk4000:FQ.allOk 4 frc4000=true:=by decide +kernel
@[reducible] private noncomputable def frc5000:List FQ.C:=[⟨[fr659,fr660,fr661,fr605,fr662,fr36],[-1,1,2,2,3,4]⟩,⟨[fr663,fr29,fr664,fr665,fr666,fr199],[2,2,1,2,2,4]⟩,⟨[fr659,fr722,fr681,fr723,fr662,fr526],[1,2,4,1,1,2]⟩,⟨[fr945,fr946,fr947,fr948,fr949,fr950],[1,-4,4,4,8,8]⟩]
private theorem frk5000:FQ.allOk 5 frc5000=true:=by decide +kernel
@[reducible] private noncomputable def frc6000:List FQ.C:=[⟨[fr73,fr74,fr19,fr75,fr76],[4,4,4,1,4]⟩,⟨[fr419,fr73,fr74,fr19,fr420],[1,4,4,4,4]⟩,⟨[fr524,fr195,fr5,fr525,fr526,fr527],[-3,1,1,1,2,1]⟩,⟨[fr546,fr73,fr74,fr19,fr547],[1,4,4,4,4]⟩,⟨[fr603,fr604,fr19,fr11,fr605,fr606,fr526],[1,3,3,3,4,6,5]⟩,⟨[fr671,fr171,fr19,fr20,fr672,fr669,fr649],[2,2,2,5,3,4,9]⟩,⟨[fr678,fr604,fr675,fr19,fr29,fr679,fr658],[1,2,1,3,3,4,6]⟩,⟨[fr680,fr681,fr29,fr679,fr682,fr665,fr199],[-2,2,2,4,1,4,4]⟩,⟨[fr678,fr604,fr19,fr151,fr679,fr677,fr526],[1,3,3,3,4,6,5]⟩,⟨[fr726,fr678,fr604,fr19,fr29,fr677,fr526],[-4,1,3,3,3,6,5]⟩,⟨[fr727,fr678,fr604,fr19,fr29,fr677,fr526],[-4,1,3,3,3,6,5]⟩,⟨[fr678,fr604,fr19,fr29,fr728,fr677,fr526],[1,3,3,3,4,6,5]⟩,⟨[fr779,fr780,fr604,fr19,fr781,fr782,fr526],[4,5,5,5,1,4,2]⟩,⟨[fr678,fr788,fr675,fr19,fr679,fr753,fr755],[1,3,3,3,4,2,8]⟩,⟨[fr603,fr675,fr19,fr1023,fr1024,fr1025,fr1026],[1,3,3,3,4,2,8]⟩,⟨[fr603,fr11,fr824,fr1024,fr36,fr1037,fr526],[2,6,3,8,3,12,7]⟩]
private theorem frk6000:FQ.allOk 6 frc6000=true:=by decide +kernel
@[reducible] private noncomputable def frc7000:List FQ.C:=[⟨[fr673,fr674,fr604,fr675,fr19,fr596,fr676,fr677],[3,2,4,2,6,2,3,3]⟩,⟨[fr673,fr604,fr19,fr724,fr596,fr725,fr677,fr526],[-1,2,3,2,2,1,3,1]⟩,⟨[fr524,fr673,fr195,fr604,fr596,fr677,fr526,fr527],[-5,-1,-1,1,2,3,3,1]⟩,⟨[fr751,fr675,fr19,fr596,fr752,fr753,fr754,fr755],[1,3,3,4,3,2,3,8]⟩,⟨[fr673,fr773,fr5,fr824,fr753,fr525,fr36,fr105],[3,6,8,1,9,3,4,6]⟩,⟨[fr524,fr673,fr195,fr773,fr5,fr753,fr525,fr527],[-1,2,5,4,5,6,3,1]⟩,⟨[fr876,fr524,fr877,fr604,fr878,fr29,fr710,fr89],[-4,-62,2,62,1,2,17,22]⟩]
private theorem frk7000:FQ.allOk 7 frc7000=true:=by decide +kernel
@[reducible] private noncomputable def frc8000:List FQ.C:=[⟨[fr16,fr17,fr18,fr19,fr20,fr11,fr21,fr22,fr23],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr169,fr170,fr171,fr18,fr172,fr19,fr20,fr86,fr173],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr174,fr170,fr171,fr18,fr172,fr19,fr20,fr86,fr173],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr16,fr17,fr18,fr19,fr20,fr11,fr225,fr22,fr23],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr409,fr16,fr17,fr18,fr19,fr20,fr11,fr22,fr23],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr494,fr495,fr2,fr18,fr177,fr19,fr20,fr30,fr496],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr497,fr495,fr2,fr18,fr177,fr19,fr20,fr30,fr496],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr595,fr170,fr171,fr18,fr172,fr19,fr20,fr86,fr596],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr597,fr170,fr171,fr18,fr172,fr19,fr20,fr86,fr596],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr643,fr604,fr644,fr19,fr645,fr646,fr647,fr648,fr649],[2,6,6,12,9,8,12,9,10]⟩,⟨[fr701,fr702,fr654,fr604,fr703,fr19,fr656,fr704],[6,4,2,4,2,6,3,6]⟩,⟨[fr701,fr717,fr5,fr646,fr718,fr719,fr36,fr649,fr46],[-2,6,8,4,3,4,4,8,2]⟩,⟨[fr915,fr170,fr171,fr18,fr172,fr19,fr20,fr86,fr916],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr917,fr170,fr171,fr18,fr172,fr19,fr20,fr86,fr916],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr1006,fr170,fr171,fr18,fr19,fr20,fr86,fr916,fr1007],[1,-6,2,6,2,14,6,12,10]⟩]
private theorem frk8000:FQ.allOk 8 frc8000=true:=by decide +kernel
@[reducible] private noncomputable def frc9000:List FQ.C:=[⟨[fr650,fr17,fr18,fr19,fr20,fr86,fr651,fr652,fr653,fr105],[-3,1,3,1,7,3,6,1,5,5]⟩,⟨[fr650,fr667,fr19,fr20,fr86,fr651,fr668,fr669,fr105,fr670],[-4,1,2,2,1,8,2,2,3,5]⟩,⟨[fr650,fr17,fr187,fr19,fr20,fr736,fr651,fr737,fr652,fr738],[-3,1,3,1,7,3,6,3,1,8]⟩,⟨[fr743,fr744,fr745,fr703,fr19,fr746,fr656,fr747,fr748,fr749],[4,4,1,3,3,2,2,1,4,1]⟩,⟨[fr930,fr184,fr17,fr18,fr19,fr20,fr12,fr931,fr932,fr105],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr930,fr184,fr17,fr187,fr19,fr20,fr12,fr931,fr933,fr934],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr930,fr184,fr17,fr187,fr19,fr20,fr944,fr931,fr941,fr89],[-1,-4,8,24,8,56,4,8,20,24]⟩,⟨[fr1009,fr184,fr17,fr18,fr19,fr20,fr944,fr931,fr1010,fr105],[1,-6,2,6,2,14,6,12,10,10]⟩]
private theorem frk9000:FQ.allOk 9 frc9000=true:=by decide +kernel
@[reducible] private noncomputable def frc11000:List FQ.C:=[⟨[fr183,fr184,fr17,fr18,fr19,fr20,fr12,fr185,fr186,fr105],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr183,fr184,fr17,fr187,fr19,fr20,fr12,fr185,fr188,fr189],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr193,fr194,fr195,fr196,fr197,fr198,fr199],[1,-6,-6,2,12,10,10]⟩,⟨[fr73,fr74,fr19,fr231,fr232],[4,4,4,1,4]⟩,⟨[fr275,fr276],[1,1]⟩,⟨[fr282,fr170,fr171,fr18,fr172,fr19,fr20,fr86,fr283],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr284,fr170,fr171,fr18,fr172,fr19,fr20,fr86,fr283],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr290,fr170,fr171,fr18,fr19,fr20,fr86,fr283,fr291],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr5,fr309,fr310],[2,1,1]⟩,⟨[fr654,fr604,fr19,fr30,fr655,fr656,fr657,fr658,fr649],[2,16,16,6,2,5,10,10,4]⟩,⟨[fr691,fr692,fr693,fr694,fr695,fr19,fr29,fr696,fr697,fr698,fr699,fr700],[140,180,55,19,21,21,30,60,3,49,12,3]⟩,⟨[fr743,fr744,fr760,fr604,fr703,fr19,fr746,fr656,fr761,fr762],[12,24,1,10,21,31,20,4,11,1]⟩,⟨[fr691,fr692,fr763,fr695,fr19,fr29,fr764,fr765,fr696,fr697,fr766,fr767],[1566,145,15,812,812,260,29,319,580,26,104,41]⟩,⟨[fr691,fr692,fr763,fr768,fr769,fr695,fr19,fr765,fr696,fr697,fr770,fr767],[19488,1624,177,203,330,9947,9947,4060,7308,330,1650,507]⟩,⟨[fr743,fr744,fr760,fr604,fr703,fr19,fr746,fr771,fr656,fr772],[5,54,5,182,28,210,1,11,20,5]⟩,⟨[fr773,fr604,fr703,fr19,fr746,fr774,fr656,fr704],[8,4,6,10,2,2,5,10]⟩,⟨[fr691,fr692,fr768,fr695,fr19,fr29,fr765,fr696,fr697,fr783,fr784,fr785],[174,-15,35,63,63,8,51,80,4,59,16,4]⟩,⟨[fr789,fr790,fr791,fr792,fr793,fr661,fr794,fr795,fr796,fr797,fr798],[1015,4466,165,812,8120,340,609,170,2233,680,335]⟩,⟨[fr37,fr768,fr802,fr803,fr29,fr697,fr783,fr770,fr14,fr804,fr785],[48,5,5,40,2,1,5,4,48,20,1]⟩,⟨[fr773,fr802,fr604,fr703,fr19,fr774,fr656,fr704],[8,2,6,4,10,2,5,10]⟩,⟨[fr691,fr692,fr763,fr815,fr695,fr19,fr29,fr765,fr696,fr697,fr816,fr817],[19488,1624,177,203,9947,9947,3300,4060,7308,330,1320,507]⟩,⟨[fr773,fr604,fr703,fr19,fr818,fr774,fr656,fr748],[8,4,6,10,2,2,5,10]⟩,⟨[fr833,fr824,fr646,fr834,fr835,fr836,fr36,fr837,fr526],[-10,5,12,10,2,10,5,18,11]⟩,⟨[fr701,fr702,fr841,fr842,fr655,fr656,fr36,fr843,fr649],[-2,12,2,10,4,9,10,18,22]⟩]
private theorem frk11000:FQ.allOk 11 frc11000=true:=by decide +kernel
@[reducible] private noncomputable def frc11001:List FQ.C:=[⟨[fr743,fr744,fr844,fr771,fr845,fr846,fr25,fr36,fr649,fr847],[-10,4,40,6,1,34,32,20,62,2]⟩,⟨[fr673,fr773,fr853,fr824,fr854,fr36,fr526,fr855],[8,24,18,5,2,5,11,8]⟩,⟨[fr833,fr702,fr856,fr630,fr857,fr835,fr858,fr25,fr859],[8,96,9,49,1,20,36,379,9]⟩,⟨[fr833,fr702,fr856,fr630,fr857,fr835,fr858,fr25,fr860],[8,96,9,49,1,20,36,379,9]⟩,⟨[fr673,fr773,fr630,fr857,fr854,fr858,fr25,fr861],[-2,12,8,2,4,9,20,18]⟩,⟨[fr1028,fr1029,fr604,fr1030,fr19,fr1031,fr1032,fr1033,fr649,fr1034],[25,50,42,15,42,10,1,5,20,2]⟩]
private theorem frk11001:FQ.allOk 11 frc11001=true:=by decide +kernel
@[reducible] private noncomputable def frc13000:List FQ.C:=[⟨[fr0,fr1,fr41,fr2,fr614,fr7,fr8,fr20,fr125,fr615,fr220,fr14,fr616,fr617],[1381142428,1749566000,3499060012,1846453460,78006,1127768880,122509104,7561518838,1977108629,28714506,1798048733,3499074412,28792512,12]⟩,⟨[fr0,fr41,fr2,fr618,fr7,fr8,fr20,fr29,fr11,fr30,fr94,fr222,fr617],[-171708581,869981652,445460656,2399376,93980740,10209092,2083277191,432600950,37904270,432596151,14921658,869982852,1]⟩,⟨[fr0,fr1,fr223,fr618,fr5,fr7,fr8,fr11,fr94,fr14,fr619,fr69,fr617],[547504150,568547085,932798232,4798752,41879320,187961480,20418184,1212902710,29843316,890921312,900490414,306223917,2]⟩,⟨[fr0,fr2,fr18,fr7,fr8,fr20,fr11,fr622,fr94,fr615,fr14,fr62,fr616,fr617],[115086535,153866788,291592668,93980740,10209092,338512735,37904270,145805834,14921658,2399376,291593868,291579667,2399376,1]⟩,⟨[fr0,fr41,fr623,fr2,fr3,fr7,fr8,fr20,fr11,fr94,fr615,fr14,fr616,fr617],[-176525133,437398502,437430503,8060954,437417502,93980740,10209092,775930237,37904270,14921658,2399376,437399702,2399376,1]⟩,⟨[fr0,fr41,fr2,fr6,fr7,fr8,fr20,fr29,fr11,fr30,fr222,fr624,fr616,fr617],[-176507333,869981652,445460656,14921658,93980740,10209092,2083277191,437399702,8060954,432596151,872382228,2399376,2399376,1]⟩,⟨[fr0,fr1,fr223,fr618,fr5,fr6,fr7,fr8,fr11,fr14,fr619,fr69,fr617],[547504150,568547085,932798232,4798752,41879320,29843316,187961480,20418184,1153216078,890921312,900490414,306223917,2]⟩,⟨[fr0,fr41,fr625,fr3,fr6,fr7,fr8,fr20,fr11,fr626,fr14,fr624,fr616,fr617],[-859767153,416445841,923226730,458325161,29843316,187961480,20418184,196001993,16121908,469674319,890921312,474473071,474473071,2]⟩,⟨[fr0,fr2,fr18,fr6,fr7,fr8,fr20,fr11,fr622,fr14,fr624,fr62,fr616,fr617],[114286743,154666580,288393500,14921658,93980740,10209092,338512735,8060954,146605626,290794076,2399376,290779875,2399376,1]⟩,⟨[fr0,fr41,fr623,fr2,fr3,fr6,fr7,fr8,fr20,fr11,fr14,fr624,fr616,fr617],[-178924509,434999126,437430503,8060954,439816878,14921658,93980740,10209092,778329613,8060954,437399702,2399376,2399376,1]⟩,⟨[fr0,fr41,fr2,fr627,fr628,fr6,fr7,fr8,fr20,fr11,fr14,fr629,fr616,fr617],[963987991,874771002,458325161,879607754,442203253,29843316,187961480,20418184,1570977476,16121908,432596151,446976003,4798752,2]⟩,⟨[fr0,fr41,fr630,fr3,fr6,fr7,fr8,fr11,fr615,fr631,fr14,fr46,fr616,fr617],[68683356,184129059,261330397,192209013,14921658,93980740,10209092,8060954,6429853,4030477,445460656,61047429,6429853,1]⟩,⟨[fr0,fr41,fr630,fr2,fr627,fr6,fr7,fr8,fr11,fr632,fr633,fr14,fr46,fr617],[3130708428,2106671060,2572197431,1178973490,512328509,179059896,1127768880,122509104,96731448,541121021,512328509,4166554382,3141954952,12]⟩,⟨[fr0,fr41,fr630,fr2,fr3,fr6,fr7,fr8,fr11,fr632,fr14,fr46,fr617],[270348598,526667765,771131485,38579118,512328509,44764974,281942220,30627276,24182862,7198128,1297802850,273160229,3]⟩,⟨[fr0,fr41,fr630,fr2,fr627,fr3,fr6,fr7,fr11,fr634,fr631,fr14,fr616,fr617],[4460335772,3821798516,4536836295,189914258,4305617533,1120554736,179059896,1127768880,96731448,61254552,565954115,5155613614,594746627,12]⟩,⟨[fr0,fr41,fr2,fr627,fr628,fr3,fr6,fr7,fr11,fr635,fr14,fr616,fr636,fr617],[7379549701,1910899258,94957129,9570608729,5149381815,560277368,89529948,563884440,48365724,30627276,2577806807,14396256,2857667965,6]⟩,⟨[fr0,fr41,fr637,fr2,fr627,fr6,fr7,fr8,fr20,fr11,fr14,fr629,fr616,fr617],[1043569476,1749542004,442203253,916650322,432605749,59686632,375922960,40836368,3141954952,32243816,865192302,451748753,9597504,4]⟩,⟨[fr0,fr41,fr630,fr2,fr627,fr6,fr7,fr8,fr20,fr11,fr635,fr14,fr616,fr617],[40385766223,35841522322,24997970796,9545368058,30745481998,1298184246,8176324380,3784498,24559398159,701302998,442203253,29209709014,208745712,87]⟩,⟨[fr638,fr2,fr18,fr3,fr6,fr7,fr20,fr11,fr30,fr639,fr615,fr14,fr616,fr617],[20418184,56958276,1711942548,956507740,29843316,187961480,2715696962,16121908,102154922,217361501,25216936,833963036,4798752,2]⟩,⟨[fr41,fr2,fr77,fr618,fr6,fr7,fr8,fr20,fr11,fr640,fr14,fr46,fr617],[865199500,310932744,285213332,4798752,29843316,187961480,20418184,971836306,16121908,260892369,579988568,9571502,2]⟩]
private theorem frk13000:FQ.allOk 13 frc13000=true:=by decide +kernel
@[reducible] private noncomputable def frc14000:List FQ.C:=[⟨[fr1,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr11,fr12,fr13,fr79,fr34,fr14,fr304],[470118635,45326947,203487086,313439464,42612462,4394152,57799392,18802362,816873184,338442508,28534339,342288099,346754549,256121367,1]⟩,⟨[fr41,fr114,fr226,fr77,fr5,fr7,fr12,fr13,fr339,fr79,fr50,fr236,fr14,fr99,fr304],[8627192016,8366301176,693592704,12244323240,6747041964,52729824,4061310096,342412068,225628344,1796057576,511349544,715149867,3073456404,2855322976,12]⟩,⟨[fr433,fr382,fr422,fr5,fr6,fr86,fr12,fr384,fr424,fr14,fr83,fr99,fr105,fr46,fr378],[82737355,54364509,31596451,717451191,202265692,405588424,27953100,33710932,883226749,420314060,1676618815,492780433,390446316,492764433,1]⟩,⟨[fr2,fr122,fr618,fr6,fr7,fr8,fr20,fr29,fr11,fr30,fr641,fr14,fr40,fr642],[192647041,698271871,4798752,29843316,187961480,20418184,331765865,166927629,16121908,273148549,12000,698274271,354857109,2]⟩,⟨[fr683,fr684,fr685,fr686,fr18,fr7,fr11,fr687,fr688,fr689,fr690,fr14,fr83,fr616,fr642],[4743301232,6473667816,2050999600,4610622376,3087142344,563884440,349934724,1803032163,61254552,155488260,5271533620,2672763936,324140166,14396256,6]⟩,⟨[fr683,fr684,fr685,fr638,fr686,fr705,fr7,fr11,fr688,fr690,fr14,fr706,fr83,fr616,fr642],[74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,19545916764,1792566501,134252970035,89537591856,4171012746,114277964085,482274576,201]⟩,⟨[fr683,fr684,fr685,fr638,fr686,fr705,fr7,fr11,fr688,fr707,fr690,fr14,fr83,fr616,fr642],[74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,11203891272,1792566501,4171012746,134252970035,89537591856,114277964085,482274576,201]⟩,⟨[fr683,fr684,fr685,fr638,fr686,fr705,fr18,fr7,fr20,fr11,fr708,fr690,fr14,fr616,fr642],[679592758,943765329,301979975,30627276,1704300467,822959331,1792566501,281942220,86925246,113712810,44764974,1789737881,1336381968,7198128,3]⟩,⟨[fr683,fr684,fr37,fr686,fr618,fr7,fr11,fr687,fr688,fr690,fr14,fr714,fr83,fr715,fr642],[4315766544,2157889272,1021952152,4955206792,4798752,187961480,220303748,601010721,20418184,1073511340,1912873464,51829420,1137094170,2055798352,2]⟩,⟨[fr683,fr684,fr638,fr686,fr18,fr618,fr7,fr11,fr687,fr688,fr690,fr14,fr83,fr715,fr642],[3071860464,1535936232,12957355,3866788972,1678893,4798752,187961480,90730198,393693041,7460829,1021681920,890921312,1135415277,1485674732,2]⟩,⟨[fr683,fr684,fr686,fr18,fr618,fr6,fr7,fr11,fr687,fr716,fr690,fr14,fr83,fr715,fr642],[2682311824,1341161912,3219661152,386902544,4798752,29843316,187961480,16121908,396828881,10209092,971420420,890921312,750191626,1239070992,2]⟩,⟨[fr683,fr684,fr685,fr618,fr6,fr7,fr11,fr297,fr687,fr720,fr690,fr36,fr83,fr46,fr642],[2682287824,4636031256,1647434672,14396256,89529948,563884440,48365724,1102578336,1190486643,30627276,1302249276,2672763936,5126406366,1273379392,6]⟩,⟨[fr684,fr2,fr122,fr729,fr618,fr6,fr7,fr8,fr20,fr11,fr12,fr641,fr730,fr731,fr642],[-471238557,45103214,894145206,422909049,4798752,29843316,187961480,20418184,1629100088,16121908,48329508,942489114,275365222,500184263,2]⟩,⟨[fr684,fr2,fr122,fr614,fr7,fr8,fr20,fr30,fr125,fr641,fr730,fr220,fr14,fr616,fr642],[-855639996,1839877052,3470357504,879633756,939807400,102090920,6024028618,1386744596,1508971984,1711339992,876641847,1359755404,2614729508,23993760,10]⟩,⟨[fr2,fr122,fr618,fr7,fr8,fr20,fr11,fr30,fr641,fr732,fr94,fr14,fr733,fr642],[273752075,526564490,2399376,93980740,10209092,1053025705,37904270,220038089,6000,260892369,14921658,171708581,354857109,1]⟩,⟨[fr683,fr684,fr734,fr2,fr122,fr5,fr7,fr8,fr11,fr732,fr730,fr94,fr14,fr616,fr642],[23963760,11996880,2047305213,90897829,2479144109,2402046751,469903700,51045460,189521350,50593059,632932833,74608290,2136405451,11996880,5]⟩,⟨[fr2,fr122,fr618,fr7,fr8,fr20,fr11,fr30,fr641,fr732,fr50,fr14,fr733,fr642],[273752075,526564490,2399376,93980740,10209092,1053025705,37904270,220038089,6000,260892369,14921658,171708581,354857109,1]⟩,⟨[fr683,fr684,fr734,fr122,fr618,fr5,fr6,fr7,fr8,fr11,fr732,fr730,fr14,fr715,fr642],[382762324,191393162,1674203302,2274188340,9597504,2357946980,59686632,375922960,40836368,32243816,331347500,451807569,1781842624,191393162,4]⟩,⟨[fr683,fr684,fr739,fr2,fr18,fr6,fr7,fr8,fr20,fr11,fr730,fr740,fr14,fr616,fr642],[9585504,4798752,1264631672,309333160,576787000,29843316,187961480,20418184,677025470,16121908,116686119,971420420,581588152,4798752,2]⟩,⟨[fr683,fr684,fr2,fr122,fr6,fr7,fr8,fr20,fr11,fr30,fr741,fr730,fr14,fr616,fr642],[9585504,4798752,309333160,576787000,29843316,187961480,20418184,677025470,16121908,687844672,293211252,116686119,581588152,4798752,2]⟩,⟨[fr684,fr638,fr2,fr122,fr19,fr6,fr7,fr20,fr11,fr641,fr730,fr742,fr46,fr616,fr642],[-956507740,20418184,1038682952,852762576,147761640,29843316,187961480,2888675538,16121908,1913027480,764363175,981724676,1824373324,4798752,2]⟩,⟨[fr683,fr684,fr685,fr638,fr750,fr122,fr5,fr7,fr11,fr30,fr688,fr631,fr14,fr616,fr642],[1950595124,2245650450,635167444,38872065,2362158246,3411282510,1500743499,563884440,272190594,288930694,22382487,174967362,2672763936,189363618,6]⟩,⟨[fr683,fr684,fr756,fr122,fr7,fr11,fr632,fr757,fr687,fr688,fr758,fr759,fr14,fr207,fr642],[18281589276,1020909200,10019437112,10338462000,1879614800,1166449080,47987520,4059972719,6010107210,204181840,518294200,8516596838,8909213120,258119925,20]⟩,⟨[fr684,fr638,fr775,fr705,fr18,fr122,fr7,fr11,fr641,fr632,fr776,fr14,fr777,fr778,fr642],[-8087663439,589486745,8677150184,10687952231,1978456380,15646503255,2913402940,1175032370,16175512878,74380656,462571398,13809280336,273004893,18931924744,31]⟩]
private theorem frk14000:FQ.allOk 14 frc14000=true:=by decide +kernel
@[reducible] private noncomputable def frc14001:List FQ.C:=[⟨[fr683,fr684,fr638,fr799,fr756,fr705,fr800,fr11,fr757,fr801,fr759,fr36,fr83,fr616,fr642],[26033056678,1383132005,975238085,760307555,109658539286,40551901650,2536681860,1370362180,9811134617,15976725800,103168243019,75728311520,96653004450,407893920,170]⟩,⟨[fr684,fr638,fr805,fr775,fr705,fr7,fr11,fr641,fr632,fr776,fr759,fr14,fr83,fr778,fr642],[-23165619609,20939660,295542192,23186559269,6139575551,2913402940,1175032370,46331425218,74380656,462571398,15077956170,13809280336,17624959635,31735692574,31]⟩,⟨[fr638,fr806,fr775,fr756,fr705,fr7,fr11,fr641,fr632,fr776,fr759,fr14,fr83,fr778,fr642],[20939660,295542192,20939660,23165619609,6139575551,2913402940,1175032370,186000,74380656,462571398,15077956170,13809280336,17624959635,8570072965,31]⟩,⟨[fr683,fr684,fr756,fr705,fr7,fr11,fr632,fr757,fr687,fr688,fr808,fr759,fr14,fr83,fr642],[5108657808,510454600,7283906896,5169231000,939807400,583224540,23993760,1021952152,420438105,102090920,259147100,7411461004,4454606560,5685470850,10]⟩,⟨[fr683,fr684,fr809,fr756,fr705,fr18,fr7,fr11,fr810,fr757,fr759,fr14,fr83,fr616,fr642],[1109374556,11996880,51045460,3202304377,963235205,1252065195,469903700,189521350,74608290,271352699,2971256448,2227303280,1590670230,11996880,5]⟩,⟨[fr683,fr684,fr638,fr122,fr7,fr20,fr11,fr812,fr687,fr688,fr14,fr813,fr616,fr814,fr642],[123481246536,61740683268,3994683629,119835201379,1879614800,108464259679,907301980,105753272100,19397370726,74608290,8909213120,3865110079,47987520,57324970669,20]⟩,⟨[fr683,fr684,fr638,fr750,fr122,fr7,fr20,fr11,fr757,fr687,fr688,fr14,fr819,fr616,fr642],[18307637284,1768158250,757688722,21990346762,32352882674,4511075520,5062622594,2177524752,3692902196,240308411,179059896,21382111488,446712202,115170048,48]⟩,⟨[fr683,fr684,fr638,fr750,fr820,fr122,fr7,fr20,fr11,fr757,fr688,fr14,fr813,fr616,fr642],[74522322714,7187463269,3171492521,92710468851,205978638,135373869659,19078090220,19958811404,8694168502,15037153544,705779484,90428513168,1804826329,487073328,203]⟩,⟨[fr683,fr684,fr638,fr750,fr122,fr5,fr7,fr11,fr30,fr812,fr757,fr688,fr14,fr616,fr642],[3324502112,275301260,64786775,3936930410,5685470850,2209626895,939807400,453650990,920183904,110265358,693489898,37304145,4454606560,23993760,10]⟩,⟨[fr683,fr684,fr122,fr821,fr5,fr6,fr7,fr11,fr822,fr687,fr823,fr716,fr14,fr616,fr642],[2896079168,1448051584,2081199591,1041283491,921417005,59686632,375922960,32243816,793664744,793657762,192988749,20418184,1781842624,9597504,4]⟩,⟨[fr683,fr684,fr5,fr6,fr7,fr11,fr297,fr822,fr687,fr823,fr825,fr14,fr83,fr616,fr642],[1448039584,724025792,113841904,29843316,187961480,16121908,867508344,396832372,396828881,617136120,10209092,890921312,1387466394,4798752,2]⟩,⟨[fr683,fr684,fr6,fr7,fr11,fr297,fr757,fr687,fr826,fr25,fr36,fr83,fr827,fr616,fr642],[1503346016,-97292168,29843316,187961480,16121908,470675972,424485588,636724891,10209092,268693548,890921312,1811951982,479792020,4798752,2]⟩,⟨[fr683,fr684,fr829,fr5,fr6,fr7,fr11,fr297,fr757,fr826,fr830,fr36,fr83,fr616,fr642],[1211465476,-243230420,1984144405,1238440803,74608290,469903700,40304770,539965039,424489079,25522730,636724891,2227303280,3893155064,11996880,5]⟩,⟨[fr683,fr684,fr5,fr6,fr7,fr11,fr297,fr831,fr687,fr826,fr832,fr36,fr83,fr616,fr642],[9272026512,4636031256,9584833328,89529948,563884440,48365724,3423842992,8582358756,1190486643,30627276,4927907760,2672763936,7447671022,4942304016,6]⟩,⟨[fr683,fr684,fr838,fr5,fr6,fr7,fr11,fr839,fr687,fr826,fr731,fr36,fr83,fr840,fr642],[3090675504,1545343752,3423842992,912382448,29843316,187961480,16121908,4798752,396828881,10209092,563056740,890921312,1341276010,1647434672,2]⟩,⟨[fr684,fr848,fr829,fr849,fr6,fr7,fr11,fr641,fr757,fr731,fr25,fr36,fr83,fr616,fr642],[-3185508745,3202304377,1348529287,71463644,104451606,657865180,56426678,2289640874,1020354654,5440680778,1836971058,3118224592,3979829595,16795632,7]⟩,⟨[fr683,fr684,fr5,fr6,fr7,fr11,fr297,fr732,fr687,fr826,fr850,fr36,fr83,fr616,fr642],[9272026512,4636031256,9584833328,89529948,563884440,48365724,3423842992,8582358756,1190486643,30627276,4927907760,2672763936,7447671022,4942304016,6]⟩,⟨[fr684,fr5,fr6,fr7,fr11,fr297,fr641,fr851,fr687,fr826,fr633,fr36,fr83,fr852,fr642],[-1315442500,1287753608,29843316,187961480,16121908,187685580,2630897000,1218150332,396828881,10209092,1213351580,890921312,1528961590,2860786252,2]⟩,⟨[fr683,fr684,fr638,fr623,fr862,fr863,fr6,fr7,fr11,fr757,fr25,fr36,fr83,fr616,fr642],[2209653102,-46108073,91881828,5614235342,159584285,2468877993,134294922,845826660,72548586,575480812,1528137884,4009145904,5116923765,21594384,9]⟩,⟨[fr683,fr684,fr685,fr122,fr6,fr7,fr20,fr11,fr30,fr757,fr687,fr864,fr14,fr616,fr642],[1727969576,1056370532,316493620,2437902144,29843316,187961480,1300807974,16121908,107346752,220303748,601010721,20418184,890921312,4798752,2]⟩,⟨[fr865,fr866,fr684,fr685,fr2,fr122,fr618,fr6,fr8,fr20,fr11,fr30,fr14,fr207,fr642],[-187961480,-62687160,187929480,62643160,192647041,698271871,4798752,29843316,20418184,999476381,16121908,335791709,698274271,166927629,2]⟩,⟨[fr867,fr684,fr685,fr2,fr122,fr618,fr6,fr8,fr20,fr11,fr30,fr868,fr14,fr207,fr642],[-100000,563788440,187929480,577941123,2094815613,14396256,89529948,61254552,2998429143,48365724,1007375127,187961480,2094822813,500782887,6]⟩,⟨[fr684,fr685,fr2,fr122,fr618,fr6,fr8,fr20,fr11,fr30,fr613,fr801,fr14,fr207,fr642],[187929480,62643160,192647041,698271871,4798752,29843316,20418184,999476381,16121908,335791709,62687160,125274320,698274271,166927629,2]⟩,⟨[fr0,fr3,fr4,fr77,fr5,fr6,fr7,fr8,fr9,fr20,fr12,fr13,fr14,fr99,fr975],[-795267886,1714518843,1098499055,16001,811377750,73476308,200,74057510,59455814,24077468,287576784,51178384,171448502,16001,2]⟩]
private theorem frk14001:FQ.allOk 14 frc14001=true:=by decide +kernel
@[reducible] private noncomputable def frc14002:List FQ.C:=[⟨[fr41,fr77,fr5,fr6,fr7,fr12,fr13,fr977,fr79,fr982,fr983,fr14,fr99,fr46,fr975],[2172920642,1098515056,2984298392,73476308,200,287576784,51178384,74057510,616019788,59455814,326070061,171448502,1098515056,640097256,2]⟩]
private theorem frk14002:FQ.allOk 14 frc14002=true:=by decide +kernel
@[reducible] private noncomputable def frc15000:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[-362735892,376678052,8000,472288581,544590359,215900765,42030433,100,58353341,23917947,13695086,376686052,234552576,28272478,330085666,1]⟩,⟨[fr41,fr27,fr77,fr5,fr7,fr12,fr13,fr32,fr78,fr79,fr50,fr80,fr14,fr52,fr46,fr15],[1506680208,116706682,1842520822,1185125634,200,469105152,56544956,47835894,27390172,944625162,921260411,214118658,660187332,837199545,1280433776,2]⟩,⟨[fr2,fr27,fr5,fr7,fr12,fr13,fr32,fr78,fr81,fr50,fr82,fr14,fr52,fr83,fr46,fr15],[314875054,116706682,1835841302,200,469105152,56544956,47835894,27390172,2157395876,921260411,325230311,345312278,837199545,2136430316,629718108,2]⟩,⟨[fr84,fr85,fr27,fr5,fr6,fr7,fr86,fr12,fr13,fr87,fr32,fr78,fr88,fr14,fr89,fr15],[1697965266,1393556992,58353341,1232795705,42030433,100,1618046907,234552576,28272478,696786496,23917947,13695086,107059329,330093666,921260411,1]⟩,⟨[fr41,fr27,fr5,fr7,fr12,fr13,fr32,fr78,fr81,fr50,fr82,fr14,fr52,fr90,fr91,fr15],[3395898532,233413364,8327081352,400,938210304,113089912,95671788,54780344,2178329436,1842520822,116345043,1320374664,1674399090,3395962532,1889250324,4]⟩,⟨[fr41,fr27,fr77,fr7,fr12,fr13,fr32,fr78,fr94,fr80,fr95,fr14,fr83,fr89,fr46,fr15],[160777287,58353341,921260411,100,234552576,28272478,23917947,13695086,42030433,107059329,472312581,330093666,1537187979,837199545,1232779705,1]⟩,⟨[fr2,fr27,fr5,fr7,fr12,fr13,fr32,fr78,fr81,fr94,fr82,fr14,fr83,fr89,fr46,fr15],[314875054,116706682,1835841302,200,469105152,56544956,47835894,27390172,2157395876,84060866,325230311,345312278,2136430316,1674399090,629718108,2]⟩,⟨[fr41,fr27,fr7,fr86,fr12,fr13,fr96,fr32,fr78,fr103,fr88,fr14,fr83,fr99,fr46,fr15],[160777287,58353341,100,921260411,234552576,28272478,556373447,23917947,13695086,42030433,107059329,330093666,1537187979,1393572992,1232779705,1]⟩,⟨[fr41,fr27,fr77,fr7,fr12,fr13,fr32,fr78,fr111,fr80,fr14,fr83,fr99,fr105,fr46,fr15],[160777287,58353341,921260411,100,234552576,28272478,23917947,13695086,42030433,107059329,330093666,1537187979,472312581,364886964,1232779705,1]⟩,⟨[fr27,fr5,fr7,fr12,fr13,fr32,fr78,fr81,fr111,fr82,fr14,fr83,fr99,fr105,fr46,fr15],[233413364,3041932496,400,938210304,113089912,95671788,54780344,3685041644,168121732,493023095,1320374664,6791861064,1889250324,1459547856,1889186324,4]⟩,⟨[fr1,fr2,fr18,fr7,fr8,fr9,fr10,fr20,fr30,fr12,fr13,fr125,fr220,fr14,fr99,fr221],[340065584,29303976,96721126,100,21381814,11623815,3662997,354193297,198698727,60122042,10865626,219972571,203742867,307371752,38116174,1]⟩,⟨[fr0,fr1,fr2,fr18,fr7,fr8,fr9,fr10,fr20,fr29,fr12,fr13,fr94,fr222,fr69,fr221],[-307371752,139151100,336675728,673348456,100,21381814,11623815,3662997,1758478667,506070479,60122042,10865626,16229704,883999082,2215757,1]⟩,⟨[fr0,fr1,fr223,fr2,fr7,fr8,fr9,fr10,fr29,fr11,fr30,fr12,fr13,fr94,fr14,fr221],[58604952,539868901,252047204,3000,200,42763628,23247630,7325994,81657315,523133402,257135187,120244084,21731252,32459408,673348456,2]⟩,⟨[fr0,fr1,fr2,fr18,fr6,fr7,fr8,fr9,fr10,fr20,fr29,fr12,fr13,fr50,fr222,fr221],[-307371752,141366857,336675728,673348456,2215757,100,21381814,11623815,3662997,1762910181,506070479,60122042,10865626,14013947,883999082,1]⟩,⟨[fr0,fr1,fr223,fr2,fr6,fr7,fr8,fr9,fr10,fr29,fr11,fr30,fr12,fr13,fr14,fr221],[58604952,539868901,252047204,3000,32459408,200,42763628,23247630,7325994,81657315,458214586,257135187,120244084,21731252,673348456,2]⟩,⟨[fr41,fr226,fr7,fr20,fr30,fr86,fr12,fr13,fr228,fr78,fr79,fr50,fr233,fr14,fr52,fr221],[436786710,21381814,100,770491229,295419853,310761608,60122042,10865626,11623815,3662997,436789710,155380804,44723429,336675728,139151100,1]⟩,⟨[fr2,fr18,fr226,fr7,fr30,fr12,fr13,fr228,fr234,fr78,fr235,fr50,fr14,fr52,fr83,fr221],[252056204,504094408,128290884,600,1268424710,360732252,65193756,69742890,260815889,21977982,2116625852,932284824,1767998164,834906600,1726930182,6]⟩,⟨[fr84,fr85,fr226,fr5,fr6,fr7,fr86,fr12,fr13,fr87,fr228,fr78,fr236,fr14,fr89,fr221],[539874901,141366857,21381814,3000,16229704,100,529156463,60122042,10865626,218394855,11623815,3662997,44723429,336675728,310761608,1]⟩,⟨[fr41,fr226,fr5,fr7,fr12,fr13,fr228,fr78,fr235,fr50,fr236,fr14,fr52,fr90,fr91,fr221],[488904096,85527256,488916096,400,240488168,43462504,46495260,14651988,76563332,621523216,159752883,1346702912,556604400,1670595508,504112408,4]⟩,⟨[fr41,fr2,fr18,fr226,fr77,fr7,fr20,fr12,fr13,fr228,fr78,fr94,fr233,fr14,fr89,fr221],[424100571,126028102,886259559,64145442,1058312926,300,194847835,180366126,32596878,34871445,10988991,48689112,134170287,883999082,834906600,3]⟩,⟨[fr2,fr18,fr226,fr7,fr30,fr12,fr13,fr228,fr234,fr78,fr235,fr94,fr14,fr83,fr89,fr221],[252056204,504094408,128290884,600,1268424710,360732252,65193756,69742890,260815889,21977982,2116625852,97378224,1767998164,1726930182,1669813200,6]⟩,⟨[fr41,fr18,fr226,fr7,fr86,fr12,fr13,fr96,fr228,fr78,fr103,fr236,fr14,fr83,fr99,fr221],[141366857,295419853,21381814,100,310761608,60122042,10865626,158487510,11623815,3662997,16229704,44723429,336675728,103088191,436789710,1]⟩,⟨[fr1,fr226,fr5,fr7,fr10,fr29,fr11,fr30,fr12,fr227,fr305,fr306,fr307,fr14,fr308,fr304],[3430934724,231197568,10483777668,17576608,570686780,6766460780,3349602776,1125890832,1353770032,806776627,75209448,114137356,286099576,1024485468,8398701544,4]⟩,⟨[fr1,fr311,fr312,fr226,fr5,fr7,fr20,fr30,fr12,fr227,fr305,fr306,fr307,fr14,fr308,fr304],[10197395504,9297292338,570686780,231197568,10483777668,17576608,14103608340,7892351612,1353770032,806776627,75209448,114137356,9583391914,1024485468,8398701544,4]⟩]
private theorem frk15000:FQ.allOk 15 frc15000=true:=by decide +kernel
@[reducible] private noncomputable def frc15001:List FQ.C:=[⟨[fr313,fr1,fr226,fr5,fr7,fr10,fr29,fr11,fr30,fr12,fr305,fr314,fr306,fr14,fr308,fr304],[806776627,27447477792,1849580544,20134867811,140612864,1338387732,28314834176,25183268954,5780020148,10830160256,601675584,938309900,106322221,8195883744,28464334256,32]⟩,⟨[fr1,fr315,fr3,fr226,fr7,fr30,fr12,fr227,fr305,fr306,fr316,fr229,fr14,fr89,fr40,fr304],[854991396,2085076124,2575943328,231197568,17576608,1125890832,1353770032,806776627,75209448,114137356,570686780,286099576,1024485468,1802283880,6766460780,4]⟩,⟨[fr313,fr1,fr18,fr226,fr7,fr20,fr30,fr12,fr96,fr227,fr305,fr306,fr316,fr14,fr40,fr304],[71524894,3512266672,132195590,231197568,17576608,294859486,921123204,1353770032,3369216884,234577475,75209448,42612462,284587204,1024485468,4396332224,4]⟩,⟨[fr313,fr1,fr18,fr3,fr226,fr7,fr29,fr30,fr12,fr305,fr230,fr306,fr316,fr14,fr40,fr304],[1613553254,29711686630,16658932890,16853802509,3699161088,281225728,30237819722,3230573851,21660320512,1203351168,1876619800,212644442,2676775464,16391767488,34721315075,64]⟩,⟨[fr1,fr18,fr312,fr3,fr226,fr7,fr29,fr30,fr12,fr227,fr305,fr306,fr317,fr14,fr40,fr304],[2914884180,2113184226,1712060340,5465297709,693592704,52729824,2481197700,749801273,4061310096,989832001,225628344,127837386,71524894,3073456404,11147819643,12]⟩,⟨[fr1,fr41,fr226,fr6,fr7,fr29,fr11,fr30,fr12,fr227,fr305,fr317,fr14,fr318,fr319,fr304],[7599413202,5386781940,693592704,511349544,52729824,1220789358,2954503164,4929689906,4061310096,3012488239,225628344,114137356,3073456404,9787561572,11499621912,12]⟩,⟨[fr1,fr320,fr3,fr226,fr6,fr7,fr11,fr30,fr12,fr227,fr305,fr321,fr14,fr322,fr40,fr304],[3065367980,41766820,936253524,231197568,170449848,17576608,2049294880,1411234222,1353770032,236089847,75209448,57068678,1024485468,654220420,3954793700,4]⟩,⟨[fr18,fr3,fr226,fr323,fr7,fr20,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr304],[654220420,4974580864,231197568,57068678,17576608,2600139140,1798693960,4952284092,1353770032,236089847,75209448,2040720540,1024485468,1870270692,570686780,4]⟩,⟨[fr1,fr3,fr226,fr324,fr325,fr6,fr7,fr29,fr11,fr30,fr12,fr227,fr305,fr14,fr318,fr304],[2047541820,1383392904,231197568,24357657,32711021,170449848,17576608,1546746120,13642560,2267264392,1353770032,236089847,75209448,1024485468,1224907200,4]⟩,⟨[fr18,fr320,fr3,fr226,fr326,fr7,fr20,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr304],[654220420,856030170,3262520524,231197568,57068678,17576608,317392020,2084037350,3240223752,1353770032,236089847,75209448,2040720540,1024485468,1870270692,4]⟩,⟨[fr1,fr18,fr3,fr226,fr327,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr304],[1235972310,1962661260,8075501232,693592704,28534339,52729824,7584230250,6391149326,4061310096,708269541,225628344,4886189310,3073456404,4374839766,1141373560,12]⟩,⟨[fr1,fr18,fr3,fr226,fr328,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr304],[189197500,3925322520,18433749584,1387185408,28534339,105459648,17451207620,12782298652,8122620192,1416539082,451256688,12055125740,6146912808,11032426652,1141373560,24]⟩,⟨[fr3,fr226,fr329,fr7,fr20,fr29,fr30,fr12,fr227,fr305,fr50,fr330,fr14,fr52,fr322,fr304],[4807513584,231197568,54980337,17576608,1653550980,3107134800,4691241467,1353770032,236089847,75209448,2040720540,2088341,1024485468,1870270692,612453600,4]⟩,⟨[fr1,fr41,fr226,fr326,fr6,fr7,fr29,fr11,fr30,fr12,fr227,fr305,fr330,fr14,fr40,fr304],[3389167904,83533640,231197568,28534339,170449848,17576608,121586396,2696894728,2166359517,1353770032,236089847,75209448,28534339,1024485468,2691833744,4]⟩,⟨[fr1,fr3,fr226,fr331,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr330,fr14,fr52,fr322,fr304],[822634620,2608300104,231197568,54980337,17576608,3384106920,2215055867,1353770032,236089847,75209448,1218085920,2088341,1024485468,1047636072,612453600,4]⟩,⟨[fr1,fr41,fr3,fr226,fr324,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr304],[411990770,654220420,2691833744,231197568,57068678,17576608,2528076750,2594374602,1353770032,236089847,75209448,1628729770,1024485468,1458279922,570686780,4]⟩,⟨[fr1,fr41,fr3,fr226,fr326,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr330,fr14,fr52,fr304],[697334160,83533640,2691833744,231197568,28534339,17576608,2813420140,2166359517,1353770032,236089847,75209448,1343386380,28534339,1024485468,1172936532,4]⟩,⟨[fr1,fr41,fr3,fr226,fr327,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr304],[1235972310,1962661260,8075501232,693592704,28534339,52729824,7584230250,8353810586,4061310096,708269541,225628344,4886189310,3073456404,4374839766,1141373560,12]⟩,⟨[fr1,fr41,fr3,fr226,fr328,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr304],[189197500,3925322520,18433749584,1387185408,28534339,105459648,17451207620,16707621172,8122620192,1416539082,451256688,12055125740,6146912808,11032426652,1141373560,24]⟩,⟨[fr1,fr41,fr3,fr226,fr332,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr330,fr14,fr52,fr304],[697334160,83533640,2691833744,231197568,28534339,17576608,2813420140,2166359517,1353770032,236089847,75209448,1343386380,28534339,1024485468,1172936532,4]⟩,⟨[fr1,fr3,fr226,fr333,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr330,fr14,fr52,fr322,fr304],[12893463540,31708687872,3005568384,109960674,228495904,40694569740,29620431326,17599010416,3069168011,977722824,13635903480,82128770,13318311084,11420055456,6862290060,52]⟩,⟨[fr1,fr3,fr226,fr334,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr330,fr14,fr52,fr322,fr304],[11516884680,36516201456,3236765952,54980337,246072512,45178283400,30460978768,18952780448,3305257858,1052932272,17053202880,139197448,14342796552,14666905008,6375136920,56]⟩,⟨[fr18,fr3,fr226,fr323,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr40,fr304],[654220420,3674511294,231197568,57068678,17576608,1798693960,3652214522,1353770032,236089847,75209448,2040720540,1024485468,1870270692,570686780,1300069570,4]⟩,⟨[fr1,fr18,fr3,fr226,fr326,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr330,fr14,fr52,fr304],[697334160,83533640,2691833744,231197568,28534339,17576608,2813420140,2082825877,1353770032,236089847,75209448,1343386380,28534339,1024485468,1172936532,4]⟩]
private theorem frk15001:FQ.allOk 15 frc15001=true:=by decide +kernel
@[reducible] private noncomputable def frc15002:List FQ.C:=[⟨[fr18,fr320,fr3,fr226,fr7,fr20,fr29,fr30,fr12,fr227,fr305,fr50,fr335,fr14,fr52,fr304],[654220420,856030170,3262520524,231197568,17576608,317392020,2084037350,672133242,1353770032,236089847,75209448,2040720540,57068678,1024485468,1870270692,4]⟩,⟨[fr3,fr226,fr329,fr7,fr20,fr29,fr30,fr12,fr227,fr305,fr50,fr336,fr14,fr52,fr322,fr304],[9698560808,462395136,112049015,35153216,3432402420,6214269600,9559991919,2707540064,472179694,150418896,4081441080,2088341,2048970936,3740541384,1287557430,8]⟩,⟨[fr226,fr324,fr325,fr7,fr29,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr83,fr69,fr40,fr304],[231197568,24357657,32711021,17576608,2430617608,1353770032,236089847,75209448,2040720540,1024485468,1870270692,1224907200,6861869448,1163670332,1383392904,4]⟩,⟨[fr18,fr3,fr226,fr326,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr336,fr14,fr52,fr83,fr304],[5484364280,34175665424,2543173248,456549424,193342688,32340742720,26226129402,14891470352,2596988317,827303928,22447925940,171206034,11269340148,20572977612,1644868800,44]⟩,⟨[fr18,fr226,fr327,fr7,fr29,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr83,fr69,fr40,fr304],[1962661260,693592704,28534339,52729824,5899878344,4061310096,708269541,225628344,6122161620,3073456404,5610812076,1141373560,18622947084,2920324216,8075501232,12]⟩,⟨[fr18,fr3,fr226,fr328,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr83,fr304],[3925322520,18433749584,1387185408,28534339,105459648,17640405120,12593101152,8122620192,1416539082,451256688,12244323240,6146912808,11221624152,1141373560,378395000,24]⟩,⟨[fr3,fr226,fr331,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr336,fr14,fr52,fr322,fr83,fr304],[5216600208,462395136,112049015,35153216,8455249900,2837051019,2707540064,472179694,150418896,4081441080,2088341,2048970936,3740541384,1287557430,3290538480,8]⟩,⟨[fr18,fr226,fr323,fr7,fr29,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr83,fr69,fr40,fr304],[654220420,231197568,57068678,17576608,1776397188,1353770032,236089847,75209448,2040720540,1024485468,1870270692,570686780,7349022588,22296772,4974580864,4]⟩,⟨[fr18,fr3,fr226,fr324,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr83,fr304],[654220420,2691833744,231197568,57068678,17576608,2940067520,1528163412,1353770032,236089847,75209448,2040720540,1024485468,1870270692,570686780,823981540,4]⟩,⟨[fr18,fr3,fr226,fr327,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr83,fr304],[1962661260,8075501232,693592704,28534339,52729824,8820202560,5155177016,4061310096,708269541,225628344,6122161620,3073456404,5610812076,1141373560,2471944620,12]⟩,⟨[fr18,fr3,fr226,fr332,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr336,fr14,fr52,fr83,fr304],[5484364280,34175665424,2543173248,456549424,193342688,32340742720,26226129402,14891470352,2596988317,827303928,22447925940,171206034,11269340148,20572977612,1644868800,44]⟩,⟨[fr3,fr226,fr333,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr336,fr14,fr52,fr322,fr83,fr304],[12145108400,1155987840,44819606,87883040,20914026720,6812505010,6768850160,1180449235,376047240,10203602700,16425754,5122427340,9351353460,3106844560,10019130440,20]⟩,⟨[fr3,fr226,fr334,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr336,fr14,fr52,fr322,fr83,fr304],[5216600208,462395136,8619155,35153216,8282866800,2966338344,2707540064,472179694,150418896,4081441080,10707496,2048970936,3740541384,1201365880,3290538480,8]⟩,⟨[fr337,fr84,fr85,fr226,fr329,fr5,fr6,fr7,fr12,fr227,fr151,fr305,fr336,fr14,fr89,fr304],[52087884260,107612192960,28316468940,3467963520,234207562,48492804040,2556747720,263649120,20306550480,3541347705,143592630080,1128141720,621822608,15367282020,61221616200,60]⟩,⟨[fr337,fr84,fr85,fr226,fr331,fr5,fr6,fr7,fr12,fr227,fr151,fr305,fr336,fr14,fr89,fr304],[14630206530,34309347240,10024341885,1155987840,117103781,13041500520,852249240,87883040,6768850160,1180449235,43960750660,376047240,168239609,5122427340,20407205400,20]⟩,⟨[fr337,fr84,fr85,fr226,fr332,fr5,fr6,fr7,fr12,fr227,fr151,fr305,fr336,fr14,fr89,fr304],[42719581780,102928041720,28316468940,3467963520,234207562,39124501560,2556747720,263649120,20306550480,3541347705,129540176360,1128141720,621822608,15367282020,61221616200,60]⟩,⟨[fr337,fr84,fr85,fr226,fr333,fr5,fr6,fr7,fr12,fr227,fr151,fr305,fr336,fr14,fr89,fr304],[85439163560,205856083440,57803975690,6935927040,117103781,75906927500,5113495440,527298240,40613100960,7082695410,259080352720,2256283440,1009437654,30734564040,122443232400,120]⟩,⟨[fr337,fr84,fr85,fr226,fr334,fr5,fr6,fr7,fr12,fr227,fr151,fr305,fr336,fr14,fr89,fr304],[189021647080,446021514120,128559887790,15027841920,117103781,169539506760,11079240120,1142479520,87995052080,15345840055,569147682960,4888614120,2304218698,66591555420,265293670200,260]⟩,⟨[fr3,fr226,fr329,fr7,fr20,fr29,fr30,fr12,fr227,fr305,fr50,fr338,fr14,fr52,fr322,fr304],[14506074392,693592704,167029352,52729824,5085953400,9404938040,14251233386,4061310096,708269541,225628344,6122161620,4176682,3073456404,5610812076,1962661260,12]⟩,⟨[fr3,fr226,fr324,fr325,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr14,fr52,fr318,fr83,fr304],[1383392904,231197568,24357657,32711021,17576608,3594287940,219722572,1353770032,236089847,75209448,2040720540,1024485468,1870270692,1224907200,4095083640,4]⟩,⟨[fr18,fr226,fr326,fr7,fr29,fr12,fr227,fr305,fr50,fr338,fr14,fr52,fr83,fr69,fr40,fr304],[3271102100,1155987840,199740373,87883040,10736717975,6768850160,1180449235,376047240,10203602700,85603017,5122427340,9351353460,31038245140,3963619625,16312602620,20]⟩,⟨[fr3,fr226,fr331,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr338,fr14,fr52,fr322,fr83,fr304],[7824900312,693592704,167029352,52729824,12745525080,4229472266,4061310096,708269541,225628344,6122161620,4176682,3073456404,5610812076,1962661260,4935807720,12]⟩,⟨[fr18,fr3,fr226,fr326,fr7,fr20,fr29,fr30,fr12,fr227,fr305,fr50,fr338,fr14,fr52,fr304],[3271102100,16312602620,1155987840,199740373,87883040,1586960100,14700337600,12348982995,6768850160,1180449235,376047240,10203602700,85603017,5122427340,9351353460,20]⟩,⟨[fr18,fr3,fr226,fr332,fr7,fr20,fr29,fr30,fr12,fr227,fr305,fr50,fr338,fr14,fr52,fr304],[3271102100,16312602620,1155987840,199740373,87883040,1586960100,14700337600,12348982995,6768850160,1180449235,376047240,10203602700,85603017,5122427340,9351353460,20]⟩]
private theorem frk15002:FQ.allOk 15 frc15002=true:=by decide +kernel
@[reducible] private noncomputable def frc15003:List FQ.C:=[⟨[fr3,fr226,fr333,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr338,fr14,fr52,fr322,fr83,fr304],[46217114936,4392753792,167029352,333955552,80721658840,25394746418,25721630608,4485707093,1428979512,38773690260,82128770,19465223892,35535143148,12430187980,37941289640,76]⟩,⟨[fr3,fr226,fr334,fr7,fr29,fr30,fr12,fr227,fr305,fr50,fr338,fr14,fr52,fr322,fr83,fr304],[13041500520,1155987840,20878669,87883040,21242541800,7188311570,6768850160,1180449235,376047240,10203602700,34799362,5122427340,9351353460,3271102100,8226346200,20]⟩,⟨[fr337,fr84,fr85,fr226,fr329,fr5,fr6,fr7,fr12,fr227,fr151,fr305,fr338,fr14,fr89,fr304],[88885882460,175208170880,56521454020,5779939200,183071734,72530371960,4261246200,439415200,33844250800,5902246175,247612018240,1880236200,1243645216,25612136700,102036027000,100]⟩,⟨[fr337,fr84,fr85,fr226,fr331,fr5,fr6,fr7,fr12,fr227,fr151,fr305,fr338,fr14,fr89,fr304],[48937807860,102928041720,34279015880,3467963520,183071734,39124501560,2556747720,263649120,20306550480,3541347705,141976628520,1128141720,672958436,15367282020,61221616200,60]⟩,⟨[fr337,fr84,fr85,fr226,fr332,fr5,fr6,fr7,fr12,fr227,fr151,fr305,fr338,fr14,fr89,fr304],[81563013100,171546736200,56521454020,5779939200,183071734,65207502600,4261246200,439415200,33844250800,5902246175,236627714200,1880236200,1243645216,25612136700,102036027000,100]⟩,⟨[fr337,fr84,fr85,fr226,fr333,fr5,fr6,fr7,fr12,fr227,fr151,fr305,fr338,fr14,fr89,fr304],[144982706240,308784125160,101006330300,10403890560,91535867,115542787340,7670243160,790947360,60919651440,10624043115,422268450880,3384425160,2018875308,46101846060,183664848600,180]⟩,⟨[fr337,fr84,fr85,fr226,fr334,fr5,fr6,fr7,fr12,fr227,fr151,fr305,fr338,fr14,fr89,fr304],[326252052400,686186944800,227916533420,23119756800,91535867,260830010400,17044984800,1757660800,135377003200,23608984700,946510856800,7520944800,4608437396,102448546800,408144108000,400]⟩,⟨[fr2,fr122,fr114,fr238,fr6,fr8,fr11,fr13,fr239,fr236,fr123,fr342,fr242,fr14,fr46,fr343],[1550460184,1880150052,12503617556,693592704,511349544,52729824,259294316,342412068,22107727952,4163845723,13794783424,225628344,4061310096,1522996220,6897136980,12]⟩,⟨[fr245,fr2,fr122,fr114,fr238,fr128,fr5,fr8,fr13,fr239,fr344,fr50,fr242,fr14,fr130,fr343],[8179130384,1550460184,3162143456,11221624152,693592704,251634205,15076776828,52729824,342412068,133814144,225628344,511349544,4061310096,1522996220,5615653040,12]⟩,⟨[fr259,fr4,fr5,fr6,fr8,fr29,fr12,fr13,fr34,fr353,fr262,fr150,fr14,fr83,fr99,fr343],[1590524832,836164488,540553889,85224924,8788304,899239178,676885016,57068678,350643821,37604724,115598784,45326947,512242734,3430934724,503268410,2]⟩,⟨[fr259,fr84,fr131,fr2,fr5,fr6,fr8,fr12,fr13,fr151,fr353,fr262,fr14,fr89,fr46,fr343],[2385787248,3595941902,-251634205,387615046,2978658343,127837386,13182456,1015327524,85603017,3448695856,56407086,173398176,380749055,3061080810,1254246732,3]⟩,⟨[fr375,fr1,fr376,fr377,fr4,fr5,fr6,fr7,fr8,fr9,fr11,fr86,fr12,fr13,fr14,fr378],[-985528866,691073949,16000,985512866,1075395549,359522833,404531384,108729018,63192902,67421864,691089949,811176848,55906200,165474710,840612120,2]⟩,⟨[fr375,fr1,fr376,fr377,fr4,fr5,fr7,fr8,fr11,fr86,fr12,fr13,fr379,fr380,fr14,fr378],[-985528866,691073949,16000,985512866,1075395549,359522833,108729018,63192902,691089949,811176848,55906200,165474710,404531384,67421864,840612120,2]⟩,⟨[fr421,fr382,fr422,fr423,fr5,fr6,fr86,fr12,fr384,fr424,fr385,fr14,fr425,fr83,fr388,fr378],[-492764433,217458036,126385804,64000,4840862496,809062768,1622353696,111812400,134843728,5503964728,1766453498,1681256240,1971121732,6706475260,1435504078,4]⟩,⟨[fr421,fr41,fr426,fr376,fr382,fr422,fr19,fr6,fr20,fr86,fr12,fr384,fr385,fr46,fr388,fr378],[883226749,1733860356,6284921360,2752014364,217458036,126385804,1070758124,809062768,6035442552,1622353696,111812400,134843728,1766453498,3770104372,1435504078,4]⟩,⟨[fr421,fr376,fr382,fr422,fr5,fr6,fr86,fr12,fr384,fr424,fr431,fr14,fr83,fr89,fr46,fr378],[-492780433,1971121732,652374108,379157412,10580536024,2427188304,4867061088,335437200,404531184,12569842720,992848260,3072646988,12234938852,8613024468,3942051464,12]⟩,⟨[fr421,fr84,fr85,fr382,fr422,fr5,fr6,fr10,fr86,fr12,fr13,fr434,fr384,fr14,fr89,fr378],[883226749,6706475260,5503964728,217458036,126385804,4840926496,809062768,6284921360,1622353696,111812400,330949420,2752014364,134843728,1681256240,3532906996,4]⟩,⟨[fr421,fr84,fr85,fr382,fr422,fr5,fr6,fr86,fr12,fr13,fr384,fr79,fr14,fr435,fr89,fr378],[883226749,-768675200,5503964728,217458036,126385804,2869804764,809062768,1622353696,111812400,330949420,134843728,1971121732,1681256240,3532906996,3532906996,4]⟩,⟨[fr421,fr41,fr114,fr382,fr423,fr5,fr86,fr12,fr379,fr383,fr380,fr79,fr385,fr14,fr99,fr378],[2649680247,16511894184,3002283380,652374108,10598720988,14522587488,4867061088,335437200,2427188304,379157412,404531184,302624108,992848260,5043768720,5610741088,12]⟩,⟨[fr41,fr436,fr114,fr382,fr423,fr5,fr6,fr86,fr12,fr383,fr79,fr385,fr437,fr14,fr99,fr378],[16511894184,404531184,3002283380,652374108,10598720988,14522587488,2427188304,4867061088,335437200,379157412,302624108,992848260,2649680247,5043768720,5610741088,12]⟩,⟨[fr0,fr1,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr20,fr12,fr13,fr14,fr99,fr69,fr535],[-761338526,676213315,755672554,835138774,126417972,330680890,79685790,36554582,55113448,289811152,670640814,44192458,1038322348,32000,676245315,2]⟩,⟨[fr0,fr1,fr3,fr5,fr6,fr8,fr9,fr20,fr12,fr13,fr536,fr537,fr14,fr99,fr69,fr535],[-761338526,676213315,755672554,835138774,126417972,79685790,36554582,289811152,670640814,44192458,330680890,55113448,1038322348,32000,676245315,2]⟩,⟨[fr548,fr2,fr540,fr549,fr5,fr7,fr12,fr13,fr542,fr550,fr50,fr14,fr52,fr83,fr551,fr535],[-128783745,503803036,159371580,73109164,2174080584,661361780,1341281628,88384916,110226896,4216262368,1352458630,1572841660,1099622686,3132709028,1007542072,4]⟩,⟨[fr548,fr540,fr549,fr5,fr7,fr12,fr13,fr542,fr550,fr50,fr95,fr14,fr52,fr83,fr308,fr535],[-380669263,159371580,73109164,3181622656,661361780,1341281628,88384916,110226896,4216262368,1352458630,64000,2076644696,1099622686,5147921172,1511345108,4]⟩]
private theorem frk15003:FQ.allOk 15 frc15003=true:=by decide +kernel
@[reducible] private noncomputable def frc15004:List FQ.C:=[⟨[fr548,fr41,fr315,fr2,fr540,fr549,fr19,fr7,fr20,fr12,fr13,fr542,fr50,fr52,fr46,fr535],[673396329,1066158200,4813080444,2108163184,159371580,73109164,31518488,661361780,4350889764,1341281628,88384916,110226896,1352458630,1099622686,3150104168,4]⟩,⟨[fr548,fr2,fr540,fr549,fr5,fr7,fr12,fr13,fr542,fr550,fr94,fr14,fr83,fr89,fr46,fr535],[-128783745,503803036,159371580,73109164,2174080584,661361780,1341281628,88384916,110226896,3208720296,252835944,1572841660,3132709028,2199245372,1007542072,4]⟩,⟨[fr548,fr553,fr540,fr549,fr5,fr7,fr12,fr13,fr542,fr550,fr14,fr83,fr99,fr105,fr46,fr535],[-1416493,126417972,79685790,36554582,835138774,330680890,670640814,44192458,55113448,1352458630,1038322348,2573960586,755704554,596754076,755672554,2]⟩,⟨[fr548,fr84,fr85,fr540,fr549,fr5,fr6,fr7,fr86,fr12,fr13,fr87,fr542,fr14,fr89,fr535],[673396329,5147921172,4216262368,159371580,73109164,3181686656,252835944,661361780,4813080444,1341281628,88384916,2108163184,110226896,2076644696,2704917260,4]⟩,⟨[fr548,fr84,fr85,fr540,fr549,fr5,fr6,fr7,fr12,fr13,fr542,fr79,fr14,fr90,fr89,fr535],[673396329,-579814304,4216262368,159371580,73109164,1670277548,252835944,661361780,1341281628,88384916,110226896,1511409108,2076644696,2704917260,2704917260,4]⟩,⟨[fr548,fr41,fr114,fr540,fr77,fr5,fr12,fr13,fr536,fr541,fr537,fr79,fr50,fr14,fr99,fr535],[673396329,4216262368,769110444,159371580,2704917260,3181622656,1341281628,88384916,661361780,73109164,110226896,81274180,252835944,2076644696,1430134928,4]⟩,⟨[fr41,fr554,fr114,fr540,fr77,fr5,fr7,fr12,fr13,fr541,fr79,fr50,fr555,fr14,fr99,fr535],[4216262368,110226896,769110444,159371580,2704917260,3181622656,661361780,1341281628,88384916,73109164,81274180,252835944,673396329,2076644696,1430134928,4]⟩,⟨[fr1,fr3,fr77,fr5,fr6,fr7,fr8,fr9,fr10,fr30,fr12,fr13,fr34,fr14,fr99,fr869],[105404829,743686836,329651166,510087613,37608918,100,29357377,25780519,42634210,2252064833,156487125,25524905,91899745,103884509,132346592,1]⟩,⟨[fr1,fr3,fr77,fr5,fr6,fr8,fr9,fr30,fr12,fr13,fr870,fr871,fr34,fr14,fr99,fr869],[105404829,743686836,329651166,510087613,37608918,29357377,25780519,2252064833,156487125,25524905,100,42634210,91899745,103884509,132346592,1]⟩,⟨[fr881,fr114,fr873,fr882,fr77,fr5,fr7,fr30,fr12,fr13,fr883,fr79,fr50,fr14,fr99,fr869],[1411487115,1699184564,176144262,154683114,3161734440,2428096704,600,8417839008,938922750,153149430,255805260,4244957708,225653508,623307054,1011242860,6]⟩,⟨[fr881,fr114,fr873,fr77,fr5,fr30,fr12,fr13,fr870,fr874,fr871,fr79,fr50,fr14,fr99,fr869],[1411487115,1699184564,176144262,3161734440,2428096704,8417839008,938922750,153149430,600,154683114,255805260,4244957708,225653508,623307054,1011242860,6]⟩,⟨[fr884,fr114,fr873,fr77,fr5,fr7,fr30,fr12,fr13,fr874,fr79,fr50,fr885,fr14,fr99,fr869],[255805260,1699184564,176144262,3161734440,2428096704,600,8417839008,938922750,153149430,154683114,4244957708,225653508,1155681855,623307054,1011242860,6]⟩,⟨[fr872,fr976,fr1,fr312,fr3,fr7,fr20,fr29,fr30,fr12,fr13,fr977,fr978,fr306,fr14,fr975],[-39654209340,3378927764,22420997987,11277630874,282781567072,17200,328856182244,26940773333,74560656705,24731603424,2821600402,6368945860,5113200004,1579740622,14744571172,172]⟩,⟨[fr872,fr976,fr41,fr2,fr7,fr20,fr30,fr12,fr13,fr977,fr978,fr50,fr52,fr318,fr319,fr975],[-7176113901,1269963558,49175786820,342897004,400,43737454400,44819714582,575153568,102356768,148115020,118911628,1098515056,951562440,16369977814,17639941372,4]⟩,⟨[fr872,fr976,fr3,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr321,fr14,fr52,fr318,fr975],[-9616525714,33735491,68652439536,4200,55053253854,1506423914,12299664329,6039112464,1555207710,1248572094,11534408088,537373032,3600418542,9991405620,5339994829,42]⟩,⟨[fr872,fr976,fr3,fr329,fr7,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr318,fr40,fr975],[-9616525714,33735491,41125812609,537373032,4200,1506423914,8954823842,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,5339994829,27526626927,42]⟩,⟨[fr872,fr976,fr3,fr331,fr7,fr29,fr12,fr977,fr978,fr50,fr14,fr52,fr318,fr62,fr40,fr975],[-9616525714,33735491,35752082289,537373032,4200,12253884554,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,5339994829,7166367118,11405435967,42]⟩,⟨[fr872,fr976,fr3,fr332,fr7,fr29,fr12,fr977,fr978,fr50,fr330,fr14,fr52,fr62,fr40,fr975],[-587797889120,9700887060,2128100136250,15831563549,250000,1037110774900,359470980000,92571887500,74319767500,686571910000,16154926451,214310627500,594726525000,506118539485,758274347390,2500]⟩,⟨[fr872,fr976,fr3,fr333,fr7,fr29,fr12,fr977,fr978,fr50,fr14,fr52,fr318,fr62,fr40,fr975],[-9616525714,33735491,35752082289,89562172,4200,12253884554,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,3548751389,5375123678,11405435967,42]⟩,⟨[fr872,fr976,fr3,fr334,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr318,fr975],[-9616525714,33735491,50740005136,44781086,4200,29975845694,12253884554,9612799169,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,1757507949,42]⟩,⟨[fr872,fr976,fr41,fr18,fr320,fr3,fr7,fr12,fr977,fr978,fr50,fr330,fr14,fr52,fr979,fr975],[-26898796362,4468739564,69365793729,678518366,34453865584,32225808258,7900,11359282968,2925271645,2348504653,21695672356,1010773084,6772215829,18793358190,94762184124,79]⟩,⟨[fr872,fr976,fr1,fr320,fr3,fr7,fr20,fr29,fr12,fr977,fr978,fr50,fr335,fr14,fr52,fr975],[-19233051428,67470982,7710524244,16154926451,104995026170,8400,82402771672,642318413,12078224928,3110415420,2497144188,15358291932,1074746064,7200837084,12272286996,84]⟩,⟨[fr872,fr976,fr3,fr329,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr318,fr975],[-9616525714,33735491,68652439536,537373032,4200,55053253854,1506423914,36481450769,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,5339994829,42]⟩,⟨[fr872,fr976,fr3,fr331,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr318,fr975],[-9616525714,33735491,47157518256,537373032,4200,22810871934,12253884554,4239068849,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,5339994829,42]⟩]
private theorem frk15004:FQ.allOk 15 frc15004=true:=by decide +kernel
@[reducible] private noncomputable def frc15005:List FQ.C:=[⟨[fr872,fr976,fr3,fr332,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr336,fr14,fr52,fr975],[-1063221001680,7549282810,5642988288620,42828161109,461000,3437543274750,1337316887260,1388714004245,662864487120,170702560550,137045651270,1266038602040,16154926451,395188797110,1096675712100,4610]⟩,⟨[fr872,fr976,fr3,fr333,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr318,fr975],[-9616525714,33735491,47157518256,89562172,4200,22810871934,12253884554,6030312289,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,3548751389,42]⟩,⟨[fr872,fr976,fr41,fr18,fr320,fr3,fr7,fr12,fr977,fr978,fr50,fr336,fr14,fr52,fr979,fr975],[-26898796362,4468739564,69365793729,678518366,14238403904,32225808258,7900,11359282968,2925271645,2348504653,21695672356,1010773084,6772215829,18793358190,104869914964,79]⟩,⟨[fr872,fr976,fr3,fr332,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr338,fr14,fr52,fr975],[-961652571400,3373549100,5249751308500,37582376749,420000,3349086159200,1225388455400,1305680741505,603911246400,155520771000,124857209400,1153440808800,16154926451,360041854200,999140562000,4200]⟩,⟨[fr872,fr976,fr41,fr320,fr3,fr7,fr20,fr12,fr977,fr978,fr50,fr338,fr14,fr52,fr979,fr975],[-10375342302,1549936015,24332163041,6287827426,17079051952,3200,4010903457,4601228544,1184920160,951293024,8788120448,409427072,2743176032,7612499520,39685613877,32]⟩,⟨[fr872,fr313,fr1,fr312,fr3,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr306,fr14,fr975],[-448134356,32809307,270430105,124654692,3210391148,278663681,200,3681336980,329466183,792458047,287576784,74057510,59455814,18369077,171448502,2]⟩,⟨[fr872,fr1,fr312,fr3,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr34,fr306,fr317,fr14,fr975],[-1475640296,172155114,767675760,10418596812,600,11734298958,4119339,2591280922,862730352,222172530,178367442,48567675,55107231,32809307,514345506,6]⟩,⟨[fr872,fr1,fr41,fr114,fr5,fr6,fr7,fr11,fr12,fr977,fr978,fr317,fr14,fr318,fr319,fr975],[-3161835649,1760193648,6422968126,271525232,5090029552,220428924,600,496367360,862730352,222172530,178367442,51178384,514345506,7446631812,8214307572,6]⟩,⟨[fr872,fr3,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr321,fr14,fr52,fr318,fr975],[-227358446,1624943182,33735491,100,1291514335,37473688,282407213,143788392,37028755,29727907,274628764,12794596,85724251,237890610,127945960,1]⟩,⟨[fr872,fr3,fr329,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr318,fr975],[-227358446,1624943182,12794596,33735491,100,1291514335,37473688,858164033,143788392,37028755,29727907,274628764,85724251,237890610,127945960,1]⟩,⟨[fr872,fr3,fr331,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr318,fr975],[-227358446,1113159342,12794596,33735491,100,523838575,293365608,90488273,143788392,37028755,29727907,274628764,85724251,237890610,127945960,1]⟩,⟨[fr872,fr3,fr332,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr330,fr14,fr52,fr975],[-227358446,1113159342,6397298,161681451,100,523838575,421311568,58501783,143788392,37028755,29727907,274628764,6397298,85724251,237890610,1]⟩,⟨[fr872,fr3,fr333,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr318,fr975],[-682075338,3339478026,6397298,101206473,300,1571515725,880096824,399410779,431365176,111086265,89183721,823886292,257172753,713671830,255891920,3]⟩,⟨[fr872,fr3,fr334,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr318,fr975],[-682075338,3595369946,3198649,101206473,300,2083299565,880096824,655302699,431365176,111086265,89183721,823886292,257172753,713671830,127945960,3]⟩,⟨[fr872,fr3,fr329,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr979,fr975],[-227358446,1624943182,12794596,161681451,100,1291514335,37473688,858164033,143788392,37028755,29727907,274628764,85724251,237890610,127945960,1]⟩,⟨[fr872,fr3,fr331,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr979,fr975],[-227358446,1113159342,12794596,161681451,100,523838575,293365608,90488273,143788392,37028755,29727907,274628764,85724251,237890610,127945960,1]⟩,⟨[fr872,fr3,fr4,fr332,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr330,fr14,fr52,fr975],[-454716892,2226318684,323362902,12794596,200,1047677150,519260234,440366468,287576784,74057510,59455814,387576077,12794596,171448502,314099769,2]⟩,⟨[fr872,fr3,fr333,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr979,fr975],[-682075338,3339478026,6397298,357098393,300,1571515725,880096824,399410779,431365176,111086265,89183721,823886292,257172753,713671830,255891920,3]⟩,⟨[fr872,fr3,fr334,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr14,fr52,fr979,fr975],[-682075338,3595369946,3198649,229152433,300,2083299565,880096824,655302699,431365176,111086265,89183721,823886292,257172753,713671830,127945960,3]⟩,⟨[fr872,fr320,fr3,fr4,fr7,fr10,fr20,fr12,fr977,fr978,fr50,fr335,fr14,fr52,fr69,fr975],[-454716892,383805878,2482274608,67406978,200,64004,1559588998,287576784,74057510,59455814,515554039,25589192,171448502,442077731,135390352,2]⟩,⟨[fr872,fr3,fr332,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr336,fr14,fr52,fr975],[-2500942906,13268320442,102356768,754928281,1100,7809359685,3227021688,3106479343,1581672312,407316305,327006977,3020916404,38383788,942966761,2616796710,11]⟩,⟨[fr872,fr3,fr332,fr5,fr7,fr20,fr29,fr30,fr12,fr977,fr978,fr50,fr338,fr14,fr52,fr975],[-1136792230,6205526510,44781086,168677455,500,3898652475,1466828040,1507995535,718941960,185143775,148639535,1373143820,19191894,428621255,1189453050,5]⟩,⟨[fr891,fr976,fr18,fr3,fr7,fr20,fr30,fr12,fr13,fr977,fr980,fr50,fr316,fr14,fr52,fr975],[-648670014,274628764,10854090449,3603555062,100,16358720464,2471674877,143788392,25589192,37028755,29727907,274628764,274628764,85724251,237890610,1]⟩,⟨[fr891,fr18,fr3,fr7,fr10,fr20,fr29,fr30,fr12,fr977,fr980,fr50,fr317,fr14,fr52,fr975],[-554129378,1050307167,4107153786,300,383837880,4157174412,112421064,15572899,431365176,111086265,89183721,823886292,25589192,257172753,713671830,3]⟩]
private theorem frk15005:FQ.allOk 15 frc15005=true:=by decide +kernel
@[reducible] private noncomputable def frc15006:List FQ.C:=[⟨[fr891,fr313,fr1,fr3,fr7,fr10,fr20,fr29,fr30,fr12,fr977,fr980,fr34,fr306,fr14,fr975],[-448134356,32809307,178748462,3210391148,200,124654692,3373319002,142484145,700776404,287576784,74057510,59455814,278663681,18369077,171448502,2]⟩,⟨[fr313,fr1,fr41,fr312,fr3,fr7,fr20,fr29,fr30,fr12,fr981,fr977,fr892,fr544,fr14,fr975],[503926146,6055630041,6648813716,503926146,28825821120,2400,36056119568,2906556807,8277976247,3450921408,713469768,888690120,3761133496,36738154,2057382024,24]⟩,⟨[fr984,fr2,fr18,fr114,fr5,fr19,fr6,fr8,fr13,fr870,fr874,fr119,fr887,fr99,fr46,fr985],[29727907,102882594,1290311845,637888,1678842377,17158343,36738154,100,25589192,1069437204,37028755,652140122,143788392,548619640,134085069,1]⟩,⟨[fr872,fr987,fr2,fr122,fr114,fr5,fr19,fr8,fr9,fr13,fr870,fr988,fr50,fr887,fr130,fr985],[130396253,653282186,857267422,251026979,1427343660,3373038941,600094669,300,111086265,76767576,1147228700,89183721,110214462,431365176,1851757820,3]⟩,⟨[fr872,fr2,fr18,fr114,fr5,fr19,fr6,fr8,fr13,fr988,fr874,fr909,fr887,fr130,fr46,fr985],[130396253,857267422,30598055,1647772584,3152610017,600094669,110214462,300,76767576,89183721,111086265,1800510886,431365176,2505040006,402255207,3]⟩,⟨[fr987,fr122,fr114,fr5,fr19,fr8,fr13,fr870,fr874,fr880,fr50,fr989,fr887,fr130,fr990,fr985],[1156798722,1477725868,1903124880,5640408484,514370418,400,102356768,958126652,148115020,325751117,146952616,118911628,575153568,1897498812,857267422,4]⟩,⟨[fr905,fr4,fr5,fr6,fr8,fr12,fr13,fr163,fr34,fr1000,fr346,fr998,fr150,fr14,fr99,fr985],[6815365776,2413531242,14440337877,661286772,1800,2588191056,460605456,9925220245,335166135,666517590,2698550368,535102326,88731750,1543036518,6802771992,18]⟩,⟨[fr935,fr905,fr936,fr2,fr5,fr19,fr6,fr8,fr9,fr12,fr13,fr871,fr83,fr89,fr46,fr985],[130396253,1135894296,2505040006,857267422,3122011962,600094669,110214462,300,111086265,431365176,76767576,89183721,1678370639,1647772584,402255207,3]⟩]
private theorem frk15006:FQ.allOk 15 frc15006=true:=by decide +kernel
@[reducible] private noncomputable def frc16000:List FQ.C:=[⟨[fr26,fr1,fr3,fr27,fr7,fr28,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr34,fr35,fr36,fr15],[71059479,829984290,5263790052,233413364,400,281211644,5395687620,927826411,800758018,938210304,432152084,95671788,54780344,802384367,42030433,1320374664,4]⟩,⟨[fr1,fr37,fr3,fr27,fr7,fr28,fr20,fr12,fr31,fr32,fr33,fr35,fr38,fr39,fr14,fr40,fr15],[1561309178,1684853552,3447469230,233413364,400,496416673,3225695752,938210304,1000627916,95671788,54780344,113089912,69032887,284237916,3005228216,5089110040,4]⟩,⟨[fr26,fr1,fr41,fr3,fr27,fr7,fr28,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr42,fr14,fr15],[56544956,837199545,910466860,1623164634,116706682,200,56544956,2435264686,779141453,640262011,469105152,47954310,47835894,27390172,84060866,660187332,2]⟩,⟨[fr1,fr41,fr3,fr27,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr35,fr43,fr38,fr14,fr40,fr15],[1632368657,1086466129,2526808552,233413364,400,2612959483,921773867,938210304,526898056,95671788,54780344,42030433,23686493,565449560,1320374664,2174558212,4]⟩,⟨[fr1,fr41,fr27,fr6,fr7,fr20,fr11,fr12,fr31,fr32,fr33,fr43,fr14,fr44,fr45,fr46,fr15],[7662427572,6480610368,700240092,504365196,1200,1429882320,4269730212,2814630912,3853371931,287015364,164341032,113089912,3961123992,10756797012,12453145692,2014196404,12]⟩,⟨[fr41,fr49,fr3,fr27,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr51,fr14,fr52,fr53,fr15],[118352570,56787409,2527399024,116706682,200,1211770526,1447433489,469105152,217589178,47835894,27390172,921260411,28272478,660187332,837199545,396299598,2]⟩,⟨[fr1,fr41,fr3,fr27,fr54,fr7,fr30,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr40,fr15],[711621702,514652168,1011742260,116706682,28272478,200,864526046,469105152,217589178,47835894,27390172,209638709,660187332,125577843,282724780,1629231582,2]⟩,⟨[fr1,fr3,fr27,fr55,fr56,fr6,fr7,fr20,fr29,fr11,fr12,fr31,fr32,fr33,fr14,fr44,fr15],[3645423145,1201925965,291766705,6349674,64331521,210152165,500,1204871890,833885430,2684544235,1172762880,543972945,119589735,68475430,1650468330,1993442370,5]⟩,⟨[fr1,fr18,fr49,fr3,fr27,fr57,fr6,fr7,fr30,fr12,fr31,fr32,fr33,fr50,fr14,fr40,fr15],[852984092,514652168,424087170,587655090,116706682,28272478,15784547,200,67149098,469105152,217589178,47835894,27390172,68276319,660187332,1205144412,2]⟩,⟨[fr1,fr18,fr3,fr27,fr58,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr15],[1003869986,1543956504,4530224166,350120046,14136239,600,2424353212,2827343800,1407315456,652767534,143507682,82170516,1759911247,1980561996,1507728649,565449560,6]⟩,⟨[fr1,fr18,fr3,fr27,fr59,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr15],[876840852,3087913008,10191347452,700240092,14136239,1200,4848706424,6785586720,2814630912,1305535068,287015364,164341032,4650721614,3961123992,4146356418,565449560,12]⟩,⟨[fr3,fr27,fr60,fr7,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr61,fr14,fr52,fr53,fr40,fr15],[19227081990,1167066820,224742933,2000,17409260380,2882998035,4691051520,2175891780,478358940,273901720,9212604110,57981847,6601873320,8371995450,3986884740,2544108670,20]⟩,⟨[fr18,fr3,fr27,fr54,fr7,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr15],[514652168,2640973842,116706682,28272478,200,1835219760,711621702,1267483758,469105152,217589178,47835894,27390172,921260411,660187332,837199545,282724780,2]⟩,⟨[fr1,fr3,fr27,fr55,fr56,fr6,fr7,fr29,fr11,fr12,fr31,fr32,fr33,fr14,fr44,fr62,fr15],[3042987200,1201925965,291766705,6349674,64331521,210152165,500,1436321375,1479672345,1172762880,543972945,119589735,68475430,1650468330,1993442370,602435945,5]⟩,⟨[fr1,fr18,fr3,fr27,fr57,fr7,fr29,fr12,fr31,fr32,fr33,fr50,fr61,fr14,fr52,fr62,fr15],[71926850,231927388,1510074722,116706682,14136239,200,1487869192,469105152,217589178,47835894,27390172,849333561,14136239,660187332,765272695,427619267,2]⟩,⟨[fr18,fr3,fr27,fr58,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr62,fr15],[1543956504,4530224166,350120046,14136239,600,416613240,3831213786,1407315456,652767534,143507682,82170516,2763781233,1980561996,2511598635,565449560,1003869986,6]⟩,⟨[fr18,fr3,fr27,fr59,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr62,fr15],[3087913008,10191347452,700240092,14136239,1200,3095024720,7662427572,2814630912,1305535068,287015364,164341032,5527562466,3961123992,5023197270,565449560,876840852,12]⟩,⟨[fr1,fr3,fr27,fr63,fr7,fr29,fr12,fr31,fr32,fr33,fr50,fr61,fr14,fr52,fr53,fr62,fr15],[4198179320,12781473340,1167066820,224742933,2000,17705939720,4691051520,2175891780,478358940,273901720,5014424790,57981847,6601873320,4173816130,3986884740,3859289955,20]⟩,⟨[fr18,fr3,fr27,fr54,fr7,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr40,fr15],[514652168,1723363962,116706682,28272478,200,711621702,349873878,469105152,217589178,47835894,27390172,921260411,660187332,837199545,282724780,917609880,2]⟩,⟨[fr18,fr3,fr27,fr55,fr56,fr7,fr29,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr62,fr15],[2434389760,7272631450,583533410,134418836,6943554,1000,6524227390,2345525760,1087945890,239179470,136950860,4606302055,3300936660,4185997725,1552494980,2422066770,10]⟩,⟨[fr1,fr18,fr3,fr27,fr64,fr7,fr29,fr12,fr31,fr32,fr33,fr50,fr61,fr14,fr52,fr62,fr15],[71926850,231927388,1510074722,116706682,14136239,200,1487869192,469105152,217589178,47835894,27390172,849333561,14136239,660187332,765272695,427619267,2]⟩,⟨[fr1,fr3,fr27,fr65,fr7,fr29,fr12,fr31,fr32,fr33,fr50,fr61,fr14,fr52,fr53,fr62,fr15],[31783024240,78584718050,7585934330,224742933,13000,108346320190,30491834880,14143296570,3109333110,1780361180,28098902475,489253472,42912176580,22634946185,23667321480,23399812710,130]⟩,⟨[fr1,fr3,fr27,fr66,fr7,fr29,fr12,fr31,fr32,fr33,fr50,fr61,fr14,fr52,fr53,fr62,fr15],[58774510480,178940626760,16338935480,224742933,28000,238893438760,65674721280,30462484920,6697025160,3834624080,70201947060,1261231724,92426226480,58433425820,46826669040,56277488700,280]⟩,⟨[fr1,fr3,fr27,fr5,fr6,fr7,fr20,fr11,fr12,fr31,fr32,fr33,fr61,fr14,fr67,fr46,fr15],[921260411,189587801,58353341,449485866,42030433,100,523731158,921260411,234552576,108794589,23917947,13695086,14136239,330093666,424087170,212027585,1]⟩]
private theorem frk16000:FQ.allOk 16 frc16000=true:=by decide +kernel
@[reducible] private noncomputable def frc16001:List FQ.C:=[⟨[fr41,fr49,fr3,fr27,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr68,fr14,fr52,fr69,fr15],[514652168,424087170,1792799502,116706682,200,704320640,514684168,469105152,217589178,47835894,27390172,921260411,28272478,660187332,837199545,338299924,2]⟩,⟨[fr3,fr27,fr60,fr7,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr70,fr14,fr52,fr53,fr15],[45861655200,2334133640,507467713,4000,13655345500,34818520760,15782670405,9382103040,4351783560,956717880,547803440,18425208220,57981847,13203746640,16743990900,9713224890,40]⟩,⟨[fr41,fr3,fr27,fr54,fr7,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr15],[514652168,2640973842,116706682,28272478,200,1835219760,711621702,1782135926,469105152,217589178,47835894,27390172,921260411,660187332,837199545,282724780,2]⟩,⟨[fr41,fr3,fr27,fr55,fr7,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr15],[514652168,1510074722,116706682,28272478,200,138871080,1277071262,85787246,469105152,217589178,47835894,27390172,921260411,660187332,837199545,282724780,2]⟩,⟨[fr1,fr41,fr3,fr27,fr57,fr6,fr7,fr11,fr30,fr12,fr31,fr32,fr33,fr70,fr14,fr40,fr15],[7023891941,2406499754,1111667145,641886751,113089912,462334763,1100,3913919361,1079471113,2580078336,1196740479,263097417,150645946,42408717,3631030326,8324642946,11]⟩,⟨[fr1,fr41,fr3,fr27,fr58,fr6,fr7,fr20,fr11,fr30,fr12,fr31,fr32,fr33,fr14,fr44,fr15],[3831213786,1543956504,4530224166,350120046,14136239,252182598,600,8079040812,2134865106,4371300304,1407315456,652767534,143507682,82170516,1980561996,565449560,6]⟩,⟨[fr1,fr41,fr3,fr27,fr59,fr6,fr7,fr11,fr30,fr12,fr31,fr32,fr33,fr14,fr44,fr40,fr15],[7662427572,3087913008,981407520,700240092,14136239,504365196,1200,4269730212,663559796,2814630912,1305535068,287015364,164341032,3961123992,565449560,9209939932,12]⟩,⟨[fr1,fr3,fr27,fr63,fr71,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr53,fr15],[6607923100,12781473340,1167066820,224742933,57981847,2000,4819487560,15296195940,4691051520,2175891780,478358940,273901720,2604681010,6601873320,1764072350,3986884740,20]⟩,⟨[fr41,fr3,fr27,fr55,fr56,fr7,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr15],[2434389760,7272631450,583533410,134418836,6943554,1000,6524227390,12322990,2345525760,1087945890,239179470,136950860,4606302055,3300936660,4185997725,1552494980,10]⟩,⟨[fr41,fr3,fr27,fr57,fr7,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr70,fr14,fr52,fr15],[4812999508,18872620182,1283773502,226179824,2200,5203004020,14047783882,4760444236,5160156672,2393480958,526194834,301291892,10133864521,84817434,7262060652,9209194995,22]⟩,⟨[fr41,fr3,fr27,fr58,fr7,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr15],[1543956504,4530224166,350120046,14136239,600,416613240,3831213786,540086518,1407315456,652767534,143507682,82170516,2763781233,1980561996,2511598635,565449560,6]⟩,⟨[fr41,fr3,fr27,fr59,fr7,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr15],[3087913008,10191347452,700240092,14136239,1200,3095024720,7662427572,2211072156,2814630912,1305535068,287015364,164341032,5527562466,3961123992,5023197270,565449560,12]⟩,⟨[fr41,fr18,fr3,fr27,fr64,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr70,fr14,fr52,fr15],[52555272,4760444236,18872620182,1283773502,226179824,2200,5203004020,14047783882,5160156672,2393480958,526194834,301291892,10133864521,84817434,7262060652,9209194995,22]⟩,⟨[fr1,fr3,fr27,fr65,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr70,fr14,fr52,fr53,fr15],[94830375550,149619062490,14588335250,507467713,25000,64407559580,183681504760,58638144000,27198647250,5979486750,3423771500,20327175825,489253472,82523416500,9819567575,59438986280,250]⟩,⟨[fr1,fr41,fr3,fr27,fr54,fr7,fr20,fr30,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr15],[711621702,514652168,2640973842,116706682,28272478,200,3258463164,2493757628,469105152,217589178,47835894,27390172,209638709,660187332,125577843,282724780,2]⟩,⟨[fr41,fr18,fr3,fr27,fr57,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr70,fr14,fr52,fr15],[52555272,4760444236,18872620182,1283773502,226179824,2200,5203004020,14047783882,5160156672,2393480958,526194834,301291892,10133864521,84817434,7262060652,9209194995,22]⟩,⟨[fr41,fr18,fr3,fr27,fr58,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr15],[1003869986,540086518,4530224166,350120046,14136239,600,416613240,3831213786,1407315456,652767534,143507682,82170516,2763781233,1980561996,2511598635,565449560,6]⟩,⟨[fr41,fr18,fr3,fr27,fr59,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr14,fr52,fr44,fr15],[876840852,2211072156,10191347452,700240092,14136239,1200,3095024720,7662427572,2814630912,1305535068,287015364,164341032,5527562466,3961123992,5023197270,565449560,12]⟩,⟨[fr1,fr3,fr27,fr66,fr7,fr29,fr12,fr31,fr32,fr33,fr50,fr70,fr14,fr52,fr53,fr69,fr15],[109152662320,332318306840,30343737320,507467713,52000,391394935820,121967339520,56573186280,12437332440,7121444720,130375044540,1261231724,171648706320,108519219380,121197246440,73885422860,520]⟩,⟨[fr3,fr27,fr60,fr7,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr72,fr14,fr52,fr53,fr15],[33816422930,1750600230,366105323,3000,9371781420,27273527510,10604888555,7036577280,3263837670,717538410,410852580,13818906165,57981847,9902809980,12557993175,7719782520,30]⟩,⟨[fr41,fr3,fr27,fr57,fr7,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr72,fr14,fr52,fr15],[2573260840,8963997510,583533410,98953673,1000,3521603200,6385356310,2761415665,2345525760,1087945890,239179470,136950860,4606302055,42408717,3300936660,4185997725,10]⟩,⟨[fr1,fr41,fr3,fr27,fr58,fr6,fr7,fr11,fr30,fr12,fr31,fr32,fr33,fr14,fr44,fr40,fr15],[3831213786,1543956504,490703760,350120046,14136239,252182598,600,2134865106,331779898,1407315456,652767534,143507682,82170516,1980561996,565449560,4039520406,6]⟩,⟨[fr1,fr41,fr3,fr27,fr59,fr6,fr7,fr20,fr11,fr30,fr12,fr31,fr32,fr33,fr14,fr44,fr15],[7662427572,3087913008,10191347452,700240092,14136239,504365196,1200,18419879864,4269730212,9873499728,2814630912,1305535068,287015364,164341032,3961123992,565449560,12]⟩,⟨[fr1,fr3,fr27,fr63,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr72,fr14,fr52,fr53,fr15],[11361430825,19172210010,1750600230,366105323,3000,10128323690,23234203145,7036577280,3263837670,717538410,410852580,2457475340,57981847,9902809980,1196562350,7719782520,30]⟩]
private theorem frk16001:FQ.allOk 16 frc16001=true:=by decide +kernel
@[reducible] private noncomputable def frc16002:List FQ.C:=[⟨[fr18,fr3,fr27,fr64,fr7,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr72,fr14,fr52,fr15],[2573260840,8963997510,583533410,98953673,1000,3521603200,6385356310,188154825,2345525760,1087945890,239179470,136950860,4606302055,42408717,3300936660,4185997725,10]⟩,⟨[fr1,fr3,fr27,fr65,fr7,fr20,fr29,fr12,fr31,fr32,fr33,fr50,fr72,fr14,fr52,fr53,fr15],[75006606250,114101890270,11087134790,366105323,19000,55603592500,144099075560,44564989440,20670971910,4544409930,2602066340,12513132795,489253472,62717796540,4527350525,48891955960,190]⟩,⟨[fr18,fr3,fr27,fr57,fr7,fr20,fr29,fr30,fr12,fr31,fr32,fr33,fr50,fr72,fr14,fr52,fr15],[2573260840,8963997510,583533410,98953673,1000,3521603200,6385356310,188154825,2345525760,1087945890,239179470,136950860,4606302055,42408717,3300936660,4185997725,10]⟩,⟨[fr1,fr3,fr27,fr66,fr7,fr29,fr12,fr31,fr32,fr33,fr50,fr72,fr14,fr52,fr53,fr69,fr15],[83963586400,255629466800,23341336400,366105323,40000,312230077420,93821030400,43517835600,9567178800,5478034400,100288495800,1261231724,132037466400,83476322600,102930433600,65081455780,400]⟩,⟨[fr27,fr5,fr7,fr86,fr12,fr96,fr97,fr32,fr78,fr88,fr35,fr14,fr98,fr83,fr99,fr46,fr15],[58353341,65402537,100,355810851,234552576,1885936481,141362390,23917947,13695086,107059329,28272478,330093666,71059479,1697965266,2524472112,1252194602,1]⟩,⟨[fr27,fr77,fr5,fr7,fr12,fr97,fr32,fr78,fr80,fr35,fr104,fr14,fr83,fr105,fr46,fr91,fr15],[58353341,2524472112,65402537,100,234552576,141362390,23917947,13695086,107059329,28272478,71059479,330093666,1697965266,780654589,1252194602,2168661261,1]⟩,⟨[fr27,fr77,fr5,fr7,fr12,fr97,fr32,fr78,fr81,fr82,fr35,fr104,fr14,fr83,fr105,fr91,fr15],[116706682,2544555020,2635194278,200,469105152,282724780,47835894,27390172,2504389204,411978643,56544956,142118958,660187332,3395930532,1561309178,4337322522,2]⟩,⟨[fr2,fr122,fr114,fr115,fr6,fr8,fr13,fr116,fr117,fr50,fr88,fr123,fr118,fr120,fr14,fr46,fr121],[314875054,321554574,1814875742,116706682,70238326,200,56544956,3351869332,47835894,13822540,753467627,2157395876,27390172,469105152,345312278,1068558612,2]⟩,⟨[fr127,fr2,fr122,fr114,fr115,fr128,fr5,fr6,fr8,fr13,fr129,fr117,fr50,fr120,fr14,fr130,fr121],[1194473456,314875054,447469418,1688960898,116706682,23938419,2283310720,7280904,200,56544956,27390172,47835894,76779962,469105152,345312278,962922420,2]⟩,⟨[fr146,fr131,fr5,fr6,fr8,fr29,fr12,fr13,fr34,fr147,fr148,fr149,fr150,fr14,fr83,fr69,fr121],[1432027572,-95753676,599705837,84060866,200,331693900,469105152,56544956,921260411,47835894,27390172,116706682,157437527,660187332,3395930532,747004038,2]⟩,⟨[fr146,fr84,fr131,fr2,fr5,fr6,fr8,fr12,fr13,fr151,fr147,fr148,fr149,fr14,fr89,fr46,fr121],[716013786,1068215158,-47876838,157437527,917920651,42030433,100,234552576,28272478,1078697938,23917947,13695086,58353341,172656139,921260411,373502019,1]⟩,⟨[fr190,fr146,fr191,fr2,fr115,fr5,fr6,fr8,fr10,fr12,fr13,fr192,fr14,fr83,fr89,fr46,fr121],[-23938419,1432027572,2157395876,314875054,116706682,1835841302,84060866,200,47835894,469105152,56544956,27390172,345312278,2136430316,1842520822,747004038,2]⟩,⟨[fr0,fr1,fr2,fr224,fr18,fr49,fr6,fr7,fr8,fr9,fr10,fr12,fr13,fr79,fr50,fr14,fr221],[408406851,141366857,40313373,419416248,85711729,209708124,2215757,100,21381814,11623815,3662997,60122042,10865626,5087983,14013947,296362355,1]⟩,⟨[fr0,fr1,fr2,fr224,fr18,fr49,fr6,fr7,fr8,fr9,fr10,fr30,fr12,fr13,fr50,fr14,fr221],[2430089174,863465091,252056204,2506321522,504094408,1253160761,28558491,600,128290884,69742890,21977982,15263949,360732252,65193756,68819733,1767998164,6]⟩,⟨[fr0,fr41,fr2,fr224,fr18,fr49,fr7,fr8,fr9,fr10,fr12,fr13,fr50,fr70,fr14,fr52,fr221],[193463529356,30458921367,16090738304,219614791384,37987351063,75268792052,24600,5259926244,2859458490,901097262,14790022332,946013814,38223677784,863465091,66731490784,34231170600,246]⟩,⟨[fr0,fr41,fr2,fr224,fr18,fr49,fr7,fr8,fr9,fr10,fr12,fr13,fr50,fr72,fr14,fr52,fr221],[79303979962,12980310929,7163172438,86356363818,13434239221,33104422514,10200,2180945028,1185629130,373625694,6132448284,532650458,15848842008,287821697,27177751818,14193412200,102]⟩,⟨[fr1,fr18,fr3,fr226,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr35,fr38,fr229,fr14,fr40,fr221],[256570948,512825228,26891339,42763628,200,147639748,109384833,120244084,199740637,23247630,7325994,21731252,108656260,54465600,673351456,1311727465,2]⟩,⟨[fr26,fr1,fr18,fr226,fr7,fr20,fr29,fr30,fr12,fr227,fr228,fr33,fr230,fr38,fr14,fr40,fr221],[21731252,278302200,1186494040,42763628,200,663348638,299758512,17299738,120244084,25890621,23247630,7325994,32459408,21731252,673351456,469368724,2]⟩,⟨[fr1,fr18,fr226,fr7,fr20,fr29,fr30,fr12,fr227,fr228,fr33,fr35,fr43,fr38,fr14,fr40,fr221],[270187348,1043864828,42763628,200,504489722,134023348,50721894,120244084,108964637,23247630,7325994,8114852,4538800,108656260,673351456,793962804,2]⟩,⟨[fr18,fr226,fr7,fr20,fr29,fr12,fr227,fr228,fr33,fr50,fr43,fr14,fr52,fr44,fr45,fr69,fr221],[1877531694,64145442,300,257906991,236543603,180366126,339803902,34871445,10988991,466142412,10865626,1010027184,417453300,867037476,1030021866,369772441,3]⟩,⟨[fr18,fr49,fr3,fr226,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr51,fr14,fr52,fr53,fr221],[1340512826,718322111,1275337070,128290884,600,3367598421,590120318,360732252,273253131,69742890,21977982,932284824,32596878,2020054368,834906600,1762613002,6]⟩,⟨[fr18,fr3,fr226,fr54,fr7,fr20,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr221],[1034375276,903993764,42763628,10865626,200,1545300482,186898176,1164541350,120244084,91084377,23247630,7325994,310761608,673351456,278302200,108656260,2]⟩,⟨[fr1,fr18,fr226,fr56,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr40,fr221],[131343523,817062756,42763628,10865626,200,490179693,174578589,120244084,91084377,23247630,7325994,179418085,673351456,146958677,325968780,34743684,2]⟩,⟨[fr1,fr18,fr49,fr226,fr57,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr40,fr221],[22687263,1034375276,162984390,42763628,10865626,200,218539043,283234849,120244084,91084377,23247630,7325994,288074345,673351456,255614937,578024984,2]⟩]
private theorem frk16002:FQ.allOk 16 frc16002=true:=by decide +kernel
@[reducible] private noncomputable def frc16003:List FQ.C:=[⟨[fr1,fr18,fr226,fr58,fr6,fr7,fr20,fr11,fr30,fr12,fr227,fr228,fr33,fr14,fr44,fr40,fr221],[1212632088,3103125828,128290884,5432813,97378224,600,2289140598,560694528,1450993546,360732252,273253131,69742890,21977982,2020054368,217312520,1408106172,6]⟩,⟨[fr1,fr41,fr226,fr59,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr40,fr221],[136123578,6206251656,256581768,5432813,1200,2289140598,6819098150,721464504,546506262,139485780,43955964,1728446070,4040108736,1533689622,217312520,3250837384,12]⟩,⟨[fr1,fr18,fr226,fr6,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr61,fr14,fr53,fr40,fr221],[294327913,491093976,42763628,16025713,200,979132863,65922329,120244084,91084377,23247630,7325994,16433695,10865626,673351456,325968780,34743684,2]⟩,⟨[fr41,fr3,fr226,fr54,fr7,fr20,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr221],[1034375276,903993764,42763628,10865626,200,1545300482,186898176,2198916626,120244084,91084377,23247630,7325994,310761608,673351456,278302200,108656260,2]⟩,⟨[fr1,fr18,fr226,fr55,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr40,fr221],[22687263,1034375276,42763628,10865626,200,381523433,65922329,120244084,91084377,23247630,7325994,288074345,673351456,255614937,108656260,469368724,2]⟩,⟨[fr1,fr18,fr226,fr57,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr61,fr14,fr52,fr40,fr221],[77015393,925719016,42763628,5432813,200,435851563,93086394,120244084,91084377,23247630,7325994,233746215,5432813,673351456,201286807,469368724,2]⟩,⟨[fr1,fr18,fr226,fr58,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr40,fr221],[68061789,3103125828,128290884,5432813,600,1144570299,306423247,360732252,273253131,69742890,21977982,864223035,2020054368,766844811,217312520,1408106172,6]⟩,⟨[fr18,fr3,fr226,fr59,fr7,fr20,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr221],[6206251656,3250837384,256581768,5432813,1200,6229427612,2425264176,3727560300,721464504,546506262,139485780,43955964,1864569648,4040108736,1669813200,217312520,12]⟩,⟨[fr18,fr49,fr3,fr226,fr7,fr20,fr29,fr12,fr227,fr228,fr33,fr50,fr68,fr14,fr52,fr40,fr221],[1034375276,162984390,228405584,42763628,200,411436642,241226306,120244084,91084377,23247630,7325994,310761608,10865626,673351456,278302200,349619400,2]⟩,⟨[fr1,fr18,fr226,fr60,fr6,fr7,fr29,fr11,fr30,fr12,fr227,fr228,fr33,fr70,fr14,fr53,fr221],[12350102820,9691695200,1282908840,99970339,973782240,6000,35935968620,6054509160,9996600555,3607322520,2732531310,697428900,219779820,225998441,20200543680,19079578670,60]⟩,⟨[fr18,fr3,fr226,fr55,fr7,fr20,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr221],[1034375276,469368724,42763628,10865626,200,893362922,404210696,512603790,120244084,91084377,23247630,7325994,310761608,673351456,278302200,108656260,2]⟩,⟨[fr18,fr3,fr226,fr57,fr7,fr20,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr70,fr14,fr52,fr221],[11052159256,6032306044,470399908,86925008,2200,11239523522,4446317656,7431469980,1322684924,1001928147,255723930,80585934,3418377688,32596878,7406866016,3061324200,22]⟩,⟨[fr1,fr18,fr226,fr63,fr6,fr7,fr29,fr11,fr30,fr12,fr227,fr228,fr33,fr70,fr14,fr53,fr221],[6233995100,9127005840,855272560,99970339,649188160,4000,22624374560,37525880,4165141895,2404881680,1821687540,464952600,146519880,117342181,13467029120,10387077870,40]⟩,⟨[fr18,fr3,fr226,fr58,fr7,fr20,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr221],[3103125828,1408106172,128290884,5432813,600,2680088766,1212632088,1646467630,360732252,273253131,69742890,21977982,932284824,2020054368,834906600,217312520,6]⟩,⟨[fr18,fr3,fr226,fr64,fr7,fr20,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr70,fr14,fr52,fr221],[11052159256,6032306044,470399908,86925008,2200,11239523522,4446317656,7431469980,1322684924,1001928147,255723930,80585934,3418377688,32596878,7406866016,3061324200,22]⟩,⟨[fr1,fr18,fr226,fr65,fr6,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr70,fr14,fr53,fr221],[36404267210,56761441820,5131635360,99970339,3008003210,24000,132747137190,25990554760,14429290080,10930125240,2789715600,879119280,887125750,704053086,80802174720,60323060440,240]⟩,⟨[fr1,fr18,fr226,fr54,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr40,fr221],[131343523,1034375276,42763628,10865626,200,55554653,391891109,120244084,91084377,23247630,7325994,179418085,673351456,146958677,108656260,903993764,2]⟩,⟨[fr1,fr18,fr226,fr66,fr6,fr7,fr29,fr11,fr30,fr12,fr227,fr228,fr33,fr70,fr14,fr53,fr221],[81041936300,118651075920,11118543280,99970339,8439446080,52000,292117462500,487836440,55646399720,31263461840,23681938020,6044383800,1904758440,1625418692,175071378560,134032308920,520]⟩,⟨[fr1,fr18,fr226,fr60,fr6,fr7,fr29,fr11,fr30,fr12,fr227,fr228,fr33,fr72,fr14,fr53,fr221],[9161760145,9583068940,1069090700,45642209,811485200,5000,32583288995,2785439890,5505519950,3006102100,2277109425,581190750,183149850,225998441,16833786400,16276312960,50]⟩,⟨[fr1,fr18,fr3,fr226,fr56,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr221],[96599839,817062756,34743684,42763628,10865626,200,524923377,174578589,120244084,91084377,23247630,7325994,214161769,673351456,181702361,325968780,2]⟩,⟨[fr41,fr3,fr226,fr57,fr7,fr20,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr72,fr14,fr52,fr221],[5171876380,2890124920,213818140,38029691,1000,5553377210,2021053480,8631309475,601220420,455421885,116238150,36629970,1553808040,16298439,3366757280,1391511000,10]⟩,⟨[fr1,fr18,fr226,fr59,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr40,fr221],[136123578,6206251656,256581768,5432813,1200,2289140598,612846494,721464504,546506262,139485780,43955964,1728446070,4040108736,1533689622,217312520,3250837384,12]⟩,⟨[fr1,fr18,fr226,fr63,fr6,fr7,fr29,fr11,fr30,fr12,fr227,fr228,fr33,fr72,fr14,fr53,fr221],[4675496325,6845254380,641454420,45642209,486891120,3000,18728413635,28144410,2390467790,1803661260,1366265655,348714450,109889910,117342181,10100271840,8670374760,30]⟩,⟨[fr1,fr18,fr226,fr57,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr72,fr14,fr52,fr40,fr221],[113436315,5171876380,213818140,38029691,1000,1907617165,682744490,601220420,455421885,116238150,36629970,1440371725,16298439,3366757280,1278074685,2890124920,10]⟩]
private theorem frk16003:FQ.allOk 16 frc16003=true:=by decide +kernel
@[reducible] private noncomputable def frc16004:List FQ.C:=[⟨[fr1,fr18,fr226,fr64,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr72,fr14,fr52,fr40,fr221],[113436315,5171876380,213818140,38029691,1000,1907617165,682744490,601220420,455421885,116238150,36629970,1440371725,16298439,3366757280,1278074685,2890124920,10]⟩,⟨[fr1,fr18,fr226,fr65,fr6,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr72,fr14,fr53,fr221],[27596555860,41984370460,3848726520,45642209,2549357860,18000,111001215540,14799228830,10821967560,8197593930,2092286700,659339460,371988860,704053086,60601631040,51109404380,180]⟩,⟨[fr1,fr18,fr226,fr66,fr6,fr7,fr29,fr11,fr30,fr12,fr227,fr228,fr33,fr72,fr14,fr53,fr221],[62339951000,91270058400,8552725600,45642209,6491881600,40000,249712181800,375258800,32177185260,24048816800,18216875400,4649526000,1465198800,1625418692,134670291200,115604996800,400]⟩,⟨[fr18,fr3,fr226,fr57,fr7,fr20,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr72,fr14,fr52,fr221],[5171876380,2890124920,213818140,38029691,1000,5553377210,2021053480,3459433095,601220420,455421885,116238150,36629970,1553808040,16298439,3366757280,1391511000,10]⟩,⟨[fr18,fr3,fr226,fr59,fr7,fr29,fr30,fr12,fr227,fr228,fr33,fr50,fr14,fr52,fr44,fr40,fr221],[6206251656,136123578,256581768,5432813,1200,2425264176,612846494,721464504,546506262,139485780,43955964,1864569648,4040108736,1669813200,217312520,3114713806,12]⟩,⟨[fr41,fr18,fr226,fr7,fr86,fr12,fr96,fr97,fr228,fr78,fr236,fr35,fr237,fr14,fr83,fr99,fr221],[87038727,262822975,21381814,100,93449088,60122042,614843802,54328130,11623815,3662997,44723429,10865626,27232800,336675728,190013199,871414750,1]⟩,⟨[fr226,fr5,fr7,fr20,fr12,fr13,fr97,fr228,fr78,fr236,fr35,fr14,fr90,fr105,fr46,fr91,fr221],[21381814,194759448,100,59211849,60122042,6808200,20287130,11623815,3662997,44723429,4057426,336675728,599086750,270187348,121079727,369473662,1]⟩,⟨[fr2,fr122,fr238,fr8,fr20,fr13,fr239,fr240,fr50,fr236,fr123,fr241,fr242,fr14,fr52,fr46,fr243],[252056204,2620720260,128290884,600,389695670,65193756,3212288260,69742890,932284824,797497037,2116625852,21977982,360732252,1767998164,834906600,3468891402,6]⟩,⟨[fr245,fr2,fr122,fr114,fr238,fr128,fr5,fr8,fr13,fr246,fr240,fr50,fr242,fr14,fr130,fr46,fr243],[1095662408,252056204,561211390,1669813200,128290884,19058087,57116982,600,65193756,21977982,69742890,97378224,360732252,1767998164,1020963444,313720124,6]⟩,⟨[fr259,fr131,fr2,fr122,fr8,fr29,fr12,fr13,fr50,fr260,fr261,fr262,fr14,fr52,fr83,fr69,fr243],[690847848,-38116174,126028102,252047204,300,382180151,180366126,32596878,466142412,34871445,10988991,64145442,883999082,417453300,863465091,676132775,3]⟩,⟨[fr259,fr131,fr2,fr122,fr8,fr29,fr12,fr13,fr125,fr260,fr261,fr262,fr14,fr83,fr89,fr69,fr243],[690847848,-38116174,126028102,252047204,300,382180151,180366126,32596878,48689112,34871445,10988991,64145442,883999082,863465091,932284824,676132775,3]⟩,⟨[fr259,fr131,fr18,fr8,fr12,fr13,fr96,fr34,fr260,fr261,fr266,fr262,fr14,fr83,fr99,fr46,fr243],[230282616,29303976,436786710,100,60122042,10865626,469249118,310761608,11623815,3662997,16229704,21381814,336675728,103088191,126028102,141361857,1]⟩,⟨[fr259,fr84,fr131,fr2,fr18,fr6,fr8,fr12,fr13,fr151,fr260,fr261,fr262,fr14,fr89,fr46,fr243],[690847848,863465091,-38116174,126028102,252047204,48689112,300,180366126,32596878,1058312926,34871445,10988991,64145442,883999082,932284824,424085571,3]⟩,⟨[fr292,fr259,fr293,fr2,fr18,fr238,fr6,fr8,fr10,fr12,fr13,fr294,fr14,fr83,fr89,fr46,fr243],[-19058087,1381695696,2116625852,252056204,504094408,128290884,97378224,600,69742890,360732252,65193756,21977982,1767998164,1726930182,1864569648,848171142,6]⟩,⟨[fr2,fr340,fr341,fr238,fr5,fr19,fr6,fr8,fr28,fr11,fr13,fr239,fr342,fr119,fr242,fr46,fr343],[1557207073,2733545989,2348508518,288996960,1673549896,276600238,213062310,21970760,385037471,1943724204,142671695,5566825328,94011810,1191916445,1692212540,2090411220,5]⟩,⟨[fr2,fr340,fr341,fr238,fr5,fr19,fr8,fr28,fr13,fr239,fr50,fr236,fr342,fr242,fr52,fr46,fr343],[7182361448,13794783424,5579901448,1155987840,8601265896,2059934108,87883040,8214881976,570686780,18453168688,1833750528,1191916445,376047240,6768850160,981501288,8361644880,20]⟩,⟨[fr2,fr340,fr341,fr238,fr5,fr19,fr8,fr28,fr13,fr239,fr125,fr342,fr119,fr242,fr83,fr46,fr343],[1557207073,2733545989,1700600450,288996960,1673549896,276600238,21970760,1032945539,142671695,5566825328,213062310,94011810,1191916445,1692212540,647908068,2090411220,5]⟩,⟨[fr2,fr18,fr341,fr238,fr8,fr13,fr239,fr125,fr236,fr35,fr123,fr342,fr242,fr83,fr105,fr46,fr343],[3073456404,1270951564,380749055,693592704,52729824,266262257,22107727952,206750300,4163845723,76149811,13794783424,225628344,4061310096,6640082109,10340577965,4636237873,12]⟩,⟨[fr2,fr340,fr341,fr238,fr5,fr19,fr8,fr28,fr20,fr13,fr239,fr125,fr236,fr342,fr242,fr46,fr343],[7182361448,13794783424,6802401800,1155987840,8601265896,2059934108,87883040,6992381624,1222500352,570686780,18453168688,852249240,1191916445,376047240,6768850160,8361644880,20]⟩,⟨[fr131,fr2,fr18,fr114,fr5,fr6,fr8,fr9,fr12,fr13,fr239,fr345,fr348,fr14,fr349,fr46,fr343],[-251634205,387615046,534861092,3061080810,64823579,127837386,13182456,173398176,1015327524,85603017,4511604464,56407086,1724347928,380749055,1724347928,1254246732,3]⟩,⟨[fr131,fr2,fr18,fr114,fr5,fr6,fr8,fr12,fr13,fr239,fr240,fr252,fr348,fr14,fr350,fr46,fr343],[-251634205,387615046,534861092,3061080810,64823579,127837386,13182456,1015327524,85603017,4511604464,56407086,173398176,1724347928,380749055,1724347928,1254246732,3]⟩,⟨[fr131,fr2,fr18,fr114,fr5,fr6,fr8,fr12,fr13,fr239,fr252,fr351,fr348,fr14,fr352,fr46,fr343],[-251634205,387615046,534861092,3061080810,64823579,127837386,13182456,1015327524,85603017,4511604464,173398176,56407086,1724347928,380749055,1724347928,1254246732,3]⟩,⟨[fr131,fr355,fr2,fr18,fr114,fr5,fr6,fr8,fr13,fr268,fr348,fr242,fr356,fr14,fr357,fr46,fr343],[-251634205,56407086,387615046,534861092,3061080810,64823579,127837386,13182456,85603017,451274700,1724347928,1015327524,173398176,380749055,1268914322,1254246732,3]⟩,⟨[fr131,fr162,fr355,fr2,fr114,fr4,fr5,fr8,fr13,fr268,fr163,fr34,fr50,fr164,fr358,fr14,fr343],[-251634205,-1015327524,56407086,387615046,379101480,1254246732,1138382698,13182456,85603017,451274700,1608420211,586028913,127837386,173398176,282035430,380749055,3]⟩]
private theorem frk16004:FQ.allOk 16 frc16004=true:=by decide +kernel
@[reducible] private noncomputable def frc16005:List FQ.C:=[⟨[fr277,fr355,fr4,fr5,fr6,fr8,fr29,fr13,fr167,fr34,fr164,fr358,fr150,fr14,fr83,fr99,fr343],[-225664384,112814172,2508493464,1621661667,255674772,26364912,2697717534,171206034,676885016,1051931463,346796352,564070860,135980841,1536728202,10292804172,1509805230,6]⟩,⟨[fr277,fr84,fr131,fr355,fr2,fr5,fr6,fr8,fr13,fr151,fr167,fr164,fr358,fr14,fr89,fr46,fr343],[-112832192,3595941902,-251634205,56407086,387615046,2978658343,127837386,13182456,85603017,3448695856,338442508,173398176,282035430,380749055,3061080810,1254246732,3]⟩,⟨[fr131,fr355,fr2,fr114,fr4,fr5,fr8,fr13,fr163,fr34,fr50,fr281,fr164,fr358,fr242,fr14,fr343],[-251634205,56407086,387615046,379101480,1254246732,1138382698,13182456,85603017,1608420211,586028913,127837386,451274700,173398176,282035430,564052824,380749055,3]⟩,⟨[fr285,fr359,fr341,fr177,fr360,fr19,fr6,fr8,fr9,fr20,fr12,fr13,fr239,fr361,fr50,fr46,fr343],[411420657,-2794429296,1287011784,177363056,1507417512,1990349556,60246984,17576608,231197568,454812384,1353770032,114137356,2407808928,75209448,110202864,164911464,4]⟩,⟨[fr287,fr359,fr341,fr360,fr238,fr19,fr6,fr8,fr28,fr20,fr12,fr13,fr239,fr362,fr363,fr46,fr343],[411420657,-2971792352,1360480360,1507417512,231197568,1990349556,170449848,17576608,103894480,528280960,1353770032,114137356,2762535040,75209448,354726112,519637576,4]⟩,⟨[fr287,fr359,fr2,fr341,fr238,fr5,fr19,fr6,fr8,fr11,fr12,fr13,fr239,fr362,fr364,fr46,fr343],[258592589,-2054823944,1201761376,2054823944,231197568,2424385920,177275908,170449848,17576608,2083030752,1353770032,114137356,928598224,75209448,1173554568,498774408,4]⟩,⟨[fr289,fr359,fr341,fr360,fr5,fr19,fr6,fr8,fr9,fr20,fr12,fr13,fr239,fr240,fr50,fr46,fr343],[1879740229,-13794783424,6612421976,7182361448,1418904448,9242295556,567279504,87883040,1155987840,1032520528,6768850160,570686780,11684318528,376047240,284969736,1179283432,20]⟩,⟨[fr292,fr359,fr341,fr360,fr238,fr5,fr19,fr6,fr8,fr20,fr12,fr13,fr239,fr365,fr50,fr46,fr343],[1879740229,-13794783424,6612421976,7182361448,1155987840,1418904448,9242295556,567279504,87883040,1032520528,6768850160,570686780,11684318528,376047240,284969736,1179283432,20]⟩,⟨[fr295,fr259,fr359,fr366,fr26,fr18,fr122,fr341,fr114,fr8,fr9,fr12,fr367,fr35,fr14,fr207,fr343],[-8203162563,40763933184,34459403812,14196080354,643724046,7612193154,1706404406,10690122086,827481882,158189472,2080778112,12183930288,676885032,383512158,9220369212,10230155876,36]⟩,⟨[fr295,fr259,fr359,fr18,fr8,fr9,fr20,fr12,fr367,fr50,fr368,fr369,fr14,fr52,fr46,fr207,fr343],[-2738924637,13612175680,2034513344,1962661260,52729824,693592704,18270128176,4061310096,225628344,6122161620,322453004,171206034,3073456404,5610812076,4372080920,9142655564,12]⟩,⟨[fr295,fr259,fr359,fr366,fr122,fr8,fr9,fr12,fr367,fr50,fr210,fr370,fr14,fr52,fr46,fr207,fr343],[-2738924637,13612175680,8833550346,3515203562,1962661260,52729824,693592704,4061310096,225628344,6122161620,115685061,171206034,3073456404,5610812076,10081315864,5511766941,12]⟩,⟨[fr295,fr259,fr359,fr366,fr18,fr122,fr8,fr9,fr20,fr12,fr367,fr50,fr371,fr372,fr14,fr52,fr343],[-1483661659,7581054720,11338769064,4569383268,697233648,10402616052,17576608,231197568,4237980252,1353770032,75209448,2040720540,2940067520,114137356,1024485468,1870270692,4]⟩,⟨[fr259,fr359,fr366,fr26,fr18,fr341,fr238,fr6,fr8,fr20,fr12,fr373,fr299,fr14,fr46,fr207,fr343],[8133582592,5363708424,3034245812,342412068,8098574748,4081441080,693592704,511349544,52729824,5180875260,4061310096,225628344,1711688433,3073456404,1640329048,3396616944,12]⟩,⟨[fr259,fr359,fr366,fr26,fr18,fr341,fr238,fr6,fr8,fr20,fr12,fr344,fr300,fr14,fr46,fr207,fr343],[8133582592,5363708424,3034245812,342412068,8098574748,4081441080,693592704,511349544,52729824,5180875260,4061310096,225628344,1711688433,3073456404,1640329048,3396616944,12]⟩,⟨[fr301,fr359,fr162,fr366,fr341,fr360,fr238,fr5,fr19,fr6,fr8,fr13,fr374,fr50,fr46,fr207,fr343],[-17698563680,-12559714950,-14214585336,2941392479,14195842308,7188050079,2427574464,18459761106,3619002744,1655921196,184554384,1198442238,789699204,133802208,7430011690,7275396645,42]⟩,⟨[fr277,fr359,fr366,fr341,fr360,fr238,fr5,fr19,fr6,fr8,fr13,fr374,fr167,fr50,fr46,fr207,fr343],[-12960368568,-12559714950,2941392479,14195842308,7188050079,2427574464,18459761106,3619002744,1655921196,184554384,1198442238,789699204,4738195112,133802208,7430011690,7275396645,42]⟩,⟨[fr359,fr366,fr341,fr360,fr238,fr5,fr19,fr6,fr8,fr13,fr374,fr50,fr303,fr281,fr46,fr207,fr343],[-12559714950,2941392479,14195842308,7188050079,2427574464,18459761106,3619002744,1655921196,184554384,1198442238,789699204,133802208,3483978344,14214585336,7430011690,7275396645,42]⟩,⟨[fr381,fr1,fr41,fr18,fr382,fr6,fr20,fr86,fr383,fr384,fr385,fr386,fr14,fr318,fr387,fr388,fr378],[-958665433,648329498,2103652866,468055752,108729018,404531384,515129984,811176848,63192902,67421864,346709651,18635400,840628120,2103684866,2103684866,628484541,2]⟩,⟨[fr391,fr41,fr392,fr377,fr382,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr393,fr14,fr53,fr388,fr378],[-1051842433,247659816,174359910,4976773912,217458036,809062768,2376608380,2937862726,1622353696,126385804,134843728,1766453498,55906200,1681256240,907781820,1435504078,4]⟩,⟨[fr381,fr41,fr394,fr382,fr395,fr6,fr20,fr29,fr30,fr86,fr383,fr384,fr385,fr14,fr318,fr388,fr378],[-1051842433,1155441636,5325493732,217458036,55906200,809062768,3981829840,1296658996,3772280640,1622353696,126385804,134843728,1766453498,1681256240,559062000,1435504078,4]⟩,⟨[fr381,fr1,fr18,fr394,fr382,fr396,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr14,fr318,fr388,fr378],[-1051842433,737532996,1155441636,3089245732,217458036,55906200,809062768,2102523832,1677250000,1622353696,126385804,134843728,1028920502,1681256240,559062000,697971082,4]⟩,⟨[fr391,fr18,fr392,fr377,fr382,fr397,fr6,fr20,fr29,fr30,fr86,fr383,fr384,fr385,fr14,fr388,fr378],[-1051842433,1155441636,838593000,3648307732,217458036,55906200,809062768,1745581840,1576189996,939653004,1622353696,126385804,134843728,1766453498,1681256240,1435504078,4]⟩,⟨[fr381,fr18,fr394,fr382,fr398,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr14,fr318,fr69,fr388,fr378],[-1051842433,1155441636,3089245732,217458036,9317700,809062768,627457840,1863604000,1622353696,126385804,134843728,1766453498,1681256240,372708000,551178996,1435504078,4]⟩,⟨[fr381,fr1,fr18,fr394,fr382,fr399,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr14,fr318,fr388,fr378],[-1051842433,178470996,1155441636,3461953732,217458036,4658850,809062768,1729815832,2236312000,1622353696,126385804,134843728,1587982502,1681256240,186354000,1257033082,4]⟩]
private theorem frk16005:FQ.allOk 16 frc16005=true:=by decide +kernel
@[reducible] private noncomputable def frc16006:List FQ.C:=[⟨[fr391,fr377,fr382,fr400,fr6,fr29,fr30,fr86,fr383,fr384,fr385,fr401,fr14,fr402,fr53,fr388,fr378],[-10518424330,37632047210,2174580360,409967091,8090627680,36075422680,3836229025,16223536960,1263858040,1348437280,17664534980,149094909,16812562400,3695297390,8572518180,14355040780,40]⟩,⟨[fr391,fr1,fr377,fr382,fr403,fr6,fr29,fr86,fr383,fr384,fr385,fr401,fr14,fr53,fr62,fr388,fr378],[-10518424330,8603715340,24928660960,2174580360,409967091,8090627680,35671049160,16223536960,1263858040,1348437280,9060819640,149094909,16812562400,8572518180,8462783705,5751325440,40]⟩,⟨[fr391,fr1,fr377,fr382,fr404,fr6,fr29,fr86,fr383,fr384,fr385,fr401,fr14,fr53,fr62,fr388,fr378],[-21036848660,17207430680,49857321920,4349160720,409967091,16181255360,63142756500,32447073920,2527716080,2696874560,18121639280,708156909,33625124800,8945694540,18975402865,11502650880,80]⟩,⟨[fr391,fr1,fr377,fr382,fr405,fr6,fr29,fr86,fr383,fr384,fr385,fr401,fr14,fr53,fr62,fr388,fr378],[-68369758145,64123491530,153836954420,14134772340,409967091,52589079920,219562806810,105452990240,8215077260,8764842320,50695985840,1174100454,109281655600,51621697260,51933340900,29184273540,260]⟩,⟨[fr391,fr1,fr377,fr382,fr406,fr6,fr29,fr86,fr383,fr384,fr385,fr401,fr14,fr53,fr62,fr388,fr378],[-147257940620,120452014760,349001253440,30444125040,409967091,113268787520,482996004600,227129517440,17694012560,18878121920,126851474960,2907262908,235375873600,103616570880,122578642780,80518556160,560]⟩,⟨[fr381,fr18,fr394,fr382,fr395,fr6,fr20,fr29,fr30,fr86,fr383,fr384,fr385,fr14,fr318,fr388,fr378],[-1051842433,1155441636,5325493732,217458036,55906200,809062768,3981829840,1296658996,2616839004,1622353696,126385804,134843728,1766453498,1681256240,559062000,1435504078,4]⟩,⟨[fr381,fr18,fr394,fr382,fr396,fr407,fr6,fr29,fr86,fr383,fr384,fr385,fr14,fr318,fr62,fr388,fr378],[-5259212165,5149750340,14191312980,1087290180,248158108,31372892,4045313840,12701372820,8111768480,631929020,674218640,8832267490,8406281200,3422767840,4942580660,7177520390,20]⟩,⟨[fr391,fr18,fr377,fr382,fr397,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr401,fr14,fr62,fr388,fr378],[-1051842433,596379636,3089245732,217458036,27953100,809062768,68395840,2973844996,1622353696,126385804,134843728,1766453498,27953100,1681256240,877298496,1435504078,4]⟩,⟨[fr381,fr18,fr394,fr382,fr398,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr14,fr318,fr62,fr388,fr378],[-1051842433,1155441636,3089245732,217458036,9317700,809062768,627457840,2414782996,1622353696,126385804,134843728,1766453498,1681256240,372708000,551178996,1435504078,4]⟩,⟨[fr381,fr18,fr394,fr382,fr399,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr14,fr318,fr62,fr388,fr378],[-1051842433,1155441636,3461953732,217458036,4658850,809062768,1372873840,2414782996,1622353696,126385804,134843728,1766453498,1681256240,186354000,178470996,1435504078,4]⟩,⟨[fr391,fr1,fr377,fr382,fr5,fr6,fr20,fr11,fr86,fr13,fr383,fr384,fr401,fr14,fr67,fr46,fr378],[-1051842433,3532906996,852997732,217458036,1639868364,809062768,2065334196,3532906996,1622353696,330949420,126385804,134843728,55906200,1681256240,1677186000,838529000,4]⟩,⟨[fr391,fr1,fr41,fr392,fr377,fr382,fr6,fr20,fr86,fr13,fr383,fr384,fr385,fr408,fr14,fr402,fr378],[-1051842433,1576189996,1155441636,838593000,2492802096,217458036,809062768,2586950560,1622353696,140685918,126385804,134843728,190263502,55906200,1681256240,1155505636,4]⟩,⟨[fr391,fr377,fr382,fr400,fr6,fr20,fr29,fr30,fr86,fr383,fr384,fr385,fr410,fr14,fr53,fr388,fr378],[-21036848660,88618485560,4349160720,969029091,16181255360,23726884100,72150845360,27736120095,32447073920,2527716080,2696874560,35329069960,149094909,33625124800,21617883630,28710081560,80]⟩,⟨[fr381,fr41,fr394,fr382,fr396,fr6,fr20,fr29,fr30,fr86,fr383,fr384,fr385,fr14,fr318,fr388,fr378],[-1051842433,1155441636,3089245732,217458036,55906200,809062768,627457840,2414782996,417908640,1622353696,126385804,134843728,1766453498,1681256240,559062000,1435504078,4]⟩,⟨[fr391,fr41,fr377,fr382,fr397,fr6,fr20,fr29,fr30,fr86,fr383,fr384,fr385,fr410,fr14,fr388,fr378],[-11570266763,11032671996,38454199052,2392038396,447249600,8899690448,14169842240,26562612956,12144332040,17845890656,1390243844,1483281008,19430988478,167718600,18493818640,15790544858,44]⟩,⟨[fr381,fr41,fr394,fr382,fr398,fr6,fr20,fr29,fr30,fr86,fr383,fr384,fr385,fr14,fr318,fr388,fr378],[-1051842433,1155441636,3089245732,217458036,9317700,809062768,627457840,2414782996,604262640,1622353696,126385804,134843728,1766453498,1681256240,372708000,1435504078,4]⟩,⟨[fr381,fr41,fr394,fr382,fr399,fr6,fr20,fr29,fr30,fr86,fr383,fr384,fr385,fr14,fr318,fr388,fr378],[-1051842433,1155441636,3461953732,217458036,4658850,809062768,1372873840,2414782996,976970640,1622353696,126385804,134843728,1766453498,1681256240,186354000,1435504078,4]⟩,⟨[fr391,fr1,fr377,fr382,fr403,fr411,fr6,fr29,fr86,fr383,fr384,fr385,fr14,fr53,fr69,fr388,fr378],[-10518424330,8603715340,24928660960,2174580360,409967091,149094909,8090627680,30935638180,16223536960,1263858040,1348437280,9060819640,16812562400,8572518180,4735410980,5751325440,40]⟩,⟨[fr381,fr41,fr18,fr394,fr382,fr396,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr14,fr318,fr388,fr378],[-1051842433,737532996,417908640,3089245732,217458036,55906200,809062768,627457840,2414782996,1622353696,126385804,134843728,1766453498,1681256240,559062000,1435504078,4]⟩,⟨[fr391,fr18,fr377,fr382,fr397,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr410,fr14,fr402,fr388,fr378],[-11570266763,11032671996,37342539008,2392038396,447249600,8899690448,11946522152,26562612956,17845890656,1390243844,1483281008,19430988478,167718600,18493818640,1111660044,15790544858,44]⟩,⟨[fr381,fr41,fr18,fr394,fr382,fr398,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr14,fr318,fr388,fr378],[-1051842433,551178996,604262640,3089245732,217458036,9317700,809062768,627457840,2414782996,1622353696,126385804,134843728,1766453498,1681256240,372708000,1435504078,4]⟩,⟨[fr381,fr41,fr18,fr394,fr382,fr399,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr14,fr318,fr388,fr378],[-1051842433,178470996,976970640,3461953732,217458036,4658850,809062768,1372873840,2414782996,1622353696,126385804,134843728,1766453498,1681256240,186354000,1435504078,4]⟩,⟨[fr391,fr18,fr377,fr382,fr404,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr410,fr14,fr402,fr388,fr378],[-11570266763,11032671996,37342539008,2392038396,447249600,8899690448,11946522152,26562612956,17845890656,1390243844,1483281008,19430988478,167718600,18493818640,1111660044,15790544858,44]⟩,⟨[fr391,fr1,fr377,fr382,fr405,fr6,fr29,fr86,fr383,fr384,fr385,fr410,fr14,fr53,fr69,fr388,fr378],[-131480304125,126927023570,292227680180,27182254500,969029091,101132846000,371134684070,202794212000,15798225500,16855466000,93879663680,1174100454,210157030000,132689199960,69164566780,52510986180,500]⟩]
private theorem frk16006:FQ.allOk 16 frc16006=true:=by decide +kernel
@[reducible] private noncomputable def frc16007:List FQ.C:=[⟨[fr391,fr1,fr377,fr382,fr406,fr6,fr29,fr86,fr383,fr384,fr385,fr410,fr14,fr53,fr69,fr388,fr378],[-273479032580,223696598840,648145184960,56539089360,969029091,210356319680,789790278140,421811960960,32860309040,35059369280,235581310640,2907262908,437126622400,271342196280,157041094540,149534461440,1040]⟩,⟨[fr391,fr377,fr382,fr400,fr6,fr20,fr29,fr30,fr86,fr383,fr384,fr385,fr412,fr14,fr53,fr388,fr378],[-5259212165,21657638360,1087290180,229832697,4045313840,5186246480,19031677400,5877941085,8111768480,631929020,674218640,8832267490,49698303,8406281200,5777208180,7177520390,20]⟩,⟨[fr381,fr1,fr41,fr394,fr382,fr407,fr6,fr20,fr29,fr11,fr86,fr13,fr383,fr384,fr14,fr318,fr378],[-1051842433,2936463360,37317636,852997732,217458036,55906200,809062768,909764560,596443636,2340019724,1622353696,330949420,126385804,134843728,1681256240,1677186000,4]⟩,⟨[fr391,fr41,fr377,fr382,fr397,fr6,fr20,fr29,fr30,fr86,fr383,fr384,fr385,fr412,fr14,fr388,fr378],[-1051842433,1155441636,3648307732,217458036,39134340,809062768,1745581840,2414782996,1340360940,1622353696,126385804,134843728,1766453498,16771860,1681256240,1435504078,4]⟩,⟨[fr391,fr1,fr377,fr382,fr403,fr6,fr29,fr86,fr383,fr384,fr385,fr412,fr14,fr53,fr69,fr388,fr378],[-5259212165,4301857670,12464330480,1087290180,229832697,4045313840,15716310605,8111768480,631929020,674218640,4530409820,49698303,8406281200,5777208180,3610163065,2875662720,20]⟩,⟨[fr381,fr41,fr394,fr382,fr395,fr6,fr29,fr30,fr86,fr383,fr384,fr385,fr14,fr318,fr413,fr388,fr378],[-1051842433,1155441636,3334578812,217458036,55906200,809062768,1296658996,1781365720,1622353696,126385804,134843728,1766453498,1681256240,559062000,1990914920,1435504078,4]⟩,⟨[fr381,fr1,fr41,fr394,fr382,fr407,fr6,fr20,fr11,fr86,fr13,fr383,fr384,fr14,fr318,fr413,fr378],[-1051842433,3532906996,37317636,256554096,217458036,55906200,809062768,909764560,3532906996,1622353696,330949420,126385804,134843728,1681256240,1677186000,596443636,4]⟩,⟨[fr391,fr18,fr377,fr382,fr397,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr412,fr14,fr402,fr388,fr378],[-1051842433,1155441636,3463388428,217458036,39134340,809062768,1375743232,2414782996,1622353696,126385804,134843728,1766453498,16771860,1681256240,184919304,1435504078,4]⟩,⟨[fr381,fr1,fr18,fr394,fr382,fr398,fr6,fr20,fr11,fr86,fr13,fr383,fr384,fr14,fr318,fr413,fr378],[-1051842433,2414782996,1155441636,1225641732,217458036,9317700,809062768,1729815832,1296658996,1622353696,330949420,126385804,134843728,1681256240,372708000,1863604000,4]⟩,⟨[fr391,fr18,fr377,fr382,fr404,fr6,fr20,fr29,fr86,fr383,fr384,fr385,fr412,fr14,fr402,fr388,fr378],[-1051842433,1155441636,3463388428,217458036,39134340,809062768,1375743232,2414782996,1622353696,126385804,134843728,1766453498,16771860,1681256240,184919304,1435504078,4]⟩,⟨[fr391,fr1,fr377,fr382,fr405,fr6,fr29,fr86,fr383,fr384,fr385,fr412,fr14,fr53,fr69,fr388,fr378],[-99925031135,95525257550,223032317300,20658513420,689498091,76860962960,292864084070,154123601120,12006651380,12810154160,72287824760,1174100454,159719342800,109766955420,60548953840,40847629860,380]⟩,⟨[fr381,fr1,fr18,fr394,fr382,fr396,fr6,fr20,fr11,fr86,fr13,fr383,fr384,fr14,fr318,fr413,fr378],[-1051842433,2414782996,1155441636,1411995732,217458036,55906200,809062768,2102523832,1296658996,1622353696,330949420,126385804,134843728,1681256240,559062000,1677250000,4]⟩,⟨[fr391,fr1,fr377,fr382,fr406,fr6,fr29,fr86,fr383,fr384,fr385,fr412,fr14,fr53,fr69,fr388,fr378],[-210368486600,172074306800,498573219200,43491607200,689498091,161812553600,633249078140,324470739200,25277160800,26968745600,181216392800,2907262908,336251248000,231088327200,139809868660,115026508800,800]⟩,⟨[fr391,fr414,fr1,fr341,fr377,fr382,fr6,fr20,fr29,fr30,fr86,fr383,fr384,fr34,fr415,fr14,fr378],[-1378304073,29075045,61894424,442761820,7284263572,217458036,809062768,8428602552,1073235723,2284955088,1622353696,126385804,134843728,626729569,82737355,1681256240,4]⟩,⟨[fr391,fr414,fr1,fr41,fr18,fr382,fr20,fr86,fr379,fr383,fr380,fr416,fr417,fr14,fr402,fr69,fr378],[-4629380818,422662335,11095145118,17213250027,1530933119,1304748216,695621822,9734122176,4854376608,758314824,809062368,422662335,82737355,10087537440,21017595042,4292730888,24]⟩,⟨[fr414,fr1,fr41,fr18,fr382,fr6,fr20,fr86,fr383,fr380,fr418,fr416,fr417,fr14,fr402,fr69,fr378],[422662335,11095145118,17213250027,1530933119,1304748216,4854376608,695621822,9734122176,758314824,809062368,4629380818,422662335,82737355,10087537440,21017595042,4292730888,24]⟩,⟨[fr421,fr414,fr41,fr376,fr430,fr392,fr382,fr422,fr6,fr86,fr384,fr385,fr14,fr83,fr46,fr388,fr378],[5931906427,335437200,2277889976,3201058132,25922372240,13128904720,652374108,379157412,2427188304,4867061088,404531184,5299360494,1842710588,5037303276,13898567008,4306512234,12]⟩,⟨[fr421,fr376,fr430,fr392,fr382,fr422,fr5,fr6,fr86,fr384,fr385,fr401,fr14,fr83,fr46,fr388,fr378],[5931906427,2530183732,31289367440,13128904720,652374108,379157412,2418230824,2427188304,4867061088,404531184,5299360494,167718600,2513584988,9998690852,15673301184,4306512234,12]⟩,⟨[fr421,fr376,fr430,fr392,fr382,fr422,fr5,fr6,fr86,fr384,fr385,fr410,fr14,fr83,fr46,fr388,fr378],[6910264927,3089245732,34084677440,10333594720,652374108,379157412,1300106824,2427188304,4867061088,404531184,5299360494,167718600,1954522988,7762442852,15673301184,4306512234,12]⟩,⟨[fr421,fr376,fr430,fr392,fr382,fr422,fr5,fr6,fr86,fr384,fr385,fr412,fr14,fr83,fr46,fr388,fr378],[7050030427,3648307732,33525615440,10892656720,652374108,379157412,181982824,2427188304,4867061088,404531184,5299360494,167718600,1395460988,5526194852,15673301184,4306512234,12]⟩,⟨[fr421,fr382,fr422,fr5,fr6,fr86,fr96,fr97,fr384,fr424,fr415,fr14,fr83,fr99,fr46,fr432,fr378],[139765500,54364509,31596451,382013991,202265692,405588424,1566270684,139765500,33710932,324164749,27953100,420314060,1676618815,2169966433,912060933,29075045,1]⟩,⟨[fr438,fr18,fr114,fr422,fr5,fr7,fr12,fr13,fr379,fr439,fr440,fr441,fr14,fr99,fr46,fr442],[33710932,1286172499,390446316,54364509,1120396941,202265692,27953100,82737355,1354136556,31596451,883226749,405588424,420314060,492780433,300625632,1]⟩,⟨[fr447,fr18,fr114,fr422,fr448,fr7,fr12,fr13,fr379,fr439,fr449,fr385,fr440,fr441,fr14,fr46,fr442],[1971121732,1989306696,10245632156,652374108,492780433,2427188304,335437200,816303844,20191882136,379157412,404531184,176544416,12569842720,4867061088,3072646988,3607507584,12]⟩,⟨[fr451,fr452,fr447,fr122,fr114,fr5,fr7,fr8,fr12,fr379,fr439,fr449,fr385,fr441,fr14,fr453,fr442],[-492780433,7229421968,1971121732,3621914384,8613024468,14202450408,2427188304,652374108,335437200,392617448,379157412,404531184,992848260,4867061088,3072646988,5340420752,12]⟩]
private theorem frk16007:FQ.allOk 16 frc16007=true:=by decide +kernel
@[reducible] private noncomputable def frc16008:List FQ.C:=[⟨[fr473,fr462,fr447,fr4,fr5,fr7,fr86,fr12,fr13,fr474,fr163,fr34,fr385,fr475,fr476,fr14,fr442],[4907432196,-985560866,985560866,1803753792,2064081365,1213594152,2433530544,167718600,171053634,202265592,3058734713,1422432855,325370496,189578706,326187054,1536323494,6]⟩,⟨[fr538,fr539,fr41,fr3,fr540,fr7,fr20,fr30,fr12,fr13,fr541,fr542,fr50,fr38,fr14,fr52,fr535],[-3085602523,1352458630,56485443542,15035995408,159371580,661361780,81409513186,68657635212,1341281628,88384916,73109164,110226896,1352458630,1352458630,2076644696,1099622686,4]⟩,⟨[fr538,fr1,fr41,fr540,fr6,fr7,fr20,fr29,fr11,fr12,fr541,fr542,fr43,fr14,fr44,fr45,fr535],[-1121308880,1255144190,1796571441,119528685,189626958,496021335,445918942,110656885,481600435,1005961221,54831873,82670172,22096229,1557483522,2127887136,2459330571,3]⟩,⟨[fr538,fr41,fr3,fr540,fr7,fr20,fr29,fr30,fr12,fr541,fr542,fr50,fr51,fr14,fr52,fr53,fr535],[-822609843,1069654848,4162956588,159371580,661361780,3363797692,1821068100,1237311358,1341281628,73109164,110226896,1352458630,44192458,2076644696,1099622686,441924580,4]⟩,⟨[fr538,fr41,fr3,fr540,fr54,fr7,fr20,fr29,fr30,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr535],[-822609843,1511579428,4162956588,159371580,44192458,661361780,3805722272,937218940,3667896548,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,4]⟩,⟨[fr538,fr41,fr3,fr540,fr55,fr7,fr20,fr29,fr30,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr535],[-822609843,1511579428,2395258268,159371580,44192458,661361780,1154174792,1821068100,1016349068,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,4]⟩,⟨[fr538,fr41,fr49,fr3,fr540,fr57,fr7,fr20,fr29,fr30,fr12,fr541,fr542,fr50,fr14,fr52,fr535],[-822609843,1511579428,662886870,2837182848,159371580,44192458,661361780,2038023952,1158181230,2342122808,1341281628,73109164,110226896,1352458630,2076644696,1099622686,4]⟩,⟨[fr538,fr41,fr3,fr540,fr58,fr7,fr20,fr29,fr30,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr535],[-2467829529,4534738284,7185774804,478114740,22096229,1984085340,3462524376,5463204300,3490971784,4023844884,219327492,330680688,4057375890,6229934088,3298868058,883849160,12]⟩,⟨[fr538,fr41,fr3,fr540,fr59,fr7,fr20,fr29,fr30,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr535],[-4935659058,9069476568,16139247928,956229480,22096229,3968170680,10460445392,10926408600,8749641888,8047689768,438654984,661361376,8114751780,12459868176,6597736116,883849160,24]⟩,⟨[fr538,fr1,fr3,fr540,fr5,fr6,fr7,fr29,fr11,fr12,fr541,fr542,fr61,fr14,fr53,fr62,fr535],[-822609843,1946400638,627559948,159371580,698043472,252835944,661361780,3410064102,1187884016,1341281628,73109164,110226896,44192458,2076644696,1325773740,1421339492,4]⟩,⟨[fr538,fr18,fr3,fr540,fr54,fr7,fr20,fr29,fr30,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr535],[-822609843,1511579428,4162956588,159371580,44192458,661361780,3805722272,937218940,2156317120,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,4]⟩,⟨[fr538,fr18,fr3,fr540,fr55,fr7,fr20,fr29,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr62,fr535],[-822609843,1511579428,2395258268,159371580,44192458,661361780,1154174792,1821068100,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,495230360,4]⟩,⟨[fr538,fr18,fr3,fr540,fr57,fr7,fr20,fr29,fr12,fr541,fr542,fr50,fr61,fr14,fr52,fr62,fr535],[-822609843,1069654848,2395258268,159371580,22096229,661361780,712250212,2262992680,1341281628,73109164,110226896,1352458630,22096229,2076644696,1099622686,605711505,4]⟩,⟨[fr538,fr18,fr3,fr540,fr58,fr7,fr20,fr29,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr62,fr535],[-2467829529,4534738284,7185774804,478114740,22096229,1984085340,3462524376,5463204300,4023844884,219327492,330680688,4057375890,6229934088,3298868058,883849160,1043766500,12]⟩,⟨[fr538,fr18,fr3,fr540,fr59,fr7,fr20,fr29,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr62,fr535],[-4935659058,9069476568,16139247928,956229480,22096229,3968170680,10460445392,10926408600,8047689768,438654984,661361376,8114751780,12459868176,6597736116,883849160,319834680,24]⟩,⟨[fr538,fr1,fr3,fr540,fr5,fr6,fr7,fr20,fr11,fr12,fr541,fr542,fr61,fr14,fr67,fr46,fr535],[-822609843,2704917260,627559948,159371580,698043472,252835944,661361780,1517033244,2704917260,1341281628,73109164,110226896,44192458,2076644696,1325773740,662822870,4]⟩,⟨[fr538,fr41,fr49,fr3,fr540,fr7,fr20,fr29,fr30,fr12,fr541,fr542,fr50,fr68,fr14,fr52,fr535],[-822609843,1511579428,662886870,2837182848,159371580,661361780,2038023952,1158181230,353462198,1341281628,73109164,110226896,1352458630,44192458,2076644696,1099622686,4]⟩,⟨[fr538,fr540,fr60,fr7,fr29,fr12,fr541,fr542,fr50,fr70,fr14,fr52,fr53,fr83,fr69,fr40,fr535],[-4113049215,796857900,154108862,3306808900,6760287380,6706408140,365545820,551134480,6762293150,66853428,10383223480,5498113430,6889362860,28821783100,13041601600,12792371580,20]⟩,⟨[fr538,fr41,fr3,fr540,fr54,fr7,fr20,fr30,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr69,fr535],[-822609843,1511579428,4162956588,159371580,44192458,661361780,3805722272,4605115488,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,937218940,4]⟩,⟨[fr538,fr41,fr3,fr540,fr55,fr7,fr20,fr30,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr69,fr535],[-822609843,1511579428,2395258268,159371580,44192458,661361780,1154174792,2837417168,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,1821068100,4]⟩,⟨[fr538,fr18,fr3,fr540,fr57,fr7,fr20,fr29,fr30,fr12,fr541,fr542,fr50,fr70,fr14,fr52,fr535],[-9048708273,15301599968,29883237588,1753087380,353539664,7274979580,18440942252,20031749100,1844221610,14754097908,804200804,1212495856,14877044930,132577374,22843091656,12095849546,44]⟩,⟨[fr538,fr41,fr3,fr540,fr58,fr7,fr20,fr30,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr69,fr535],[-2467829529,4534738284,7185774804,478114740,22096229,1984085340,3462524376,8954176084,4023844884,219327492,330680688,4057375890,6229934088,3298868058,883849160,5463204300,12]⟩,⟨[fr538,fr18,fr3,fr540,fr59,fr7,fr20,fr29,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr69,fr535],[-4935659058,9069476568,16139247928,956229480,22096229,3968170680,10460445392,10606573920,8047689768,438654984,661361376,8114751780,12459868176,6597736116,883849160,319834680,24]⟩,⟨[fr538,fr540,fr63,fr7,fr29,fr12,fr541,fr542,fr50,fr70,fr14,fr52,fr53,fr83,fr69,fr40,fr535],[-4113049215,796857900,154108862,3306808900,6760287380,6706408140,365545820,551134480,6762293150,66853428,10383223480,5498113430,6889362860,25739605860,16123778840,6628017100,20]⟩]
private theorem frk16008:FQ.allOk 16 frc16008=true:=by decide +kernel
@[reducible] private noncomputable def frc16009:List FQ.C:=[⟨[fr538,fr41,fr3,fr540,fr57,fr7,fr20,fr30,fr12,fr541,fr542,fr50,fr70,fr14,fr52,fr69,fr535],[-9048708273,15301599968,29883237588,1753087380,353539664,7274979580,18440942252,37177570678,14754097908,804200804,1212495856,14877044930,132577374,22843091656,12095849546,20031749100,44]⟩,⟨[fr538,fr41,fr3,fr540,fr59,fr7,fr20,fr30,fr12,fr541,fr542,fr50,fr14,fr52,fr44,fr69,fr535],[-4935659058,9069476568,16139247928,956229480,22096229,3968170680,10460445392,19676050488,8047689768,438654984,661361376,8114751780,12459868176,6597736116,883849160,10926408600,24]⟩,⟨[fr538,fr41,fr3,fr540,fr64,fr7,fr20,fr30,fr12,fr541,fr542,fr50,fr70,fr14,fr52,fr69,fr535],[-9048708273,15301599968,29883237588,1753087380,353539664,7274979580,18440942252,37177570678,14754097908,804200804,1212495856,14877044930,132577374,22843091656,12095849546,20031749100,44]⟩,⟨[fr538,fr540,fr65,fr7,fr29,fr12,fr541,fr542,fr50,fr70,fr14,fr52,fr53,fr83,fr69,fr40,fr535],[-102826230375,19921447500,616435448,82670222500,174400994670,167660203500,9138645500,13778362000,169057328750,1825444562,259580587000,137452835750,170692982880,643490146500,394618483590,153371718540,500]⟩,⟨[fr538,fr540,fr66,fr7,fr29,fr12,fr541,fr542,fr50,fr70,fr14,fr52,fr53,fr83,fr69,fr40,fr535],[-53469639795,10359152700,154108862,42988515700,87113191630,87183305820,4752095660,7164748240,87909810950,1023203426,134981905240,71475474590,88020628560,334614876180,207297491990,86164222300,260]⟩,⟨[fr538,fr543,fr84,fr85,fr540,fr5,fr6,fr7,fr86,fr12,fr151,fr541,fr542,fr70,fr14,fr89,fr535],[-822609843,3535396640,5147921172,3995300078,159371580,1325603420,252835944,661361780,1140138372,1341281628,7751723008,73109164,110226896,44192458,2076644696,2704917260,4]⟩,⟨[fr538,fr1,fr540,fr60,fr5,fr6,fr7,fr29,fr11,fr30,fr12,fr541,fr542,fr14,fr44,fr91,fr535],[-822609843,3015885166,159371580,44192458,2651377160,252835944,661361780,2084290362,3326853072,1009245698,1341281628,73109164,110226896,2076644696,441924580,4162956588,4]⟩,⟨[fr538,fr1,fr540,fr63,fr5,fr6,fr7,fr20,fr29,fr11,fr12,fr541,fr542,fr14,fr44,fr91,fr535],[-822609843,2890488628,159371580,44192458,883678840,252835944,661361780,633056084,1325837740,3076059996,1341281628,73109164,110226896,2076644696,441924580,2395258268,4]⟩,⟨[fr538,fr1,fr540,fr64,fr5,fr6,fr7,fr28,fr29,fr11,fr30,fr12,fr541,fr542,fr14,fr91,fr535],[-822609843,2573960586,159371580,44192458,1325603420,252835944,661361780,1325773740,758516622,2443003912,567321118,1341281628,73109164,110226896,2076644696,4162956588,4]⟩,⟨[fr538,fr1,fr540,fr65,fr5,fr6,fr7,fr20,fr29,fr11,fr12,fr541,fr542,fr14,fr44,fr91,fr535],[-2467829529,8229541304,478114740,22096229,2651036520,758507832,1984085340,1015319092,4419437800,8344330828,4023844884,219327492,330680688,6229934088,883849160,7185774804,12]⟩,⟨[fr538,fr1,fr540,fr66,fr5,fr6,fr7,fr20,fr29,fr11,fr12,fr541,fr542,fr14,fr44,fr91,fr535],[-4935659058,16459082608,956229480,22096229,7069771360,1517015664,3968170680,2030638184,10606573920,16688661656,8047689768,438654984,661361376,12459868176,883849160,16139247928,24]⟩,⟨[fr538,fr1,fr540,fr60,fr6,fr7,fr29,fr11,fr30,fr12,fr541,fr542,fr72,fr14,fr53,fr40,fr535],[-4113049215,14188046790,796857900,131824386,1264179720,3306808900,7396600270,14851507280,143643770,6706408140,365545820,551134480,89137904,10383223480,7557897140,11900992540,20]⟩,⟨[fr538,fr41,fr3,fr540,fr57,fr7,fr20,fr29,fr30,fr12,fr541,fr542,fr50,fr72,fr14,fr52,fr535],[-4113049215,7557897140,14185914240,796857900,154673603,3306808900,10190119760,9105340500,8727623125,6706408140,365545820,551134480,6762293150,66288687,10383223480,5498113430,20]⟩,⟨[fr538,fr1,fr540,fr63,fr6,fr7,fr20,fr29,fr11,fr12,fr541,fr542,fr72,fr14,fr53,fr40,fr535],[-4113049215,16680890740,796857900,131824386,1264179720,3306808900,7622175620,7540244040,19837195180,6706408140,365545820,551134480,89137904,10383223480,7557897140,6628017100,20]⟩,⟨[fr538,fr41,fr3,fr540,fr64,fr7,fr20,fr29,fr30,fr12,fr541,fr542,fr50,fr72,fr14,fr52,fr535],[-4113049215,7557897140,14185914240,796857900,154673603,3306808900,10190119760,9105340500,8727623125,6706408140,365545820,551134480,6762293150,66288687,10383223480,5498113430,20]⟩,⟨[fr538,fr1,fr540,fr65,fr6,fr7,fr20,fr29,fr11,fr12,fr541,fr542,fr72,fr14,fr53,fr40,fr535],[-78147935085,312323070550,15140300100,395473158,24019414680,62829369100,135593629760,147878490270,367679001400,127421754660,6945370580,10471555120,1825444562,197281246120,143600045660,118022861740,380]⟩,⟨[fr538,fr1,fr540,fr66,fr6,fr7,fr20,fr29,fr11,fr12,fr541,fr542,fr72,fr14,fr53,fr40,fr535],[-82260984300,332299570940,15937158000,197736579,25283594400,66136178000,149807024680,152123124660,394107415880,134128162800,7310916400,11022689600,2046406852,207664469600,151157942800,132560342000,400]⟩,⟨[fr538,fr26,fr1,fr18,fr3,fr540,fr7,fr28,fr20,fr29,fr30,fr12,fr541,fr542,fr35,fr14,fr535],[-1063126983,25175930,1036413700,170795274,5606059428,159371580,661361780,341220860,8307820358,303620120,2767431620,1341281628,73109164,110226896,63208986,2076644696,4]⟩,⟨[fr538,fr26,fr1,fr41,fr341,fr3,fr540,fr20,fr29,fr30,fr12,fr536,fr541,fr537,fr544,fr14,fr535],[-1199188838,113560846,2660993963,6072538612,113560846,5649728088,318743160,12511701216,1030417453,6064296773,2682563256,1322723560,146218328,220453792,21069662,4153289392,8]⟩,⟨[fr26,fr1,fr41,fr341,fr3,fr540,fr7,fr20,fr29,fr30,fr12,fr541,fr537,fr545,fr544,fr14,fr535],[113560846,2660993963,6072538612,113560846,5649728088,318743160,1322723560,12511701216,1030417453,6064296773,2682563256,146218328,220453792,1199188838,21069662,4153289392,8]⟩,⟨[fr548,fr2,fr224,fr49,fr540,fr549,fr5,fr7,fr12,fr13,fr542,fr50,fr14,fr52,fr83,fr46,fr535],[1475576403,503803036,6417440592,3208720296,159371580,73109164,2174080584,661361780,1341281628,88384916,110226896,1352458630,1572841660,1099622686,3132709028,4216262368,4]⟩,⟨[fr548,fr2,fr224,fr49,fr540,fr549,fr5,fr7,fr12,fr542,fr50,fr61,fr14,fr52,fr83,fr46,fr535],[2268605177,976666844,12056746078,5034042734,239057370,109663746,35071442,992042670,2011922442,165340344,2028687945,66288687,2138300200,1649434029,3815214382,5992950117,6]⟩,⟨[fr548,fr41,fr2,fr224,fr49,fr540,fr549,fr7,fr12,fr542,fr50,fr70,fr14,fr52,fr83,fr46,fr535],[5310578369,813706276,2395258268,26323115056,7858462568,478114740,219327492,1984085340,4023844884,330680688,4057375890,132577374,3834675820,3298868058,5049024168,11172193958,12]⟩,⟨[fr548,fr41,fr2,fr224,fr49,fr540,fr549,fr7,fr12,fr542,fr50,fr72,fr14,fr52,fr83,fr46,fr535],[903509919,282925906,472863808,4313531746,1383397858,79685790,36554582,330680890,670640814,55113448,676229315,22096229,565458540,549811343,399579448,1714724133,2]⟩]
private theorem frk16009:FQ.allOk 16 frc16009=true:=by decide +kernel
@[reducible] private noncomputable def frc16010:List FQ.C:=[⟨[fr548,fr540,fr549,fr5,fr7,fr12,fr96,fr97,fr542,fr550,fr35,fr14,fr98,fr83,fr99,fr46,fr535],[219545797,79685790,36554582,304829278,330680890,670640814,2496717984,220962290,55113448,468609470,44192458,1038322348,50351860,2573960586,3407252034,1418559424,2]⟩,⟨[fr2,fr18,fr114,fr549,fr128,fr8,fr13,fr536,fr557,fr561,fr50,fr119,fr558,fr14,fr105,fr46,fr559],[503803036,1034639712,2098069316,159371580,128783745,661361780,88384916,5248528964,73109164,110226896,252835944,3208720296,1341281628,1572841660,101176056,1141482536,4]⟩,⟨[fr563,fr564,fr2,fr122,fr114,fr5,fr6,fr8,fr9,fr13,fr557,fr561,fr50,fr558,fr14,fr130,fr559],[-128783745,2039808668,503803036,898326132,2234382896,3072406716,17568762,661361780,159371580,88384916,73109164,110226896,235267182,1341281628,1572841660,1168911628,4]⟩,⟨[fr579,fr131,fr4,fr5,fr6,fr8,fr29,fr12,fr13,fr580,fr34,fr581,fr582,fr14,fr83,fr99,fr559],[627548314,-2832986,285370634,125695551,63208986,165340445,384355479,335320407,22096229,27556724,6503202,18277291,39842895,519161174,1286980293,377852277,1]⟩,⟨[fr579,fr84,fr131,fr2,fr5,fr6,fr8,fr12,fr13,fr151,fr580,fr581,fr582,fr14,fr89,fr46,fr559],[627548314,783177257,-128783745,125950759,543520146,63208986,165340445,335320407,22096229,802180074,27556724,18277291,39842895,393210415,676229315,285370634,1]⟩,⟨[fr872,fr539,fr1,fr3,fr873,fr7,fr28,fr20,fr29,fr30,fr12,fr13,fr874,fr875,fr35,fr14,fr869],[-21294116247,1637623540,18616138135,143505861508,2524734422,8600,5680582225,178200232906,3979726605,288458274316,13457892750,1386550093,2217124634,3666542060,808591737,8934067774,86]⟩,⟨[fr872,fr539,fr2,fr18,fr873,fr7,fr20,fr30,fr12,fr13,fr874,fr875,fr50,fr52,fr44,fr45,fr869],[-7127011131,1261680498,415538036,48848488784,117429508,400,43717907608,6873573170,625948500,102099620,103122076,170536840,1053911480,903475808,16136005082,17397685580,4]⟩,⟨[fr872,fr539,fr3,fr873,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr51,fr14,fr52,fr44,fr869],[-10236690397,12741944,69107687604,1233009834,4200,56171215248,665736992,130725417629,6572459250,1082781798,1790636820,11066070540,536023005,4363149378,9486495984,5347488106,42]⟩,⟨[fr872,fr539,fr3,fr873,fr60,fr7,fr29,fr30,fr12,fr874,fr875,fr50,fr14,fr52,fr44,fr40,fr869],[-10236690397,12741944,41022079980,1233009834,536023005,4200,665736992,126760845230,6572459250,1082781798,1790636820,11066070540,4363149378,9486495984,5347488106,28085607624,42]⟩,⟨[fr872,fr539,fr3,fr873,fr63,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr14,fr52,fr44,fr869],[-10236690397,12741944,47666767404,1233009834,536023005,4200,24009834948,11386197092,122685072554,6572459250,1082781798,1790636820,11066070540,4363149378,9486495984,5347488106,42]⟩,⟨[fr872,fr539,fr3,fr873,fr64,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr61,fr14,fr52,fr869],[-312326943765,4210994070,1459020367580,36696721250,7906349578,125000,795311572660,492145695300,3652498880785,195608906250,32225648750,53292762500,329347337500,8046716047,129855636250,282336190000,1250]⟩,⟨[fr872,fr539,fr3,fr873,fr65,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr14,fr52,fr44,fr869],[-20473380794,25483888,95333534808,2466019668,178674335,8400,48019669896,22772394184,248943631808,13144918500,2165563596,3581273640,22132141080,8726298756,18972991968,7121489512,84]⟩,⟨[fr872,fr539,fr3,fr873,fr66,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr14,fr52,fr44,fr869],[-40946761588,50967776,204961016416,4932039336,178674335,16800,124627233392,45544788368,512181210416,26289837000,4331127192,7162547280,44264282160,17452597512,37945983936,7096005624,168]⟩,⟨[fr872,fr539,fr49,fr3,fr873,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr68,fr14,fr52,fr869],[-10236690397,12741944,8046716047,53014255510,1233009834,4200,34704811160,3339481045,114631985535,6572459250,1082781798,1790636820,11066070540,536023005,4363149378,9486495984,42]⟩,⟨[fr872,fr539,fr3,fr873,fr60,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr14,fr52,fr44,fr869],[-10236690397,12741944,69107687604,1233009834,536023005,4200,56171215248,665736992,154846452854,6572459250,1082781798,1790636820,11066070540,4363149378,9486495984,5347488106,42]⟩,⟨[fr872,fr539,fr3,fr873,fr64,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr70,fr14,fr52,fr869],[-1131262175525,5230349590,5700160808380,135337507970,42741473931,461000,3571696465460,1242107141720,14390638319470,721405646250,118848192590,196543708100,1214632980700,16093432094,478907586490,1041255868720,4610]⟩,⟨[fr872,fr539,fr3,fr873,fr64,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr72,fr14,fr52,fr869],[-511834519850,637097200,2650712775500,61650491700,18754434203,210000,1735240558000,569309854600,6575548815885,328622962500,54139089900,89531841000,553303527000,8046716047,218157468900,474324799200,2100]⟩,⟨[fr872,fr26,fr341,fr3,fr873,fr5,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr34,fr35,fr14,fr869],[-483534171,32245351,126267646,3267278608,58714754,7541471,200,3264458202,305308920,6199492590,312974250,51561038,85268420,243531976,18804459,207769018,2]⟩,⟨[fr872,fr1,fr18,fr341,fr3,fr873,fr7,fr20,fr30,fr12,fr874,fr875,fr35,fr43,fr38,fr14,fr869],[-1579583917,304480920,20668083,662879610,10369989168,176144262,600,11843387889,19535602736,938922750,154683114,255805260,56413377,32245351,102867540,623307054,6]⟩,⟨[fr872,fr1,fr18,fr114,fr873,fr6,fr7,fr11,fr30,fr12,fr874,fr875,fr43,fr14,fr44,fr45,fr869],[-3283292029,1630240140,1455042636,5473577064,176144262,225653508,600,5572322904,10303328198,938922750,154683114,255805260,51049810,623307054,7553442018,8319189168,6]⟩,⟨[fr872,fr3,fr873,fr5,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr51,fr14,fr52,fr44,fr869],[-486247929,3283561156,58714754,25483888,200,2660257552,32915280,6217132017,312974250,51561038,85268420,526955740,25524905,207769018,451737904,255249050,2]⟩,⟨[fr872,fr3,fr873,fr60,fr5,fr7,fr29,fr30,fr12,fr874,fr875,fr50,fr14,fr52,fr44,fr40,fr869],[-486247929,1953432380,58714754,25524905,25483888,200,32915280,6035623966,312974250,51561038,85268420,526955740,207769018,451737904,255249050,1330128776,2]⟩,⟨[fr872,fr3,fr873,fr63,fr5,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr14,fr52,fr44,fr869],[-486247929,2262564956,58714754,25524905,25483888,200,1128763252,543413380,5834258442,312974250,51561038,85268420,526955740,207769018,451737904,255249050,2]⟩,⟨[fr872,fr3,fr873,fr64,fr5,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr61,fr14,fr52,fr869],[-972495858,4525129912,117429508,25524905,561465876,400,2257526504,1597324860,11540892359,625948500,103122076,170536840,1053911480,25524905,415538036,903475808,4]⟩]
private theorem frk16010:FQ.allOk 16 frc16010=true:=by decide +kernel
@[reducible] private noncomputable def frc16011:List FQ.C:=[⟨[fr872,fr3,fr873,fr65,fr5,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr14,fr52,fr44,fr869],[-2917487574,13575389736,352288524,25524905,152903328,1200,6772579512,3260480280,35516048752,1877845500,309366228,511610520,3161734440,1246614108,2710427424,1020996200,12]⟩,⟨[fr872,fr3,fr873,fr66,fr5,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr14,fr52,fr44,fr869],[-5834975148,29192771872,704577048,25524905,305806656,2400,17629143824,6520960560,73074089904,3755691000,618732456,1023221040,6323468880,2493228216,5420854848,1020996200,24]⟩,⟨[fr872,fr49,fr3,fr873,fr7,fr28,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr68,fr14,fr52,fr869],[-486247929,370131631,2543297894,58714754,200,25483888,1690229128,122313973,5476868755,312974250,51561038,85268420,526955740,25524905,207769018,451737904,2]⟩,⟨[fr872,fr3,fr873,fr60,fr5,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr14,fr52,fr44,fr869],[-486247929,3283561156,58714754,25524905,25483888,200,2660257552,32915280,7365752742,312974250,51561038,85268420,526955740,207769018,451737904,255249050,2]⟩,⟨[fr872,fr3,fr873,fr64,fr5,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr70,fr14,fr52,fr869],[-5348727219,26930206916,645862294,204199240,1046069918,2200,16500380572,5977547180,68388452187,3442716750,567171418,937952620,5796513140,76574715,2285459198,4969116944,22]⟩,⟨[fr872,fr543,fr84,fr873,fr5,fr6,fr7,fr30,fr12,fr151,fr874,fr875,fr70,fr14,fr89,fr308,fr869],[-486247929,2041992400,3396366660,58714754,2543297894,75217836,200,2933570861,312974250,4847970736,51561038,85268420,25524905,207769018,1053911480,220572556,2]⟩,⟨[fr872,fr3,fr873,fr64,fr5,fr7,fr20,fr29,fr30,fr12,fr874,fr875,fr50,fr72,fr14,fr52,fr869],[-972495858,5035628012,117429508,35734867,50967776,400,3278522704,1086826760,12510838749,625948500,103122076,170536840,1053911480,15314943,415538036,903475808,4]⟩,⟨[fr872,fr543,fr84,fr873,fr5,fr6,fr7,fr30,fr12,fr151,fr874,fr875,fr72,fr14,fr89,fr308,fr869],[-486247929,1786743350,3396366660,58714754,2543297894,75217836,200,2933570861,312974250,4847970736,51561038,85268420,25524905,207769018,1053911480,731070656,2]⟩,⟨[fr872,fr26,fr1,fr341,fr3,fr873,fr6,fr20,fr29,fr30,fr12,fr13,fr870,fr874,fr871,fr14,fr869],[-13659505893,1863277048,19864181248,1863277048,97698199384,2524734422,3234366948,90944271932,18000904200,240081350128,13457892750,331864782,8600,2217124634,3666542060,8934067774,86]⟩,⟨[fr539,fr18,fr3,fr873,fr7,fr20,fr30,fr12,fr13,fr874,fr879,fr880,fr50,fr38,fr14,fr52,fr869],[526955740,20795819772,7021624256,58714754,200,31442701624,10354526332,312974250,51049810,51561038,85268420,1284910359,526955740,526955740,207769018,451737904,2]⟩,⟨[fr18,fr3,fr873,fr7,fr28,fr20,fr29,fr30,fr12,fr874,fr879,fr880,fr50,fr43,fr14,fr52,fr869],[2220789786,8319189168,176144262,600,765747150,8670068142,98745840,16992277226,938922750,154683114,255805260,1203494737,1580867220,51049810,623307054,1355213712,6]⟩,⟨[fr26,fr1,fr3,fr873,fr5,fr7,fr28,fr20,fr29,fr30,fr12,fr874,fr879,fr880,fr35,fr14,fr869],[32245351,432933445,3267278608,58714754,251073447,200,126267646,4004057446,115907451,6632426035,312974250,51561038,85268420,483534171,18804459,207769018,2]⟩,⟨[fr886,fr2,fr122,fr882,fr5,fr19,fr8,fr30,fr13,fr870,fr883,fr50,fr119,fr887,fr99,fr105,fr888],[42634210,243498830,724188010,29357377,989256473,139614321,100,678790158,25524905,1246825943,25780519,37608918,770454570,156487125,145536938,306200966,1]⟩,⟨[fr2,fr122,fr882,fr5,fr19,fr8,fr30,fr13,fr870,fr883,fr889,fr50,fr890,fr119,fr887,fr105,fr888],[1752066856,3180832556,176144262,4480169458,1128759802,600,5237036452,153149430,8063103410,154683114,255805260,225653508,183036791,4913801296,938922750,2710427424,6]⟩,⟨[fr891,fr2,fr122,fr5,fr19,fr8,fr9,fr30,fr13,fr870,fr883,fr889,fr50,fr119,fr887,fr105,fr888],[183036791,1752066856,3180832556,4480169458,1128759802,600,176144262,5237036452,153149430,8063103410,154683114,255805260,225653508,4913801296,938922750,2710427424,6]⟩,⟨[fr905,fr2,fr122,fr4,fr5,fr19,fr6,fr8,fr11,fr30,fr12,fr13,fr906,fr346,fr907,fr902,fr888],[1351710966,692996637,1590416278,2456900648,2240084729,381343110,112826754,300,876033428,5075418874,469461375,76574715,77341557,183036791,88072131,127902630,3]⟩,⟨[fr922,fr905,fr925,fr2,fr122,fr893,fr19,fr6,fr8,fr9,fr20,fr12,fr13,fr923,fr927,fr89,fr888],[-2072427619,5406843864,19581607396,13258138516,16835738016,309366228,12011524408,451307016,1200,352288524,49490092120,1877845500,306298860,511610520,29262014412,6323468880,12]⟩,⟨[fr935,fr905,fr122,fr882,fr5,fr6,fr8,fr10,fr30,fr12,fr13,fr937,fr939,fr14,fr89,fr940,fr888],[-230998879,901140644,3396366660,58714754,7011710564,75217836,200,51561038,2215568012,312974250,51049810,85268420,2805978336,207769018,1053911480,1752066856,2]⟩,⟨[fr935,fr905,fr2,fr122,fr882,fr19,fr6,fr8,fr10,fr20,fr12,fr13,fr937,fr939,fr941,fr89,fr888],[-3013419029,3604562576,15365961476,30805432740,234859016,14534885404,300871344,800,206244152,78683812004,1251897000,204199240,341073680,19581607396,39089617004,4215645920,8]⟩,⟨[fr935,fr905,fr942,fr943,fr2,fr122,fr882,fr5,fr6,fr8,fr10,fr12,fr13,fr937,fr14,fr89,fr888],[470495705,901140644,2510773174,1201514061,147602581,2805956336,58714754,6126095078,75217836,200,51561038,312974250,51049810,85268420,60166437,1053911480,2]⟩,⟨[fr984,fr986,fr2,fr341,fr5,fr19,fr6,fr8,fr28,fr20,fr13,fr870,fr874,fr560,fr887,fr46,fr985],[445918605,7515120018,6791377116,2746287640,8094939792,5505513351,551072310,1500,4768832378,4374594469,383837880,11507594436,555431325,566745453,2156825880,2011276035,15]⟩,⟨[fr26,fr987,fr18,fr122,fr341,fr114,fr5,fr6,fr8,fr874,fr991,fr992,fr887,fr14,fr130,fr566,fr985],[25589192,212057720,1100839122,103561843,25589192,472489952,2223349838,36738154,100,37028755,29727907,150590870,143788392,85724251,234843040,1164337726,1]⟩,⟨[fr26,fr987,fr18,fr122,fr341,fr114,fr5,fr6,fr8,fr988,fr874,fr953,fr887,fr14,fr130,fr566,fr985],[25589192,212057720,1100839122,103561843,25589192,472489952,2223349838,36738154,100,29727907,37028755,150590870,143788392,85724251,234843040,1164337726,1]⟩,⟨[fr2,fr18,fr114,fr882,fr5,fr19,fr6,fr8,fr12,fr13,fr870,fr993,fr346,fr348,fr994,fr46,fr985],[596474916,30598055,1647772584,111086265,647570011,339302163,110214462,300,431365176,76767576,3874185716,89183721,260792506,1252520003,1252520003,402255207,3]⟩]
private theorem frk16011:FQ.allOk 16 frc16011=true:=by decide +kernel
@[reducible] private noncomputable def frc16012:List FQ.C:=[⟨[fr2,fr18,fr114,fr5,fr19,fr6,fr8,fr9,fr12,fr13,fr870,fr995,fr346,fr348,fr996,fr46,fr985],[596474916,30598055,1647772584,647570011,339302163,110214462,300,111086265,431365176,76767576,3874185716,89183721,260792506,1252520003,1252520003,402255207,3]⟩,⟨[fr2,fr18,fr114,fr5,fr19,fr6,fr8,fr12,fr13,fr870,fr997,fr346,fr998,fr348,fr999,fr46,fr985],[596474916,30598055,1647772584,647570011,339302163,110214462,300,431365176,76767576,3874185716,111086265,260792506,89183721,1252520003,1252520003,402255207,3]⟩,⟨[fr1003,fr2,fr114,fr4,fr5,fr19,fr8,fr13,fr909,fr163,fr34,fr50,fr346,fr348,fr887,fr1004,fr985],[89183721,596474916,6219603,402255207,1453047474,339302163,300,76767576,810020592,836075518,509434425,110214462,260792506,378637428,431365176,111086265,3]⟩,⟨[fr891,fr359,fr2,fr122,fr341,fr177,fr360,fr19,fr6,fr8,fr20,fr12,fr13,fr870,fr874,fr1005,fr985],[1167378091,-3411625591,1214595479,1508600121,1098515056,2027887919,2313110535,5326471043,220428924,600,6503058579,862730352,153535152,4551462590,222172530,178367442,6]⟩,⟨[fr918,fr359,fr1008,fr360,fr5,fr19,fr6,fr8,fr20,fr12,fr13,fr870,fr874,fr879,fr920,fr89,fr985],[229808739,-857267422,830344918,857267422,366806464,1543086342,73476308,200,24109470,287576784,51178384,957271980,74057510,59455814,589097284,1098515056,2]⟩,⟨[fr918,fr905,fr359,fr2,fr122,fr341,fr5,fr19,fr8,fr30,fr12,fr13,fr874,fr879,fr921,fr50,fr985],[209693123,184331856,-475781220,1015861162,568214459,475781220,3214445201,758688409,300,741601640,431365176,76767576,111086265,89183721,1712071306,110214462,3]⟩,⟨[fr922,fr359,fr2,fr341,fr360,fr882,fr19,fr6,fr8,fr20,fr11,fr12,fr13,fr870,fr875,fr924,fr985],[1167378091,-5439513510,2723195600,4635003096,804510414,222172530,3817870922,220428924,600,8530946498,10609464120,862730352,153535152,8607238428,178367442,4055775838,6]⟩,⟨[fr922,fr905,fr359,fr925,fr882,fr5,fr6,fr8,fr12,fr13,fr875,fr1014,fr14,fr1015,fr83,fr89,fr985],[-99412486,2093166276,857267422,2129707303,37028755,1812213825,36738154,100,143788392,25589192,29727907,134085069,85724251,857267422,1702480109,549257528,1]⟩,⟨[fr922,fr359,fr1016,fr2,fr882,fr5,fr19,fr6,fr8,fr20,fr12,fr13,fr870,fr875,fr1014,fr89,fr985],[1135582443,-4205569598,4205569598,4259414606,370287550,6201136942,3402172096,367381540,1000,12857334,1437883920,255891920,4624824876,297279070,1340850690,5492575280,10]⟩,⟨[fr922,fr359,fr2,fr882,fr5,fr19,fr8,fr20,fr12,fr13,fr125,fr97,fr870,fr875,fr105,fr46,fr985],[634833756,-2505040006,2263792372,185143775,2698313264,1835171117,500,542768943,718941960,127945960,183690770,2505040006,3116922852,148639535,2746287640,670425345,5]⟩,⟨[fr922,fr543,fr84,fr359,fr2,fr882,fr5,fr19,fr6,fr8,fr12,fr13,fr870,fr875,fr89,fr46,fr985],[634833756,-2505040006,-542768943,-2505040006,2263792372,185143775,2698313264,1835171117,183690770,500,718941960,127945960,3116922852,148639535,2746287640,670425345,5]⟩,⟨[fr935,fr359,fr2,fr5,fr19,fr8,fr9,fr20,fr12,fr13,fr125,fr97,fr870,fr871,fr105,fr46,fr985],[634833756,-2505040006,2263792372,2698313264,1835171117,500,185143775,542768943,718941960,127945960,183690770,2505040006,3116922852,148639535,2746287640,670425345,5]⟩,⟨[fr935,fr543,fr84,fr359,fr2,fr5,fr19,fr6,fr8,fr9,fr12,fr13,fr870,fr871,fr89,fr46,fr985],[634833756,-2505040006,-542768943,-2505040006,2263792372,2698313264,1835171117,183690770,500,185143775,718941960,127945960,3116922852,148639535,2746287640,670425345,5]⟩,⟨[fr366,fr341,fr8,fr28,fr20,fr12,fr870,fr874,fr1017,fr953,fr35,fr1018,fr954,fr14,fr46,fr207,fr985],[647876099,424602836,300,1902863341,24028589813,431365176,1455610100,111086265,89183721,1065913218,76767576,196855842,10952692356,257172753,10323233584,7177856826,3]⟩,⟨[fr905,fr359,fr366,fr26,fr18,fr122,fr341,fr8,fr12,fr874,fr1017,fr1019,fr953,fr14,fr83,fr207,fr985],[2570768228,2950338186,1116450610,76767576,44217224,790962979,475781220,300,431365176,111086265,89183721,110214462,451772610,257172753,1625778936,542674992,3]⟩,⟨[fr905,fr359,fr122,fr8,fr20,fr12,fr874,fr1017,fr955,fr210,fr953,fr35,fr956,fr14,fr957,fr89,fr985],[7289966432,127945960,5278808809,100,3576328700,143788392,37028755,29727907,1957226378,1663860770,1868962123,25589192,65618614,85724251,6054630868,424602836,1]⟩,⟨[fr958,fr905,fr359,fr959,fr5,fr8,fr30,fr12,fr874,fr1017,fr955,fr35,fr956,fr14,fr83,fr89,fr985],[421727679,1269046704,255891920,4529345964,6080990082,200,574452998,287576784,74057510,59455814,586731216,51178384,131237228,171448502,3404960218,849205672,2]⟩,⟨[fr905,fr359,fr26,fr122,fr8,fr20,fr12,fr874,fr1017,fr955,fr210,fr953,fr35,fr14,fr957,fr89,fr985],[75168498864,997237536,262474456,55982462468,1600,28742780724,2300614272,592460080,475646512,23572625596,16778980220,18387327211,146952616,1371588016,59209009452,7318594288,16]⟩,⟨[fr958,fr905,fr359,fr26,fr959,fr5,fr8,fr30,fr12,fr874,fr1017,fr955,fr35,fr14,fr83,fr89,fr985],[323299758,1006572248,124654692,32809307,3085736456,3489054829,200,705690226,287576784,74057510,59455814,849205672,18369077,171448502,3404960218,914824286,2]⟩,⟨[fr905,fr359,fr366,fr26,fr8,fr12,fr97,fr874,fr1017,fr953,fr35,fr1020,fr938,fr14,fr83,fr105,fr985],[165737997320,306012133538,125107641133,752757816,14300,20561740056,84596030877,5295111965,4251090701,44786467530,2906496640,6372430538,121218717282,12258567893,243454655587,62223721180,143]⟩,⟨[fr905,fr359,fr366,fr26,fr1027,fr936,fr8,fr12,fr874,fr1017,fr953,fr35,fr938,fr14,fr83,fr105,fr985],[46086663364,46502204138,15042461258,775822059,806636746,28198676959,3500,5032593720,1296006425,1040476745,6229077738,119799661,11724304207,3000348785,59586803815,18026016870,35]⟩,⟨[fr905,fr359,fr26,fr5,fr8,fr30,fr12,fr874,fr1017,fr939,fr210,fr953,fr35,fr14,fr83,fr105,fr985],[17375807064,623273460,164046535,2016591865,1000,12785660498,1437883920,370287550,297279070,7331764816,3085736456,2240671780,91845385,857242510,17024801090,4574121430,10]⟩,⟨[fr359,fr1035,fr8,fr28,fr20,fr12,fr870,fr874,fr1017,fr50,fr953,fr954,fr14,fr52,fr46,fr207,fr985],[-954946403,25589192,100,954946403,5546375191,143788392,1531261374,37028755,29727907,274628764,99412486,3172849103,85724251,237890610,3306934172,1812213825,1]⟩,⟨[fr905,fr359,fr1036,fr5,fr8,fr30,fr12,fr874,fr1017,fr955,fr50,fr953,fr369,fr14,fr52,fr83,fr985],[1875628654,748498611,620552651,1274840793,100,159280539,143788392,37028755,29727907,913918259,274628764,227358446,12794596,85724251,237890610,1702480109,1]⟩]
private theorem frk16012:FQ.allOk 16 frc16012=true:=by decide +kernel
@[reducible] private noncomputable def frc16013:List FQ.C:=[⟨[fr905,fr543,fr84,fr359,fr5,fr6,fr8,fr12,fr874,fr1017,fr953,fr369,fr14,fr89,fr46,fr207,fr985],[3799049444,947739694,-5994864521,1331577574,1048946167,110214462,300,431365176,111086265,89183721,682075338,38383788,257172753,1647772584,402255207,2775576212,3]⟩,⟨[fr905,fr359,fr366,fr5,fr8,fr12,fr874,fr1017,fr955,fr50,fr210,fr953,fr370,fr14,fr52,fr83,fr985],[5213526774,6138290123,2216691321,134941964,400,575153568,148115020,118911628,222191273,1098515056,72296521,909433784,51178384,342897004,951562440,7833488116,4]⟩,⟨[fr905,fr359,fr366,fr122,fr5,fr8,fr30,fr12,fr874,fr1017,fr50,fr953,fr371,fr372,fr14,fr52,fr985],[1948728268,2685984550,950468066,1702480109,125916704,100,430836176,143788392,37028755,29727907,274628764,355304406,293365608,25589192,85724251,237890610,1]⟩,⟨[fr905,fr359,fr366,fr26,fr122,fr341,fr114,fr5,fr8,fr12,fr988,fr874,fr969,fr35,fr14,fr207,fr985],[67435004808,72804097280,24654821770,885851289,20779904728,4526044714,11122121580,27143456085,5400,7764573168,1605306978,1999552770,12099627612,495965079,4629109554,13876463716,54]⟩,⟨[fr905,fr359,fr366,fr1036,fr5,fr8,fr12,fr988,fr874,fr50,fr969,fr368,fr369,fr14,fr52,fr207,fr985],[3799049444,2468965022,568693724,308176819,717560111,300,431365176,89183721,111086265,823886292,682075338,70869151,38383788,257172753,713671830,1259142794,3]⟩,⟨[fr905,fr359,fr114,fr5,fr6,fr8,fr11,fr12,fr988,fr874,fr210,fr969,fr370,fr14,fr46,fr207,fr985],[3799049444,-383837880,1994600923,101206473,110214462,300,346828339,431365176,89183721,111086265,857707727,682075338,38383788,257172753,222191273,970128791,3]⟩,⟨[fr905,fr359,fr366,fr122,fr5,fr8,fr30,fr12,fr988,fr874,fr50,fr969,fr371,fr372,fr14,fr52,fr985],[1948728268,2685984550,950468066,1702480109,125916704,100,430836176,143788392,29727907,37028755,274628764,355304406,293365608,25589192,85724251,237890610,1]⟩,⟨[fr970,fr162,fr366,fr2,fr341,fr360,fr5,fr19,fr6,fr8,fr20,fr30,fr13,fr874,fr875,fr207,fr985],[-270050868,-431365176,243644997,414797453,549257528,181677463,2209399508,520979626,110214462,300,957226937,23067253,76767576,111086265,89183721,782377518,3]⟩,⟨[fr971,fr359,fr2,fr341,fr360,fr5,fr19,fr6,fr8,fr20,fr30,fr13,fr874,fr875,fr167,fr972,fr985],[-10788652476,-7515120018,2022544738,2746287640,4768832378,3326107414,10274345729,551072310,1500,4374594469,2757556343,383837880,555431325,445918605,718941960,1904501268,15]⟩,⟨[fr1039,fr971,fr359,fr366,fr2,fr341,fr882,fr5,fr19,fr6,fr8,fr30,fr13,fr875,fr167,fr207,fr985],[-7231939923,32509747408,40414482936,22259614760,14166916122,26364361344,5332140720,123492212832,1822623978,5290294176,14400,2951364824,3684843648,4280818608,6901842816,40531277466,144]⟩,⟨[fr971,fr359,fr366,fr26,fr122,fr341,fr114,fr8,fr874,fr875,fr973,fr167,fr50,fr14,fr46,fr207,fr985],[2283191444,2589053978,935808506,76767576,654538099,295139116,541926312,300,111086265,89183721,451772610,143788392,110214462,257172753,44217224,903959200,3]⟩,⟨[fr359,fr366,fr2,fr341,fr360,fr5,fr19,fr6,fr8,fr30,fr13,fr874,fr875,fr974,fr887,fr207,fr985],[1914453874,2906386913,2361152687,4394060224,2410646641,15760742190,5125063945,881715696,2400,2098991898,614140608,888690120,713469768,2160406944,1290514464,4344566270,24]⟩]
private theorem frk16013:FQ.allOk 16 frc16013=true:=by decide +kernel
@[reducible] private noncomputable def frc17000:List FQ.C:=[⟨[fr2,fr112,fr113,fr114,fr115,fr5,fr6,fr8,fr11,fr13,fr116,fr117,fr118,fr119,fr120,fr14,fr46,fr121],[1437648257,1951381866,1951381866,787851436,291766705,1147495431,210152165,500,2035694979,141362390,5777830842,119589735,68475430,2141186580,1172762880,212820073,1867510095,5]⟩,⟨[fr2,fr112,fr113,fr115,fr5,fr19,fr8,fr124,fr13,fr116,fr117,fr50,fr88,fr118,fr120,fr52,fr46,fr121],[3731771146,6472187628,2052568076,583533410,4433580272,430834486,1000,4419619552,282724780,8129763156,239179470,1527449941,1070593290,136950860,2345525760,1107145611,3735020190,10]⟩,⟨[fr2,fr112,fr113,fr115,fr5,fr8,fr124,fr13,fr125,fr116,fr117,fr118,fr119,fr120,fr14,fr83,fr46,fr121],[4312944771,5854145598,4606302055,875300115,3442486293,1500,1247843543,424087170,630456495,17333492526,358769205,205426290,6423559740,3518288640,638460219,3611397851,5602530285,15]⟩,⟨[fr2,fr18,fr113,fr115,fr8,fr13,fr125,fr116,fr117,fr88,fr126,fr123,fr118,fr120,fr83,fr105,fr46,fr121],[6601873320,1834296628,863280695,1167066820,2000,392793421,149984104,33518693320,478358940,7534676270,172656139,21573958760,273901720,4691051520,4854234717,14108804745,6606759685,20]⟩,⟨[fr2,fr112,fr113,fr115,fr5,fr19,fr8,fr124,fr20,fr13,fr125,fr116,fr117,fr88,fr118,fr120,fr46,fr121],[5597656719,9708281442,4606302055,875300115,6650370408,646251729,1500,5101979387,1527449941,424087170,630456495,12194644734,358769205,1605889935,205426290,3518288640,5602530285,15]⟩,⟨[fr131,fr2,fr18,fr114,fr132,fr5,fr8,fr9,fr12,fr13,fr116,fr133,fr50,fr136,fr14,fr137,fr46,fr121],[-47876838,157437527,231015613,837199545,23917947,70238326,100,58353341,234552576,28272478,1441382090,13695086,42030433,539348969,172656139,539348969,373502019,1]⟩,⟨[fr131,fr2,fr18,fr114,fr5,fr8,fr10,fr12,fr13,fr116,fr138,fr139,fr50,fr136,fr14,fr141,fr46,fr121],[-47876838,157437527,231015613,837199545,70238326,100,23917947,234552576,28272478,1441382090,13695086,58353341,42030433,539348969,172656139,539348969,373502019,1]⟩,⟨[fr131,fr2,fr18,fr114,fr5,fr8,fr12,fr13,fr116,fr142,fr139,fr50,fr143,fr136,fr14,fr145,fr46,fr121],[-47876838,157437527,231015613,837199545,70238326,100,234552576,28272478,1441382090,23917947,58353341,42030433,13695086,539348969,172656139,539348969,373502019,1]⟩,⟨[fr131,fr156,fr2,fr18,fr114,fr5,fr8,fr13,fr153,fr50,fr136,fr120,fr157,fr158,fr14,fr159,fr46,fr121],[-47876838,13695086,157437527,231015613,837199545,70238326,100,28272478,121525662,42030433,539348969,234552576,58353341,23917947,172656139,388602251,373502019,1]⟩,⟨[fr131,fr162,fr156,fr2,fr114,fr4,fr5,fr8,fr13,fr153,fr163,fr34,fr50,fr164,fr165,fr158,fr14,fr121],[-95753676,-469105152,27390172,314875054,121520846,747004038,685900161,200,56544956,243051324,1007454735,402937103,84060866,116706682,184786754,47835894,345312278,2]⟩,⟨[fr166,fr131,fr156,fr5,fr6,fr8,fr29,fr13,fr167,fr34,fr164,fr165,fr150,fr158,fr14,fr83,fr69,fr121],[-86682940,-95753676,27390172,599705837,84060866,200,331693900,56544956,156368384,921260411,116706682,184786754,157437527,47835894,660187332,3395930532,747004038,2]⟩,⟨[fr166,fr84,fr131,fr156,fr2,fr5,fr6,fr8,fr13,fr151,fr167,fr164,fr165,fr158,fr14,fr89,fr46,fr121],[-43341470,1068215158,-47876838,13695086,157437527,917920651,42030433,100,28272478,1078697938,78184192,58353341,92393377,23917947,172656139,921260411,373502019,1]⟩,⟨[fr131,fr156,fr2,fr114,fr4,fr5,fr8,fr13,fr163,fr34,fr50,fr168,fr164,fr165,fr120,fr158,fr14,fr121],[-95753676,27390172,314875054,121520846,747004038,685900161,200,56544956,1007454735,402937103,84060866,243051324,116706682,184786754,226053828,47835894,345312278,2]⟩,⟨[fr175,fr176,fr2,fr113,fr177,fr178,fr19,fr6,fr8,fr9,fr20,fr12,fr13,fr116,fr117,fr179,fr50,fr121],[1290519028,-7906337170,275525180,3424312942,698560082,4482024228,5278449644,113272143,1200,700240092,2078927382,2814630912,339269736,7220508908,287015364,164341032,391093053,12]⟩,⟨[fr180,fr176,fr2,fr113,fr178,fr115,fr5,fr19,fr8,fr20,fr12,fr13,fr116,fr181,fr117,fr50,fr46,fr121],[959005843,-6472187628,50248668,2790665150,3681522478,583533410,752057794,4112356964,1000,738097074,2345525760,282724780,5784237396,136950860,239179470,420304330,53497712,10]⟩,⟨[fr182,fr176,fr2,fr113,fr178,fr132,fr5,fr19,fr8,fr9,fr20,fr12,fr13,fr116,fr138,fr50,fr46,fr121],[959005843,-6472187628,50248668,2790665150,3681522478,239179470,752057794,4112356964,1000,583533410,738097074,2345525760,282724780,5784237396,136950860,420304330,53497712,10]⟩,⟨[fr190,fr146,fr200,fr84,fr176,fr201,fr122,fr115,fr5,fr6,fr8,fr10,fr12,fr192,fr202,fr14,fr89,fr121],[-147232929,2339178420,783309839,-388140326,811582317,28272478,2086105592,58353341,2442454479,42030433,100,23917947,234552576,13695086,2431335133,330093666,921260411,1]⟩,⟨[fr190,fr176,fr2,fr114,fr115,fr5,fr19,fr8,fr10,fr12,fr13,fr125,fr203,fr116,fr192,fr105,fr46,fr121],[959005843,-6472187628,3731771146,2052568076,583533410,4433580272,430834486,1000,239179470,2345525760,282724780,420304330,6472187628,5784237396,136950860,7160036034,3735020190,10]⟩,⟨[fr204,fr146,fr176,fr205,fr201,fr18,fr122,fr113,fr114,fr8,fr9,fr12,fr206,fr117,fr126,fr14,fr207,fr121],[-8326576620,41998066200,37670801918,14780008483,639535311,7466295609,3864840595,9200128327,1782250845,3600,2100720276,8443892736,493023096,861046092,378273897,11883371976,9703308550,36]⟩,⟨[fr204,fr146,fr176,fr18,fr8,fr9,fr20,fr12,fr206,fr117,fr50,fr208,fr209,fr14,fr52,fr46,fr207,fr121],[-1392302178,7023887876,1363902580,1543956504,600,350120046,9259661252,1407315456,82170516,143507682,2763781233,515728240,84817434,1980561996,2511598635,1209555634,4346942026,6]⟩,⟨[fr204,fr146,fr176,fr205,fr122,fr8,fr9,fr12,fr206,fr117,fr50,fr210,fr211,fr14,fr52,fr46,fr207,fr121],[-1392302178,7023887876,3086971398,1311715246,1543956504,600,350120046,1407315456,82170516,143507682,2763781233,450180837,84817434,1980561996,2511598635,4965589058,2585045943,6]⟩,⟨[fr204,fr146,fr176,fr205,fr18,fr122,fr8,fr9,fr20,fr12,fr206,fr117,fr50,fr212,fr213,fr14,fr52,fr121],[-746825506,3849161452,5614393784,2202913422,335814046,4994778886,200,116706682,1934662400,469105152,27390172,47835894,921260411,1277071262,56544956,660187332,837199545,2]⟩,⟨[fr204,fr146,fr176,fr205,fr122,fr8,fr9,fr20,fr12,fr206,fr117,fr50,fr212,fr213,fr14,fr52,fr46,fr121],[-746825506,3849161452,5614393784,2202913422,5330592932,200,116706682,1934662400,469105152,27390172,47835894,921260411,1277071262,56544956,660187332,837199545,335814046,2]⟩,⟨[fr146,fr176,fr205,fr201,fr18,fr113,fr115,fr6,fr8,fr124,fr12,fr117,fr214,fr215,fr14,fr46,fr207,fr121],[2154864994,1979124280,987856231,84817434,2350144703,921260411,175060023,126091299,300,148001436,703657728,71753841,41085258,441698787,990280998,47832392,455622671,3]⟩]
private theorem frk17000:FQ.allOk 17 frc17000=true:=by decide +kernel
@[reducible] private noncomputable def frc17001:List FQ.C:=[⟨[fr146,fr176,fr205,fr201,fr18,fr113,fr115,fr6,fr8,fr124,fr12,fr129,fr117,fr216,fr14,fr46,fr207,fr121],[2154864994,1979124280,987856231,84817434,2350144703,921260411,175060023,126091299,300,148001436,703657728,41085258,71753841,441698787,990280998,47832392,455622671,3]⟩,⟨[fr217,fr176,fr162,fr205,fr113,fr178,fr115,fr5,fr19,fr6,fr8,fr13,fr117,fr218,fr50,fr46,fr207,fr121],[-1809039196,-1463781684,-1407315456,442560772,1703208324,1088255676,350120046,2663741064,195949356,43213851,600,169634868,143507682,82170516,208968747,710195666,1032890142,6]⟩,⟨[fr166,fr176,fr205,fr113,fr178,fr115,fr5,fr19,fr6,fr8,fr13,fr117,fr218,fr167,fr50,fr46,fr207,fr121],[-1339934044,-1463781684,442560772,1703208324,1088255676,350120046,2663741064,195949356,43213851,600,169634868,143507682,82170516,469105152,208968747,710195666,1032890142,6]⟩,⟨[fr176,fr205,fr113,fr178,fr115,fr5,fr19,fr6,fr8,fr13,fr117,fr218,fr50,fr219,fr168,fr46,fr207,fr121],[-1463781684,442560772,1703208324,1088255676,350120046,2663741064,195949356,43213851,600,169634868,143507682,82170516,208968747,401723740,1407315456,710195666,1032890142,6]⟩,⟨[fr2,fr122,fr112,fr238,fr8,fr124,fr20,fr13,fr239,fr240,fr50,fr241,fr119,fr242,fr14,fr52,fr46,fr243],[383924096,1662301772,521631778,106909070,500,521631778,498623651,54328130,1981397846,58119075,776904020,18314985,894468580,300610210,1299454544,695755500,2369111057,5]⟩,⟨[fr244,fr2,fr122,fr113,fr238,fr6,fr8,fr124,fr13,fr239,fr240,fr50,fr95,fr241,fr242,fr14,fr46,fr243],[357787432,94051648,515785988,187757222,42763628,3333633,200,170030210,21731252,375253716,23247630,29125775,327688692,7325994,120244084,579299808,798509702,2]⟩,⟨[fr2,fr18,fr112,fr113,fr238,fr8,fr124,fr20,fr13,fr239,fr125,fr240,fr241,fr119,fr242,fr14,fr46,fr243],[1151772288,4986905316,1564895334,1553808040,320727210,1500,11087294,3049678993,162984390,5944193538,243445560,174357225,54944955,2683405740,901830630,3898363632,2120427855,15]⟩,⟨[fr2,fr18,fr113,fr238,fr8,fr20,fr13,fr239,fr240,fr236,fr126,fr123,fr241,fr242,fr14,fr105,fr46,fr243],[738947324,2425963812,121722780,128290884,600,2264226482,40849200,3212288260,69742890,797497037,24344556,2116625852,21977982,360732252,1281107044,1255955748,726448362,6]⟩,⟨[fr244,fr2,fr18,fr113,fr238,fr8,fr124,fr13,fr239,fr125,fr240,fr241,fr242,fr14,fr83,fr99,fr46,fr243],[536681148,141077472,773678982,146917262,64145442,300,389763886,32596878,562880574,48689112,34871445,10988991,180366126,868949712,134718571,491533038,424085571,3]⟩,⟨[fr131,fr2,fr18,fr247,fr8,fr9,fr20,fr12,fr13,fr239,fr248,fr50,fr136,fr14,fr250,fr105,fr46,fr243],[-38116174,126028102,1310360130,34871445,300,64145442,194847835,180366126,32596878,1425778004,10988991,48689112,529156463,883999082,529156463,834906600,424085571,3]⟩,⟨[fr131,fr2,fr18,fr8,fr10,fr20,fr12,fr13,fr239,fr251,fr252,fr50,fr136,fr14,fr254,fr105,fr46,fr243],[-38116174,126028102,1310360130,300,34871445,194847835,180366126,32596878,1425778004,10988991,64145442,48689112,529156463,883999082,529156463,834906600,424085571,3]⟩,⟨[fr131,fr2,fr18,fr8,fr20,fr12,fr13,fr239,fr255,fr252,fr50,fr256,fr136,fr14,fr258,fr105,fr46,fr243],[-38116174,126028102,1310360130,300,194847835,180366126,32596878,1425778004,34871445,64145442,48689112,10988991,529156463,883999082,529156463,834906600,424085571,3]⟩,⟨[fr259,fr131,fr18,fr8,fr12,fr96,fr203,fr34,fr260,fr261,fr262,fr126,fr14,fr263,fr83,fr99,fr46,fr243],[230282616,246616496,349861702,100,60122042,762758490,54328130,93449088,11623815,3662997,21381814,10865626,336675728,27232800,190013199,777965662,87033727,1]⟩,⟨[fr131,fr271,fr2,fr18,fr8,fr20,fr13,fr268,fr50,fr136,fr242,fr272,fr273,fr14,fr274,fr105,fr46,fr243],[-38116174,10988991,126028102,1310360130,300,194847835,32596878,105365646,48689112,529156463,180366126,64145442,34871445,883999082,375194621,834906600,424085571,3]⟩,⟨[fr131,fr162,fr271,fr2,fr18,fr122,fr4,fr8,fr13,fr268,fr163,fr50,fr164,fr165,fr273,fr14,fr69,fr243],[-76232348,-360732252,21977982,252056204,934011389,1239896219,1669813200,600,65193756,210731292,28558491,97378224,128290884,179632800,69742890,1767998164,418254161,6]⟩,⟨[fr277,fr131,fr271,fr2,fr122,fr8,fr29,fr13,fr167,fr50,fr164,fr165,fr273,fr14,fr52,fr83,fr69,fr243],[-45243604,-38116174,10988991,126028102,252047204,300,382180151,32596878,60122042,466142412,64145442,89816400,34871445,883999082,417453300,863465091,676132775,3]⟩,⟨[fr277,fr131,fr271,fr2,fr122,fr8,fr29,fr13,fr125,fr167,fr164,fr165,fr273,fr14,fr83,fr89,fr69,fr243],[-45243604,-38116174,10988991,126028102,252047204,300,382180151,32596878,48689112,60122042,64145442,89816400,34871445,883999082,863465091,932284824,676132775,3]⟩,⟨[fr277,fr131,fr280,fr271,fr18,fr8,fr13,fr96,fr167,fr34,fr164,fr165,fr273,fr14,fr83,fr99,fr46,fr243],[-45243604,87911928,48689112,10988991,1310360130,300,32596878,1310369130,60122042,932284824,64145442,89816400,34871445,1010027184,309264573,378084306,424085571,3]⟩,⟨[fr277,fr84,fr131,fr271,fr2,fr18,fr6,fr8,fr13,fr151,fr167,fr164,fr165,fr273,fr14,fr89,fr46,fr243],[-45243604,863465091,-38116174,10988991,126028102,252047204,48689112,300,32596878,1058312926,60122042,64145442,89816400,34871445,883999082,932284824,424085571,3]⟩,⟨[fr131,fr271,fr2,fr18,fr122,fr4,fr8,fr13,fr163,fr50,fr281,fr164,fr165,fr242,fr273,fr14,fr69,fr243],[-76232348,21977982,252056204,934011389,1239896219,1669813200,600,65193756,28558491,97378224,210731292,128290884,179632800,150000960,69742890,1767998164,418254161,6]⟩,⟨[fr285,fr176,fr2,fr18,fr122,fr113,fr177,fr178,fr8,fr9,fr20,fr12,fr13,fr239,fr240,fr286,fr50,fr243],[134346153,-493469824,57481408,705615554,25211310,185534800,350723268,307935024,200,42763628,1298277590,120244084,21731252,526374416,23247630,7325994,32459408,2]⟩,⟨[fr287,fr176,fr18,fr113,fr178,fr238,fr6,fr8,fr20,fr12,fr13,fr239,fr288,fr240,fr50,fr14,fr46,fr243],[321007497,-2116625852,2251241248,990990228,1125635624,213818140,94974342,1000,2346024962,601220420,108656260,1930425544,36629970,116238150,67322698,1115486032,287982946,10]⟩,⟨[fr289,fr176,fr18,fr113,fr178,fr247,fr6,fr8,fr9,fr20,fr12,fr13,fr239,fr251,fr50,fr14,fr46,fr243],[321007497,-2116625852,2251241248,990990228,1125635624,116238150,94974342,1000,213818140,2346024962,601220420,108656260,1930425544,36629970,67322698,1115486032,287982946,10]⟩,⟨[fr292,fr200,fr84,fr176,fr2,fr18,fr238,fr6,fr8,fr10,fr12,fr13,fr239,fr294,fr14,fr89,fr46,fr243],[321007497,-2116625852,-1355034734,-2116625852,1125635624,2251241248,213818140,162297040,1000,116238150,601220420,108656260,1930425544,36629970,2241121656,3107616080,1413618570,10]⟩]
private theorem frk17001:FQ.allOk 17 frc17001=true:=by decide +kernel
@[reducible] private noncomputable def frc17002:List FQ.C:=[⟨[fr292,fr176,fr2,fr18,fr238,fr8,fr10,fr20,fr12,fr13,fr239,fr125,fr203,fr294,fr14,fr105,fr46,fr243],[321007497,-2116625852,1125635624,2251241248,213818140,1000,116238150,1355034734,601220420,108656260,1930425544,162297040,2116625852,36629970,2241121656,3107616080,1413618570,10]⟩,⟨[fr295,fr259,fr176,fr205,fr201,fr18,fr122,fr113,fr8,fr9,fr20,fr12,fr296,fr240,fr126,fr14,fr207,fr243],[-470230149,2376862792,2248356076,875386264,40849200,2992816498,189787102,540374696,600,128290884,2318434074,360732252,21977982,69742890,24344556,2020054368,458676296,6]⟩,⟨[fr295,fr259,fr176,fr18,fr8,fr9,fr124,fr20,fr12,fr296,fr240,fr50,fr208,fr209,fr14,fr52,fr207,fr243],[-157018323,793753944,166594356,1117799037,200,42763628,83423761,1694311216,120244084,7325994,23247630,310761608,141361857,10865626,673351456,278302200,378725031,2]⟩,⟨[fr295,fr259,fr176,fr205,fr122,fr8,fr9,fr12,fr297,fr296,fr240,fr50,fr211,fr14,fr52,fr46,fr207,fr243],[-471054969,2381261832,2151286764,825751848,2133314512,600,128290884,360732252,484905658,21977982,69742890,932284824,32596878,2020054368,834906600,4914325900,560694528,6]⟩,⟨[fr295,fr259,fr176,fr205,fr18,fr122,fr8,fr9,fr20,fr12,fr296,fr240,fr50,fr212,fr213,fr14,fr52,fr243],[-797023749,4119761992,5880426060,2255696456,2908232602,5227907642,600,128290884,4896890838,360732252,21977982,69742890,932284824,1212632088,65193756,2020054368,834906600,6]⟩,⟨[fr259,fr176,fr205,fr201,fr18,fr113,fr238,fr6,fr8,fr20,fr12,fr240,fr298,fr299,fr14,fr46,fr207,fr243],[1338161736,1047357980,534562480,65193756,4115811580,621523216,128290884,97378224,600,3462628206,360732252,69742890,21977982,275473701,2020054368,248414906,491135704,6]⟩,⟨[fr259,fr176,fr205,fr201,fr18,fr113,fr238,fr6,fr8,fr20,fr12,fr246,fr240,fr300,fr14,fr46,fr207,fr243],[1338161736,1047357980,534562480,65193756,4115811580,621523216,128290884,97378224,600,3462628206,360732252,21977982,69742890,275473701,2020054368,248414906,491135704,6]⟩,⟨[fr301,fr176,fr162,fr205,fr18,fr113,fr178,fr238,fr6,fr8,fr124,fr20,fr13,fr240,fr302,fr14,fr46,fr243],[-491763588,-114348522,-360732252,321007497,1543349247,621523216,290172378,128290884,97378224,600,165675419,86312569,65193756,69742890,21977982,1439709612,236991267,6]⟩,⟨[fr277,fr176,fr205,fr18,fr113,fr178,fr238,fr6,fr8,fr124,fr20,fr13,fr240,fr302,fr167,fr14,fr46,fr243],[-371519504,-114348522,321007497,1543349247,621523216,290172378,128290884,97378224,600,165675419,86312569,65193756,69742890,21977982,120244084,1439709612,236991267,6]⟩,⟨[fr176,fr205,fr18,fr113,fr178,fr238,fr8,fr20,fr13,fr240,fr302,fr50,fr303,fr281,fr14,fr46,fr207,fr243],[-95922832,15068877,218792502,92767400,48362063,21381814,100,272592233,10865626,11623815,3662997,16229704,21838556,60122042,239951602,77930917,76864745,1]⟩,⟨[fr131,fr2,fr341,fr5,fr6,fr8,fr9,fr28,fr20,fr12,fr13,fr239,fr345,fr346,fr347,fr250,fr46,fr343],[849773175,1280606835,1700600450,2150316474,213062310,21970760,288996960,1748095406,305625088,1692212540,142671695,2921079632,94011810,514983527,862173964,862173964,2090411220,5]⟩,⟨[fr131,fr2,fr341,fr5,fr6,fr8,fr28,fr20,fr12,fr13,fr239,fr240,fr252,fr346,fr347,fr254,fr46,fr343],[849773175,1280606835,1700600450,2150316474,213062310,21970760,1748095406,305625088,1692212540,142671695,2921079632,94011810,288996960,514983527,862173964,862173964,2090411220,5]⟩,⟨[fr131,fr2,fr341,fr5,fr6,fr8,fr28,fr20,fr12,fr13,fr239,fr252,fr346,fr347,fr351,fr258,fr46,fr343],[849773175,1280606835,1700600450,2150316474,213062310,21970760,1748095406,305625088,1692212540,142671695,2921079632,288996960,514983527,862173964,94011810,862173964,2090411220,5]⟩,⟨[fr131,fr354,fr2,fr341,fr4,fr5,fr6,fr8,fr28,fr11,fr13,fr268,fr346,fr347,fr242,fr272,fr46,fr343],[509863905,56407086,768364101,1166962670,412471816,1125201158,127837386,13182456,654771754,852279016,85603017,2273009124,226495753,455433606,1015327524,173398176,841774916,3]⟩,⟨[fr41,fr426,fr376,fr382,fr422,fr19,fr6,fr20,fr86,fr12,fr384,fr424,fr385,fr427,fr428,fr429,fr388,fr378],[985528866,5106578658,1415540078,108729018,63192902,574911958,404531384,3294451548,811176848,55906200,67421864,1766453498,883226749,1845519290,1845519290,1845519290,717752039,2]⟩,⟨[fr443,fr444,fr445,fr341,fr422,fr5,fr7,fr28,fr20,fr12,fr13,fr379,fr439,fr446,fr441,fr14,fr46,fr442],[404531184,7541905632,4485090276,3532906996,652374108,5552598936,2427188304,4008998636,1353842320,335437200,992848260,10136007960,379157412,764203839,4867061088,558678444,3607507584,12]⟩,⟨[fr444,fr445,fr341,fr422,fr5,fr7,fr28,fr20,fr12,fr13,fr379,fr439,fr449,fr450,fr441,fr14,fr46,fr442],[7541905632,4485090276,3532906996,652374108,5552598936,2427188304,4008998636,1353842320,335437200,992848260,10136007960,379157412,404531184,764203839,4867061088,558678444,3607507584,12]⟩,⟨[fr454,fr452,fr122,fr113,fr114,fr422,fr5,fr7,fr13,fr439,fr449,fr455,fr441,fr14,fr453,fr456,fr46,fr442],[111812400,1436389628,3397193064,111812400,3197469796,217458036,4771935160,809062768,330949420,126385804,134843728,716405233,1622353696,1681256240,1649267768,3312870532,3051493564,4]⟩,⟨[fr462,fr447,fr18,fr114,fr458,fr7,fr8,fr86,fr12,fr13,fr379,fr459,fr385,fr463,fr14,fr464,fr46,fr442],[-492780433,492780433,497326674,2561408039,94789353,606797076,163093527,1216765272,83859300,204075961,3831205262,101132796,44136104,1571230340,768161747,1571230340,901876896,3]⟩,⟨[fr462,fr447,fr18,fr114,fr7,fr9,fr86,fr12,fr13,fr379,fr465,fr466,fr385,fr463,fr14,fr468,fr46,fr442],[-492780433,492780433,497326674,2561408039,606797076,94789353,1216765272,83859300,204075961,3831205262,101132796,163093527,44136104,1571230340,768161747,1571230340,901876896,3]⟩,⟨[fr462,fr447,fr18,fr114,fr7,fr86,fr12,fr13,fr379,fr469,fr466,fr385,fr470,fr463,fr14,fr472,fr46,fr442],[-492780433,492780433,497326674,2561408039,606797076,1216765272,83859300,204075961,3831205262,94789353,163093527,44136104,101132796,1571230340,768161747,1571230340,901876896,3]⟩,⟨[fr462,fr482,fr447,fr18,fr114,fr7,fr12,fr13,fr478,fr385,fr463,fr441,fr483,fr484,fr14,fr485,fr46,fr442],[-492780433,101132796,492780433,497326674,2561408039,606797076,83859300,204075961,603643062,44136104,1571230340,1216765272,163093527,94789353,768161747,1111081868,901876896,3]⟩,⟨[fr462,fr488,fr482,fr447,fr4,fr5,fr7,fr12,fr13,fr478,fr163,fr34,fr385,fr489,fr490,fr484,fr14,fr442],[-985560866,-2433530544,202265592,985560866,1803753792,2064081365,1213594152,167718600,171053634,1207286124,3058734713,1422432855,325370496,326187054,594109890,189578706,1536323494,6]⟩,⟨[fr491,fr462,fr482,fr447,fr4,fr5,fr7,fr12,fr13,fr492,fr163,fr34,fr385,fr489,fr490,fr484,fr14,fr442],[-396109276,-985560866,202265592,985560866,1803753792,2064081365,1213594152,167718600,171053634,811176848,3058734713,1422432855,325370496,326187054,594109890,189578706,1536323494,6]⟩]
private theorem frk17002:FQ.allOk 17 frc17002=true:=by decide +kernel
@[reducible] private noncomputable def frc17003:List FQ.C:=[⟨[fr462,fr482,fr447,fr4,fr5,fr7,fr12,fr13,fr163,fr34,fr385,fr493,fr489,fr490,fr441,fr484,fr14,fr442],[-985560866,202265592,985560866,1803753792,2064081365,1213594152,167718600,171053634,3058734713,1422432855,325370496,1207286124,326187054,594109890,1226244420,189578706,1536323494,6]⟩,⟨[fr451,fr498,fr447,fr122,fr113,fr499,fr500,fr19,fr7,fr8,fr20,fr86,fr12,fr13,fr379,fr439,fr449,fr442],[1181498805,-7959200598,893386606,818786018,3532906996,2086474830,4426293602,4702205090,2427188304,652374108,5510988066,4867061088,335437200,992848260,6103536804,379157412,404531184,12]⟩,⟨[fr501,fr498,fr447,fr113,fr500,fr422,fr5,fr19,fr7,fr20,fr30,fr86,fr12,fr13,fr379,fr439,fr465,fr442],[764203839,-7541905632,476091640,3532906996,4008998636,652374108,2102278744,3450320192,2427188304,1353842320,401491052,4867061088,335437200,992848260,5268946872,379157412,404531184,12]⟩,⟨[fr502,fr498,fr447,fr113,fr500,fr458,fr5,fr19,fr7,fr8,fr20,fr30,fr86,fr12,fr13,fr379,fr503,fr442],[764203839,-7541905632,476091640,3532906996,4008998636,379157412,2102278744,3450320192,2427188304,652374108,1353842320,401491052,4867061088,335437200,992848260,5268946872,404531184,12]⟩,⟨[fr504,fr505,fr122,fr341,fr506,fr422,fr19,fr7,fr9,fr20,fr11,fr86,fr12,fr13,fr379,fr459,fr507,fr442],[393832935,-3348558476,570724208,1575331740,1773226736,217458036,1865197232,809062768,126385804,2532487632,1193088224,1622353696,111812400,330949420,3425495488,134843728,1390983220,4]⟩,⟨[fr473,fr498,fr508,fr500,fr422,fr5,fr19,fr7,fr9,fr86,fr12,fr13,fr459,fr83,fr89,fr46,fr442],[650249866,-492780433,1273673065,492780433,108729018,1289969636,144932746,404531384,63192902,811176848,55906200,165474710,67421864,1382115898,1766453498,108470831,2]⟩,⟨[fr509,fr498,fr447,fr422,fr5,fr7,fr9,fr86,fr12,fr379,fr510,fr203,fr459,fr14,fr83,fr105,fr46,fr442],[254734613,-2513968544,1495030092,217458036,1850866312,809062768,126385804,1622353696,111812400,1756315624,330949420,2513968544,134843728,186226148,726354892,3532906996,1202502528,4]⟩,⟨[fr509,fr498,fr200,fr84,fr447,fr422,fr5,fr7,fr9,fr86,fr12,fr13,fr379,fr459,fr14,fr89,fr46,fr442],[254734613,-2513968544,-2513968544,726354892,1495030092,217458036,1850866312,809062768,126385804,1622353696,111812400,330949420,1756315624,134843728,186226148,3532906996,1202502528,4]⟩,⟨[fr511,fr473,fr498,fr512,fr454,fr122,fr113,fr114,fr5,fr7,fr8,fr86,fr439,fr449,fr513,fr14,fr514,fr442],[-37214209971,187737048936,168557108036,59427736666,785026215,38914737550,21680671102,8007389736,46110333951,21844694736,5871366972,43803549792,3412416708,3640780656,2233908585,45393918480,28118008408,108]⟩,⟨[fr511,fr473,fr498,fr18,fr515,fr7,fr8,fr20,fr86,fr439,fr449,fr385,fr516,fr14,fr46,fr517,fr388,fr442],[-47648580785,252137109080,117889500880,165571017724,72704822260,4045313840,1087290180,132038641424,8111768480,631929020,674218640,8832267490,4518467862,8406281200,78717334900,8477873724,7177520390,20]⟩,⟨[fr518,fr473,fr505,fr519,fr520,fr7,fr8,fr28,fr86,fr439,fr449,fr385,fr521,fr36,fr522,fr83,fr388,fr442],[-83320226759,411362867944,269524562864,99807709824,796539036,67152209744,18049016988,72318017428,134655356768,10490021732,11192029424,146615640334,4241945082,139544267920,63756344172,301612069892,119146838474,332]⟩,⟨[fr518,fr473,fr505,fr519,fr37,fr520,fr122,fr7,fr8,fr28,fr86,fr439,fr449,fr385,fr14,fr83,fr388,fr442],[-492780433,2230431288,1971121732,1245858410,1146707148,111812400,43355882,809062768,217458036,1766453498,1622353696,126385804,134843728,1766453498,2827963388,6663119378,1435504078,4]⟩,⟨[fr511,fr473,fr498,fr200,fr84,fr18,fr7,fr8,fr86,fr13,fr439,fr449,fr516,fr14,fr514,fr89,fr46,fr442],[-1051842433,5212095288,970236912,411174912,-6986322744,744266724,809062768,217458036,1622353696,330949420,126385804,134843728,55906200,1681256240,3237132820,3532906996,1202502528,4]⟩,⟨[fr518,fr473,fr505,fr519,fr7,fr8,fr28,fr86,fr297,fr439,fr449,fr385,fr523,fr14,fr83,fr46,fr388,fr442],[-1051842433,5212095288,5325493732,2177628410,809062768,217458036,648329498,1622353696,901885567,126385804,134843728,1766453498,55906200,1681256240,8726484827,3966778819,1435504078,4]⟩,⟨[fr518,fr473,fr505,fr519,fr18,fr122,fr7,fr8,fr20,fr86,fr439,fr449,fr385,fr528,fr529,fr14,fr388,fr442],[-1610904433,8193759288,11094648728,4316789908,455937252,10001566376,809062768,217458036,3751028368,1622353696,126385804,134843728,1766453498,2414782996,111812400,1681256240,1435504078,4]⟩,⟨[fr473,fr498,fr512,fr454,fr18,fr113,fr422,fr7,fr20,fr86,fr439,fr449,fr385,fr530,fr14,fr514,fr46,fr442],[10269290664,5752781320,2762784092,335437200,8349956264,2871008156,652374108,2427188304,7844859744,4867061088,379157412,404531184,992848260,2149215699,5043768720,4185830276,509286292,12]⟩,⟨[fr473,fr498,fr512,fr454,fr18,fr113,fr422,fr7,fr20,fr86,fr439,fr449,fr385,fr531,fr14,fr514,fr46,fr442],[10269290664,5752781320,2762784092,335437200,8349956264,2871008156,652374108,2427188304,7844859744,4867061088,379157412,404531184,992848260,2149215699,5043768720,4185830276,509286292,12]⟩,⟨[fr532,fr505,fr488,fr519,fr341,fr506,fr422,fr5,fr19,fr7,fr12,fr13,fr439,fr533,fr385,fr522,fr46,fr442],[-21210889532,-14820065286,-17034713808,2222017631,11137729086,10348389093,2283309378,15951633270,3043587666,8495159064,1174030200,1633800810,1327050942,1415859144,1841168100,4471676193,55869820,42]⟩,⟨[fr491,fr505,fr519,fr341,fr506,fr422,fr5,fr19,fr7,fr12,fr13,fr439,fr533,fr492,fr385,fr522,fr46,fr442],[-15532651596,-14820065286,2222017631,11137729086,10348389093,2283309378,15951633270,3043587666,8495159064,1174030200,1633800810,1327050942,1415859144,5678237936,1841168100,4471676193,55869820,42]⟩,⟨[fr505,fr519,fr341,fr506,fr422,fr5,fr19,fr7,fr12,fr13,fr439,fr533,fr385,fr534,fr493,fr522,fr46,fr442],[-14820065286,2222017631,11137729086,10348389093,2283309378,15951633270,3043587666,8495159064,1174030200,1633800810,1327050942,1415859144,1841168100,4176175724,17034713808,4471676193,55869820,42]⟩,⟨[fr548,fr552,fr540,fr549,fr5,fr7,fr12,fr13,fr542,fr50,fr427,fr14,fr52,fr428,fr83,fr45,fr46,fr535],[-379268770,2863867738,79685790,36554582,1590843328,330680890,670640814,44192458,55113448,676229315,755704554,1038322348,549811343,755704554,2573960586,755704554,2108131184,2]⟩,⟨[fr201,fr556,fr18,fr113,fr114,fr549,fr5,fr6,fr8,fr13,fr536,fr557,fr119,fr558,fr14,fr99,fr46,fr559],[1416493,55113448,1997037412,1416493,575506681,79685790,1424474329,126417972,330680890,42775965,2109129502,36554582,1346792658,670640814,1038322348,772702470,569324775,2]⟩,⟨[fr556,fr244,fr2,fr113,fr549,fr5,fr6,fr8,fr124,fr20,fr13,fr536,fr557,fr560,fr558,fr14,fr46,fr559],[1653403440,28878482664,17183206428,13524586300,2390573700,13358886984,3792539160,9920426700,15353896364,5038594432,1325773740,40223290908,1096637460,2881324269,20119224420,13966464012,17122238040,60]⟩,⟨[fr244,fr2,fr113,fr549,fr5,fr6,fr8,fr20,fr11,fr13,fr536,fr557,fr561,fr562,fr558,fr14,fr46,fr559],[9626160888,5727735476,9626160888,796857900,4452962328,1264179720,3306808900,6797496932,15353896364,441924580,13407763636,365545820,551134480,960441423,6706408140,4655488004,5707412680,20]⟩]
private theorem frk17003:FQ.allOk 17 frc17003=true:=by decide +kernel
@[reducible] private noncomputable def frc17004:List FQ.C:=[⟨[fr201,fr564,fr18,fr122,fr113,fr114,fr549,fr5,fr6,fr8,fr557,fr561,fr565,fr558,fr14,fr130,fr566,fr559],[88384916,1182465968,2490405396,129368348,88384916,2439762512,159371580,3061528004,252835944,661361780,73109164,110226896,557455095,1341281628,2076644696,1168911628,2572028100,4]⟩,⟨[fr131,fr2,fr18,fr114,fr567,fr8,fr9,fr12,fr13,fr536,fr568,fr50,fr136,fr14,fr570,fr105,fr46,fr559],[-128783745,125950759,258659928,524517329,18277291,165340445,39842895,335320407,22096229,976811834,27556724,63208986,401090037,393210415,401090037,25294014,285370634,1]⟩,⟨[fr131,fr2,fr18,fr114,fr8,fr10,fr12,fr13,fr536,fr571,fr572,fr50,fr136,fr14,fr574,fr105,fr46,fr559],[-128783745,125950759,258659928,524517329,165340445,18277291,335320407,22096229,976811834,27556724,39842895,63208986,401090037,393210415,401090037,25294014,285370634,1]⟩,⟨[fr131,fr2,fr18,fr114,fr8,fr12,fr13,fr536,fr575,fr572,fr50,fr576,fr136,fr14,fr578,fr105,fr46,fr559],[-128783745,125950759,258659928,524517329,165340445,335320407,22096229,976811834,18277291,39842895,63208986,27556724,401090037,393210415,401090037,25294014,285370634,1]⟩,⟨[fr131,fr587,fr2,fr18,fr114,fr8,fr13,fr584,fr50,fr136,fr558,fr588,fr589,fr14,fr590,fr105,fr46,fr559],[-128783745,27556724,125950759,258659928,524517329,165340445,22096229,160706629,63208986,401090037,335320407,39842895,18277291,393210415,287856403,25294014,285370634,1]⟩,⟨[fr131,fr162,fr587,fr2,fr114,fr4,fr5,fr8,fr13,fr584,fr163,fr34,fr50,fr164,fr165,fr589,fr14,fr559],[-128783745,-335320407,27556724,125950759,6999543,285370634,129428929,165340445,22096229,160706629,388088857,128720583,63208986,39842895,73390739,18277291,393210415,1]⟩,⟨[fr593,fr131,fr587,fr4,fr5,fr6,fr8,fr29,fr13,fr167,fr34,fr164,fr165,fr589,fr14,fr83,fr99,fr559],[-48933160,-2832986,27556724,285370634,125695551,63208986,165340445,384355479,22096229,111773469,6503202,39842895,73390739,18277291,519161174,1286980293,377852277,1]⟩,⟨[fr593,fr84,fr131,fr587,fr2,fr5,fr6,fr8,fr13,fr151,fr167,fr164,fr165,fr589,fr14,fr89,fr46,fr559],[-48933160,783177257,-128783745,27556724,125950759,543520146,63208986,165340445,22096229,802180074,111773469,39842895,73390739,18277291,393210415,676229315,285370634,1]⟩,⟨[fr131,fr587,fr2,fr114,fr4,fr5,fr8,fr13,fr163,fr34,fr50,fr594,fr164,fr165,fr558,fr589,fr14,fr559],[-128783745,27556724,125950759,6999543,285370634,129428929,165340445,22096229,388088857,128720583,63208986,160706629,39842895,73390739,174613778,18277291,393210415,1]⟩,⟨[fr563,fr176,fr2,fr113,fr177,fr178,fr19,fr6,fr8,fr9,fr20,fr12,fr13,fr536,fr557,fr561,fr50,fr559],[916368619,-6115800298,692401208,2691352690,1700518826,3424447608,1311362336,738160977,1984085340,478114740,3714984438,4023844884,265154748,4701020828,219327492,330680688,20346855,12]⟩,⟨[fr598,fr176,fr2,fr113,fr178,fr549,fr5,fr19,fr6,fr8,fr20,fr12,fr13,fr536,fr557,fr571,fr50,fr559],[960441423,-9626160888,20322796,3918748208,5707412680,796857900,3401037652,1051924676,380008882,3306808900,1090084252,6706408140,441924580,6701355496,365545820,551134480,884170838,20]⟩,⟨[fr599,fr176,fr2,fr113,fr178,fr567,fr5,fr19,fr6,fr8,fr9,fr20,fr12,fr13,fr536,fr50,fr600,fr559],[960441423,-9626160888,20322796,3918748208,5707412680,365545820,3401037652,1051924676,380008882,3306808900,796857900,1090084252,6706408140,441924580,6701355496,884170838,551134480,20]⟩,⟨[fr601,fr176,fr2,fr113,fr178,fr549,fr5,fr19,fr6,fr8,fr10,fr20,fr12,fr13,fr536,fr568,fr50,fr559],[960441423,-9626160888,20322796,3918748208,5707412680,796857900,3401037652,1051924676,380008882,3306808900,365545820,1090084252,6706408140,441924580,6701355496,551134480,884170838,20]⟩,⟨[fr602,fr579,fr176,fr205,fr201,fr122,fr113,fr114,fr5,fr8,fr9,fr12,fr557,fr561,fr126,fr14,fr207,fr559],[-9568142847,48187892952,42842923768,15022423472,226583370,7820068388,5295334388,2769443436,4058564274,5952256020,1434344220,12071534652,657982476,992042064,568880874,18689802264,7611611084,36]⟩,⟨[fr602,fr579,fr176,fr122,fr607,fr8,fr9,fr12,fr557,fr561,fr608,fr50,fr208,fr209,fr14,fr52,fr207,fr559],[-9048708273,56054386360,14221130272,3749662452,6438855628,7274979580,1753087380,14754097908,804200804,1212495856,16902617448,14877044930,2921104264,486117038,22843091656,12095849546,12489091544,44]⟩,⟨[fr602,fr579,fr176,fr205,fr8,fr9,fr124,fr12,fr297,fr557,fr561,fr50,fr211,fr14,fr52,fr83,fr46,fr559],[-822609843,4071452248,4162956588,1691163546,661361780,159371580,468609470,1341281628,990094449,73109164,110226896,1352458630,44192458,2076644696,1099622686,7021864781,4188300657,4]⟩,⟨[fr602,fr579,fr176,fr205,fr18,fr122,fr8,fr9,fr20,fr12,fr557,fr561,fr50,fr212,fr213,fr14,fr52,fr559],[-3793603269,19285150024,25906716504,10014715688,3407674504,22659662300,1984085340,478114740,10623573288,4023844884,219327492,330680688,4057375890,5463204300,265154748,6229934088,3298868058,12]⟩,⟨[fr579,fr176,fr205,fr201,fr18,fr113,fr549,fr8,fr20,fr12,fr557,fr561,fr50,fr609,fr14,fr46,fr207,fr559],[7971880776,4530132760,2154741128,265154748,8324912144,2199245372,478114740,1984085340,7824200160,4023844884,219327492,330680688,758507832,1672365285,6229934088,1004551732,3185951540,12]⟩,⟨[fr579,fr176,fr205,fr201,fr18,fr113,fr549,fr8,fr20,fr12,fr557,fr561,fr50,fr610,fr14,fr46,fr207,fr559],[7971880776,4530132760,2154741128,265154748,8324912144,2199245372,478114740,1984085340,7824200160,4023844884,219327492,330680688,758507832,1672365285,6229934088,1004551732,3185951540,12]⟩,⟨[fr611,fr176,fr162,fr205,fr113,fr178,fr549,fr5,fr6,fr8,fr13,fr557,fr612,fr50,fr14,fr46,fr207,fr559],[-5799786566,-3835124346,-4694485698,555182143,2835873934,2664796841,557800530,3010097484,405131500,2314766230,309347206,255882074,385794136,479794304,1938662754,775209892,1130665701,14]⟩,⟨[fr593,fr176,fr205,fr113,fr178,fr549,fr5,fr6,fr8,fr13,fr557,fr612,fr167,fr50,fr14,fr46,fr207,fr559],[-4234958000,-3835124346,555182143,2835873934,2664796841,557800530,3010097484,405131500,2314766230,309347206,255882074,385794136,1564828566,479794304,1938662754,775209892,1130665701,14]⟩,⟨[fr176,fr205,fr113,fr178,fr549,fr5,fr6,fr8,fr13,fr557,fr612,fr50,fr613,fr594,fr14,fr46,fr207,fr559],[-3835124346,555182143,2835873934,2664796841,557800530,3010097484,405131500,2314766230,309347206,255882074,385794136,479794304,1105300868,4694485698,1938662754,775209892,1130665701,14]⟩,⟨[fr886,fr244,fr2,fr113,fr882,fr5,fr19,fr6,fr8,fr124,fr20,fr30,fr13,fr870,fr883,fr560,fr887,fr888],[1279026300,14741403888,13674135576,5269557400,880721310,16324287102,10557600306,1128267540,3000,9471846488,9020599804,42089345040,765747150,20660311866,773415570,2093058303,4694613750,30]⟩,⟨[fr244,fr2,fr113,fr882,fr5,fr19,fr6,fr8,fr124,fr20,fr30,fr13,fr870,fr883,fr889,fr890,fr887,fr888],[14741403888,13674135576,5269557400,880721310,16324287102,10557600306,1128267540,3000,9471846488,9020599804,42089345040,765747150,20660311866,773415570,1279026300,3372084603,4694613750,30]⟩]
private theorem frk17004:FQ.allOk 17 frc17004=true:=by decide +kernel
@[reducible] private noncomputable def frc17005:List FQ.C:=[⟨[fr891,fr244,fr2,fr113,fr5,fr19,fr6,fr8,fr9,fr124,fr30,fr13,fr870,fr883,fr889,fr887,fr566,fr888],[897803851,5445531565,4567594250,2107822960,9235894782,3320980142,451307016,1200,352288524,3337708605,16835738016,306298860,7362064766,309366228,511610520,1877845500,2255149951,12]⟩,⟨[fr201,fr122,fr113,fr114,fr882,fr5,fr8,fr870,fr883,fr889,fr50,fr892,fr887,fr14,fr130,fr105,fr566,fr888],[51049810,2857006146,51049810,488310704,58714754,4889805940,200,261545846,51561038,85268420,75217836,333098499,312974250,207769018,849712240,262015674,2364664576,2]⟩,⟨[fr2,fr122,fr893,fr5,fr19,fr8,fr9,fr30,fr12,fr13,fr870,fr894,fr50,fr346,fr136,fr896,fr105,fr888],[692996637,1590416278,77341557,2240084729,381343110,300,88072131,2618518226,469461375,76574715,3562090330,127902630,112826754,183036791,1228450324,1228450324,1355213712,3]⟩,⟨[fr2,fr122,fr5,fr19,fr8,fr10,fr30,fr12,fr13,fr870,fr897,fr898,fr50,fr346,fr136,fr900,fr105,fr888],[692996637,1590416278,2240084729,381343110,300,77341557,2618518226,469461375,76574715,3562090330,127902630,88072131,112826754,183036791,1228450324,1228450324,1355213712,3]⟩,⟨[fr2,fr122,fr5,fr19,fr8,fr30,fr12,fr13,fr870,fr901,fr898,fr50,fr346,fr902,fr136,fr904,fr105,fr888],[692996637,1590416278,2240084729,381343110,300,2618518226,469461375,76574715,3562090330,77341557,88072131,112826754,183036791,127902630,1228450324,1228450324,1355213712,3]⟩,⟨[fr912,fr122,fr5,fr6,fr8,fr29,fr30,fr13,fr909,fr34,fr346,fr136,fr887,fr913,fr914,fr14,fr99,fr888],[42634210,1146135770,1764482671,37608918,100,351676007,256842398,25524905,267542067,32478991,138011890,140406316,156487125,29357377,25780519,103884509,461997758,1]⟩,⟨[fr891,fr176,fr2,fr122,fr113,fr177,fr19,fr6,fr8,fr9,fr124,fr20,fr12,fr13,fr870,fr883,fr889,fr888],[2621537992,-4895401849,6629069258,8417869008,1053911480,9735605357,6005762204,225653508,600,176144262,3841490369,25798957540,938922750,153149430,7087381766,154683114,255805260,6]⟩,⟨[fr918,fr176,fr2,fr122,fr113,fr882,fr19,fr6,fr8,fr124,fr20,fr12,fr13,fr870,fr883,fr919,fr920,fr888],[11236698579,-58634425506,33561343350,8929319922,8431291840,1409154096,28574886918,1805228064,4800,50203133666,70093185322,7511382000,1225195440,95641475556,1237464912,2046442080,58413632142,48]⟩,⟨[fr918,fr905,fr176,fr2,fr122,fr113,fr882,fr5,fr19,fr8,fr30,fr12,fr13,fr883,fr919,fr921,fr50,fr888],[1000848277,2689410948,-2710427424,6159676376,3218167012,2710427424,528432786,19147154182,4289755214,1800,32259464860,2816768250,459448290,464049342,767415780,10224024848,676960524,18]⟩,⟨[fr922,fr176,fr2,fr122,fr113,fr893,fr19,fr6,fr8,fr9,fr124,fr20,fr12,fr13,fr870,fr923,fr924,fr888],[1310768996,-7315503603,3314534629,4208934504,526955740,77341557,3002881102,112826754,300,88072131,6788547863,12899478770,469461375,76574715,13279296240,127902630,9735605357,3]⟩,⟨[fr922,fr905,fr176,fr925,fr113,fr893,fr5,fr6,fr8,fr9,fr11,fr30,fr12,fr13,fr923,fr14,fr926,fr888],[-230998879,4405274356,1752066856,4558045192,3396366660,51561038,3615343904,75217836,200,58714754,9135188500,2805956336,312974250,51049810,85268420,207769018,5148433516,2]⟩,⟨[fr922,fr176,fr928,fr929,fr2,fr122,fr893,fr5,fr6,fr8,fr9,fr12,fr13,fr870,fr923,fr14,fr89,fr888],[2562451579,-4806056244,4806056244,15280129148,1180820648,22447650688,412488304,49008760624,601742688,1600,469718032,2503794000,408398480,2402987336,682147360,481331496,8431291840,16]⟩,⟨[fr922,fr176,fr2,fr893,fr5,fr19,fr8,fr9,fr20,fr30,fr12,fr13,fr125,fr203,fr870,fr923,fr105,fr888],[1124028201,-4913801296,4558045192,257805190,5441429034,3519200102,1000,293573770,1250347468,14029781680,1564871250,255249050,376089180,4913801296,5321899372,426342100,5269557400,10]⟩,⟨[fr935,fr176,fr936,fr2,fr178,fr882,fr5,fr19,fr6,fr8,fr10,fr12,fr13,fr870,fr937,fr938,fr89,fr888],[387093907,-1590416278,7827502684,107767052,1590416278,117429508,961259576,2873061572,150435672,400,103122076,625948500,102099620,1378551268,170536840,7202328950,2107822960,4]⟩,⟨[fr935,fr176,fr623,fr2,fr882,fr19,fr8,fr10,fr20,fr12,fr13,fr125,fr203,fr870,fr937,fr941,fr105,fr888],[717841593,-4656564908,11223825344,5097483896,234859016,4266407824,800,206244152,6804468944,1251897000,204199240,300871344,4656564908,5708567240,341073680,3627619356,4215645920,8]⟩,⟨[fr935,fr905,fr176,fr942,fr951,fr882,fr5,fr8,fr10,fr30,fr12,fr13,fr937,fr126,fr14,fr83,fr105,fr888],[1110138225,4356740936,376089180,11145248404,3463467560,234859016,18071831744,800,206244152,11599914524,1251897000,128981404,341073680,75217836,831076072,13585466640,3463467560,8]⟩,⟨[fr952,fr905,fr176,fr205,fr201,fr122,fr113,fr5,fr8,fr9,fr30,fr12,fr883,fr937,fr126,fr14,fr207,fr888],[-1450602513,8140297356,9129441040,3205501664,96736053,6633653954,865866890,6899810343,600,176144262,5368519656,938922750,154683114,255805260,56413377,623307054,672394784,6]⟩,⟨[fr952,fr905,fr176,fr607,fr5,fr8,fr9,fr20,fr30,fr12,fr883,fr937,fr50,fr209,fr14,fr52,fr207,fr888],[-486247929,2727905828,913382592,658133542,1341750972,200,58714754,1409821028,2147822794,312974250,51561038,85268420,526955740,25524905,207769018,451737904,1201546922,2]⟩,⟨[fr952,fr905,fr205,fr122,fr5,fr8,fr9,fr12,fr297,fr883,fr937,fr50,fr210,fr211,fr14,fr52,fr207,fr888],[-2917487574,16367434968,510498100,11666866419,15856225913,1200,352288524,1877845500,2018228083,309366228,511610520,3161734440,3250645876,153149430,1246614108,2710427424,3448137556,12]⟩,⟨[fr952,fr905,fr176,fr205,fr122,fr5,fr8,fr9,fr30,fr12,fr883,fr937,fr50,fr212,fr213,fr14,fr52,fr888],[-2224490937,12267702284,16075406508,5646633166,10189099980,879094164,600,176144262,11631619534,938922750,154683114,255805260,1580867220,1630240140,153149430,623307054,1355213712,6]⟩,⟨[fr905,fr205,fr201,fr113,fr882,fr8,fr124,fr20,fr12,fr883,fr889,fr953,fr126,fr954,fr14,fr46,fr207,fr888],[1699128144,251073447,96736053,865866890,176144262,600,266156389,29884110206,938922750,154683114,255805260,1450602513,56413377,9661753818,623307054,614008425,9801835824,6]⟩,⟨[fr905,fr176,fr122,fr882,fr8,fr20,fr12,fr883,fr889,fr955,fr210,fr953,fr126,fr956,fr14,fr957,fr89,fr888],[83009383376,1020996200,72440596364,234859016,800,58855129724,1251897000,206244152,341073680,21514360620,19340707100,22582065385,204199240,515925616,831076072,78464309876,3205504752,8]⟩,⟨[fr958,fr905,fr176,fr959,fr122,fr882,fr5,fr8,fr30,fr12,fr883,fr889,fr955,fr126,fr956,fr14,fr89,fr888],[796909245,2823277488,510498100,9119612812,6792733320,117429508,18924202888,400,416504212,625948500,103122076,170536840,1086826760,102099620,257962808,415538036,1602752376,4]⟩,⟨[fr905,fr176,fr201,fr122,fr882,fr8,fr20,fr12,fr883,fr889,fr955,fr210,fr953,fr126,fr14,fr957,fr89,fr888],[125260643088,1010141168,257962808,116892228060,469718032,1600,89721294780,2503794000,412488304,682147360,35418818404,29007808900,33846012569,150435672,1662152144,119910956804,6926935120,16]⟩]
private theorem frk17005:FQ.allOk 17 frc17005=true:=by decide +kernel
@[reducible] private noncomputable def frc17006:List FQ.C:=[⟨[fr958,fr905,fr176,fr959,fr122,fr882,fr5,fr8,fr30,fr12,fr883,fr889,fr955,fr126,fr960,fr14,fr89,fr888],[796909245,2823277488,510498100,9119612812,6792733320,117429508,18924202888,400,416504212,625948500,103122076,170536840,1086826760,102099620,257962808,415538036,1602752376,4]⟩,⟨[fr958,fr905,fr176,fr201,fr959,fr122,fr882,fr5,fr8,fr30,fr12,fr883,fr889,fr955,fr965,fr14,fr89,fr888],[490610385,2006480528,102099620,102099620,4627229532,6792733320,117429508,10858332908,400,824902692,625948500,103122076,170536840,1903623720,150435672,415538036,1806951616,4]⟩,⟨[fr905,fr176,fr205,fr201,fr122,fr114,fr882,fr8,fr12,fr96,fr203,fr883,fr889,fr953,fr126,fr938,fr14,fr888],[5349686284,26138228864,13533974149,257962808,12455106007,14715827273,469718032,1600,2503794000,7788892153,15473834751,412488304,682147360,3868273368,150435672,24536659998,1662152144,16]⟩,⟨[fr905,fr176,fr114,fr882,fr5,fr8,fr30,fr12,fr96,fr883,fr889,fr939,fr210,fr953,fr126,fr956,fr14,fr888],[25297419344,1276245250,16981833300,293573770,7529641890,1000,31702513048,1564871250,12974952360,257805190,426342100,7276873306,4559806406,3707484895,255249050,644907020,1038845090,10]⟩,⟨[fr905,fr176,fr201,fr122,fr114,fr882,fr8,fr30,fr12,fr96,fr883,fr889,fr939,fr966,fr210,fr953,fr14,fr888],[14270660384,255249050,255249050,1404074860,15577758440,293573770,1000,24580859468,1564871250,11060379400,257805190,426342100,7072674066,376089180,2313614766,1665492495,1038845090,10]⟩,⟨[fr905,fr176,fr122,fr882,fr8,fr124,fr20,fr12,fr883,fr889,fr50,fr953,fr209,fr954,fr14,fr52,fr207,fr888],[1966237890,81978301,377552023,117429508,400,428519799,15441409947,625948500,103122076,170536840,1053911480,972495858,51049810,5234360649,415538036,903475808,5464147811,4]⟩,⟨[fr905,fr176,fr122,fr882,fr607,fr8,fr12,fr883,fr889,fr955,fr50,fr953,fr209,fr14,fr52,fr83,fr967,fr888],[269129725500,120597182768,44903785096,1820157374,83221124168,6200,9702201750,1598392178,2643321020,41140262848,16335627940,44537023849,3737605860,6440839558,14003875024,60383581364,5892667610,62]⟩,⟨[fr905,fr176,fr968,fr882,fr607,fr5,fr8,fr30,fr12,fr883,fr889,fr955,fr50,fr953,fr14,fr52,fr83,fr888],[2653207500,876033428,51049810,58714754,876033428,3615343904,200,3859867816,312974250,51561038,85268420,1929944908,526955740,230998879,207769018,451737904,3396366660,2]⟩,⟨[fr905,fr200,fr84,fr176,fr122,fr882,fr5,fr6,fr8,fr12,fr883,fr889,fr955,fr953,fr209,fr14,fr89,fr888],[6447266756,2517814006,-4988631068,2773063056,8384997728,58714754,10928295622,75217836,200,312974250,51561038,85268420,5579041392,486247929,25524905,207769018,1053911480,2]⟩,⟨[fr905,fr176,fr205,fr882,fr5,fr8,fr124,fr12,fr297,fr883,fr889,fr50,fr953,fr211,fr14,fr52,fr83,fr888],[8183717484,9850683468,3555267846,176144262,5967177580,600,49372920,938922750,2970049418,154683114,255805260,1580867220,1458743787,76574715,623307054,1355213712,14690643698,6]⟩,⟨[fr905,fr176,fr205,fr122,fr882,fr5,fr8,fr30,fr12,fr883,fr889,fr50,fr953,fr212,fr213,fr14,fr52,fr888],[12267702284,16075406508,5646633166,10189099980,176144262,879094164,600,11631619534,938922750,154683114,255805260,1580867220,2224490937,1630240140,153149430,623307054,1355213712,6]⟩,⟨[fr905,fr176,fr205,fr201,fr122,fr113,fr882,fr5,fr6,fr8,fr30,fr12,fr883,fr889,fr969,fr14,fr207,fr888],[5733326604,6346381108,2415714386,153149430,6144738020,1053911480,176144262,4248381624,225653508,600,4841994804,938922750,154683114,255805260,999295497,623307054,747612620,6]⟩,⟨[fr970,fr176,fr162,fr205,fr2,fr113,fr882,fr5,fr19,fr6,fr8,fr124,fr30,fr13,fr883,fr923,fr207,fr888],[-1070344260,400833790,-1877845500,1350252551,2771986548,2107822960,352288524,8776352533,1525372440,451307016,1200,1542100903,18185990567,306298860,309366228,511610520,1795607702,12]⟩,⟨[fr971,fr176,fr2,fr113,fr882,fr5,fr19,fr6,fr8,fr124,fr20,fr30,fr13,fr883,fr923,fr167,fr972,fr888],[-19095440616,-14741403888,13674135576,5269557400,880721310,16324287102,10557600306,1128267540,3000,9471846488,9020599804,42089345040,765747150,773415570,1279026300,1564871250,3372084603,30]⟩,⟨[fr971,fr176,fr205,fr2,fr113,fr893,fr5,fr19,fr6,fr8,fr9,fr124,fr30,fr13,fr923,fr167,fr207,fr888],[-444395760,400833790,1350252551,2771986548,2107822960,309366228,8776352533,1525372440,451307016,1200,352288524,1542100903,18185990567,306298860,511610520,625948500,1795607702,12]⟩,⟨[fr971,fr176,fr205,fr201,fr122,fr113,fr882,fr5,fr6,fr8,fr30,fr883,fr923,fr973,fr167,fr14,fr207,fr888],[5107378104,6346381108,2415714386,153149430,6144738020,1053911480,176144262,4248381624,225653508,600,4841994804,154683114,255805260,999295497,312974250,623307054,747612620,6]⟩,⟨[fr176,fr205,fr2,fr113,fr882,fr5,fr19,fr6,fr8,fr124,fr30,fr13,fr883,fr923,fr974,fr887,fr207,fr888],[400833790,1350252551,2771986548,2107822960,352288524,8776352533,1525372440,451307016,1200,1542100903,18185990567,306298860,309366228,511610520,1070344260,807501240,1795607702,12]⟩,⟨[fr2,fr341,fr882,fr5,fr19,fr6,fr8,fr28,fr20,fr12,fr13,fr870,fr993,fr346,fr347,fr896,fr46,fr985],[5964749160,5492575280,1110862650,16189879584,3393021630,1102144620,3000,9537664756,8749188938,4313651760,767675760,18701537112,891837210,7618005072,3757560009,3757560009,4022552070,30]⟩,⟨[fr2,fr341,fr5,fr19,fr6,fr8,fr9,fr28,fr20,fr12,fr13,fr870,fr995,fr346,fr347,fr900,fr46,fr985],[5964749160,5492575280,16189879584,3393021630,1102144620,3000,1110862650,9537664756,8749188938,4313651760,767675760,18701537112,891837210,7618005072,3757560009,3757560009,4022552070,30]⟩,⟨[fr2,fr341,fr5,fr19,fr6,fr8,fr28,fr20,fr12,fr13,fr870,fr997,fr346,fr347,fr998,fr904,fr46,fr985],[5964749160,5492575280,16189879584,3393021630,1102144620,3000,9537664756,8749188938,4313651760,767675760,18701537112,1110862650,7618005072,3757560009,891837210,3757560009,4022552070,30]⟩,⟨[fr1001,fr2,fr341,fr882,fr5,fr19,fr6,fr8,fr28,fr20,fr13,fr909,fr346,fr347,fr887,fr1002,fr46,fr985],[891837210,5964749160,5492575280,28814271,16189879584,3393021630,1102144620,3000,9537664756,8749188938,767675760,23015188872,7618005072,3757560009,4313651760,1082048379,4022552070,30]⟩]
private theorem frk17006:FQ.allOk 17 frc17006=true:=by decide +kernel
@[reducible] private noncomputable def frc18000:List FQ.C:=[⟨[fr131,fr2,fr113,fr132,fr5,fr19,fr6,fr8,fr9,fr124,fr20,fr12,fr13,fr116,fr133,fr134,fr135,fr46,fr121],[11508070116,11195313438,9212604110,717538410,13300740816,1292503458,1260912990,3000,1750600230,10203958774,3054899882,7036577280,848174340,17352712188,410852580,4854140721,4854140721,11205060570,30]⟩,⟨[fr131,fr2,fr113,fr5,fr19,fr6,fr8,fr10,fr124,fr20,fr12,fr13,fr116,fr138,fr139,fr134,fr140,fr46,fr121],[11508070116,11195313438,9212604110,13300740816,1292503458,1260912990,3000,717538410,10203958774,3054899882,7036577280,848174340,17352712188,410852580,1750600230,4854140721,4854140721,11205060570,30]⟩,⟨[fr131,fr2,fr113,fr5,fr19,fr6,fr8,fr124,fr20,fr12,fr13,fr116,fr142,fr139,fr134,fr143,fr144,fr46,fr121],[11508070116,11195313438,9212604110,13300740816,1292503458,1260912990,3000,10203958774,3054899882,7036577280,848174340,17352712188,717538410,1750600230,4854140721,410852580,4854140721,11205060570,30]⟩,⟨[fr131,fr152,fr2,fr113,fr4,fr5,fr19,fr6,fr8,fr124,fr20,fr13,fr153,fr134,fr120,fr154,fr155,fr46,fr121],[354114410,13695086,358433151,282513531,73719818,413870100,28339485,42030433,100,320473341,18280869,28272478,724512534,150746718,234552576,58353341,23917947,299782201,1]⟩,⟨[fr131,fr2,fr18,fr113,fr247,fr6,fr8,fr9,fr124,fr20,fr12,fr13,fr239,fr248,fr134,fr14,fr249,fr46,fr243],[3852089964,3376906872,6753723744,3107616080,348714450,486891120,3000,641454420,3242261476,7172720282,1803661260,325968780,5791276632,109889910,1587469389,6723364968,1587469389,4240855710,30]⟩,⟨[fr131,fr2,fr18,fr113,fr6,fr8,fr10,fr124,fr20,fr12,fr13,fr239,fr251,fr252,fr134,fr14,fr253,fr46,fr243],[3852089964,3376906872,6753723744,3107616080,486891120,3000,348714450,3242261476,7172720282,1803661260,325968780,5791276632,109889910,641454420,1587469389,6723364968,1587469389,4240855710,30]⟩,⟨[fr131,fr2,fr18,fr113,fr6,fr8,fr124,fr20,fr12,fr13,fr239,fr255,fr252,fr134,fr256,fr14,fr257,fr46,fr243],[3852089964,3376906872,6753723744,3107616080,486891120,3000,3242261476,7172720282,1803661260,325968780,5791276632,348714450,641454420,1587469389,109889910,6723364968,1587469389,4240855710,30]⟩,⟨[fr131,fr267,fr2,fr18,fr113,fr6,fr8,fr124,fr20,fr13,fr268,fr134,fr242,fr269,fr270,fr14,fr46,fr69,fr243],[372448738,10988991,331310558,662612116,310761608,48689112,300,305085760,678991253,32596878,721213014,153961842,180366126,64145442,34871445,678716626,392184925,31900646,3]⟩,⟨[fr277,fr131,fr271,fr18,fr8,fr96,fr278,fr167,fr34,fr164,fr165,fr279,fr273,fr14,fr263,fr83,fr99,fr46,fr243],[-45243604,739849488,10988991,1049585106,300,2288275470,162984390,60122042,280347264,64145442,89816400,32596878,34871445,1010027184,81698400,570039597,2333896986,261101181,3]⟩,⟨[fr457,fr445,fr341,fr458,fr5,fr7,fr8,fr28,fr20,fr86,fr12,fr13,fr379,fr459,fr460,fr14,fr461,fr46,fr442],[764203839,1121272569,883226749,94789353,1388149734,606797076,163093527,1002249659,338460580,1216765272,83859300,248212065,1317236718,101132796,471369102,139669611,471369102,901876896,3]⟩,⟨[fr457,fr445,fr341,fr5,fr7,fr9,fr28,fr20,fr86,fr12,fr13,fr379,fr465,fr466,fr460,fr14,fr467,fr46,fr442],[764203839,1121272569,883226749,1388149734,606797076,94789353,1002249659,338460580,1216765272,83859300,248212065,1317236718,101132796,163093527,471369102,139669611,471369102,901876896,3]⟩,⟨[fr457,fr445,fr341,fr5,fr7,fr28,fr20,fr86,fr12,fr13,fr379,fr469,fr466,fr460,fr470,fr14,fr471,fr46,fr442],[764203839,1121272569,883226749,1388149734,606797076,1002249659,338460580,1216765272,83859300,248212065,1317236718,94789353,163093527,471369102,101132796,139669611,471369102,901876896,3]⟩,⟨[fr477,fr445,fr341,fr4,fr5,fr7,fr28,fr20,fr12,fr13,fr478,fr479,fr460,fr441,fr480,fr481,fr14,fr46,fr442],[606796776,4435023897,5149752094,448825200,5856756807,3640782456,5893811234,1522094920,503155800,1489272390,14665421700,2202846477,2760890832,7300591632,978561162,568736118,3130629183,4962436176,18]⟩,⟨[fr2,fr113,fr567,fr5,fr6,fr8,fr9,fr124,fr20,fr12,fr13,fr536,fr568,fr346,fr134,fr14,fr569,fr46,fr559],[5710278945,6762293150,548318730,3798119223,1896269580,4960213350,1195286850,7676948182,2519297216,10059612210,662886870,10052033244,826701720,2881324269,3609810333,9864556275,3609810333,8561119020,30]⟩,⟨[fr2,fr113,fr5,fr6,fr8,fr10,fr124,fr20,fr12,fr13,fr536,fr571,fr572,fr346,fr134,fr14,fr573,fr46,fr559],[5710278945,6762293150,3798119223,1896269580,4960213350,548318730,7676948182,2519297216,10059612210,662886870,10052033244,826701720,1195286850,2881324269,3609810333,9864556275,3609810333,8561119020,30]⟩,⟨[fr2,fr113,fr5,fr6,fr8,fr124,fr20,fr12,fr13,fr536,fr575,fr572,fr346,fr134,fr576,fr14,fr577,fr46,fr559],[5710278945,6762293150,3798119223,1896269580,4960213350,7676948182,2519297216,10059612210,662886870,10052033244,548318730,1195286850,2881324269,3609810333,826701720,9864556275,3609810333,8561119020,30]⟩,⟨[fr583,fr2,fr113,fr4,fr5,fr6,fr8,fr124,fr20,fr13,fr584,fr346,fr134,fr558,fr585,fr586,fr14,fr46,fr559],[496021032,3426167367,3773640806,851205252,1938389433,1137761748,2976128010,4379180842,546879044,397732122,11045540970,1558553511,2038205412,6035767326,717172110,328991238,5918733765,4285466160,18]⟩,⟨[fr2,fr113,fr893,fr5,fr19,fr6,fr8,fr9,fr124,fr20,fr30,fr12,fr13,fr870,fr894,fr346,fr134,fr895,fr888],[3464983185,2634778700,386707785,8162143551,1906715550,564133770,1500,440360655,4735923244,4510299902,21044672520,2347306875,382873575,7982849058,639513150,3372084603,1842675486,1842675486,15]⟩,⟨[fr2,fr113,fr5,fr19,fr6,fr8,fr10,fr124,fr20,fr30,fr12,fr13,fr870,fr897,fr898,fr346,fr134,fr899,fr888],[3464983185,2634778700,8162143551,1906715550,564133770,1500,386707785,4735923244,4510299902,21044672520,2347306875,382873575,7982849058,639513150,440360655,3372084603,1842675486,1842675486,15]⟩,⟨[fr2,fr113,fr5,fr19,fr6,fr8,fr124,fr20,fr30,fr12,fr13,fr870,fr901,fr898,fr346,fr134,fr902,fr903,fr888],[3464983185,2634778700,8162143551,1906715550,564133770,1500,4735923244,4510299902,21044672520,2347306875,382873575,7982849058,386707785,440360655,3372084603,1842675486,639513150,1842675486,15]⟩,⟨[fr908,fr2,fr113,fr893,fr5,fr19,fr6,fr8,fr124,fr20,fr30,fr13,fr909,fr346,fr134,fr887,fr910,fr911,fr888],[639513150,3464983185,2634778700,263419254,8162143551,1906715550,564133770,1500,4735923244,4510299902,21044672520,382873575,10330155933,3372084603,1842675486,2347306875,440360655,123288531,15]⟩]
private theorem frk18000:FQ.allOk 18 frc18000=true:=by decide +kernel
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
theorem cashF512x68p8c293fa64f:Rules53 .f 512 ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 0 t0 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz l0 x0 y0 un h.q.hc h.pay.pos h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases splitGap53 h.modT (by decide) (258) with d2x0|d2x0
     ·rcases step53 b (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 0 h.pay.floor ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ur d1x1 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 1 ezr d3x0 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc t0 h.q.hX y0 d1x1 az d2x0 h.bi hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 d2x0 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 3 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 d2x1 d0x0 az h.bi hz.hw ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 ezr ez h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 5 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 ezr ez erz h.q.hL d2x0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 ezr erz h.q.hL d2x1 d2x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 ezr h.q.hv.2 d1x2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 9 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 10 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d4x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 13 ezr erz h.q.hL d4x1 d4x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 ezr erz h.q.hL d3x1 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 18 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 20 ezr h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 21 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 22 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 d1x3 h.bi d2x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 re ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 1 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 3 ez erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 4 ezr ez erz h.q.hL d3x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 d1x3 h.bi hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 5 ezr ez erz h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 ezr ez erz h.q.hL d3x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 7 ezr erz h.q.hL d2x1 d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 12 ez h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 13 ezr erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 14 ezr ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 15 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 18 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 ezr ez erz h.q.hL d3x0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 15 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 19 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 ezr ez erz h.q.hL d3x0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 ezr erz h.q.hL d3x1 d3x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 21 ezr ez erz h.q.hL d3x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 ezr ez erz h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 23 ezr erz h.q.hL d2x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 ezr erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 ezr ez erz h.q.hL d3x0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 2 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 3 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 14 ezr ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 2 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with d1x0|d1x0
    ·exact False.elim (FQ.f6 frk6000 0 ez kwz h.q.hv.1 tf d1x0)
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 1 ez h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 kz ut d2x0 h.bi d0x0 h.q.he.2 ζ
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 2 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d1x0 ut d2x0 h.bi d0x0 d4x0 h.q.he.2 ζ
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 3 d4x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz d3x0 h.q.hc h.pay.pos d4x3 h.q.hX y0 tf h.bi d4x5 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 4 ez h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d1x0 ut d2x0 h.bi d0x0 d3x1 d3x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 0 ez kwz h.q.hv.1 tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 0 d0x0 d4x0 d2x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 5 ez h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 d4x0 d5x0 h.q.hK h.bi d0x1 d2x0 h.q.he.2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 6 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 d4x0 d5x0 h.bi d0x1 d2x0 h.q.he.2 ζ
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 0 ez kwz h.q.hv.1 tf d3x0)
      ·rcases step53 T (15) with d4x0|d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 4 h.q.hL h.q.hi h.cz d5x0 h.q.hc d2x0 d2x2 h.q.hX y0 tf d1x1 h.bi d6x0 d0x1 uk h.q.he.2 ζ
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exact False.elim (FQ.f2 frk2000 1 d6x0 d7x0 um)
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 7 ez h.q.hL h.cz d5x0 h.q.hc h.pay.pos d2x0 h.q.hX y0 d7x0 tf h.bi d0x1 uk h.q.he.2 ζ
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 5 h.q.hL kwz h.q.hi h.cz h.q.hc d2x2 h.q.hX y0 d7x0 d1x1 d6x0 h.bi d0x1 um h.q.he.2 d5x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 6 h.q.hL kwz h.q.hi h.cz h.q.hc d2x2 h.q.hX y0 d3x0 d7x0 d1x1 d6x0 h.bi d0x1 um d5x0 ζ
         ·exact False.elim (FQ.f2 frk2000 2 d2x0 d6x0 d4x0)
       ·rcases splitGap53 h.modT (by decide) (3) with d5x0|d5x0
        ·exact False.elim (FQ.f2 frk2000 3 d4x0 d5x0 um)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 8 ez h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 d5x0 d6x0 h.bi d0x1 uk um h.q.he.2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 d5x0 d6x0 h.bi d0x1 uk um h.q.he.2 ζ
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 0 h.so d2x0 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.pay.pos hg h.q.hX z0x1 d1x0 cm h.bi h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg h.q.hX ut z0x0 d2x0 z0x1 cm h.bi h.q.he.2 ζ
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 1 h.so d2x0 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.pay.pos hg h.q.hX ut z0x0 z0x1 cm d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg h.q.hX ut z0x0 d2x0 z0x1 cm h.bi h.q.he.2 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 2 h.so d3x0 av h.q.hL h.q.hi h.cz h.q.ha h.pay.pos d0x0 hg h.q.hX z0x1 d2x0 cm h.bi d0x1 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 3 h.so h.q.hv.2 av h.q.hL h.cz h.pay.pos d0x0 hg h.q.hX z0x0 d1x1 d3x0 z0x1 cm d0x1 um h.q.he.2 ζ
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 4 h.so d3x0 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.pay.pos d0x0 hg h.q.hX z0x0 z0x1 cm h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 3 h.so h.q.hv.2 av h.q.hL h.cz h.pay.pos d0x0 hg h.q.hX z0x0 d1x1 d3x0 z0x1 cm d0x1 um h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 8 her h.so ie uv h.q.hL z0x0 h.q.hi h.pay.pole.1 h.cz h.pay.pos z0x1 h.q.hX ut cm h.bi gr ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 0 hk h.so av hX h.q.hi h.b0 h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 d0x0 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 5 hk h.so h.q.hv.2 uv hX h.q.hi h.cz hL h.q.hc h.pay.pos hg wax1 ut d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 1 hk h.so av h.q.hi h.b0 h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 d0x0 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 6 hk h.so h.q.hv.2 uv h.q.hi h.cz wax2 h.q.hc h.pay.pos hg wax3 wax1 ut d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 2 hk h.so av h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 d0x0 wax3 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 7 hk h.so h.q.hv.2 uv h.q.hi h.cz h.q.hc h.pay.pos hg wax2 wax1 ut wax3 d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 9 g0x0 hk h.q.hi h.pay.pole.1 h.cz h.q.hr h.q.hc h.pay.pos ur wax1 wax2 wax0 h.q.hs h.bi d0x0 re ζ
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 10 g0x0 d0x0 hk h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos vr wax1 wax2 wax0 h.bi d0x5 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 3 hk y h.so av ue h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 d0x0 cm lmu xmu h.q.he.2 ζ
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 hk y h.so h.q.hv.2 uv h.q.hi h.cz h.pay.pos g0x0 ut d0x0 cm lmu xmu h.bi d1x0 h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 g0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 9 hk d2x1 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ur ut d1x0 d1x1 xmu h.bi ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 10 d2x0 hk y h.q.hi h.pay.pole.1 h.cz h.q.hr h.pay.pos d2x1 ur d1x0 d1x1 h.q.hs xmu h.bi d3x0 re ζ
      ·have vr:=hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 11 d2x0 d3x0 hk y h.so h.q.hi h.pay.pole.1 h.cz h.pay.pos vr d2x1 d1x0 d1x1 xmu h.bi d3x5 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 hk y h.so uv ue h.q.hi h.cz h.pay.pos rv ur ut d2x1 d1x0 d1x1 cm xmu h.bi ζ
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
   ·exact False.elim (FQ.f8 frk8000 1 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 2 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 13 wax0 high.eq h.so av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 14 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax1 h.q.hX ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 15 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.q.he.2 ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 1 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d2x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 11 wax0 g0x0 d1x0 h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi d2x0 d0x0 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 wax0 high.eq d2x1 d2x3 hg d3x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 16 wax0 g0x0 d2x1 d2x0 high.eq h.pay.floor ie h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc wax2 d3x0 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 17 wax0 high.eq h.so uv h.q.hL h.q.hi h.b0 h.cz wax1 h.q.hc h.pay.pos d0x1 d0x2 hg wax2 um h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 18 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av uv h.cz wax1 h.q.hc wax2 h.q.hX d1x1 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 19 wax0 g0x0 high.eq h.q.hv.2 h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 20 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc wax2 h.q.hX ut high.w5 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 21 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 22 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 23 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hc h.q.hX y7 wax0 h.bi h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hc wax1 h.q.hX ge8 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 1 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 2 g0x0 high.eq lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos h.q.hX y g0x1 ut h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 3 high.eq lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut g0x0 g0x1 h.q.he.2 high.w2 ζ
theorem cashF1024x68p09980c0cdd:Rules53 .f 1024 ⟨336678728,3000,-539874901,96724126,340065584,-141366857,-29303976,0,60122042,5000,10865626,16229704,-230282616,100,21381814,11623815,3662997⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 10 ezr h.so h.q.hv.2 h.cz l0 x0 y0 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d0x0 d1x0 h.bi uk ζ
    ·rcases step53 k (-1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 11 t0 ezr h.so h.q.hv.2 h.cz l0 x0 y0 h.q.hv.1 h.q.hr h.q.hc h.pay.pos d1x0 d2x0 re ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 t0 ezr d2x0 h.so h.cz l0 x0 y0 h.q.hr un h.q.he.1 h.q.hc h.pay.pos d1x0 h.bi ζ
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 t0 ezr h.so h.q.hv.2 h.pay.pole.1 h.cz l0 x0 y0 h.q.hv.1 h.q.hr h.q.hc h.pay.pos ut d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 14 t0 ezr d1x0 h.so h.pay.pole.1 h.cz l0 x0 y0 h.q.hr un h.q.he.1 h.q.hc h.pay.pos h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 12 t0 ezr h.so d0x1 h.q.hv.2 d0x2 h.pay.pole.1 h.cz l0 x0 y0 h.q.hc h.pay.pos kz ut h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 12 t0 ezr h.so d0x1 h.q.hv.2 d0x2 h.pay.pole.1 h.cz l0 x0 y0 h.q.hc h.pay.pos kz ut h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 13 t0 ezr h.so d0x1 h.q.hv.2 d0x2 h.pay.pole.1 h.cz l0 x0 y0 h.q.he.1 h.q.hc h.pay.pos ut h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 14 t0 ez h.so d0x1 h.q.hv.2 d0x2 h.cz l0 x0 y0 h.q.hc h.pay.pos ut d0x3 h.bi d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 15 t0 ez h.so d0x1 h.q.hv.2 d0x2 h.cz l0 x0 y0 h.q.hc h.pay.pos ut d0x3 h.bi d0x0 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 3 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases splitGap53 h.modT (by decide) (514) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 16 ezr h.q.hv.2 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 d1x1 az d2x0 h.bi hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 17 h.pay.floor ezr h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 d2x0 az h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 18 ezr h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 d2x1 d0x0 az h.bi hz.hw ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 19 h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d0x0 h.bi d1x0 h.limit d1x1 re ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 20 h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 22 ezr h.q.hv.2 h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 23 ezr h.q.hv.2 d1x2 h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 ezr h.q.hv.2 h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 1 ezr ez h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 ezr h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d2x0 hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 3 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 ezr h.q.hv.2 h.q.hL d2x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 ezr h.q.hv.2 h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 ezr h.q.hv.2 h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 8 h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 hz.hw ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 ezr h.q.hv.2 h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 d1x3 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 3 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 ezr h.q.hv.2 h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 12 ezr h.q.hv.2 h.q.hL d2x1 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 d1x3 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 14 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 ezr h.q.hv.2 h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 16 ezr h.q.hv.2 h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 17 ezr h.q.hv.2 h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 d1x3 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 ezr h.q.hv.2 h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 d1x3 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 3 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 19 ezr h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 21 ezr h.q.hv.2 h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 22 ezr h.q.hv.2 h.q.hL d2x1 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 d1x3 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 ezr h.q.hv.2 h.q.hL d3x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 ezr h.q.hv.2 h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 ezr h.q.hv.2 h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 0 ezr h.q.hv.2 h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 hz.hw ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 1 ezr h.q.hv.2 h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 ezr h.q.hv.2 h.q.hL d3x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 ezr h.q.hv.2 h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 ezr h.q.hv.2 h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 2 ezr h.q.hv.2 h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 d1x3 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 16 ezr h.q.hv.2 h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 4 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.cash67 with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (127) with d1x0|d1x0
    ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 3 ez kwz h.q.hv.1 tf d1x0)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 ez h.q.hL h.cz h.q.hv.1 h.q.he.1 d2x0 h.q.hc h.pay.pos h.q.hX y0 kz ut d3x0 h.bi d0x0 ζ
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 16 h.so h.q.hv.2 h.q.hL h.cz h.q.he.1 h.q.hc h.pay.pos h.q.hX d3x0 y0 d1x0 ut h.bi d0x0 d4x0 ζ
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 17 d4x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz d2x0 h.q.hc h.pay.pos d4x3 h.q.hX y0 tf h.bi d4x5 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 18 ez h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d1x0 ut tf h.bi d0x0 d2x1 d2x0 ζ
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 3 ez kwz h.q.hv.1 tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 0 d0x0 d4x0 d2x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 19 ez h.so h.q.hv.2 h.q.hL kwz h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 d4x0 d5x0 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 20 h.so h.q.hv.2 h.q.hL h.cz h.q.he.1 h.q.hc h.pay.pos h.q.hX d5x0 y0 d3x0 d4x0 h.bi d1x0 d2x0 ζ
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.modT (by decide) (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 ez h.q.hv.2 h.q.hL h.cz d3x0 h.q.hc d2x0 d2x2 h.q.hX y0 tf d0x1 d4x0 h.bi d1x0 uk ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 21 ez h.q.hv.2 h.q.hL h.cz d3x0 h.q.hc h.pay.pos d2x0 h.q.hX y0 d4x0 tf h.bi d1x0 uk ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 6 h.q.hL h.q.hi h.cz h.q.hv.1 h.q.hc h.pay.pos d2x2 h.q.hX y0 tf d0x1 h.bi d3x1 um h.q.he.2 d3x0 ζ
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact False.elim (FQ.f1 frk1000 0 d0x0 d1x4)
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 4 h.so ie d2x0 h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX ut z0x1 d1x0 cm h.bi d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 7 h.so ie h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX ut z0x0 d2x0 z0x1 cm h.bi d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 5 d1x0 h.so ie av h.q.hL h.pay.pole.1 h.cz h.q.ha h.pay.pos hg h.q.hX ut h.q.hK z0x1 cm h.bi h.q.he.2 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 6 h.so h.q.hv.2 d3x0 av h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg d0x0 h.q.hX z0x1 d2x0 cm h.bi h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 7 h.so h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX z0x0 d1x1 d3x0 z0x1 cm h.bi um h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 8 d2x0 h.so h.q.hv.2 av h.q.hL h.cz h.q.ha h.pay.pos hg d0x0 h.q.hX z0x1 cm h.bi d0x1 uk h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 8 her h.so ie uv h.q.hL z0x0 h.q.hi h.cz h.pay.pos z0x1 h.q.hX ut cm h.bi gr h.q.he.2 ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 4 hk h.so h.q.hv.2 av hX h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 hk h.so h.q.hv.2 hX h.cz hL h.q.hv.1 h.q.hc h.pay.pos hg wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 5 hk h.so h.q.hv.2 av h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 hk h.so h.q.hv.2 h.cz wax2 h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 6 hk h.so h.q.hv.2 av h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 d0x0 wax3 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 hk h.so h.q.hv.2 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 ut wax3 d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 g0x0 hk h.so ie h.cz h.q.hr h.q.hc h.pay.pos ut wax1 wax2 wax0 h.bi d1x0 d0x0 re ζ
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 g0x0 hk h.so ie h.cz h.q.hr h.q.hc h.pay.pos d1x0 wax1 wax2 wax0 h.bi d0x0 d2x0 re ζ
      ·rcases step53 T (7) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 12 g0x0 hk h.q.hv.2 h.cz h.q.hc d2x0 d2x2 ur wax1 wax2 wax0 d1x1 h.bi d3x0 d0x0 uk h.q.he.2 ζ
       ·rcases splitGap53 h.modT (by decide) (1) with d4x0|d4x0
        ·exact False.elim (FQ.f2 frk2000 4 d3x0 d4x0 um)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 11 g0x0 hk h.q.hv.2 h.cz h.q.hc h.pay.pos d2x0 ur wax1 wax2 d4x0 wax0 h.bi d0x0 uk h.q.he.2 ζ
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 g0x0 d0x0 hk h.so h.q.hv.2 h.pay.pole.1 h.cz h.q.hc h.pay.pos vr wax1 wax2 wax0 h.bi d0x5 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 7 hk y h.so h.q.hv.2 av h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 d0x0 cm lmu xmu h.bi h.q.he.2 re ζ
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 13 hk y h.so h.q.hv.2 h.cz h.q.hv.1 h.pay.pos g0x0 ut d0x0 cm lmu xmu h.bi d1x0 um h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 4 d2x0 g0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 hk d2x1 y h.so h.q.hv.2 ie ue h.cz h.pay.pos g0x0 rv ut d1x0 d1x1 xmu h.bi re ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 15 d2x0 hk y h.so ie h.cz h.q.hr h.pay.pos d2x1 ut d1x0 d1x1 xmu h.bi d4x0 d3x0 re ζ
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 16 d2x0 hk y h.so ie h.cz h.q.hr h.pay.pos d4x0 d2x1 d1x0 d1x1 xmu h.bi d3x0 d5x0 re ζ
        ·rcases step53 T (7) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 8 d2x0 hk y h.q.hv.2 h.cz d5x0 d5x2 d2x1 ur d1x0 d1x1 d4x1 xmu h.bi d6x0 d3x0 uk h.q.he.2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 17 d2x0 hk d6x0 y h.q.hv.2 h.cz h.pay.pos d5x0 d2x1 ur d1x0 d1x1 xmu h.bi d3x0 uk h.q.he.2 ζ
      ·have vr:=hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 18 d2x0 d3x0 hk y h.so h.q.hv.2 h.pay.pole.1 h.cz h.pay.pos vr d2x1 d1x0 d1x1 xmu h.bi d3x5 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 19 hk y h.so h.q.hv.2 ie ue h.cz h.pay.pos rv ut d2x1 d1x0 d1x1 cm xmu h.bi re ζ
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
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 5 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 6 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 20 wax0 high.eq h.so h.q.hv.2 ie av hw la h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 21 wax0 high.eq h.q.hv.2 av la h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax1 h.q.hX ut h.bi h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 22 wax0 high.eq h.q.hv.2 av la wax2 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.bi h.q.he.2 ζ
   ·rcases step53 r (716) with d0x0|d0x0
    ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 7 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d0x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 13 wax0 g0x0 d0x0 h.so h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi d2x0 d1x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 23 wax0 d2x1 d2x0 high.eq h.so h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 h.bi d1x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 0 wax0 high.eq h.so h.q.hv.2 h.q.hL h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d1x1 d1x2 wax2 h.bi um h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 1 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX d1x1 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 2 wax0 g0x0 high.eq h.q.hv.2 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x2 d0x3 h.bi d0x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 3 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc d0x1 wax2 h.q.hX ut d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 4 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 4 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 5 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX y7 wax0 h.bi h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 6 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ge8 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 7 g0x0 high.eq g0x1 lm h.q.hv.2 av la h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos h.q.hX y h.bi h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 8 g0x0 high.eq lm h.q.hv.2 av la h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos h.q.hX y g0x1 h.bi h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 9 high.eq lm h.q.hv.2 av la h.q.hL h.cz h.q.hv.1 h.pay.pos h.q.hX y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
theorem cashF1024x68p90f6fabd81:Rules53 .f 1024 ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 0 ezr erz ue h.q.hi h.pay.pole.1 h.cz l0 y0 un h.q.hc h.pay.pos kz ur h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 3 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases splitGap53 h.modT (by decide) (514) with d2x0|d2x0
     ·rcases step53 w (0) with d3x0|d3x0
      ·rcases step53 T (2049) with d4x0|d4x0
       ·rcases splitGap53 h.modT (by decide) (512) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 22 ezr h.q.hL h.q.hi h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc t0 y0 d1x1 d5x0 h.bi d3x0 ζ
        ·exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 8 un d5x0 d4x0)
       ·rcases splitGap53 h.modT (by decide) (512) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 23 ezr d4x0 av h.q.hL h.q.hi h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 y0 d1x1 d5x0 h.bi d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 0 h.pay.floor ezr h.q.hL h.q.hi h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc y0 d5x0 d1x1 h.bi d3x0 ζ
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 1 ezr d3x0 erz h.q.hL h.cz h.q.he.1 h.q.hc t0 y0 d1x1 az d2x0 h.bi d4x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 2 h.pay.floor ezr h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d4x0 t0 y0 d1x1 az h.bi hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 3 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc y0 d2x0 d1x1 az h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 4 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 d2x1 d0x0 h.bi hz.hw ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 5 ezr ez h.q.hL h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 y0 d0x0 h.bi h.limit d1x1 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 6 ezr d1x2 erz h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 y0 d1x3 h.bi d2x0 hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 7 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 8 ezr erz h.q.hL d2x1 d2x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 y0 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 9 h.q.hv.2 d1x2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 10 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 11 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 12 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 7 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 8 ezr erz h.q.hL d3x1 d3x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 y0 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 13 ezr ez h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 y0 d1x3 h.bi hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 10 ezr h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 11 ezr h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 14 ezr erz h.q.hL d2x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 7 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 15 ezr ez erz h.q.hL d3x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 16 ezr ez erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 17 ezr ez erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 18 ezr ez erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 19 ezr ez erz h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 20 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 7 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 15 ezr ez erz h.q.hL d3x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 16 ezr ez erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 17 ezr ez erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 18 ezr ez erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 21 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 22 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 15 ezr ez erz h.q.hL d3x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 23 ezr h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 17 ezr ez erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 18 ezr ez erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 0 h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 1 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 7 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 2 h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 3 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 4 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 5 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 6 erz h.q.hL d3x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 7 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 8 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 3 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 9 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 5 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 10 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d2x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 11 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 7 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 8 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 3 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 9 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 5 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 12 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 7 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 8 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 3 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 9 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 5 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 13 d2x1 d2x0 ve h.q.hL d3x0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 d1x3 h.bi d2x5 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 14 d2x1 d2x0 ve h.q.hL d3x1 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 d1x3 h.bi d2x5 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 15 d2x1 d2x0 ve h.q.hL d3x0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 d1x3 h.bi d2x5 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 16 d2x1 d2x0 ve h.q.hL d3x0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 d1x3 h.bi d2x5 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 17 d2x1 d2x0 ve h.q.hL d3x0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 d1x3 h.bi d2x5 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 18 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 7 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 19 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 20 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 y0 ut d1x3 h.bi d1x0 d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 4 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 5 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 21 erz h.q.hL d3x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 7 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 8 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 22 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 9 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 5 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 23 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 0 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 7 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 8 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 22 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 9 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 5 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 1 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 7 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 8 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 22 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 9 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 5 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi d1x0 h.limit d2x0 ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 2 d2x1 d2x0 ve h.q.hL d3x0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 d1x3 h.bi d2x5 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 3 d2x1 d2x0 ve h.q.hL d3x1 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 d1x3 h.bi d2x5 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 4 d2x1 d2x0 ve h.q.hL d3x0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 d1x3 h.bi d2x5 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 5 d2x1 d2x0 ve h.q.hL d3x0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 d1x3 h.bi d2x5 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 6 d2x1 d2x0 ve h.q.hL d3x0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 d1x3 h.bi d2x5 ζ
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 1 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos y0 kz ut tf h.bi uk ζ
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 h.so d2x0 av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha un h.pay.pos hg z0x1 d1x0 cm h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 7 h.so ie uv h.q.hL h.pay.pole.1 h.cz un h.pay.pos hg z0x0 d2x0 z0x1 cm h.bi h.q.he.2 ζ
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 15 h.so d2x0 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.pay.pos hg ut z0x0 z0x1 cm d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 7 h.so ie uv h.q.hL h.pay.pole.1 h.cz un h.pay.pos hg z0x0 d2x0 z0x1 cm h.bi h.q.he.2 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 16 h.so d3x0 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.pay.pos hg d0x0 z0x1 d2x0 cm d0x1 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 17 h.so h.q.hv.2 av h.q.hL h.cz h.pay.pos hg d0x0 z0x0 d1x1 d3x0 z0x1 cm d0x1 um h.q.he.2 ζ
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 18 h.so d3x0 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.pay.pos hg d0x0 z0x0 z0x1 cm h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 17 h.so h.q.hv.2 av h.q.hL h.cz h.pay.pos hg d0x0 z0x0 d1x1 d3x0 z0x1 cm d0x1 um h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 8 her h.so ie uv h.q.hL z0x0 h.q.hi h.cz h.pay.pos hg z0x1 ut cm h.bi gr ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 10 hk h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 hs d0x0 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 19 hk h.so h.q.hv.2 uv h.q.hi h.pay.pole.1 h.cz hL h.q.hc h.pay.pos hg wax1 d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 11 hk h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 hs d0x0 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 20 hk h.so h.q.hv.2 uv h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax3 wax1 d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 12 hk h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 hs d0x0 wax3 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 hk h.so h.q.hv.2 uv h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax1 wax3 d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 9 g0x0 ue h.q.hi h.pay.pole.1 h.cz h.q.hr h.q.hc h.pay.pos ur wax2 wax0 h.q.hs h.bi d0x0 uk ζ
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 10 g0x0 d0x0 hk h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos vr wax2 wax0 h.bi d0x5 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 13 hk y h.so av ue h.q.hi h.pay.pole.1 h.cz h.q.ha un h.pay.pos g0x0 hs d0x0 cm lmu h.q.he.2 ζ
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 22 hk y h.so h.q.hv.2 uv h.q.hi h.pay.pole.1 h.cz h.pay.pos g0x0 d0x0 cm lmu h.bi d1x0 h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 4 d2x0 g0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 hk d2x1 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ur ut d1x0 d1x1 h.bi ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 d2x0 y ue h.q.hi h.pay.pole.1 h.cz h.q.hr h.pay.pos d2x1 ur d1x0 d1x1 h.q.hs h.bi d3x0 uk ζ
      ·have vr:=hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 d2x0 d3x0 hk y h.so h.q.hi h.pay.pole.1 h.cz h.pay.pos vr d2x1 d1x0 d1x1 h.bi d3x5 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 2 hk y h.so uv ue h.q.hi h.cz h.pay.pos rv ur ut d2x1 d1x0 d1x1 cm h.bi ζ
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
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 5 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 6 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 3 wax0 high.eq av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax2 ut h.q.he.2 ζ
   ·rcases splitGap53 h.q.hp (by decide) (460) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 4 wax0 high.eq av la h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 5 wax0 high.eq h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz un h.q.hc h.pay.pos hg wax1 d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 6 wax0 high.eq av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 7 wax0 high.eq av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax2 ut h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 8 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av uv h.cz wax1 h.q.hc wax2 d1x1 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 9 wax0 g0x0 high.eq h.q.hv.2 h.cz wax1 h.q.hv.1 h.q.hc wax2 ut d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 10 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc wax2 ut high.w5 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 11 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 ut d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 11 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 12 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc y7 wax0 h.bi h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 13 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc wax1 ge8 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 14 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos y ut h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 15 g0x0 high.eq lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos y g0x1 ut h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 high.eq lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos y ut g0x0 g0x1 h.q.he.2 high.w2 ζ
theorem cashA128x68p7fe7469eb5:Rules53 .a 128 ⟨1630545684,1210231624,-1676618815,492780433,883226749,-1375991182,0,0,405588424,1075365550,27953100,82737355,-817905366,202265692,54364509,31596451,33710932⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 11 z0x0 ezr h.so erz ue h.q.hi h.cz z0x1 z0x2 z0x3 un h.q.hc h.pay.pos h.pay.pole.1 h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 12 z0x0 ezr h.so erz ue h.q.hi z0x1 z0x2 un h.q.hc h.pay.pos h.pay.pole.1 z0x3 z0x4 h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 17 z0x0 ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX z0x1 ut rb h.bi h.limit d1x1 d0x0 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact False.elim (FQ.f3 frk3000 1 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 18 z0x0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x0 ezr h.q.hv.2 erz h.q.hL d2x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 21 z0x0 h.q.hv.2 d1x2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 22 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit re d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 23 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact False.elim (FQ.f3 frk3000 1 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 1 d1x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 1 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 0 z0x0 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d3x0 d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 1 z0x0 ezr erz h.q.hL d4x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 d2x0 d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 2 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 d2x0 d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 3 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 d2x0 d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 4 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 d2x0 d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 5 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 6 z0x0 h.q.hv.2 erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 7 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 8 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 9 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 10 z0x0 ezr erz h.q.hL h.q.hi h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX z0x1 d1x3 h.bi d2x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 11 z0x0 ezr ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pole.1 h.q.hX z0x1 ut d1x3 h.bi hz.hw ζ
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 frk8000 4 z0x0 d2x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 1 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 1 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 13 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 14 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 1 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 ezr erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d4x0 re d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 22 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 1 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 re d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 1 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 re d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 frk8000 4 z0x0 d2x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 1 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 1 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 1 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 5 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 ezr ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr un h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 3 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 1 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 4 z0x0 ezr erz h.q.hL d3x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 re d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 5 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 6 z0x0 ezr ez erz h.q.hL d4x0 h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 8 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 9 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 1 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 10 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 re d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 11 z0x0 ezr h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 8 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 1 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 12 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 re d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 13 z0x0 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ur d1x1 h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 14 z0x0 h.pay.floor ezr ez h.q.hv.2 h.q.hL h.q.hv.1 h.q.hc z0x1 h.q.hX z0x2 az rb h.bi hz.hw re ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 15 h.pay.floor ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX z0x1 z0x0 az rb h.bi hz.hw re ζ
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 frk6000 1 z0x0 ez kwz h.q.hv.1 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 13 z0x0 h.q.hL z0x1 kwz h.q.hi h.cz h.q.hc h.pay.pos z0x2 d2x0 ut h.bi d5x0 d0x0 d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 14 ez d5x0 h.so h.q.hL z0x1 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos z0x2 d2x0 ut d4x0 ay d3x1 d1x0 ζ
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 13 z0x0 h.q.hL z0x1 kwz h.q.hi h.cz h.q.hc h.pay.pos z0x2 d2x0 ut h.bi d5x0 d0x0 d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 14 z0x0 ez d5x0 h.so h.q.hL z0x1 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos z0x2 ut h.q.he.2 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 z0x0 h.pay.floor ez h.so d3x1 d3x2 h.q.hL z0x1 h.cz h.q.hc z0x2 ut h.bi d0x0 h.q.he.2 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 17 z0x0 h.so d3x1 d3x2 h.q.hL z0x1 h.q.hi h.cz h.q.hc z0x2 ut d3x3 h.bi d0x0 h.q.he.2 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 z0x0 h.pay.floor ez h.so d3x1 d3x2 h.q.hL z0x1 h.cz h.q.hc z0x2 ut h.bi d0x0 h.q.he.2 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 18 z0x0 h.so d3x1 d3x2 h.q.hL z0x1 h.q.hi h.cz h.q.hc z0x2 ut d3x3 h.bi d0x0 h.q.he.2 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 19 z0x0 h.so d3x1 d3x2 h.q.hL z0x1 h.q.hi h.cz h.q.hc z0x2 ut d3x3 h.bi d0x0 h.q.he.2 d1x0 ζ
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 1 z0x0 ez kwz h.q.hv.1 d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 0 d1x0 d4x0 d2x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 15 z0x0 h.so h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d3x0 d4x0 h.bi d0x0 d2x0 h.q.he.2 ζ
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d3x0)
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (FQ.f6 frk6000 1 z0x0 ez kwz h.q.hv.1 d4x0)
       ·rcases step53 T (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 20 z0x0 h.q.hL z0x1 h.q.hi h.cz h.q.hc d2x0 d2x2 z0x2 d4x0 d3x1 h.bi d0x0 uk h.q.he.2 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 2 d5x0 h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d4x0 h.bi d0x0 uk um h.q.he.2 ζ
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 16 z0x0 d0x0 ve h.q.hL z0x1 h.q.hi h.cz d1x0 h.q.hc h.pay.pos h.pay.pole.1 d0x3 z0x2 h.bi d0x5 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 17 z0x0 d0x0 ve h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos h.pay.pole.1 z0x2 kz h.bi d1x1 d0x5 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 18 z0x0 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos z0x1 h.q.hX z0x2 kz ut h.bi uk ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 19 ez z0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut z0x0 h.bi uk ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 21 z0x1 h.q.hv.2 uv h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 hg h.q.hX d0x0 cm h.bi uk h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 15 z0x1 d0x0 h.so av h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.pay.pos h.pay.pole.1 hg h.q.hX z0x0 cm h.bi h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 22 h.so h.q.hv.2 uv h.q.hL z0x0 h.cz h.pay.pos h.pay.pole.1 hg h.q.hX z0x2 ut d0x0 cm h.bi h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 16 d0x0 h.so av h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.pay.pos h.pay.pole.1 hg h.q.hX z0x2 z0x1 cm h.bi h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 23 z0x0 her h.so ie uv h.q.hi h.cz z0x1 h.pay.pos hg h.q.hX z0x2 ut cm h.bi gr ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 17 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz h.pay.pole.1 h.q.hX z0x1 z0x0 cm h.bi gr hw h.q.he.2 ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 9 hk h.so av hX h.q.hi h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax1 d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 18 hk h.so h.q.hv.2 uv hX h.cz hL h.q.hc h.pay.pos h.pay.pole.1 hg wax1 ut d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 10 hk h.so av h.q.hi h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax3 wax1 d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 19 hk h.so h.q.hv.2 uv h.cz wax2 h.q.hc h.pay.pos h.pay.pole.1 hg wax3 wax1 ut d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 11 hk h.so av h.q.hi h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax2 wax1 d0x0 wax3 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 20 hk h.so h.q.hv.2 uv h.cz h.q.hc h.pay.pos h.pay.pole.1 hg wax2 wax1 ut wax3 d0x0 h.bi wax0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 0 g0x0 hk h.so ue h.q.hi h.cz h.q.hc h.pay.pos h.pay.pole.1 wax2 rv ur ut wax1 wax0 h.bi ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 12 y h.so av ue h.q.hi h.cz h.q.ha h.q.hv.1 h.pay.pos h.pay.pole.1 g0x0 hs d0x0 cm lmu xmu h.bi h.q.he.2 ζ
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 21 hk y h.so h.q.hv.2 uv h.cz h.pay.pos h.pay.pole.1 g0x0 ut d0x0 cm lmu xmu h.bi d1x0 h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 2 d2x0 g0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 22 hk d2x1 y h.so ue h.q.hi h.cz h.pay.pos h.pay.pole.1 g0x0 rv ur ut d1x0 d1x1 xmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 23 d2x0 hk y h.so ue h.q.hi h.cz h.pay.pos h.pay.pole.1 d2x1 rv ur ut d1x0 d1x1 xmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 0 hk y h.so ue h.q.hi h.cz h.pay.pos h.pay.pole.1 rv ur ut d2x1 d1x0 d1x1 cm xmu h.bi ζ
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
   ·exact False.elim (FQ.f8 frk8000 5 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 6 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 1 wax0 high.eq h.so ie av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos h.pay.pole.1 hg h.q.hX wax2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 2 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 hg h.q.hX wax1 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 3 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax3 ζ
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 4 wax0 high.eq ie av la h.q.hL h.b0 h.cz wax1 h.q.hv.1 un h.q.hc h.pay.pos h.pay.pole.1 hg wax2 d0x0 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 5 g0x0 high.eq d0x0 la h.q.hL h.q.hi h.b0 h.cz wax1 h.q.hc h.pay.pos h.pay.pole.1 wax2 d1x0 d2x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 6 wax0 high.eq h.so h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos hg d2x1 d2x2 wax2 h.bi d1x0 um h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 7 wax0 high.eq d1x1 d1x0 h.so h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos h.pay.pole.1 hg wax2 h.bi d1x5 h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 8 wax0 g0x0 high.eq lm h.pay.floor ie av uv h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 d1x1 h.bi high.w2 ζ
    ·rcases step53 p (373) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 9 wax0 g0x0 high.eq h.q.hv.2 d0x1 h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut d0x3 h.bi h.q.he.2 d1x0 d0x0 ζ
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 10 wax0 g0x0 high.eq lm d1x0 h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 ut d0x3 d3x0 high.w2 d2x0 d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 11 wax0 g0x0 high.eq lm d3x0 d1x0 ie h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 ut h.bi d2x0 d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 12 wax0 g0x0 high.eq d2x1 d2x0 h.q.hv.2 h.cz wax1 h.q.hc h.pay.pole.1 h.q.hX wax2 d0x3 h.bi high.w2 d2x5 h.q.he.2 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 13 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc d0x1 h.q.hX wax2 ut d0x3 h.bi d1x0 h.q.he.2 d0x0 ζ
     ·exact False.elim (FQ.f6 frk6000 2 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 14 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 14 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 15 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 h.bi high.w2 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 16 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut ge8 h.bi high.w2 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 17 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y ut high.w2 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 18 g0x0 high.eq lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y g0x1 ut high.w2 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 19 high.eq lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y ut g0x0 g0x1 high.w2 h.q.he.2 ζ
theorem cashA64x68pc3cb81c612:Rules53 .a 64 ⟨1314582838,795421664,-1286980293,380685263,673396329,-1054065592,2832986,0,335320407,768694958,22096229,63208986,-627548314,165340445,39842895,18277291,27556724⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 20 z0x0 ezr erz h.q.hi h.pay.pole.1 h.cz z0x1 z0x2 z0x3 h.q.hv.1 h.q.hc h.pay.pos h.bi uk re ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 21 z0x0 ezr erz h.q.hi h.pay.pole.1 z0x1 z0x2 h.q.hv.1 h.q.hc h.pay.pos z0x3 z0x4 h.bi uk re ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 1 z0x0 d1x0 ez erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX z0x1 ut az h.bi d0x0 ζ
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 2 z0x0 ezr ez h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d1x0 h.bi h.limit d2x1 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 3 z0x0 ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 4 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 5 z0x0 ez erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 6 z0x0 ez d2x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 7 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 8 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 9 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX z0x1 d2x3 h.bi d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 11 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 14 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 15 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX z0x1 d2x3 h.bi d3x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 16 z0x0 ez d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 17 z0x0 h.q.hL d5x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d6x0 d4x0 re hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 18 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 19 z0x0 ez erz h.q.hL d6x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 20 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 21 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 22 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 23 z0x0 h.q.hL d5x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d6x0 d4x0 re hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 18 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 19 z0x0 ez erz h.q.hL d6x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 0 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 21 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 1 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 2 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 re ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 3 z0x0 h.q.hL d5x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d6x0 d4x0 re hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 18 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 19 z0x0 ez erz h.q.hL d6x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 0 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 21 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 1 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 4 z0x0 h.q.hL d5x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d6x0 d4x0 re hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 10 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 19 z0x0 ez erz h.q.hL d6x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 0 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 21 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 1 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 5 z0x0 d4x1 d4x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz d3x0 h.q.hc vr h.q.hX z0x1 d2x3 h.bi d4x5 ζ
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 6 z0x0 ezr h.q.hL d4x0 h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 7 z0x0 ezr h.q.hL d4x1 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 h.bi h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 8 z0x0 ezr h.q.hL d4x0 h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 9 z0x0 ezr h.q.hL d4x0 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 h.bi h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 10 z0x0 ezr h.q.hL d4x0 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 h.bi h.limit d3x0 ζ
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 11 z0x0 ezr h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX z0x1 d2x3 h.bi d4x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 4 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 5 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 12 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 13 z0x0 ezr h.q.hL d3x1 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d2x3 h.bi d4x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 4 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 5 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 12 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 14 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 15 z0x0 ezr h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d2x3 h.bi d4x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 4 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 5 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 12 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 16 z0x0 ezr h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d2x3 h.bi d4x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 4 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 5 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 12 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 17 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d1x1 h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 18 z0x0 h.pay.floor ezr ez av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 h.q.hX z0x2 rb h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 19 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 z0x0 rb h.bi ζ
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact False.elim (FQ.f6 frk6000 3 z0x0 ez kwz h.q.hv.1 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 22 z0x0 h.so h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d2x0 ut h.bi d1x0 d0x0 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 20 z0x0 d5x0 h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 ut d4x0 h.bi d1x0 ay d0x0 d3x1 h.q.he.2 ζ
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15003 23 z0x0 h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d2x0 ut h.q.hK h.bi d1x0 d0x0 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 0 z0x0 ez d5x0 h.so h.q.hL z0x1 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos z0x2 ut d1x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 20 z0x0 h.so d3x1 d3x2 h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 ut h.bi d1x0 d0x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 21 z0x0 h.so d3x1 d3x2 h.q.hL z0x1 h.q.hi h.cz h.q.hc z0x2 ut d3x3 h.bi d1x0 d0x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 20 z0x0 h.so d3x1 d3x2 h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 ut h.bi d1x0 d0x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 22 z0x0 ez h.so d3x1 d3x2 h.q.hL z0x1 h.cz h.q.hc z0x2 ut d3x3 h.bi d1x0 d0x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 23 z0x0 ez h.so d3x1 d3x2 h.q.hL z0x1 h.cz h.q.hc z0x2 ut d3x3 h.bi d1x0 d0x0 h.q.he.2 ζ
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 3 z0x0 ez kwz h.q.hv.1 d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 0 d1x0 d4x0 d2x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 1 z0x0 h.so h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d3x0 d4x0 h.bi d0x0 d2x0 h.q.he.2 ζ
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d3x0)
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exact False.elim (FQ.f6 frk6000 3 z0x0 ez kwz h.q.hv.1 d4x0)
       ·rcases step53 T (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 0 z0x0 h.q.hL z0x1 h.q.hi h.cz h.q.hc d2x0 d2x2 z0x2 d4x0 d3x1 h.bi d5x0 d0x0 uk h.q.he.2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 2 z0x0 d5x0 h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d4x0 h.bi d0x0 uk um h.q.he.2 ζ
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 3 z0x0 d0x0 ve h.q.hL z0x1 h.q.hi h.pay.pole.1 h.cz d1x0 h.q.hc h.pay.pos d0x3 z0x2 h.bi d0x5 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 4 z0x0 d0x0 ve h.q.hL z0x1 h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos z0x2 kz h.bi d1x1 d0x5 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 5 z0x0 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos z0x1 h.q.hX z0x2 kz ut h.bi uk ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 6 ez z0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut z0x0 h.bi uk ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 21 h.pay.floor z0x1 h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX d0x0 cm h.bi uk h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 22 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX z0x0 cm h.bi h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 1 h.so h.q.hv.2 uv h.q.hL z0x0 h.cz h.pay.pos hg h.q.hX z0x2 ut d0x0 cm h.bi um h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 23 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.pay.pos hg h.q.hX z0x2 z0x1 cm h.bi h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 2 z0x0 her h.so ie uv h.q.hi h.pay.pole.1 h.cz z0x1 h.pay.pos h.q.hX z0x2 ut cm h.bi gr ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 0 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hX z0x1 z0x0 cm h.bi gr hw ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 13 h.so av hX h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 hs d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 1 hk h.so h.q.hv.2 uv hX h.cz hL h.q.hc h.pay.pos hg wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 14 h.so av h.q.hi h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 hs d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 2 hk h.so h.q.hv.2 uv h.cz wax2 h.q.hc h.pay.pos hg wax3 wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 15 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 hs d0x0 wax3 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 3 hk h.so h.q.hv.2 uv h.cz h.q.hc h.pay.pos hg wax2 wax1 ut wax3 d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 3 g0x0 hk ue h.q.hi h.pay.pole.1 h.cz h.q.hr h.q.hc h.pay.pos wax2 ur wax1 wax0 h.bi d0x0 uk ζ
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 4 g0x0 d0x0 hk h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos vr wax2 wax1 wax0 h.bi d0x5 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 16 y h.so av ue h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 cm lmu xmu h.bi h.q.he.2 ζ
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 4 hk y h.so h.q.hv.2 uv h.cz h.pay.pos g0x0 ut d0x0 cm lmu xmu h.bi d1x0 um h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 3 d2x0 g0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 5 hk d2x1 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ur ut d1x0 d1x1 xmu h.bi ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 6 d2x0 hk y ue h.q.hi h.pay.pole.1 h.cz h.q.hr h.pay.pos d2x1 ur d1x0 d1x1 xmu h.bi d3x0 uk ζ
      ·have vr:=hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 7 d2x0 d3x0 hk y h.so h.q.hi h.pay.pole.1 h.cz h.pay.pos vr d2x1 d1x0 d1x1 xmu h.bi d3x5 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 8 hk y h.so uv ue h.q.hi h.cz h.pay.pos rv ur ut d2x1 d1x0 d1x1 cm xmu h.bi ζ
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
   ·exact False.elim (FQ.f8 frk8000 7 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 9 wax0 high.eq h.so av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 10 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 ut ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 11 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg ut wax3 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 12 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax2 ut ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 13 wax0 g0x0 high.eq lm h.pay.floor ie av uv h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 d1x1 h.bi high.w2 ζ
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact False.elim (FQ.f6 frk6000 4 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d1x0 h.q.he.2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 14 wax0 g0x0 high.eq ie d0x1 h.cz wax1 h.q.hc h.q.hX wax2 d1x0 ut d0x2 d0x3 h.bi d0x0 high.w2 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 15 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc d0x1 h.q.hX wax2 ut d0x3 h.bi d0x0 d1x0 h.q.he.2 ζ
     ·exact False.elim (FQ.f6 frk6000 2 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 16 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 16 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 17 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 h.bi h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 18 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut ge8 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 19 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 20 g0x0 high.eq lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y g0x1 ut h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 21 high.eq lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
theorem cashE64x68p7e9c8d0cf3:EvenRules53 64 ⟨466400316,20939660,-568547085,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩:=by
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
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 2 d0x0 ezr d4x0 yn h.q.hi h.q.hc h.pay.pos un d2x0 h.bi d3x0 re ζ
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 frk2000 5 d3x0 d5x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 3 d0x0 h.so h.q.hv.2 h.q.hc h.pay.pos h.q.hv.1 un d5x0 d2x0 az h.bi d4x0 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 4 d0x0 ez d4x0 h.so erz h.q.hc h.pay.pos h.q.hv.1 un d2x0 az h.bi ay ζ
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 5 d0x0 ez h.so h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 h.q.hr un h.q.he.1 d3x0 d1x1 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 6 d0x0 ezr d3x0 yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un h.bi d2x0 re ζ
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 7 d0x0 ez d2x0 erz h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d3x0 h.bi d1x1 ay ζ
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 frk2000 5 d2x0 d5x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 8 d0x0 h.so h.q.hv.2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d5x0 h.bi d1x1 d4x0 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 9 d0x0 ez d4x0 h.so erz h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d1x1 ay ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 10 d0x0 ez h.so d1x1 d1x2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d2x0 ay ζ
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 11 d0x0 ez d2x0 erz h.pay.pole.1 h.q.hc h.pay.pos un az d3x0 h.bi h.q.he.2 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 12 d0x0 ez d2x0 h.so d1x1 h.pay.pole.1 h.q.hc h.pay.pos un d3x0 ya h.bi h.q.he.2 ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 10 d0x0 ez h.so d1x1 d1x2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d2x0 ay ζ
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 11 d0x0 ez d2x0 erz h.pay.pole.1 h.q.hc h.pay.pos un az d3x0 h.bi h.q.he.2 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 13 d0x0 ez d2x0 h.so erz h.pay.pole.1 h.q.hc h.pay.pos un d3x0 h.bi h.q.he.2 ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 10 d0x0 ez h.so d1x1 d1x2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d2x0 ay ζ
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 11 d0x0 ez d2x0 erz h.pay.pole.1 h.q.hc h.pay.pos un az d3x0 h.bi h.q.he.2 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 12 d0x0 ez d2x0 h.so d1x1 h.pay.pole.1 h.q.hc h.pay.pos un d3x0 ya h.bi h.q.he.2 ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 10 d0x0 ez h.so d1x1 d1x2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d2x0 ay ζ
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 14 d0x0 ez d2x0 h.so d1x1 erz h.pay.pole.1 h.q.hc un d1x3 d3x0 h.bi ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 13 d0x0 ez d2x0 h.so erz h.pay.pole.1 h.q.hc h.pay.pos un d3x0 h.bi h.q.he.2 ζ
   ·rcases step53 a (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 15 d0x0 ez h.so d1x1 d1x2 erz h.pay.pole.1 h.q.hc un d1x3 h.bi ay d2x0 ζ
    ·rcases step53 k (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 16 d0x0 ez d2x0 h.so d1x1 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi d3x0 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 17 d0x0 ez d3x0 h.so d1x1 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d1x3 h.bi ay ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 18 h.pay.floor h.so h.q.hv.2 erz h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 d0x0 az h.bi ay ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 19 ez h.so kwz yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d0x0 h.bi h.q.he.2 ζ
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 3 h.so ie yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 h.q.hr un h.q.he.1 hg h.bi hw ζ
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
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f8 frk8000 9 lm h.q.hv.2 av h.q.hv.1 d2x0 hg d0x0 d3x0 h.q.he.2)
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact False.elim (FQ.f9 frk9000 0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d4x0 d0x0 h.q.he.2)
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 9 lm h.q.hv.2 h.q.hv.1 h.q.ha high.w5 d4x0 d0x0 d1x0 h.q.he.2)
    ·rcases step53 e (0) with d3x0|d3x0
     ·exact False.elim (FQ.f5 frk5000 0 high.eq d2x1 h.q.ha hg d0x0 d3x0)
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact False.elim (FQ.f9 frk9000 0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d4x0 d0x0 h.q.he.2)
      ·exact False.elim (FQ.f5 frk5000 1 d2x1 h.q.ha d4x0 d0x0 d1x0 h.q.he.2)
    ·rcases step53 w (85) with d3x0|d3x0
     ·exact False.elim (FQ.f9 frk9000 1 high.eq la h.b0 h.q.hv.1 h.q.ha hg d2x2 d1x0 h.q.he.2 d3x0)
     ·exact False.elim (FQ.f6 frk6000 5 d3x0 h.so h.b0 h.q.hv.1 d2x1 d1x0 h.q.he.2)
    ·exact False.elim (FQ.f7 frk7000 0 high.eq lm h.q.hv.2 ie h.q.hv.1 hg d2x1 d0x0)
    ·exact False.elim (FQ.f7 frk7000 0 high.eq lm h.q.hv.2 ie h.q.hv.1 hg d2x1 d0x0)
   ·rcases step53 r (42) with d2x0|d2x0
    ·exact False.elim (FQ.f6 frk6000 6 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d2x0)
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d6x0)
        ·rcases splitGap53 h.modT (by decide) (1) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (FQ.f6 frk6000 7 high.eq d1x0 h.q.ha hg d8x0 d0x0 h.q.he.2)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 4 d3x0 high.eq lm d2x0 h.q.hv.2 h.q.hc un d8x0 d6x1 d7x0 d0x0 h.bi d4x0 ay ζ
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (FQ.f6 frk6000 7 high.eq d1x0 h.q.ha hg d8x0 d0x0 h.q.he.2)
          ·rcases step53 T (99) with d9x0|d9x0
           ·rcases step53 p (15) with d10x0|d10x0
            ·exact False.elim (FQ.f11 frk11000 10 d3x0 high.eq lm d2x0 ie h.q.hv.1 un d8x0 d6x1 d0x0 d9x0 d10x0)
            ·rcases step53 k (52) with d11x0|d11x0
             ·exact False.elim (FQ.f8 frk8000 10 high.eq d3x0 lm h.q.hv.2 ie h.q.hv.1 d8x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 5 d3x0 high.eq lm h.pay.floor d2x0 d11x0 h.q.hc un d6x1 d0x0 h.bi d9x0 d4x0 ay ζ
           ·rcases step53 k (52) with d10x0|d10x0
            ·exact False.elim (FQ.f8 frk8000 10 high.eq d3x0 lm h.q.hv.2 ie h.q.hv.1 d8x0 d10x0)
            ·rcases splitGap53 h.modT (by decide) (25) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 6 d3x0 high.eq lm h.pay.floor d2x0 d10x0 h.q.hc un d6x1 d11x0 d0x0 h.bi d4x0 ay ζ
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 7 d3x0 high.eq lm h.pay.floor d2x0 d10x0 h.q.hv.2 h.q.hc h.q.hv.1 un d11x0 d0x0 h.bi ay ζ
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d7x0)
         ·rcases step53 T (3) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases splitGap53 h.modT (by decide) (0) with d10x0|d10x0
            ·exact False.elim (FQ.f4 frk4000 0 av h.q.hv.1 d6x0 d10x0 d5x0)
            ·exact False.elim (FQ.f2 frk2000 6 un d10x0 d8x0)
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact False.elim (FQ.f6 frk6000 7 high.eq d1x0 h.q.ha hg d10x0 d0x0 h.q.he.2)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 8 d3x0 high.eq d9x0 d2x0 yn h.q.hc un d10x0 d7x1 d0x0 h.bi d8x0 d4x0 d5x0 ζ
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact False.elim (FQ.f6 frk6000 7 high.eq d1x0 h.q.ha hg d9x0 d0x0 h.q.he.2)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 9 d3x0 high.eq h.pay.floor d2x0 h.q.hv.2 yn h.q.hc un d9x0 d7x1 d0x0 h.bi d4x0 d5x0 ζ
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f6 frk6000 7 high.eq d1x0 h.q.ha hg d7x0 d0x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 10 d3x0 high.eq d2x0 h.q.hv.2 yn h.pay.pole.1 h.q.hc un d7x0 d6x3 d0x0 h.bi d4x0 d5x0 ζ
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (FQ.f8 frk8000 11 high.eq d1x0 h.q.hi hg d8x0 d6x2 d4x0 h.q.he.2 d5x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 11 d3x0 high.eq lm yn h.pay.pole.1 h.q.hc un d6x1 d8x0 d6x3 d0x0 d7x0 d4x0 h.q.he.2 ζ
         ·exact False.elim (FQ.f4 frk4000 1 d7x0 d6x1 h.bi d4x0 h.q.he.2)
        ·exact False.elim (FQ.f5 frk5000 2 high.eq d3x0 d2x0 d6x1 d0x0 d5x0)
        ·exact False.elim (FQ.f5 frk5000 2 high.eq d3x0 d2x0 d6x1 d0x0 d5x0)
       ·exact False.elim (FQ.f7 frk7000 1 high.eq h.q.hv.2 h.q.hv.1 d5x1 hg d5x2 d0x0 h.q.he.2)
       ·exact False.elim (FQ.f6 frk6000 8 lm h.q.hv.2 h.q.hv.1 d5x1 hg d0x0 h.q.he.2)
      ·exact False.elim (FQ.f7 frk7000 2 d4x0 high.eq d4x1 h.q.hv.2 hg d0x0 h.q.he.2 high.w2)
     ·exact False.elim (FQ.f6 frk6000 9 d3x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d0x0 h.q.he.2)
     ·exact False.elim (FQ.f6 frk6000 10 d3x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d0x0 h.q.he.2)
     ·exact False.elim (FQ.f6 frk6000 11 lm h.q.hv.2 h.q.hv.1 h.q.ha d3x0 d0x0 h.q.he.2)
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 12 high.eq h.so ie la yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.q.ha hg d2x0 d3x0 ζ
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 13 high.eq h.so ie av h.q.hc h.pay.pos h.q.hv.1 h.q.he.1 d4x0 hg d2x0 d5x0 h.bi ay ζ
       ·rcases step53 k (38) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 14 h.so ie yn h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 hg d3x0 d5x0 h.bi d6x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 15 d1x0 high.eq d6x0 h.so ie h.q.hi h.q.hc h.pay.pos un d3x0 d2x0 d5x0 h.bi ay ζ
      ·rcases step53 k (38) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 16 h.so ie yn h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 hg d3x0 ut h.bi d5x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 17 d1x0 high.eq d5x0 ie yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un d3x0 d2x0 h.bi d4x0 ζ
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 frk2000 7 d4x1 d5x0 ay)
       ·rcases step53 r (52) with d6x0|d6x0
        ·exact False.elim (FQ.f9 frk9000 2 high.eq h.so ie h.b0 h.q.hv.1 d4x1 hg d3x0 d2x0 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 18 d1x0 high.eq d6x0 h.so h.q.hv.2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d2x0 d7x0 h.bi ay ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 19 d1x0 high.eq h.so ie h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 d7x0 d2x0 h.bi ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 20 high.eq h.pay.floor h.so ie h.b0 h.pay.pole.1 h.q.hc h.q.hv.1 un hg d2x0 d4x2 h.q.he.2 ay ζ
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact False.elim (FQ.f9 frk9000 3 high.eq d1x0 lm ie h.q.hv.1 d0x0 d2x0 d5x0 d6x0 ay)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 21 d1x0 high.eq lm h.pay.floor d6x0 ie h.q.hi h.q.hc un h.q.he.1 d4x1 d5x0 h.bi ay ζ
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (22) with d7x0|d7x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·exact False.elim (FQ.f7 frk7000 3 lm ie h.q.hv.1 hg d5x0 d0x0 ya d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 22 d1x0 high.eq d8x0 ie h.q.hc un d5x0 high.w5 d2x0 d4x1 d7x0 d6x0 h.bi high.w2 ζ
         ·rcases step53 p (23) with d8x0|d8x0
          ·rcases step53 a (4) with d9x0|d9x0
           ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 11 high.eq d1x0 h.pay.floor h.q.hv.2 ie h.q.hv.1 d0x0 d2x0 d9x0 d8x0)
           ·rcases step53 p (13) with d10x0|d10x0
            ·rcases step53 T (96) with d11x0|d11x0
             ·exact False.elim (FQ.f11 frk11000 12 d1x0 high.eq h.pay.floor ie h.q.hv.1 un d0x0 high.w5 d2x0 d4x1 d11x0 d10x0)
             ·rcases splitGap53 h.modT (by decide) (24) with d12x0|d12x0
              ·exact False.elim (FQ.f11 frk11000 13 d1x0 high.eq h.pay.floor d9x0 d11x0 ie h.q.hv.1 high.w5 d2x0 d4x1 d12x0 d10x0)
              ·rcases step53 p (10) with d13x0|d13x0
               ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 14 high.eq d1x0 h.pay.floor h.q.hv.2 ie h.q.hv.1 d0x0 high.w5 d2x0 d13x0)
               ·rcases step53 k (52) with d14x0|d14x0
                ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 15 d1x0 h.q.hv.2 ie h.q.hv.1 d0x0 high.w5 d2x0 d14x0)
                ·rcases step53 w (88) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 23 high.eq h.pay.floor d9x0 d14x0 h.q.hv.2 ie h.q.hc un hg d5x0 d12x0 h.bi d10x0 d15x0 ζ
                 ·exact False.elim (FQ.f6 frk6000 12 d1x0 d15x0 h.q.hv.2 h.q.hv.1 high.w5 d6x0 h.q.he.2)
            ·rcases step53 T (95) with d11x0|d11x0
             ·rcases splitGap53 h.modT (by decide) (23) with d12x0|d12x0
              ·exact False.elim (FQ.f11 frk11000 16 d1x0 high.eq d9x0 ie h.q.hv.1 un high.w5 d2x0 d4x1 d6x0 d12x0 d8x0)
              ·exact False.elim (FQ.f2 frk2000 8 un d12x0 d11x0)
             ·rcases step53 k (52) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 15 d1x0 h.q.hv.2 ie h.q.hv.1 d0x0 high.w5 d2x0 d12x0)
              ·rcases h.vCases with d13x0|⟨d13x0,d13x1,d13x2,d13x3,d13x4,d13x5⟩
               ·rcases splitGap53 h.modT (by decide) (24) with d14x0|d14x0
                ·rcases step53 r (44) with d15x0|d15x0
                 ·exact False.elim (FQ.f6 frk6000 13 lm d9x0 ie h.q.hv.1 hg d0x0 d15x0)
                 ·rcases step53 p (17) with d16x0|d16x0
                  ·exact False.elim (FQ.f11 (x10:=0) frk11000 17 high.eq d1x0 h.pay.floor d15x0 d12x0 un high.w5 d4x1 d6x0 d14x0 d16x0)
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 0 d1x0 high.eq h.pay.floor d16x0 d15x0 d12x0 d11x0 un high.w5 cm d6x0 d17x0 d13x0 ay ζ
                   ·rcases step53 w (88) with d18x0|d18x0
                    ·exact False.elim (FQ.f11 (x10:=0) frk11000 18 d17x0 d9x0 d15x0 d12x0 un d4x1 d6x0 d14x0 h.bi d18x0 d8x0)
                    ·exact False.elim (FQ.f6 frk6000 12 d1x0 d18x0 h.q.hv.2 h.q.hv.1 high.w5 d6x0 h.q.he.2)
                ·rcases step53 p (15) with d15x0|d15x0
                 ·rcases step53 w (88) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 1 high.eq h.pay.floor d10x0 d9x0 d12x0 h.q.hc un hg d5x0 d14x0 d6x0 h.bi d13x0 d16x0 ζ
                  ·exact False.elim (FQ.f6 frk6000 12 d1x0 d16x0 h.q.hv.2 h.q.hv.1 high.w5 d6x0 h.q.he.2)
                 ·rcases step53 r (44) with d16x0|d16x0
                  ·exact False.elim (FQ.f6 frk6000 13 lm d9x0 ie h.q.hv.1 hg d0x0 d16x0)
                  ·rcases step53 w (88) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 2 h.pay.floor d15x0 d9x0 d16x0 d12x0 h.q.hc un hg d5x0 d14x0 d6x0 h.bi d13x0 d17x0 ζ
                   ·exact False.elim (FQ.f6 frk6000 12 d1x0 d17x0 h.q.hv.2 h.q.hv.1 high.w5 d6x0 h.q.he.2)
               ·exact False.elim (FQ.f1 frk1000 4 d11x0 d13x4)
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact False.elim (FQ.f7 frk7000 3 lm ie h.q.hv.1 hg d5x0 d0x0 ya d9x0)
           ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
            ·rcases splitGap53 h.modT (by decide) (23) with d11x0|d11x0
             ·rcases step53 k (52) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 19 d1x0 d9x0 h.q.hv.2 ie h.q.hv.1 high.w5 d2x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 3 d1x0 high.eq d9x0 d12x0 h.q.hc un d5x0 high.w5 d2x0 d4x1 d11x0 d6x0 h.bi d10x0 ζ
             ·rcases step53 k (52) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 19 d1x0 d9x0 h.q.hv.2 ie h.q.hv.1 high.w5 d2x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 4 d1x0 high.eq d8x0 d9x0 d12x0 h.q.hv.2 h.q.hc un d11x0 high.w5 d6x0 h.bi d10x0 ay ζ
            ·exact False.elim (FQ.f2 frk2000 9 un d7x0 d10x4)
        ·rcases step53 p (47) with d7x0|d7x0
         ·rcases step53 a (6) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 5 d1x0 high.eq h.pay.floor ie h.q.hc h.q.hv.1 un d6x0 d2x0 d4x1 h.bi d7x0 ay d8x0 ζ
          ·rcases step53 T (83) with d9x0|d9x0
           ·exact False.elim (FQ.f11 frk11000 20 d1x0 high.eq h.pay.floor d8x0 ie h.q.hv.1 un high.w5 d2x0 d4x1 d9x0 d7x0)
           ·rcases step53 p (45) with d10x0|d10x0
            ·rcases step53 k (53) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 21 d1x0 h.q.hv.2 ie h.q.hv.1 d6x0 high.w5 d2x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 6 d1x0 high.eq h.pay.floor d11x0 ie h.q.hc h.q.hv.1 un high.w5 d2x0 d4x1 h.bi d10x0 ay ζ
            ·rcases step53 k (53) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 21 d1x0 h.q.hv.2 ie h.q.hv.1 d6x0 high.w5 d2x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 7 d1x0 high.eq h.pay.floor d11x0 d9x0 ie h.q.hc h.q.hv.1 un high.w5 d4x1 h.bi d7x0 ay ζ
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 21 d1x0 h.q.hv.2 ie h.q.hv.1 d6x0 high.w5 d2x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 8 d1x0 high.eq h.pay.floor d8x0 ie h.q.hi h.q.hc un h.q.he.1 d6x0 high.w5 d4x1 h.bi ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 9 d1x0 high.eq ie d3x1 h.q.hi h.pay.pole.1 h.q.hc un d0x0 d2x0 d3x2 d3x3 h.bi ay ζ
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (FQ.f1 frk1000 0 d5x0 d3x0)
       ·exact False.elim (FQ.f7 frk7000 4 high.eq d1x0 h.q.hi d3x1 d0x0 d3x2 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 10 d1x0 high.eq h.q.hi h.pay.pole.1 h.q.hc un d3x1 d0x0 d2x0 d5x2 d5x3 h.bi d4x0 ay ζ
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 a (18) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (25) with d9x0|d9x0
           ·rcases step53 a (14) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (24) with d12x0|d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 11 d1x0 high.eq h.pay.pole.1 h.q.hc un d3x1 high.w5 d2x0 d5x3 d14x0 d6x0 d4x0 d13x0 ay ζ
                ·exact False.elim (FQ.f3 frk3000 2 d14x0 d3x1 d4x0 h.q.he.2)
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 12 d1x0 high.eq d13x0 h.q.hi h.pay.pole.1 h.q.hc un d3x1 high.w5 d5x3 d12x0 d6x0 d4x0 ay ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 13 d1x0 high.eq h.q.hi h.pay.pole.1 h.q.hc un d3x1 d12x0 d2x0 d5x3 d11x0 d6x0 d4x0 ay ζ
             ·rcases step53 r (50) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 22 high.eq d3x1 hg d11x0 high.w5 ya d4x0 d12x0 h.q.he.2)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 14 d1x0 high.eq d12x0 h.q.hi h.pay.pole.1 h.q.hc un d11x0 d2x0 d5x3 d9x0 d6x0 d4x0 d10x0 ζ
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 23 high.eq d1x0 d10x0 d3x1 high.w5 d2x0 d4x0 d11x0 h.q.he.2)
             ·rcases step53 i (0) with d12x0|d12x0
              ·rcases step53 p (74) with d13x0|d13x0
               ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 0 high.eq d1x0 d11x0 high.w5 d5x3 d9x0 d12x0 d4x0 h.q.he.2 d13x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 15 high.eq d10x0 d11x0 d13x0 h.pay.pole.1 h.q.hc un hg high.w5 d9x0 d12x0 d6x0 d4x0 ay ζ
              ·exact False.elim (FQ.f3 frk3000 2 d12x0 d3x1 d4x0 h.q.he.2)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 16 d1x0 high.eq h.q.hi h.pay.pole.1 h.q.hc un d3x1 d9x0 d2x0 d5x3 d8x0 d6x0 d4x0 ay ζ
          ·rcases step53 w (93) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 17 high.eq h.q.hi h.pay.pole.1 h.q.hc un d3x1 hg d8x0 d2x0 d5x3 ya d6x0 d4x0 d9x0 ζ
           ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 1 high.eq d1x0 d9x0 d3x1 high.w5 d4x0 h.q.he.2 d7x0)
         ·rcases step53 p (52) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact False.elim (FQ.f3 frk3000 3 h.q.hi d3x1 d4x0 d9x0)
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 2 high.eq d1x0 h.pay.floor d9x0 d7x0 high.w5 d2x0 d10x0 d8x0)
            ·exact False.elim (FQ.f3 frk3000 2 d10x0 d3x1 d4x0 h.q.he.2)
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact False.elim (FQ.f3 frk3000 3 h.q.hi d3x1 d4x0 d9x0)
           ·rcases step53 i (0) with d10x0|d10x0
            ·rcases step53 p (54) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 3 high.eq d1x0 h.pay.floor d9x0 d7x0 high.w5 d2x0 d10x0 d11x0)
             ·rcases step53 k (55) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 4 high.eq d1x0 d9x0 d7x0 high.w5 d2x0 d10x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 18 d1x0 high.eq h.pay.floor d9x0 d7x0 d12x0 h.pay.pole.1 h.q.hc un high.w5 d10x0 d6x0 d4x0 ay ζ
            ·exact False.elim (FQ.f3 frk3000 2 d10x0 d3x1 d4x0 h.q.he.2)
        ·exact False.elim (FQ.f4 frk4000 1 d6x0 d3x1 h.bi d4x0 h.q.he.2)
      ·exact False.elim (FQ.f7 frk7000 5 d4x0 high.eq d4x1 d1x0 h.q.hi d0x0 d3x2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 19 d1x0 high.eq lm ie h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 high.w5 d2x0 d3x3 h.bi ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 19 d1x0 high.eq lm ie h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 high.w5 d2x0 d3x3 h.bi ay ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 20 d1x1 d1x0 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 21 d1x0 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 d1x1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 22 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 d1x1 cm h.bi high.w2 ζ
theorem cashP32x68p95578096ce:Rules53 .p 32 ⟨1911556461,1807671952,-1698183330,461997758,940991410,1402973168,-414035670,0,156487125,5000,25524905,37608918,-450570322,100,29357377,25780519,42634210⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 7 ezr erz kwz h.q.hi h.pay.pole.1 h.cz z0x1 z0x2 z0x3 h.q.he.1 h.q.hc h.pay.pos ur h.bi uk ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 8 ezr erz kwz h.q.hi h.pay.pole.1 z0x1 z0x2 h.q.he.1 h.q.hc h.pay.pos z0x3 z0x4 ur h.bi uk ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 5 z0x0 d0x0 ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos h.q.hX z0x1 d2x1 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 6 z0x0 d0x0 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX z0x1 ut d1x0 h.limit d1x1 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 7 z0x0 d0x0 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 8 z0x0 d0x0 erz h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 9 z0x0 d0x0 erz h.q.hL d2x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 10 z0x0 d0x0 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 11 z0x0 d0x0 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 12 z0x0 d0x0 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 13 z0x0 d0x0 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 14 z0x0 d0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 9 z0x0 d0x0 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 15 z0x0 d0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 11 z0x0 d0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 12 z0x0 d0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact False.elim (FQ.f7 frk7000 6 z0x0 d2x0 d0x0 h.q.hv.2 d1x2 h.q.he.1 vr vw)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 14 z0x0 d0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 9 z0x0 d0x0 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 16 z0x0 d0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 11 z0x0 d0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 12 z0x0 d0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact False.elim (FQ.f7 frk7000 6 z0x0 d2x0 d0x0 h.q.hv.2 d1x2 h.q.he.1 vr vw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 17 z0x0 h.pay.floor av erz h.q.hL h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ur d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 18 z0x0 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 d0x0 az h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 19 z0x0 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX z0x1 d0x0 h.bi h.limit d1x1 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 20 z0x0 erz h.q.hL h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 21 z0x0 erz h.q.hL d2x0 h.q.hi h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 22 z0x0 erz h.q.hL d2x1 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 23 z0x0 erz h.q.hL d2x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 0 z0x0 erz h.q.hL d2x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 1 z0x0 erz h.q.hL d2x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 2 z0x0 d1x2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 3 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 22 z0x0 erz h.q.hL d3x1 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 4 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 0 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 1 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 5 z0x0 d2x1 d2x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr h.q.hX z0x1 d1x3 h.bi d2x5 vw ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 3 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 22 z0x0 erz h.q.hL d3x1 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 6 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 0 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 1 z0x0 erz h.q.hL d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 7 z0x0 d2x1 d2x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr h.q.hX z0x1 d1x3 h.bi d2x5 vw ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 8 z0x0 h.pay.floor ezr av erz h.q.hL h.pay.pole.1 h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos z0x1 h.q.hX z0x2 h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 9 d1x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX z0x1 z0x0 ut az h.bi d0x0 ζ
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 10 h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 z0x0 ut d1x0 h.bi d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 11 h.pay.floor ezr erz h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 z0x0 d1x1 h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 9 z0x0 uv h.q.hL z0x1 kwz h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos z0x2 kz ut h.bi uk ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 10 z0x0 uv h.q.hL kwz h.q.hi h.q.he.1 h.q.hc h.pay.pos z0x1 h.q.hX z0x2 kz ut h.bi uk ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 11 z0x1 uv h.q.hL kwz h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos h.q.hX kz ut z0x0 h.bi uk ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 12 z0x1 h.so ie h.q.hL h.q.hi h.b0 h.cz h.q.he.1 h.pay.pos hg h.q.hX ut d0x0 cm uk um ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 22 z0x1 d0x0 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg h.q.hX z0x0 cm ζ
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 13 h.so ie h.q.hL h.q.hi h.b0 h.cz h.q.he.1 h.pay.pos hg h.q.hX z0x2 ut z0x1 d0x0 cm um ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 23 d0x0 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg h.q.hX z0x2 z0x1 cm ζ
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 14 z0x0 h.so ie h.q.hi h.b0 h.cz z0x1 h.q.he.1 h.pay.pos hg h.q.hX z0x2 ut d0x0 cm um ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 0 z0x0 d0x0 h.so av h.q.hi h.b0 h.pay.pole.1 h.cz z0x1 h.q.ha h.q.he.1 h.pay.pos hg h.q.hX z0x2 cm hw ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 1 h.pay.floor ie av uv h.q.hL h.q.hi h.cz hg h.q.hX z0x1 ut z0x0 cm h.bi gr um hw ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 17 h.so av hX h.q.hi h.b0 h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax1 hs d0x0 wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 2 h.so ie hX h.q.hi h.b0 h.cz hL h.q.he.1 h.q.hc h.pay.pos hg wax1 ut hs d0x0 wax0 um ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 18 h.so av h.q.hi h.b0 h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax3 wax1 hs d0x0 wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 3 h.so ie h.q.hi h.b0 h.cz wax2 h.q.he.1 h.q.hc h.pay.pos hg wax3 wax1 ut hs d0x0 wax0 um ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 19 h.so av h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax2 wax1 hs d0x0 wax3 wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 4 h.so ie h.q.hi h.b0 h.cz h.q.he.1 h.q.hc h.pay.pos hg wax2 wax1 ut hs wax3 d0x0 wax0 um ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 15 g0x0 h.so ie ue h.q.hi h.b0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.pay.pos wax1 hs wax0 wax2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 20 y h.so av hX h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 hs d0x0 cm lmu xmu ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 5 y ie h.q.hi h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.pay.pos g0x0 ur hs d0x0 cm lmu xmu h.bi uk ζ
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
   ·exact False.elim (FQ.f8 frk8000 12 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 13 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 6 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ζ
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 7 wax0 high.eq h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 8 wax0 g0x0 high.eq h.so ie av h.q.hL h.q.hi h.b0 h.cz h.q.he.1 h.q.hc h.pay.pos h.q.hX wax1 d0x0 ut ζ
   ·rcases step53 r (25) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 9 wax0 high.eq h.so ie av wax2 h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 d0x0 ζ
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 a (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 10 wax0 g0x0 high.eq d0x0 av wax2 h.q.hi h.pay.pole.1 h.cz wax1 un h.q.he.1 h.q.hc h.pay.pos wax3 h.bi d2x0 ζ
      ·rcases step53 k (19) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 16 wax0 g0x0 d0x0 h.so ie wax2 h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos wax3 d3x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 11 wax0 high.eq d2x0 d3x0 h.so ie wax2 h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 12 wax0 high.eq h.so wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d1x1 d1x2 hg wax3 um ζ
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (FQ.f9 frk9000 4 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0 h.q.he.2)
     ·exact False.elim (FQ.f9 frk9000 5 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d1x0 d0x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 13 wax0 high.eq d0x0 h.so la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 d2x0 d1x0 ζ
      ·rcases step53 w (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 17 wax0 g0x0 ie h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 d2x0 h.bi d1x0 d3x0 ζ
       ·rcases step53 k (21) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 18 wax0 g0x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos wax2 d2x0 d4x0 d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 19 wax0 g0x0 d4x0 d3x0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi d1x0 ζ
     ·rcases step53 k (21) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 frk9000 6 wax0 high.eq h.so ie h.b0 h.q.hv.1 d1x2 hg d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 14 wax0 high.eq d3x0 h.so h.q.hL h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos d1x1 d1x2 hg wax2 d2x0 um ζ
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f1 frk1000 0 d1x1 d3x0)
       ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d1x1 d4x0)
        ·rcases step53 r (24) with d5x0|d5x0
         ·exact False.elim (FQ.f5 frk5000 3 wax0 high.eq d2x0 d1x2 hg d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 15 wax0 g0x0 high.eq d2x0 d5x0 h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 d4x1 h.bi d3x1 um ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 16 wax0 g0x0 high.eq lm h.pay.floor ie av h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 d1x1 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 17 wax0 g0x0 high.eq d0x1 h.q.hi h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.q.hX wax2 ut d0x3 h.bi d0x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 18 wax0 g0x0 lm ie h.q.hi h.cz wax1 h.q.hc d0x1 h.q.hX wax2 ut high.w5 d0x3 h.bi d0x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 19 wax0 g0x0 high.eq lm ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 ut d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 19 wax0 g0x0 high.eq lm ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 20 g0x0 lm h.pay.floor av h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc h.q.hX wax1 wax0 d1x1 d2x0 h.bi h.q.he.2 high.w2 ζ
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.modT (by decide) (26) with d4x0|d4x0
         ·rcases step53 k (34) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 21 g0x0 high.eq ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 d2x0 high.w5 wax0 d1x1 d4x0 h.bi d5x0 d3x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 22 eq7 g0x0 high.eq d5x0 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 d2x0 d1x1 d4x0 h.bi d3x0 ζ
         ·rcases step53 k (34) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 23 g0x0 high.eq h.pay.floor ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 d2x0 high.w5 wax0 d1x1 h.bi d5x0 d3x0 ζ
          ·rcases step53 T (110) with d6x0|d6x0
           ·rcases splitGap53 h.modT (by decide) (27) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 0 eq7 g0x0 high.eq d5x0 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 d2x0 d1x1 d7x0 h.bi d3x0 ζ
            ·exact False.elim (FQ.f2 frk2000 10 un d7x0 d6x0)
           ·rcases splitGap53 h.modT (by decide) (27) with d7x0|d7x0
            ·exact False.elim (FQ.f2 frk2000 11 d6x0 d7x0 d3x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 1 eq7 g0x0 high.eq h.pay.floor d5x0 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 d2x0 d7x0 h.bi d3x0 ζ
        ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 2 g0x0 high.eq lm h.pay.floor ie uv h.q.hL h.cz h.q.hc d3x0 d3x2 h.q.hX wax1 wax0 d1x1 d4x0 h.bi ζ
         ·rcases splitGap53 h.modT (by decide) (26) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 g0x0 high.eq uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc d3x0 h.q.hX wax1 d4x0 high.w5 wax0 d1x1 d5x0 h.bi ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 4 g0x0 high.eq h.pay.floor ie uv h.q.hL h.cz h.q.he.1 h.q.hc d3x0 h.q.hX wax1 d4x0 d5x0 high.w5 wax0 h.bi ζ
     ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 5 g0x0 high.eq ie h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 d0x3 d1x0 h.bi d0x0 high.w2 ζ
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (239) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 6 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hc h.q.hX wax1 d1x0 ut wax0 d0x3 h.bi d0x0 d2x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 g0x0 high.eq d3x0 h.q.hL d0x1 h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 d1x0 ut wax0 h.bi d0x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 8 g0x0 d2x1 d2x0 high.eq ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.q.hX wax1 d1x0 wax0 d0x3 h.bi d2x5 ζ
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 g0x0 high.eq lm h.q.hL h.q.hi h.cz h.q.ha h.q.hc d0x1 h.q.hX wax1 ut wax0 d0x3 h.bi d0x0 d1x0 ζ
      ·exact False.elim (FQ.f6 frk6000 2 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 10 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 10 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 11 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.q.hX wax1 ge8 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 12 g0x0 high.eq g0x1 lm h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos h.q.hX y high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 13 g0x0 high.eq h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y g0x1 d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 14 g0x0 high.eq lm h.so av d0x2 h.q.hi h.b0 h.pay.pole.1 h.cz d0x1 h.q.ha h.q.he.1 h.pay.pos y g0x1 high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 15 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hX y d0x0 g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 high.eq lm h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos h.q.hX y g0x1 cm high.w2 ζ
theorem cashG32x68pf2cd2723a3:MixRules62 .skip 32 ⟨1897938076,1812213825,-1702480109,397649944,1008875006,-1406508949,-459617478,0,143788392,1272423880,25589192,36738154,-378631432,100,0,37028755,29727907⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 23 z0x0 erz ue kwz h.q.hi h.pay.pole.1 h.cz z0x2 z0x3 h.q.hv.1 h.q.hc h.pay.pos h.bi uk ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 12 z0x0 d0x0 ezr av erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos h.q.hX z0x1 d2x1 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 13 z0x0 d0x0 ez h.so h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX z0x1 ut d1x0 h.limit d1x1 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 14 z0x0 d0x0 erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 15 z0x0 d0x0 erz d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 16 z0x0 d0x0 erz d3x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 17 z0x0 d0x0 erz d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 18 z0x0 d0x0 erz d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 19 z0x0 d0x0 erz d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 20 z0x0 d0x0 ez h.q.hv.2 d1x2 erz h.cz h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 21 z0x0 d0x0 ezr d1x2 erz h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 22 z0x0 d0x0 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 23 z0x0 d0x0 erz d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 0 z0x0 d0x0 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 1 z0x0 d0x0 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 19 z0x0 d0x0 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (FQ.f7 frk7000 6 z0x0 d3x0 d0x0 h.q.hv.2 d1x2 h.q.he.1 vr vw)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 2 z0x0 d0x0 ez h.q.hv.2 d1x2 erz h.cz h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 ζ
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 22 z0x0 d0x0 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 23 z0x0 d0x0 erz d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 3 z0x0 d0x0 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 1 z0x0 d0x0 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15004 19 z0x0 d0x0 erz d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (FQ.f7 frk7000 6 z0x0 d3x0 d0x0 h.q.hv.2 d1x2 h.q.he.1 vr vw)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 4 z0x0 d0x0 ez d1x2 erz h.cz h.q.hv.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 5 z0x0 h.pay.floor ezr av erz h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 6 z0x0 ezr av erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ur d2x1 d0x0 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 7 z0x0 ezr ez uv h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX z0x1 d0x0 h.bi h.limit d1x1 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 8 z0x0 erz h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 9 z0x0 erz d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 10 z0x0 erz d3x1 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 11 z0x0 erz d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 12 z0x0 erz d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 13 z0x0 erz d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 14 z0x0 erz d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 15 z0x0 erz d3x1 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 16 z0x0 erz ue d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 17 z0x0 erz d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 18 z0x0 erz d3x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 d2x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 19 z0x0 d1x2 erz ue h.cz h.q.ha h.q.hv.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 re ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 9 z0x0 erz d2x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 10 z0x0 erz d2x1 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 20 z0x0 erz d2x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 12 z0x0 erz d2x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 13 z0x0 erz d2x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 9 z0x0 erz d2x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 10 z0x0 erz d2x1 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 21 z0x0 erz d2x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 12 z0x0 erz d2x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 13 z0x0 erz d2x0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 22 z0x0 d1x0 h.q.hv.2 erz h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX z0x1 ut az h.bi d0x0 ζ
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15005 23 z0x0 h.q.hv.2 erz h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x0 h.bi d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15006 0 z0x0 h.pay.floor ezr erz h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ur d1x1 h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15006 1 h.pay.floor ezr ez av erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 h.q.hX z0x0 rb h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 0 ez kwz h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX kz z0x1 z0x0 h.bi uk h.q.he.2 ζ
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15006 2 z0x1 h.so h.q.hv.2 uv h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos hg h.q.hX d0x0 cm uk h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 20 z0x1 d0x0 h.so av h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX z0x0 cm h.q.he.2 ζ
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15006 3 z0x0 her h.so ie uv h.q.hi h.b0 h.cz d0x0 h.pay.pos hg z0x1 ut cm gr ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15006 4 z0x0 h.so h.q.hv.2 uv h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos z0x1 h.q.hX d0x0 cm gr h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15006 5 her ie uv h.q.hi h.b0 h.cz h.pay.pos hg h.q.hX z0x0 ut z0x2 cm gr ef ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 21 h.pay.floor her h.q.hv.2 ie av uv h.q.hi h.pay.pole.1 h.cz h.q.hX z0x2 z0x0 cm h.bi gr hw ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 22 h.pay.floor her h.q.hv.2 ie av uv h.q.hi h.pay.pole.1 h.cz z0x1 h.q.hX z0x0 cm h.bi gr hw ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 h.so av hX h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 hs d0x0 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 23 h.so h.q.hv.2 uv hX h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax1 hs d0x0 wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 18 h.so av h.q.hi h.b0 h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 hs d0x0 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 0 h.so h.q.hv.2 uv h.q.hi h.b0 h.pay.pole.1 h.cz wax2 h.q.hc h.pay.pos hg wax3 hs d0x0 wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 19 h.so av h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 hs d0x0 wax3 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 1 h.so h.q.hv.2 uv h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 hs wax3 d0x0 wax0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15006 6 g0x0 ue h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos rv ur wax1 hs wax2 h.q.hs h.bi uk ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 y h.so av hX h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 cm xmu h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 2 y h.so uv ue h.q.hi h.b0 h.cz h.pay.pos g0x0 rv ur ut hs d0x0 cm xmu ζ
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 3 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ζ
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exact False.elim (FQ.f8 frk8000 14 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 4 wax0 high.eq d1x0 la h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 d0x0 d2x0 ζ
      ·exact False.elim (FQ.f9 frk9000 7 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 d2x2 hg d0x0 h.q.he.2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 5 wax0 g0x0 high.eq h.so ie av h.q.hi h.b0 h.cz h.q.he.1 h.q.hc h.pay.pos h.q.hX wax1 d0x0 ut ζ
   ·rcases step53 r (25) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 6 wax0 high.eq h.so av la wax2 h.b0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.pay.pos hg wax3 d0x0 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (12) with d3x0|d3x0
       ·exact False.elim (FQ.f2 frk2000 12 d0x0 d3x0 h.q.he.2)
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 7 wax0 g0x0 high.eq d0x0 wax2 h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax3 d3x0 h.bi d4x0 d1x0 d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 8 wax0 high.eq d4x0 h.so wax2 h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax3 d3x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 9 wax0 high.eq h.so wax2 h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos d2x1 d2x2 hg wax3 um h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 10 wax0 d1x1 d1x0 high.eq h.so wax2 h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax3 d1x5 h.q.he.2 ζ
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (FQ.f9 frk9000 4 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0 h.q.he.2)
     ·exact False.elim (FQ.f9 frk9000 5 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d1x0 d0x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15006 7 wax0 g0x0 d0x0 h.so h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 d1x0 d2x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 11 wax0 high.eq h.so h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos d2x1 d2x2 hg wax2 um h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 12 wax0 d1x1 d1x0 high.eq h.so h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 d1x5 h.q.he.2 ζ
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
        ·rcases splitGap53 h.modT (by decide) (30) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 13 lm av h.cz h.q.ha h.q.hv.1 h.q.hc hg h.q.hX y7 wax0 d1x1 d4x0 d3x0 h.bi h.q.he.2 high.w2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 14 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.cz h.q.hc h.q.hX y7 d4x0 wax0 h.bi d2x0 high.w2 ζ
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases splitGap53 h.modT (by decide) (26) with d5x0|d5x0
          ·rcases step53 k (34) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 15 g0x0 high.eq ie h.cz h.q.hv.1 h.q.hc h.q.hX y7 d3x0 high.w5 wax0 d1x1 d5x0 h.bi d6x0 d4x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 16 eq7 g0x0 high.eq d6x0 h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 d3x0 d1x1 d5x0 h.bi d2x0 d4x0 ζ
          ·rcases step53 k (34) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 17 g0x0 high.eq h.pay.floor ie h.cz h.q.hv.1 h.q.hc h.q.hX y7 d3x0 high.w5 wax0 d1x1 h.bi d6x0 d4x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 18 eq7 g0x0 high.eq h.pay.floor d6x0 h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 d3x0 d1x1 h.bi d2x0 d4x0 ζ
         ·rcases splitGap53 h.q.hp (by decide) (11) with d5x0|d5x0
          ·rcases step53 T (116) with d6x0|d6x0
           ·rcases splitGap53 h.modT (by decide) (28) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 19 g0x0 high.eq lm h.pay.floor h.cz h.q.hc d4x2 h.q.hX y7 wax0 d1x1 d7x0 d5x0 h.bi d2x0 um ζ
            ·exact False.elim (FQ.f2 frk2000 13 d4x0 d7x0 d6x0)
           ·rcases step53 r (22) with d7x0|d7x0
            ·exact False.elim (FQ.f6 frk6000 14 lm ie h.q.hv.1 d4x2 hg d3x0 d7x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 20 g0x0 high.eq lm h.pay.floor d6x0 d7x0 h.cz h.q.hc h.q.hX y7 wax0 d1x1 d5x0 h.bi d2x0 um ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 21 g0x0 high.eq h.pay.floor h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 d5x0 high.w5 wax0 d1x1 h.bi d2x0 um ζ
       ·exact False.elim (FQ.f1 frk1000 0 d0x0 d2x4)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
       ·rcases step53 p (213) with d3x0|d3x0
        ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 5 high.eq g0x0 h.q.hv.2 d0x1 h.q.hv.1 wax0 d0x3 d2x0 h.q.he.2 d3x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 22 high.eq d3x0 h.cz h.q.ha h.q.hv.1 h.q.hc hg h.q.hX y7 ut wax0 d2x0 h.bi d0x0 h.q.he.2 high.w2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 23 g0x0 high.eq d0x1 h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 d2x0 ut wax0 d0x3 h.bi d0x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 0 g0x0 d1x1 d1x0 high.eq h.q.hi h.pay.pole.1 h.cz h.q.hc h.q.hX y7 wax0 d0x3 h.bi d1x5 h.q.he.2 high.w2 ζ
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (21) with d2x0|d2x0
       ·exact False.elim (FQ.f6 frk6000 15 lm h.q.ha d0x1 hg d1x0 d2x0 h.q.he.2)
       ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
        ·exact False.elim (FQ.f2 frk2000 14 d2x0 d3x0 h.q.he.2)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 1 g0x0 high.eq lm h.q.hi h.cz h.q.hc h.q.hX y7 d3x0 ut high.w5 wax0 d0x3 h.bi d0x0 d1x0 ζ
      ·exact False.elim (FQ.f6 frk6000 2 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 2 g0x0 high.eq lm ie h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 2 g0x0 high.eq lm ie h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 3 g0x0 high.eq lm h.pay.floor ie av uv h.q.hi h.cz h.q.hc wax1 h.q.hX ge8 d1x1 h.bi high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 4 g0x0 high.eq lm d0x1 h.q.hi h.cz h.q.hc wax1 h.q.hX ut ge8 d0x2 d0x3 h.bi d0x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 5 g0x0 high.eq uv h.q.hi h.pay.pole.1 h.cz un h.q.hc wax1 h.q.hX high.w5 ge8 d0x3 h.bi h.q.he.2 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 6 g0x0 high.eq lm ie h.q.hi h.cz h.q.he.1 h.q.hc wax1 h.q.hX ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 6 g0x0 high.eq lm ie h.q.hi h.cz h.q.he.1 h.q.hc wax1 h.q.hX ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 7 g0x0 g0x1 lm h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 8 g0x0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y g0x1 d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 9 d0x0 g0x0 high.eq lm h.so av d0x2 h.q.hi h.b0 h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y g0x1 high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 10 g0x0 high.eq lm h.pay.floor ie av uv h.cz h.q.hX y d0x0 g0x1 ut h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 11 high.eq lm h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz h.q.he.1 h.pay.pos h.q.hX y g0x1 cm high.w2 ζ
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
