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
private noncomputable def fr2:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr3:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr4:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr10:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr11:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr15:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr16:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1630797852 (.sub (.v 0) (.v 1))) (.mul 1210117959 (.v 1))) (.mul (-1736120961) (.v 2))) (.mul 522369374 (.v 3))) (.mul 853565044 (.sub (.v 4) (.v 5)))) (.mul (-1375918417) (.v 6))) (.mul (-53045125) (.sub (.v 7) (.v 5)))) (.mul 252859175 (.v 8))) (.mul 27952005 (.v 9))) (.mul 41613811 (.v 10))) (.mul 3351647455 (.v 11))) (.mul 55887390 (.v 12))) (.mul 50379639 (.v 13))) (.mul 4420427 (.v 14))) (.mul 23304822 (.v 15))) (.k 0)
private noncomputable def fr17:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def fr18:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def fr19:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 512)
private noncomputable def fr20:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr21:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr22:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr25:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr26:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr27:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr28:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def fr30:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr31:FQ.R:=.le (.k (-512)) (.v 12)
private noncomputable def fr32:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr33:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr35:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def fr36:FQ.R:=.le (.mul (-4) (.k 512)) (.v 14)
private noncomputable def fr37:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def fr38:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr39:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 258))
private noncomputable def fr40:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr41:FQ.R:=.le (.mul 4 (.add (.k 258) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr42:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 16)
private noncomputable def fr43:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr44:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr45:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 16))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr46:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr47:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul 2 (.v 7)))
private noncomputable def fr48:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr49:FQ.R:=.le (.add (.sub (.v 2) (.mul 2 (.v 1))) (.k 1)) (.v 0)
private noncomputable def fr50:FQ.R:=.le (.v 0) (.sub (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr51:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 16))
private noncomputable def fr52:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr53:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr54:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr55:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr56:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr58:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr59:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr63:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.v 16) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr65:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr66:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr67:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 16)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 16)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr69:FQ.R:=.le (.v 16) (.mul 2 (.v 4))
private noncomputable def fr70:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr71:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 16)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr72:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 16)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr73:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 512))
private noncomputable def fr74:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 512))
private noncomputable def fr75:FQ.R:=.le (.mul (-8) (.k 512)) (.v 14)
private noncomputable def fr76:FQ.R:=.le (.mul 3 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr77:FQ.R:=.le (.mul (-12) (.k 512)) (.v 14)
private noncomputable def fr78:FQ.R:=.le (.mul 3 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr79:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr80:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr81:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-512))
private noncomputable def fr82:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 63))
private noncomputable def fr83:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-512))
private noncomputable def fr84:FQ.R:=.le (.k (-512)) (.v 13)
private noncomputable def fr85:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr86:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr87:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr88:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr89:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr90:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr91:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr92:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-512))
private noncomputable def fr93:FQ.R:=.le (.add (.sub (.v 16) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr94:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr95:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr96:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr97:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr98:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def fr99:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr100:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def fr101:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 2))
private noncomputable def fr102:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr103:FQ.R:=.le (.mul 4 (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr104:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr105:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr106:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr107:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr108:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr109:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr110:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr111:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr112:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr113:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr114:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def fr115:FQ.R:=.le (.add (.mul (-12) (.k 512)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr116:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fr117:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def fr118:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr119:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr120:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def fr121:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1630797852 (.sub (.v 0) (.v 1))) (.mul 1210117959 (.v 1))) (.mul (-1736120961) (.v 2))) (.mul 522369374 (.v 3))) (.mul 853565044 (.sub (.v 4) (.v 5)))) (.mul (-1375918417) (.v 6))) (.mul (-53045125) (.sub (.v 7) (.v 5)))) (.mul 252859175 (.v 8))) (.mul 5000 (.v 6))) (.mul 27952005 (.v 9))) (.mul 41613811 (.v 10))) (.mul (-764038654) (.v 11))) (.mul 3351647455 (.v 12))) (.mul 55887390 (.v 13))) (.mul 50379639 (.v 14))) (.mul 4420427 (.v 15))) (.mul 23304822 (.v 16))) (.k 0)
private noncomputable def fr122:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr123:FQ.R:=.le (.mul (-6) (.k 512)) (.v 16)
private noncomputable def fr124:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fr125:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 17)
private noncomputable def fr126:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr127:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr128:FQ.R:=.le (.mul (-12) (.k 512)) (.v 15)
private noncomputable def fr129:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def fr130:FQ.R:=.le (.mul 2 (.k 512)) (.v 0)
private noncomputable def fr131:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr132:FQ.R:=.le (.mul 2 (.k 512)) (.v 11)
private noncomputable def fr133:FQ.R:=.eq (.v 11) (.mul 3 (.k 512))
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr135:FQ.R:=.le (.mul 4 (.k 512)) (.v 11)
private noncomputable def fr136:FQ.R:=.le (.mul 4 (.k 512)) (.v 8)
private noncomputable def fr137:FQ.R:=.le (.mul 2 (.k 512)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr138:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def fr139:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def fr140:FQ.R:=.le (.mul 2 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr141:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 512))) (.v 15)
private noncomputable def fr142:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 512))
private noncomputable def fr144:FQ.R:=.le (.mul 3 (.k 512)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr145:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fr146:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr147:FQ.R:=.le (.mul 5 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr148:FQ.R:=.le (.mul 7 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr149:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr150:FQ.R:=.le (.k (-512)) (.v 14)
private noncomputable def fr151:FQ.R:=.le (.mul (-2) (.k 512)) (.v 16)
private noncomputable def fr152:FQ.R:=.le (.mul (-5) (.k 512)) (.v 15)
private noncomputable def fr153:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr154:FQ.R:=.le (.v 18) (.k 512)
private noncomputable def fr155:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr156:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr157:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def fr158:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def fr159:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr160:FQ.R:=.le (.v 1) (.k 512)
private noncomputable def fr161:FQ.R:=.le (.mul 0 (.k 512)) (.v 16)
private noncomputable def fr162:FQ.R:=.le (.mul 2 (.k 512)) (.v 13)
private noncomputable def fr163:FQ.R:=.le (.mul 2 (.k 512)) (.v 15)
private noncomputable def fr164:FQ.R:=.le (.v 18) (.mul 2 (.k 512))
private noncomputable def fr165:FQ.R:=.le (.v 17) (.mul 2 (.k 512))
private noncomputable def fr166:FQ.R:=.le (.v 1) (.mul 2 (.k 512))
private noncomputable def fr167:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def fr168:FQ.R:=.le (.mul 3 (.k 512)) (.v 16)
private noncomputable def fr169:FQ.R:=.le (.mul 9 (.k 512)) (.v 15)
private noncomputable def fr170:FQ.R:=.le (.v 18) (.mul 3 (.k 512))
private noncomputable def fr171:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def fr172:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 127))
private noncomputable def fr173:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 11)) (.k 512))
private noncomputable def fr174:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr175:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr176:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def fr177:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 512))
private noncomputable def fr178:FQ.R:=.le (.v 7) (.k 170)
private noncomputable def fr179:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 7)
private noncomputable def fr180:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 10)
private noncomputable def fr181:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr182:FQ.R:=.le (.v 1) (.mul 3 (.k 512))
private noncomputable def fr183:FQ.R:=.le (.mul 15 (.k 512)) (.v 16)
private noncomputable def fr184:FQ.R:=.le (.sub (.v 18) (.k 512)) (.v 13)
private noncomputable def fr185:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 512))) (.v 14)
private noncomputable def fr186:FQ.R:=.le (.mul 3 (.k 512)) (.v 14)
private noncomputable def fr187:FQ.R:=.le (.mul 4 (.k 512)) (.v 13)
private noncomputable def fr188:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr189:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr190:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fr191:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr192:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr193:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr194:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 19))) (.v 15)
private noncomputable def fr195:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul 2 (.v 18))) (.v 16)
private noncomputable def fr196:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fr197:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fr198:FQ.R:=.le (.sub (.v 19) (.mul 2 (.k 512))) (.v 14)
private noncomputable def fr199:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 18))) (.v 15)
private noncomputable def fr200:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul 2 (.v 19))) (.v 16)
private noncomputable def fr201:FQ.R:=.le (.v 19) (.sub (.mul 4 (.v 11)) (.k 512))
private noncomputable def fr202:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul 2 (.v 17))) (.v 16)
private noncomputable def fr203:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def fr204:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 512))) (.v 14)
private noncomputable def fr205:FQ.R:=.le (.mul 4 (.v 11)) (.v 19)
private noncomputable def fr206:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr207:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr208:FQ.R:=.le (.mul 4 (.v 11)) (.v 17)
private noncomputable def fr209:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 17))) (.v 15)
private noncomputable def fr210:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def fr211:FQ.R:=.le (.k 3) (.v 19)
private noncomputable def fr212:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 19)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr213:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 512))
private noncomputable def fr214:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr215:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr216:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr217:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def fr218:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 512))
private noncomputable def fr219:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 17)) (.v 4))
private noncomputable def fr220:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr221:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fr222:FQ.R:=.le (.mul (-9) (.k 512)) (.v 15)
private noncomputable def fr223:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 512))
private noncomputable def fr224:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 512))
private noncomputable def fr225:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def fr226:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 512))
private noncomputable def fr227:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr228:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def fr229:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 178))
private noncomputable def fr230:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr231:FQ.R:=.le (.mul 2 (.add (.k 178) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr232:FQ.R:=.le (.v 4) (.k 358)
private noncomputable def fr233:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 512))
private noncomputable def fr234:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def fr235:FQ.R:=.le (.mul 0 (.k 512)) (.v 15)
private noncomputable def fr236:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 512))
private noncomputable def fr237:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 1))
private noncomputable def fr238:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr239:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr240:FQ.R:=.le (.k 512) (.v 4)
private noncomputable def fr241:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 179))
private noncomputable def fr242:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr243:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fr244:FQ.R:=.le (.mul 2 (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr245:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 512))
private noncomputable def fr246:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 17) (.v 0))) (.v 6))
private noncomputable def fr247:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 174))
private noncomputable def fr248:FQ.R:=.le (.mul 4 (.add (.k 174) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr249:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr250:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fr251:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul 2 (.v 9))
private noncomputable def fr252:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def fr253:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def fr254:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr255:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr256:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr257:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr258:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr259:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr260:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fr261:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr262:FQ.R:=.le (.mul (-8) (.k 512)) (.v 15)
private noncomputable def fr263:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr264:FQ.R:=.le (.mul 8 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr265:FQ.R:=.eq (.v 11) (.mul 2 (.k 512))
private noncomputable def fr266:FQ.R:=.le (.mul (-4) (.k 512)) (.v 16)
private noncomputable def fr267:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1644287223 (.sub (.v 0) (.v 1))) (.mul 1205619114 (.v 1))) (.mul (-1731864888) (.v 2))) (.mul 341603337 (.v 3))) (.mul 1030828795 (.sub (.v 4) (.v 5)))) (.mul (-1372416132) (.v 6))) (.mul (-255178212) (.sub (.v 7) (.v 5)))) (.mul 29879241 (.v 8))) (.mul 27888327 (.v 9))) (.mul 41086914 (.v 10))) (.mul 100 (.v 11))) (.mul 55291951 (.v 12))) (.mul 5504135 (.v 13))) (.mul 47282147 (.v 14))) (.k 0)
private noncomputable def fr268:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def fr269:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def fr270:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 256)
private noncomputable def fr271:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fr272:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr273:FQ.R:=.le (.k (-256)) (.v 12)
private noncomputable def fr274:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def fr275:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def fr276:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr277:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 130))
private noncomputable def fr278:FQ.R:=.le (.v 3) (.k 63)
private noncomputable def fr279:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr280:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 3)
private noncomputable def fr281:FQ.R:=.le (.mul 4 (.add (.k 130) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr282:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr283:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr284:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr285:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr286:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr287:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr288:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr289:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr290:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr291:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr293:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr294:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr295:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr296:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr297:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr298:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr299:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr300:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr301:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def fr302:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr303:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr304:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr305:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr306:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 256))
private noncomputable def fr307:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 256))
private noncomputable def fr308:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def fr309:FQ.R:=.le (.mul (-8) (.k 256)) (.v 13)
private noncomputable def fr310:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr311:FQ.R:=.le (.mul (-12) (.k 256)) (.v 13)
private noncomputable def fr312:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr313:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def fr314:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr315:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-256))
private noncomputable def fr316:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr317:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def fr318:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr319:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr320:FQ.R:=.le (.k (-256)) (.v 13)
private noncomputable def fr321:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def fr322:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1644287223 (.sub (.v 0) (.v 1))) (.mul 1205619114 (.v 1))) (.mul (-1731864888) (.v 2))) (.mul 341603337 (.v 3))) (.mul 1030828795 (.sub (.v 4) (.v 5)))) (.mul (-1372416132) (.v 6))) (.mul (-255178212) (.sub (.v 7) (.v 5)))) (.mul 29879241 (.v 8))) (.mul 5000 (.v 6))) (.mul 27888327 (.v 9))) (.mul 41086914 (.v 10))) (.mul (-554391906) (.v 11))) (.mul 100 (.v 12))) (.mul 55291951 (.v 13))) (.mul 5504135 (.v 14))) (.mul 47282147 (.v 15))) (.k 0)
private noncomputable def fr323:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def fr324:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr325:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def fr326:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def fr327:FQ.R:=.le (.mul 2 (.k 256)) (.v 0)
private noncomputable def fr328:FQ.R:=.le (.mul 2 (.k 256)) (.v 11)
private noncomputable def fr329:FQ.R:=.eq (.v 11) (.mul 3 (.k 256))
private noncomputable def fr330:FQ.R:=.le (.mul 4 (.k 256)) (.v 11)
private noncomputable def fr331:FQ.R:=.le (.mul 4 (.k 256)) (.v 8)
private noncomputable def fr332:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr333:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def fr334:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fr335:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr336:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 256))) (.v 14)
private noncomputable def fr337:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 256))
private noncomputable def fr338:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr339:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def fr340:FQ.R:=.le (.mul 5 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr341:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr342:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def fr343:FQ.R:=.le (.mul (-5) (.k 256)) (.v 14)
private noncomputable def fr344:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr345:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fr346:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr347:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def fr348:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def fr349:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def fr350:FQ.R:=.le (.mul 0 (.k 256)) (.v 15)
private noncomputable def fr351:FQ.R:=.le (.mul 2 (.k 256)) (.v 13)
private noncomputable def fr352:FQ.R:=.le (.mul 2 (.k 256)) (.v 14)
private noncomputable def fr353:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def fr354:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def fr355:FQ.R:=.le (.v 1) (.mul 2 (.k 256))
private noncomputable def fr356:FQ.R:=.le (.mul 9 (.k 256)) (.v 14)
private noncomputable def fr357:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def fr358:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def fr359:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def fr360:FQ.R:=.le (.v 1) (.mul 3 (.k 256))
private noncomputable def fr361:FQ.R:=.le (.mul 6 (.k 256)) (.v 15)
private noncomputable def fr362:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def fr363:FQ.R:=.le (.mul 4 (.k 256)) (.v 13)
private noncomputable def fr364:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr365:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr366:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr367:FQ.R:=.le (.sub (.v 18) (.k 256)) (.v 13)
private noncomputable def fr368:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr369:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr370:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def fr371:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr372:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def fr373:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr374:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 256))
private noncomputable def fr375:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fr376:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 256))
private noncomputable def fr377:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr378:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr379:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def fr380:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 256))
private noncomputable def fr381:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def fr382:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 114))
private noncomputable def fr383:FQ.R:=.le (.mul 2 (.add (.k 114) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr384:FQ.R:=.le (.v 4) (.k 230)
private noncomputable def fr385:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 256))
private noncomputable def fr386:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def fr387:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.k 256))
private noncomputable def fr388:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def fr389:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 115))
private noncomputable def fr390:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr391:FQ.R:=.le (.mul 2 (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr392:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 256))
private noncomputable def fr393:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def fr394:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 256))
private noncomputable def fr395:FQ.R:=.le (.v 4) (.k 179)
private noncomputable def fr396:FQ.R:=.le (.v 4) (.k 178)
private noncomputable def fr397:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def fr398:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def fr399:FQ.R:=.le (.v 7) (.k 333)
private noncomputable def fr400:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 5)
private noncomputable def fr401:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 4)
private noncomputable def fr402:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr403:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr404:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 256))
private noncomputable def fr405:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr406:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr407:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def fr408:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr409:FQ.R:=.le (.v 1) (.k 180)
private noncomputable def fr410:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def fr411:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr412:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr413:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def fr414:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul 6 (.k 256))
private noncomputable def fr415:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def fr416:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def fr417:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 3))
private noncomputable def fr418:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 3)) (.v 5)
private noncomputable def fr419:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr420:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr421:FQ.R:=.le (.v 5) (.k 286)
private noncomputable def fr422:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def fr423:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr424:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def fr425:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr426:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 88))
private noncomputable def fr427:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr428:FQ.R:=.eq (.v 10) (.k 256)
private noncomputable def fr429:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 10)) (.v 11)) (.v 4))
private noncomputable def fr430:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr431:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 11)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr432:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 5))) (.mul 4 (.k 88))
private noncomputable def fr433:FQ.R:=.le (.v 11) (.k 1)
private noncomputable def fr434:FQ.R:=.le (.v 8) (.k 283)
private noncomputable def fr435:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 16)
private noncomputable def fr436:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 256))
private noncomputable def fr437:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr438:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr439:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr440:FQ.R:=.le (.v 2) (.k 212)
private noncomputable def fr441:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def fr442:FQ.R:=.le (.v 9) (.k 286)
private noncomputable def fr443:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 86))
private noncomputable def fr444:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr445:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def fr446:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fr447:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr448:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def fr449:FQ.R:=.le (.mul 4 (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr450:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def fr451:FQ.R:=.le (.add (.k 355) (.k 1)) (.v 10)
private noncomputable def fr452:FQ.R:=.le (.v 9) (.k 283)
private noncomputable def fr453:FQ.R:=.le (.add (.k 283) (.k 1)) (.v 9)
private noncomputable def fr454:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr455:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 85))
private noncomputable def fr456:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr457:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr458:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr459:FQ.R:=.le (.v 9) (.k 798)
private noncomputable def fr460:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def fr461:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr462:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr463:FQ.R:=.le (.v 2) (.k 213)
private noncomputable def fr464:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr465:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr466:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr467:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr468:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr469:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def fr470:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr471:FQ.R:=.eq (.v 11) (.mul 2 (.k 256))
private noncomputable def fr472:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 256))
private noncomputable def fr473:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 256))
private noncomputable def fr474:FQ.R:=.le (.mul 11 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr475:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def fr476:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fr477:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 256))
private noncomputable def fr478:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 256))
private noncomputable def fr479:FQ.R:=.le (.mul 17 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr480:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1688995814 (.sub (.v 0) (.v 1))) (.mul 1190708336 (.v 1))) (.mul (-1717758743) (.v 2))) (.mul 538204924 (.v 3))) (.mul 822619383 (.sub (.v 4) (.v 5)))) (.mul (-1360808307) (.v 6))) (.mul (-71309976) (.sub (.v 7) (.v 5)))) (.mul 273585126 (.v 8))) (.mul 27677275 (.v 9))) (.mul 68382929 (.v 10))) (.mul 149144080 (.v 11))) (.mul 49597733 (.v 12))) (.mul 38608008 (.v 13))) (.mul 5942498 (.v 14))) (.mul 24857330 (.v 15))) (.k 0)
private noncomputable def fr481:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr482:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fr483:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr484:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr485:FQ.R:=.le (.k (-64)) (.v 12)
private noncomputable def fr486:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fr487:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr488:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def fr489:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr490:FQ.R:=.le (.v 7) (.k (-1))
private noncomputable def fr491:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr492:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr493:FQ.R:=.le (.mul (-8) (.k 64)) (.v 14)
private noncomputable def fr494:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr495:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def fr496:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr497:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-64))
private noncomputable def fr498:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def fr499:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-64))
private noncomputable def fr500:FQ.R:=.le (.k (-64)) (.v 13)
private noncomputable def fr501:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr502:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def fr503:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def fr504:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-64))
private noncomputable def fr505:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr506:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr507:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr508:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def fr509:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr510:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr511:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr512:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fr513:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr514:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fr515:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1688995814 (.sub (.v 0) (.v 1))) (.mul 1190708336 (.v 1))) (.mul (-1717758743) (.v 2))) (.mul 538204924 (.v 3))) (.mul 822619383 (.sub (.v 4) (.v 5)))) (.mul (-1360808307) (.v 6))) (.mul (-71309976) (.sub (.v 7) (.v 5)))) (.mul 273585126 (.v 8))) (.mul 1409424417 (.v 6))) (.mul 27677275 (.v 9))) (.mul 68382929 (.v 10))) (.mul (-740551390) (.v 11))) (.mul 149144080 (.v 12))) (.mul 49597733 (.v 13))) (.mul 38608008 (.v 14))) (.mul 5942498 (.v 15))) (.mul 24857330 (.v 16))) (.k 0)
private noncomputable def fr516:FQ.R:=.le (.mul (-6) (.k 64)) (.v 16)
private noncomputable def fr517:FQ.R:=.le (.mul (-12) (.k 64)) (.v 15)
private noncomputable def fr518:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr519:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr520:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr521:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def fr522:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr523:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr524:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr525:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fr526:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr527:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 15)
private noncomputable def fr528:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr529:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def fr530:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr531:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr532:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr533:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr534:FQ.R:=.le (.k (-64)) (.v 14)
private noncomputable def fr535:FQ.R:=.le (.mul (-2) (.k 64)) (.v 16)
private noncomputable def fr536:FQ.R:=.le (.mul (-5) (.k 64)) (.v 15)
private noncomputable def fr537:FQ.R:=.le (.v 18) (.k 64)
private noncomputable def fr538:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr539:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fr540:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def fr541:FQ.R:=.le (.mul 0 (.k 64)) (.v 16)
private noncomputable def fr542:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr543:FQ.R:=.le (.mul 2 (.k 64)) (.v 15)
private noncomputable def fr544:FQ.R:=.le (.v 18) (.mul 2 (.k 64))
private noncomputable def fr545:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr546:FQ.R:=.le (.v 1) (.mul 2 (.k 64))
private noncomputable def fr547:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr548:FQ.R:=.le (.mul 3 (.k 64)) (.v 16)
private noncomputable def fr549:FQ.R:=.le (.mul 9 (.k 64)) (.v 15)
private noncomputable def fr550:FQ.R:=.le (.v 18) (.mul 3 (.k 64))
private noncomputable def fr551:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fr552:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 15))
private noncomputable def fr553:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr554:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr555:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def fr556:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def fr557:FQ.R:=.le (.mul 3 (.v 4)) (.sub (.add (.mul 2 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 1)))
private noncomputable def fr558:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 15))
private noncomputable def fr559:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr560:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def fr561:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fr562:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr563:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr564:FQ.R:=.le (.v 1) (.mul 3 (.k 64))
private noncomputable def fr565:FQ.R:=.le (.mul 15 (.k 64)) (.v 16)
private noncomputable def fr566:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr567:FQ.R:=.le (.sub (.v 18) (.k 64)) (.v 13)
private noncomputable def fr568:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr569:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def fr570:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def fr571:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 19))) (.v 15)
private noncomputable def fr572:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 18))) (.v 16)
private noncomputable def fr573:FQ.R:=.le (.sub (.v 19) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr574:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 18))) (.v 15)
private noncomputable def fr575:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 19))) (.v 16)
private noncomputable def fr576:FQ.R:=.le (.v 19) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr577:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 17))) (.v 16)
private noncomputable def fr578:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def fr579:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr580:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 17))) (.v 15)
private noncomputable def fr581:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr582:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr583:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr584:FQ.R:=.le (.mul (-9) (.k 64)) (.v 15)
private noncomputable def fr585:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr586:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr587:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def fr588:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr589:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr590:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr591:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr592:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def fr593:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr594:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr595:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr596:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr597:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr598:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr599:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 4))
private noncomputable def fr600:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr601:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr602:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr603:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr604:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr605:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr606:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 8))
private noncomputable def fr607:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 6))
private noncomputable def fr608:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 21))
private noncomputable def fr609:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr610:FQ.R:=.le (.v 6) (.k 158)
private noncomputable def fr611:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def fr612:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr613:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr614:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr615:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr616:FQ.R:=.le (.v 9) (.k 185)
private noncomputable def fr617:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fr618:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr619:FQ.R:=.le (.add (.k 185) (.k 1)) (.v 9)
private noncomputable def fr620:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr621:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr622:FQ.R:=.le (.mul (-8) (.k 64)) (.v 15)
private noncomputable def fr623:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr624:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def fr625:FQ.R:=.le (.mul (-4) (.k 64)) (.v 16)
@[reducible] private noncomputable def frc1000:List FQ.C:=[⟨[fr27,fr28],[1,1]⟩,⟨[fr129,fr130],[1,1]⟩,⟨[fr326,fr327],[1,1]⟩,⟨[fr518,fr519],[1,1]⟩]
private theorem frk1000:FQ.allOk 1 frc1000=true:=by decide +kernel
@[reducible] private noncomputable def frc2000:List FQ.C:=[⟨[fr100,fr101,fr102],[1,1,2]⟩,⟨[fr27,fr191,fr192],[1,1,1]⟩,⟨[fr348,fr159,fr349],[4,1,1]⟩,⟨[fr348,fr159,fr355],[4,1,1]⟩,⟨[fr348,fr159,fr360],[4,1,1]⟩,⟨[fr5,fr449,fr450],[2,1,1]⟩,⟨[fr505,fr506,fr28],[1,1,2]⟩,⟨[fr539,fr159,fr540],[4,1,1]⟩,⟨[fr539,fr159,fr546],[4,1,1]⟩,⟨[fr539,fr159,fr564],[4,1,1]⟩]
private theorem frk2000:FQ.allOk 2 frc2000=true:=by decide +kernel
@[reducible] private noncomputable def frc3000:List FQ.C:=[⟨[fr49,fr50],[1,1]⟩,⟨[fr137,fr138],[1,1]⟩,⟨[fr332,fr333],[1,1]⟩,⟨[fr337,fr338],[1,1]⟩,⟨[fr189,fr465,fr427,fr242],[2,1,1,3]⟩,⟨[fr524,fr525],[1,1]⟩,⟨[fr529,fr530],[1,1]⟩]
private theorem frk3000:FQ.allOk 3 frc3000=true:=by decide +kernel
@[reducible] private noncomputable def frc4000:List FQ.C:=[⟨[fr430,fr466,fr15,fr89,fr258],[2,1,2,1,3]⟩]
private theorem frk4000:FQ.allOk 4 frc4000=true:=by decide +kernel
@[reducible] private noncomputable def frc5000:List FQ.C:=[⟨[fr556,fr412,fr23,fr557,fr558,fr258],[3,3,7,1,2,2]⟩,⟨[fr598,fr599,fr33,fr600,fr601,fr602],[-1,1,2,2,1,4]⟩]
private theorem frk5000:FQ.allOk 5 frc5000=true:=by decide +kernel
@[reducible] private noncomputable def frc6000:List FQ.C:=[⟨[fr79,fr80,fr23,fr81,fr82],[4,4,4,1,4]⟩,⟨[fr256,fr238,fr5,fr257,fr258,fr259],[-3,1,1,1,2,1]⟩,⟨[fr79,fr80,fr23,fr497,fr498],[4,4,4,1,4]⟩,⟨[fr411,fr412,fr23,fr12,fr596,fr597,fr258],[1,3,3,3,4,6,5]⟩]
private theorem frk6000:FQ.allOk 6 frc6000=true:=by decide +kernel
@[reducible] private noncomputable def frc8000:List FQ.C:=[⟨[fr19,fr20,fr21,fr22,fr23,fr24,fr12,fr25,fr26],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr73,fr20,fr21,fr22,fr23,fr24,fr12,fr25,fr26],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr20,fr21,fr22,fr23,fr24,fr12,fr76,fr25,fr26],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr213,fr214,fr215,fr22,fr216,fr23,fr24,fr107,fr217],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr218,fr214,fr215,fr22,fr216,fr23,fr24,fr107,fr217],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr270,fr20,fr21,fr22,fr23,fr24,fr12,fr25,fr26],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr306,fr20,fr21,fr22,fr23,fr24,fr12,fr25,fr26],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr20,fr21,fr22,fr23,fr24,fr12,fr310,fr25,fr26],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr374,fr214,fr215,fr22,fr216,fr23,fr24,fr107,fr375],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr376,fr214,fr215,fr22,fr216,fr23,fr24,fr107,fr375],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr20,fr21,fr22,fr23,fr24,fr12,fr494,fr25,fr26],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr581,fr214,fr215,fr22,fr216,fr23,fr24,fr107,fr582],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr583,fr214,fr215,fr22,fr216,fr23,fr24,fr107,fr582],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr588,fr214,fr215,fr22,fr23,fr24,fr107,fr582,fr589],[1,-6,2,6,2,14,6,12,10]⟩]
private theorem frk8000:FQ.allOk 8 frc8000=true:=by decide +kernel
@[reducible] private noncomputable def frc11000:List FQ.C:=[⟨[fr143,fr144],[1,1]⟩,⟨[fr158,fr159,fr160],[4,1,1]⟩,⟨[fr158,fr159,fr166],[4,1,1]⟩,⟨[fr158,fr159,fr182],[4,1,1]⟩,⟨[fr226,fr227,fr21,fr22,fr23,fr24,fr13,fr228,fr229,fr104],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr226,fr227,fr21,fr230,fr23,fr24,fr13,fr228,fr231,fr232],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr236,fr237,fr238,fr239,fr240,fr241,fr242],[1,-6,-6,2,12,10,10]⟩,⟨[fr380,fr227,fr21,fr22,fr23,fr24,fr13,fr381,fr382,fr104],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr380,fr227,fr21,fr230,fr23,fr24,fr13,fr381,fr383,fr384],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr387,fr237,fr238,fr388,fr239,fr389,fr242],[1,-6,-6,12,2,10,10]⟩,⟨[fr394,fr214,fr215,fr23,fr24,fr107,fr375,fr28,fr395],[1,-6,2,2,8,6,12,6,10]⟩,⟨[fr394,fr214,fr215,fr22,fr23,fr24,fr107,fr375,fr396],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr394,fr400,fr215,fr22,fr23,fr24,fr395],[1,6,2,6,2,14,4]⟩,⟨[fr404,fr405,fr406,fr407,fr408,fr409],[1,-6,-6,12,2,10]⟩,⟨[fr411,fr412,fr23,fr12,fr388,fr413,fr258],[1,3,3,3,4,6,5]⟩,⟨[fr414,fr415,fr416,fr417,fr418,fr419,fr420,fr28,fr421],[-6,6,32,1,3,16,6,126,3]⟩,⟨[fr436,fr437,fr416,fr438,fr412,fr439,fr23,fr440],[-3,12,8,4,8,4,12,12]⟩,⟨[fr411,fr412,fr23,fr388,fr454,fr455,fr258],[1,3,3,4,3,6,5]⟩,⟨[fr436,fr437,fr416,fr438,fr462,fr28,fr427,fr463],[-9,36,24,12,4,28,4,36]⟩,⟨[fr603,fr604,fr605,fr412,fr606,fr23,fr607,fr608,fr609,fr610],[-10,25,50,42,15,42,1,5,20,2]⟩,⟨[fr603,fr437,fr620,fr438,fr462,fr427,fr621,fr609],[-3,12,8,4,6,6,12,14]⟩]
private theorem frk11000:FQ.allOk 11 frc11000=true:=by decide +kernel
@[reducible] private noncomputable def frc12000:List FQ.C:=[⟨[fr422,fr428,fr429,fr430,fr155,fr24,fr12,fr425,fr431,fr432,fr15,fr433,fr434],[-10,120,60,153,105,105,2,100,1,4,153,55,1]⟩]
private theorem frk12000:FQ.allOk 12 frc12000=true:=by decide +kernel
@[reducible] private noncomputable def frc15000:List FQ.C:=[⟨[fr0,fr1,fr3,fr4,fr112,fr5,fr6,fr7,fr8,fr9,fr10,fr12,fr13,fr14,fr15,fr267],[-341587337,269150895,596781549,506483688,16000,102337877,41086914,100,55291951,5504135,47282147,269134895,29879241,27888327,438668109,1]⟩,⟨[fr0,fr1,fr3,fr4,fr112,fr5,fr6,fr8,fr9,fr12,fr13,fr14,fr268,fr269,fr15,fr267],[-341587337,269150895,596781549,506483688,16000,102337877,41086914,55291951,5504135,269134895,29879241,27888327,100,47282147,438668109,1]⟩,⟨[fr40,fr111,fr273,fr112,fr5,fr7,fr13,fr14,fr313,fr109,fr52,fr314,fr315,fr15,fr99,fr267],[16468993584,2211356672,663503412,9307806996,14467237368,1200,358550892,334659924,567385764,1051014200,493042968,66049620,2894337525,5264017308,6110364388,12]⟩,⟨[fr40,fr111,fr273,fr112,fr5,fr13,fr14,fr268,fr269,fr109,fr52,fr314,fr315,fr15,fr99,fr267],[16468993584,2211356672,663503412,9307806996,14467237368,358550892,334659924,1200,567385764,1051014200,493042968,66049620,2894337525,5264017308,6110364388,12]⟩,⟨[fr40,fr316,fr111,fr273,fr112,fr5,fr7,fr13,fr14,fr109,fr52,fr314,fr317,fr15,fr99,fr267],[16468993584,567385764,2211356672,663503412,9307806996,14467237368,1200,358550892,334659924,1051014200,493042968,66049620,2326951761,5264017308,6110364388,12]⟩]
private theorem frk15000:FQ.allOk 15 frc15000=true:=by decide +kernel
@[reducible] private noncomputable def frc16000:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16],[-1044706746,585307964,16001,1150780995,1015747875,253675046,83227622,6703294910,111774780,100759278,8840854,46609644,585323965,505718350,55904010,841343785,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr10,fr12,fr13,fr14,fr17,fr18,fr15,fr16],[-1044706746,585307964,16001,1150780995,1015747875,253675046,83227622,111774780,100759278,8840854,585323965,505718350,55904010,6703294910,46609644,841343785,2]⟩,⟨[fr83,fr2,fr31,fr84,fr5,fr7,fr13,fr14,fr37,fr85,fr52,fr86,fr15,fr54,fr89,fr90,fr16],[-575398497,32002,223549560,201518556,4840407832,13406589820,1011436700,111808020,93219288,5503673668,1601039838,17681708,1682687570,1434584594,6944355836,2301561990,4]⟩,⟨[fr40,fr91,fr2,fr31,fr84,fr23,fr7,fr24,fr13,fr14,fr37,fr52,fr86,fr92,fr54,fr48,fr16],[866207550,2976974256,1375934418,111774780,100759278,534574632,6703294910,2897703300,505718350,55904010,46609644,800519919,8840854,400259960,717292297,1885629284,2]⟩,⟨[fr83,fr2,fr31,fr84,fr5,fr7,fr13,fr14,fr94,fr37,fr85,fr86,fr15,fr89,fr95,fr48,fr16],[-47951208,191804833,55887390,50379639,826508293,3351647455,252859175,27952005,41613811,23304822,992324752,4420427,228875060,968901629,800519919,383593665,1]⟩,⟨[fr31,fr84,fr5,fr7,fr13,fr14,fr37,fr85,fr86,fr103,fr92,fr15,fr89,fr99,fr104,fr48,fr16],[223549560,201518556,2538813840,13406589820,1011436700,111808020,93219288,3202079676,17681708,166455244,1,1682719572,6944483844,2301657996,567511192,2301593992,4]⟩,⟨[fr105,fr106,fr31,fr84,fr5,fr6,fr7,fr107,fr13,fr14,fr108,fr37,fr86,fr92,fr15,fr95,fr16],[1736120961,1375918417,55887390,50379639,1210117959,41613811,3351647455,1488487128,252859175,27952005,687967209,23304822,4420427,200129980,420679893,800519919,1]⟩,⟨[fr105,fr106,fr31,fr84,fr5,fr6,fr7,fr13,fr14,fr37,fr109,fr86,fr92,fr15,fr110,fr95,fr16],[-215227956,1375918417,55887390,50379639,634703460,41613811,3351647455,252859175,27952005,23304822,575414499,4420427,200129980,420679893,800519919,800519919,1]⟩,⟨[fr40,fr111,fr31,fr112,fr5,fr13,fr14,fr17,fr35,fr18,fr109,fr52,fr86,fr92,fr15,fr99,fr16],[4127755251,643958140,167662170,2401559757,3630305874,758577525,83856015,10054942365,151138917,69914466,218324746,124841433,13261281,600389940,1262039679,1507918751,3]⟩,⟨[fr40,fr113,fr111,fr31,fr112,fr5,fr7,fr13,fr14,fr35,fr109,fr52,fr86,fr114,fr15,fr99,fr16],[4127755251,69914466,643958140,167662170,2401559757,3630305874,10054942365,758577525,83856015,151138917,218324746,124841433,13261281,600389940,1262039679,1507918751,3]⟩,⟨[fr271,fr1,fr272,fr3,fr273,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr276,fr277,fr15,fr278,fr267],[-865657029,219375196,278883270,5088517620,110583902,200,7430939126,216392890,2841943822,59758482,94564294,11008270,55776654,140932788,877336218,548355282,2]⟩,⟨[fr271,fr279,fr1,fr280,fr272,fr3,fr4,fr273,fr7,fr24,fr13,fr274,fr275,fr276,fr15,fr58,fr267],[-272612096,70466394,234302637,2483172676,275900964,3214765088,1395425026,221167804,400,246576862,119516964,189128588,22016540,41086914,1754672436,369270813,4]⟩,⟨[fr271,fr279,fr1,fr40,fr3,fr273,fr7,fr11,fr24,fr33,fr13,fr274,fr275,fr281,fr15,fr43,fr267],[-564709953,111553308,1386953510,2361441984,1629715726,221167804,400,111553308,1467320904,1269435590,119516964,189128588,22016540,164347656,1754672436,2096050166,4]⟩,⟨[fr271,fr279,fr1,fr40,fr272,fr3,fr273,fr24,fr33,fr34,fr13,fr268,fr275,fr269,fr276,fr15,fr267],[-893405265,70466394,932015150,1087747650,275900964,5697937764,221167804,7696094890,1066983326,2503937000,119516964,400,22016540,189128588,41086914,1754672436,4]⟩,⟨[fr271,fr1,fr40,fr3,fr273,fr7,fr24,fr33,fr13,fr274,fr275,fr276,fr282,fr283,fr15,fr43,fr267],[-987360457,1345866596,1651478802,2169440570,221167804,400,1754633582,641202656,119516964,189128588,22016540,41086914,23488798,557766540,1754672436,2976695266,4]⟩,⟨[fr271,fr1,fr40,fr3,fr273,fr24,fr33,fr13,fr268,fr275,fr269,fr276,fr282,fr283,fr15,fr43,fr267],[-987360457,1345866596,1651478802,2169440570,221167804,1754633582,641202656,119516964,400,22016540,189128588,41086914,23488798,557766540,1754672436,2976695266,4]⟩,⟨[fr271,fr1,fr40,fr273,fr5,fr6,fr7,fr12,fr13,fr274,fr275,fr282,fr15,fr284,fr285,fr48,fr267],[-933997893,993534626,1476660524,110583902,128609570,82173828,200,435768086,59758482,94564294,11008270,18592218,877336218,2030212908,2309096178,181676024,2]⟩,⟨[fr271,fr1,fr40,fr273,fr5,fr6,fr12,fr13,fr268,fr275,fr269,fr282,fr15,fr284,fr285,fr48,fr267],[-933997893,993534626,1476660524,110583902,128609570,82173828,435768086,59758482,200,11008270,94564294,18592218,877336218,2030212908,2309096178,181676024,2]⟩,⟨[fr271,fr40,fr286,fr3,fr273,fr7,fr24,fr33,fr13,fr274,fr275,fr52,fr287,fr15,fr54,fr288,fr267],[-1798739754,499858110,772873233,9921704406,442335608,800,4257281658,6292758203,239033928,378257176,44033080,3102602332,111553308,3509344872,2773907020,2661279546,8]⟩,⟨[fr271,fr40,fr3,fr273,fr289,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr267],[-899369877,1580568828,5733725436,221167804,55776654,400,5005027068,871536172,4613462436,119516964,189128588,22016540,1551301166,1754672436,1386953510,557766540,4]⟩,⟨[fr271,fr22,fr3,fr273,fr290,fr7,fr24,fr33,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr58,fr267],[-899369877,1580568828,3502659276,221167804,55776654,400,1658427828,1673363620,119516964,189128588,22016540,1551301166,1754672436,1386953510,557766540,313705632,4]⟩,⟨[fr271,fr22,fr286,fr3,fr273,fr291,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr15,fr54,fr267],[-899369877,1580568828,836649810,4060425816,221167804,55776654,400,2773960908,1150419442,1359593988,119516964,189128588,22016540,1551301166,1754672436,1386953510,4]⟩,⟨[fr271,fr22,fr3,fr273,fr292,fr7,fr24,fr33,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr58,fr267],[-899369877,1580568828,3502659276,221167804,9296109,400,1658427828,1859285800,119516964,189128588,22016540,1551301166,1754672436,1386953510,371844360,127783452,4]⟩,⟨[fr271,fr22,fr3,fr273,fr293,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr267],[-1798739754,3161137656,7749007272,442335608,9296109,800,4804233096,3974138504,488121816,239033928,378257176,44033080,3102602332,3509344872,2773907020,371844360,8]⟩]
private theorem frk16000:FQ.allOk 16 frc16000=true:=by decide +kernel
@[reducible] private noncomputable def frc16001:List FQ.C:=[⟨[fr271,fr22,fr3,fr273,fr24,fr33,fr34,fr13,fr268,fr275,fr269,fr52,fr287,fr15,fr54,fr284,fr267],[-899369877,1580568828,5733725436,221167804,5005027068,871536172,522944178,119516964,400,22016540,189128588,1551301166,55776654,1754672436,1386953510,557766540,4]⟩,⟨[fr271,fr1,fr3,fr273,fr294,fr7,fr33,fr13,fr274,fr275,fr52,fr295,fr15,fr54,fr288,fr65,fr267],[-4496849385,388374420,18440604300,1105839020,151032984,2000,19774994720,597584820,945642940,110082700,7368131410,127850286,8773362180,6546393130,5345838420,428443290,20]⟩,⟨[fr271,fr1,fr3,fr273,fr296,fr7,fr33,fr13,fr274,fr275,fr52,fr295,fr15,fr54,fr288,fr65,fr267],[-4496849385,4919363940,12399284940,1105839020,151032984,2000,18264664880,597584820,945642940,110082700,2837141890,127850286,8773362180,2015403610,5345838420,4959432810,20]⟩,⟨[fr271,fr1,fr3,fr273,fr297,fr7,fr33,fr13,fr274,fr275,fr52,fr295,fr15,fr54,fr288,fr65,fr267],[-4496849385,4919363940,12399284940,1105839020,75516492,2000,16754335040,597584820,945642940,110082700,2837141890,203366778,8773362180,2015403610,3835508580,5337015270,20]⟩,⟨[fr271,fr1,fr3,fr273,fr298,fr7,fr33,fr13,fr274,fr275,fr52,fr295,fr15,fr54,fr288,fr65,fr267],[-58459042005,69993050580,155149384860,14375907260,302065968,26000,228378664400,7768602660,12293358220,1431075100,30841525210,1813086702,114053708340,20158927570,66475239780,62207131770,260]⟩,⟨[fr271,fr1,fr3,fr273,fr299,fr7,fr33,fr13,fr274,fr275,fr52,fr295,fr15,fr54,fr288,fr65,fr267],[-31477945695,34435547580,86794994580,7740873140,75516492,14000,124831994480,4183093740,6619500580,770578900,19859993230,1045984986,61413535260,14107825270,34400209260,35471194590,140]⟩,⟨[fr271,fr22,fr3,fr273,fr289,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr267],[-899369877,1580568828,5733725436,221167804,55776654,400,5005027068,871536172,3032893608,119516964,189128588,22016540,1551301166,1754672436,1386953510,557766540,4]⟩,⟨[fr271,fr22,fr3,fr273,fr290,fr300,fr7,fr33,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr65,fr267],[-22484246925,31222081560,70982203620,5529195100,979809393,414606957,10000,57968870440,2987924100,4728214700,550413500,38782529150,43866810900,34673837750,22236302640,24426919080,100]⟩,⟨[fr271,fr22,fr3,fr273,fr291,fr7,fr24,fr33,fr13,fr274,fr275,fr52,fr295,fr15,fr54,fr65,fr267],[-899369877,1022802288,3502659276,221167804,27888327,400,1100661288,2544835792,119516964,189128588,22016540,1551301166,27888327,1754672436,1386953510,453147267,4]⟩,⟨[fr271,fr22,fr3,fr273,fr292,fr7,fr24,fr33,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr65,fr267],[-899369877,1580568828,3502659276,221167804,9296109,400,1658427828,1987069252,119516964,189128588,22016540,1551301166,1754672436,1386953510,371844360,127783452,4]⟩,⟨[fr271,fr1,fr3,fr273,fr5,fr6,fr7,fr24,fr12,fr13,fr274,fr275,fr295,fr15,fr301,fr48,fr267],[-899369877,3102602332,1271593116,221167804,1208263872,164347656,400,1820931344,3102602332,119516964,189128588,22016540,55776654,1754672436,1673299620,836585810,4]⟩,⟨[fr271,fr1,fr40,fr3,fr273,fr6,fr24,fr12,fr13,fr268,fr275,fr269,fr295,fr15,fr284,fr48,fr267],[-899369877,3102602332,465035748,1271593116,221167804,164347656,2285967092,3102602332,119516964,400,22016540,189128588,55776654,1754672436,1673299620,371550062,4]⟩,⟨[fr271,fr40,fr22,fr286,fr3,fr273,fr7,fr24,fr33,fr13,fr274,fr275,fr52,fr302,fr15,fr54,fr267],[-899369877,1150355442,430213386,836649810,4060425816,221167804,400,2773960908,1150419442,119516964,189128588,22016540,1551301166,55776654,1754672436,1386953510,4]⟩,⟨[fr271,fr40,fr22,fr286,fr3,fr273,fr24,fr33,fr13,fr268,fr275,fr269,fr52,fr302,fr15,fr54,fr267],[-899369877,1150355442,430213386,836649810,4060425816,221167804,2773960908,1150419442,119516964,400,22016540,189128588,1551301166,55776654,1754672436,1386953510,4]⟩,⟨[fr271,fr3,fr273,fr294,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr303,fr15,fr54,fr288,fr267],[-4496849385,20997610020,1105839020,214958127,2000,3058759740,20163369140,4616819445,597584820,945642940,110082700,7756505830,63925143,8773362180,6934767550,7263592710,20]⟩,⟨[fr271,fr40,fr3,fr273,fr290,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr267],[-899369877,1580568828,3502659276,221167804,55776654,400,1658427828,1987069252,1266863196,119516964,189128588,22016540,1551301166,1754672436,1386953510,557766540,4]⟩,⟨[fr271,fr40,fr3,fr273,fr291,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr303,fr15,fr54,fr267],[-9893068647,15712957488,42991384356,2432845844,446213232,4400,25493671128,21857761772,21465343446,1314686604,2080414468,242181940,17064312826,167329962,19301396796,15256488610,44]⟩,⟨[fr271,fr40,fr3,fr273,fr292,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr267],[-899369877,1580568828,3502659276,221167804,9296109,400,1658427828,1987069252,1452785376,119516964,189128588,22016540,1551301166,1754672436,1386953510,371844360,4]⟩,⟨[fr271,fr40,fr3,fr273,fr293,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr267],[-1798739754,3161137656,7749007272,442335608,9296109,800,4804233096,3974138504,3649259472,239033928,378257176,44033080,3102602332,3509344872,2773907020,371844360,8]⟩,⟨[fr271,fr1,fr3,fr273,fr296,fr304,fr7,fr33,fr13,fr274,fr275,fr52,fr15,fr54,fr288,fr58,fr267],[-4496849385,4919363940,12399284940,1105839020,151032984,127850286,2000,16501489220,597584820,945642940,110082700,2837141890,8773362180,2015403610,5345838420,1763175660,20]⟩,⟨[fr271,fr40,fr22,fr3,fr273,fr290,fr7,fr24,fr33,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr267],[-899369877,313705632,1266863196,3502659276,221167804,55776654,400,1658427828,1987069252,119516964,189128588,22016540,1551301166,1754672436,1386953510,557766540,4]⟩,⟨[fr271,fr22,fr3,fr273,fr291,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr303,fr15,fr54,fr267],[-9893068647,15712957488,42991384356,2432845844,446213232,4400,25493671128,21857761772,5752385958,1314686604,2080414468,242181940,17064312826,167329962,19301396796,15256488610,44]⟩,⟨[fr271,fr40,fr22,fr3,fr273,fr292,fr7,fr24,fr33,fr13,fr274,fr275,fr52,fr15,fr54,fr284,fr267],[-899369877,127783452,1452785376,3502659276,221167804,9296109,400,1658427828,1987069252,119516964,189128588,22016540,1551301166,1754672436,1386953510,371844360,4]⟩,⟨[fr271,fr22,fr3,fr273,fr297,fr7,fr24,fr33,fr13,fr274,fr275,fr52,fr303,fr15,fr54,fr43,fr267],[-9893068647,15712957488,37238998398,2432845844,446213232,4400,13988899212,21857761772,1314686604,2080414468,242181940,17064312826,167329962,19301396796,15256488610,5752385958,44]⟩]
private theorem frk16001:FQ.allOk 16 frc16001=true:=by decide +kernel
@[reducible] private noncomputable def frc16002:List FQ.C:=[⟨[fr271,fr1,fr3,fr273,fr298,fr7,fr33,fr13,fr274,fr275,fr52,fr303,fr15,fr54,fr288,fr58,fr267],[-112421234625,140180748660,292785473340,27645975500,859832508,50000,394873471910,14939620500,23641073500,2752067500,53731897090,1813086702,219334054500,33188440090,179440236480,72209908890,500]⟩,⟨[fr271,fr22,fr3,fr273,fr291,fr7,fr24,fr33,fr13,fr274,fr275,fr52,fr303,fr15,fr54,fr43,fr267],[-9893068647,15712957488,37238998398,2432845844,446213232,4400,13988899212,21857761772,1314686604,2080414468,242181940,17064312826,167329962,19301396796,15256488610,5752385958,44]⟩,⟨[fr271,fr1,fr3,fr273,fr299,fr7,fr33,fr13,fr274,fr275,fr52,fr303,fr15,fr54,fr288,fr58,fr267],[-58459042005,63951731220,161190704220,14375907260,214958127,26000,209289434930,7768602660,12293358220,1431075100,36882844570,1045984986,114053708340,26200246930,92277123960,40472583150,260]⟩,⟨[fr271,fr1,fr40,fr273,fr5,fr6,fr12,fr13,fr268,fr275,fr269,fr282,fr303,fr15,fr284,fr48,fr267],[-21684686055,49676731300,73833026200,5529195100,41066921170,4108691400,21788404300,2987924100,10000,550413500,4728214700,159912174,1154548089,43866810900,89965164510,7159554385,100]⟩,⟨[fr271,fr3,fr273,fr294,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr305,fr15,fr54,fr288,fr267],[-4496849385,20145274780,1105839020,193649746,2000,1780256880,21868039620,2805607060,597584820,945642940,110082700,7756505830,85233524,8773362180,6934767550,7902844140,20]⟩,⟨[fr271,fr40,fr3,fr273,fr291,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr305,fr15,fr54,fr267],[-4496849385,7902844140,20302129080,1105839020,195218289,2000,13869804540,9935346260,10935889935,597584820,945642940,110082700,7756505830,83664981,8773362180,6934767550,20]⟩,⟨[fr271,fr1,fr3,fr273,fr296,fr7,fr33,fr13,fr274,fr275,fr52,fr305,fr15,fr54,fr288,fr58,fr267],[-4496849385,4919363940,12399284940,1105839020,193649746,2000,16927656840,597584820,945642940,110082700,2837141890,85233524,8773362180,2015403610,7902844140,3894013760,20]⟩,⟨[fr271,fr22,fr3,fr273,fr291,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr305,fr15,fr54,fr267],[-4496849385,7902844140,20302129080,1105839020,195218289,2000,13869804540,9935346260,3033045795,597584820,945642940,110082700,7756505830,83664981,8773362180,6934767550,20]⟩,⟨[fr271,fr22,fr3,fr273,fr297,fr7,fr24,fr33,fr34,fr13,fr274,fr275,fr52,fr305,fr15,fr54,fr267],[-4496849385,7902844140,20302129080,1105839020,195218289,2000,13869804540,9935346260,3033045795,597584820,945642940,110082700,7756505830,83664981,8773362180,6934767550,20]⟩,⟨[fr271,fr1,fr3,fr273,fr298,fr7,fr33,fr13,fr274,fr275,fr52,fr305,fr15,fr54,fr288,fr58,fr267],[-85440138315,105086899620,223967429100,21010941380,580949238,38000,316784236310,11354111580,17967215860,2091571300,42286711150,1813086702,166693881420,26673683830,150154038660,67208520330,380]⟩,⟨[fr271,fr1,fr3,fr273,fr299,fr7,fr33,fr13,fr274,fr275,fr52,fr305,fr15,fr54,fr288,fr58,fr267],[-89936987700,98387278800,247985698800,22116780400,290474619,40000,340489634260,11951696400,18912858800,2201654000,56742837800,2091969972,175467243600,40308072200,158056882800,75943777740,400]⟩,⟨[fr271,fr1,fr40,fr3,fr273,fr5,fr6,fr12,fr13,fr268,fr275,fr269,fr305,fr15,fr284,fr48,fr267],[-899369877,1987069252,2641200976,156060036,221167804,1060632148,164347656,871536172,119516964,400,22016540,189128588,55776654,1754672436,3904365780,426450994,4]⟩,⟨[fr307,fr279,fr1,fr22,fr272,fr3,fr273,fr7,fr24,fr33,fr34,fr13,fr308,fr309,fr276,fr15,fr267],[-893405265,70466394,932015150,1087747650,275900964,5697937764,221167804,400,7696094890,1066983326,1416189350,119516964,189128588,22016540,41086914,1754672436,4]⟩,⟨[fr307,fr1,fr40,fr3,fr273,fr7,fr24,fr33,fr13,fr308,fr309,fr276,fr282,fr283,fr15,fr43,fr267],[-987360457,1345866596,1651478802,2169440570,221167804,400,1754633582,641202656,119516964,189128588,22016540,41086914,23488798,557766540,1754672436,2976695266,4]⟩,⟨[fr307,fr1,fr40,fr273,fr5,fr6,fr7,fr12,fr13,fr308,fr309,fr282,fr15,fr284,fr285,fr48,fr267],[-933997893,993534626,1476660524,110583902,128609570,82173828,200,435768086,59758482,94564294,11008270,18592218,877336218,2030212908,2309096178,181676024,2]⟩,⟨[fr307,fr22,fr3,fr273,fr7,fr24,fr33,fr34,fr13,fr308,fr309,fr52,fr287,fr15,fr54,fr284,fr267],[-899369877,1580568828,5733725436,221167804,400,5005027068,871536172,522944178,119516964,189128588,22016540,1551301166,55776654,1754672436,1386953510,557766540,4]⟩,⟨[fr307,fr1,fr40,fr3,fr273,fr6,fr7,fr24,fr12,fr13,fr308,fr309,fr295,fr15,fr284,fr48,fr267],[-899369877,3102602332,465035748,1271593116,221167804,164347656,400,2285967092,3102602332,119516964,189128588,22016540,55776654,1754672436,1673299620,371550062,4]⟩,⟨[fr307,fr40,fr22,fr286,fr3,fr273,fr7,fr24,fr33,fr13,fr308,fr309,fr52,fr302,fr15,fr54,fr267],[-899369877,1150355442,430213386,836649810,4060425816,221167804,400,2773960908,1150419442,119516964,189128588,22016540,1551301166,55776654,1754672436,1386953510,4]⟩,⟨[fr307,fr1,fr40,fr273,fr5,fr6,fr7,fr12,fr13,fr308,fr309,fr282,fr303,fr15,fr284,fr48,fr267],[-21684686055,49676731300,73833026200,5529195100,41066921170,4108691400,10000,21788404300,2987924100,4728214700,550413500,159912174,1154548089,43866810900,89965164510,7159554385,100]⟩,⟨[fr307,fr1,fr40,fr3,fr273,fr5,fr6,fr7,fr12,fr13,fr308,fr309,fr305,fr15,fr284,fr48,fr267],[-899369877,1987069252,2641200976,156060036,221167804,1060632148,164347656,400,871536172,119516964,189128588,22016540,55776654,1754672436,3904365780,426450994,4]⟩,⟨[fr279,fr1,fr40,fr3,fr273,fr7,fr11,fr24,fr33,fr13,fr311,fr308,fr312,fr276,fr15,fr43,fr267],[70466394,1345866596,1087747650,2780149318,221167804,400,275900964,2412319926,653131880,119516964,22016540,189128588,893405265,41086914,1754672436,2917788446,4]⟩,⟨[fr1,fr40,fr3,fr273,fr7,fr24,fr33,fr13,fr311,fr308,fr312,fr276,fr282,fr283,fr15,fr43,fr267],[1345866596,1651478802,2169440570,221167804,400,1754633582,641202656,119516964,22016540,189128588,987360457,41086914,23488798,557766540,1754672436,2976695266,4]⟩,⟨[fr1,fr40,fr273,fr5,fr6,fr7,fr12,fr13,fr311,fr308,fr312,fr282,fr15,fr284,fr285,fr48,fr267],[993534626,1476660524,110583902,128609570,82173828,200,435768086,59758482,11008270,94564294,933997893,18592218,877336218,2030212908,2309096178,181676024,2]⟩,⟨[fr22,fr3,fr273,fr7,fr24,fr33,fr34,fr13,fr311,fr308,fr52,fr312,fr287,fr15,fr54,fr284,fr267],[1580568828,5733725436,221167804,400,5005027068,871536172,522944178,119516964,22016540,189128588,1551301166,899369877,55776654,1754672436,1386953510,557766540,4]⟩]
private theorem frk16002:FQ.allOk 16 frc16002=true:=by decide +kernel
@[reducible] private noncomputable def frc16003:List FQ.C:=[⟨[fr1,fr40,fr3,fr273,fr6,fr7,fr24,fr12,fr13,fr311,fr308,fr312,fr295,fr15,fr284,fr48,fr267],[3102602332,465035748,1271593116,221167804,164347656,400,2285967092,3102602332,119516964,22016540,189128588,899369877,55776654,1754672436,1673299620,371550062,4]⟩,⟨[fr40,fr22,fr286,fr3,fr273,fr7,fr24,fr33,fr13,fr311,fr308,fr52,fr312,fr302,fr15,fr54,fr267],[1150355442,430213386,836649810,4060425816,221167804,400,2773960908,1150419442,119516964,22016540,189128588,1551301166,899369877,55776654,1754672436,1386953510,4]⟩,⟨[fr1,fr40,fr273,fr5,fr6,fr7,fr12,fr13,fr311,fr308,fr312,fr282,fr303,fr15,fr284,fr48,fr267],[49676731300,73833026200,5529195100,41066921170,4108691400,10000,21788404300,2987924100,550413500,4728214700,21684686055,159912174,1154548089,43866810900,89965164510,7159554385,100]⟩,⟨[fr1,fr40,fr3,fr273,fr5,fr6,fr7,fr12,fr13,fr311,fr308,fr312,fr305,fr15,fr284,fr48,fr267],[1987069252,2641200976,156060036,221167804,1060632148,164347656,400,871536172,119516964,22016540,189128588,899369877,55776654,1754672436,3904365780,426450994,4]⟩,⟨[fr318,fr319,fr2,fr22,fr111,fr320,fr5,fr6,fr8,fr14,fr268,fr119,fr321,fr15,fr99,fr48,fr322],[5504135,47282147,4,1552995826,178869046,55291951,1386182808,41086914,100,27888327,1026788509,775650587,29879241,438668105,596781537,1372411132,1]⟩,⟨[fr318,fr2,fr22,fr111,fr320,fr122,fr6,fr8,fr14,fr268,fr323,fr52,fr119,fr321,fr15,fr48,fr322],[22016540,795708732,667252072,3077372552,221167804,9798591,151732766,400,111553308,5698571468,189128588,12614890,3898311064,119516964,958963704,5489644528,4]⟩,⟨[fr271,fr2,fr22,fr111,fr320,fr6,fr8,fr14,fr268,fr325,fr323,fr52,fr119,fr321,fr15,fr48,fr322],[56251029,795708732,667252072,3077372552,221167804,151732766,400,111553308,5698571468,22016540,189128588,12614890,3898311064,119516964,958963704,5489644528,4]⟩,⟨[fr271,fr131,fr2,fr22,fr111,fr320,fr6,fr8,fr14,fr325,fr323,fr328,fr52,fr119,fr15,fr48,fr322],[56251029,-119516964,795708732,667252072,3077372552,221167804,151732766,400,111553308,22016540,189128588,5698571468,12614890,3898311064,958963704,5489644528,4]⟩,⟨[fr271,fr329,fr2,fr22,fr111,fr320,fr6,fr8,fr14,fr325,fr323,fr134,fr52,fr119,fr15,fr48,fr322],[56251029,-5658732480,795708732,667252072,3077372552,221167804,151732766,400,111553308,22016540,189128588,39838988,12614890,3898311064,958963704,5489644528,4]⟩,⟨[fr271,fr2,fr155,fr111,fr320,fr6,fr8,fr14,fr325,fr323,fr52,fr330,fr331,fr119,fr15,fr48,fr322],[56251029,795708732,667252072,3077372552,221167804,151732766,400,111553308,22016540,189128588,12614890,5579054504,119516964,3898311064,958963704,6156896600,4]⟩,⟨[fr334,fr2,fr22,fr111,fr5,fr6,fr8,fr9,fr14,fr323,fr335,fr336,fr321,fr15,fr142,fr48,fr322],[1800260404,795708732,642022292,3102602332,3873081284,164347656,400,221167804,111553308,189128588,9798591,22016540,119516964,958963704,2098050660,3689384124,4]⟩,⟨[fr358,fr149,fr4,fr5,fr6,fr8,fr13,fr14,fr363,fr361,fr356,fr15,fr89,fr99,fr58,fr90,fr322],[554391906,-341582337,775629583,429968531,41086914,100,29879241,27888327,55291951,47282147,5504135,438668109,1731864888,21000,596781549,596760549,1]⟩,⟨[fr358,fr91,fr2,fr6,fr8,fr24,fr13,fr14,fr188,fr363,fr361,fr356,fr28,fr15,fr95,fr48,fr322],[1108783812,2923733298,341603337,82173828,200,2025998752,59758482,55776654,1030828795,110583902,94564294,11008270,1364454831,535732881,1551301166,2744822264,2]⟩,⟨[fr358,fr149,fr189,fr2,fr6,fr8,fr13,fr14,fr363,fr361,fr356,fr15,fr89,fr95,fr48,fr58,fr322],[554391906,56251029,807764748,198927183,41086914,100,29879241,27888327,55291951,47282147,5504135,239740926,936156156,775650583,397833366,974577766,1]⟩,⟨[fr358,fr105,fr2,fr5,fr6,fr8,fr13,fr14,fr193,fr188,fr363,fr361,fr356,fr15,fr95,fr48,fr322],[1108783812,1872312312,341603337,1559278467,82173828,200,59758482,55776654,1949155532,56251029,110583902,94564294,11008270,535732881,1551301166,795666732,2]⟩,⟨[fr397,fr358,fr189,fr398,fr22,fr320,fr6,fr8,fr13,fr14,fr269,fr350,fr15,fr95,fr48,fr399,fr322],[-341603337,2217567624,11749936008,5489728528,6927459552,221167804,164347656,400,119516964,111553308,22016540,189128588,1754672436,3102602332,5489644528,2387126196,4]⟩,⟨[fr397,fr358,fr401,fr2,fr320,fr5,fr8,fr13,fr14,fr94,fr269,fr350,fr15,fr89,fr95,fr48,fr322],[56251029,2217567624,3898311064,795708732,221167804,3231058992,400,119516964,111553308,164347656,22016540,189128588,958963704,3744624624,3102602332,5489644528,4]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr480],[-1076377848,498744943,16000,1218981800,1003889871,158513001,136765858,298288160,99195466,77216016,11884996,49714660,498760943,547170252,55354550,996558956,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr10,fr12,fr13,fr14,fr481,fr482,fr15,fr480],[-1076377848,498744943,16000,1218981800,1003889871,158513001,136765858,99195466,77216016,11884996,498760943,547170252,55354550,298288160,49714660,996558956,2]⟩,⟨[fr492,fr40,fr22,fr3,fr485,fr7,fr24,fr33,fr13,fr486,fr482,fr493,fr52,fr491,fr15,fr54,fr480],[-1360852886,1186487442,7227580192,6978362400,297586398,894864480,12064239976,1186583442,1641510756,231648048,149143980,35654988,2586055521,55354550,2989724868,3504267147,6]⟩,⟨[fr499,fr2,fr485,fr500,fr5,fr7,fr13,fr14,fr488,fr501,fr52,fr86,fr15,fr54,fr89,fr502,fr480],[-304757450,1219029800,297586398,231648048,4706190416,894864480,1641510756,166063650,149143980,8164849842,2253928221,35654988,1770695068,1843630647,5430433258,2437963600,6]⟩,⟨[fr499,fr485,fr500,fr112,fr5,fr7,fr13,fr14,fr488,fr501,fr52,fr86,fr15,fr54,fr89,fr90,fr480],[-304749450,99195466,77216016,32000,2381384672,298288160,547170252,55354550,49714660,2721616614,751309407,11884996,996574956,614543549,3435517486,1219029800,2]⟩,⟨[fr40,fr91,fr2,fr485,fr500,fr23,fr7,fr24,fr13,fr14,fr488,fr52,fr86,fr504,fr54,fr48,fr480],[1408962586,5726886242,2721648614,198390932,154432032,728498702,596576320,5424522070,1094340504,110709100,99429320,1502618814,23769992,751309407,1229087098,4034270642,4]⟩,⟨[fr499,fr485,fr500,fr112,fr5,fr7,fr13,fr14,fr488,fr501,fr86,fr507,fr15,fr89,fr95,fr90,fr480],[-152374725,49597733,38608008,16000,1190692336,149144080,273585126,27677275,24857330,1360808307,5942498,68382929,498287478,1717758743,614543549,609514900,1]⟩]
private theorem frk16003:FQ.allOk 16 frc16003=true:=by decide +kernel
@[reducible] private noncomputable def frc16004:List FQ.C:=[⟨[fr40,fr91,fr2,fr485,fr500,fr23,fr7,fr24,fr13,fr14,fr488,fr86,fr507,fr504,fr95,fr48,fr480],[1408962586,5726886242,2721648614,198390932,154432032,728498702,596576320,5424522070,1094340504,110709100,99429320,23769992,273531716,751309407,2458174196,4034270642,4]⟩,⟨[fr508,fr485,fr500,fr5,fr7,fr13,fr14,fr488,fr501,fr86,fr15,fr89,fr99,fr104,fr48,fr480],[68382929,49597733,38608008,581193436,149144080,273585126,27677275,24857330,751309407,5942498,498287478,1717758743,609514900,141794507,609498900,1]⟩,⟨[fr105,fr106,fr485,fr500,fr5,fr6,fr7,fr107,fr13,fr14,fr108,fr488,fr86,fr504,fr15,fr95,fr480],[6871034972,5443233228,198390932,154432032,4762833344,273531716,596576320,5726886242,1094340504,110709100,2721648614,99429320,23769992,751309407,1993149912,3005237628,4]⟩,⟨[fr105,fr106,fr485,fr500,fr5,fr6,fr7,fr13,fr14,fr488,fr109,fr86,fr504,fr15,fr110,fr95,fr480],[-1010321856,5443233228,198390932,154432032,2324773744,273531716,596576320,1094340504,110709100,99429320,2438059600,23769992,751309407,1993149912,3005237628,3005237628,4]⟩,⟨[fr40,fr111,fr485,fr112,fr5,fr13,fr14,fr481,fr486,fr482,fr109,fr52,fr86,fr504,fr15,fr99,fr480],[16329699684,1468030936,595172796,9015712884,14288308032,3283021512,332127300,1789728960,463296096,298287960,1407687148,820595148,71309976,2253928221,5979449736,5906491652,12]⟩,⟨[fr40,fr509,fr111,fr485,fr112,fr5,fr7,fr13,fr14,fr486,fr109,fr52,fr86,fr510,fr15,fr99,fr480],[16329699684,298287960,1468030936,595172796,9015712884,14288308032,1789728960,3283021512,332127300,463296096,1407687148,820595148,71309976,2253928221,5979449736,5906491652,12]⟩]
private theorem frk16004:FQ.allOk 16 frc16004=true:=by decide +kernel
@[reducible] private noncomputable def frc17000:List FQ.C:=[⟨[fr29,fr30,fr1,fr3,fr31,fr7,fr32,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr38,fr39,fr15,fr16],[-20638497997,598558800,21101595697,110926335138,3465018180,207802142210,6270886350,156416362088,3447093881,52991875331,15677268850,3123537618,274066474,1444898964,1134465510,1957805758,26082153366,62]⟩,⟨[fr29,fr30,fr1,fr40,fr3,fr31,fr7,fr24,fr12,fr13,fr35,fr36,fr37,fr41,fr42,fr15,fr43,fr16],[-372992707,55904010,1489231818,1134465510,72235496,111774780,6703294910,785158216,1543879042,505718350,100759278,8840854,46609644,83227622,55904010,841359786,1637633602,2]⟩,⟨[fr29,fr30,fr1,fr22,fr44,fr3,fr31,fr24,fr33,fr34,fr13,fr17,fr35,fr36,fr18,fr38,fr15,fr16],[-1078895902,70194209,975575887,978902879,278263264,5640817164,223549560,7545468401,1113450733,1390982647,1011436700,13406589820,201518556,17681708,93219288,41613811,1682719572,4]⟩,⟨[fr29,fr1,fr40,fr44,fr3,fr31,fr7,fr32,fr24,fr34,fr13,fr35,fr36,fr37,fr38,fr45,fr15,fr16],[-3517464542,2897757828,4621369653,854103014,18607112508,670648680,40219769460,823017286,27651761807,10590397195,3034310100,604555668,53045124,279657864,124841433,70194209,5048158716,12]⟩,⟨[fr29,fr1,fr40,fr44,fr3,fr31,fr32,fr24,fr34,fr13,fr17,fr35,fr36,fr18,fr38,fr45,fr15,fr16],[-3517464542,2897757828,4621369653,854103014,18607112508,670648680,823017286,27651761807,10590397195,3034310100,40219769460,604555668,53045124,279657864,124841433,70194209,5048158716,12]⟩,⟨[fr29,fr1,fr40,fr31,fr5,fr6,fr7,fr12,fr13,fr35,fr36,fr37,fr45,fr15,fr46,fr47,fr48,fr16],[-2029517373,2083999476,2776484892,223549560,172129812,166455244,13406589820,965919276,1011436700,201518556,17681708,93219288,37269340,1682719572,3978778296,4537818396,456842600,4]⟩,⟨[fr29,fr1,fr40,fr31,fr5,fr6,fr12,fr13,fr17,fr35,fr36,fr18,fr45,fr15,fr46,fr47,fr48,fr16],[-2029517373,2083999476,2776484892,223549560,172129812,166455244,965919276,1011436700,13406589820,201518556,17681708,93219288,37269340,1682719572,3978778296,4537818396,456842600,4]⟩,⟨[fr29,fr40,fr51,fr3,fr31,fr7,fr24,fr33,fr13,fr35,fr36,fr37,fr52,fr53,fr15,fr54,fr55,fr16],[-2162818948,495489802,679489879,9952817434,447099120,26813179640,4275996582,6206468589,2022873400,403037112,35363416,186438576,3202079676,111808020,3365439144,2869169188,2477059958,8]⟩,⟨[fr29,fr40,fr3,fr31,fr56,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr16],[-540704737,743137440,2827949298,111774780,27952005,6703294910,2367754014,482959638,2216850154,505718350,100759278,8840854,46609644,800519919,841359786,717292297,279520050,2]⟩,⟨[fr29,fr22,fr3,fr31,fr57,fr7,fr24,fr33,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr58,fr16],[-540704737,743137440,1709869098,111774780,27952005,6703294910,690633714,838592152,505718350,100759278,8840854,46609644,800519919,841359786,717292297,279520050,203407586,2]⟩,⟨[fr29,fr22,fr51,fr3,fr31,fr59,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr16],[-540704737,743137440,419280075,1989389148,111774780,27952005,6703294910,1249673814,622719663,635152564,505718350,100759278,8840854,46609644,800519919,841359786,717292297,2]⟩,⟨[fr29,fr1,fr22,fr3,fr31,fr60,fr7,fr24,fr33,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr16],[-1081409474,220468472,1486274880,3419738196,223549560,9317335,13406589820,1822204372,1863531004,1011436700,201518556,17681708,93219288,1380571366,1682719572,1214116122,372693400,4]⟩,⟨[fr29,fr22,fr3,fr31,fr61,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr16],[-2162818948,2972549760,7584863192,447099120,9317335,26813179640,4253308456,4167998952,304449856,2022873400,403037112,35363416,186438576,3202079676,3365439144,2869169188,372693400,8]⟩,⟨[fr29,fr22,fr3,fr31,fr24,fr33,fr34,fr13,fr17,fr35,fr36,fr18,fr52,fr53,fr15,fr54,fr46,fr16],[-540704737,743137440,2827949298,111774780,2367754014,482959638,215872489,505718350,6703294910,100759278,8840854,46609644,800519919,27952005,841359786,717292297,279520050,2]⟩,⟨[fr29,fr3,fr31,fr62,fr7,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr63,fr15,fr54,fr55,fr43,fr16],[-2162818948,7598946654,447099120,65446281,26813179640,7876938072,95722063,2022873400,403037112,35363416,186438576,3202079676,46361739,3365439144,2869169188,2045314980,3911418,8]⟩,⟨[fr29,fr1,fr3,fr31,fr64,fr7,fr33,fr13,fr35,fr36,fr37,fr52,fr63,fr15,fr54,fr55,fr65,fr16],[-2162818948,1959477012,4985006832,447099120,65446281,26813179640,7226386680,2022873400,403037112,35363416,186438576,1242602664,46361739,3365439144,909692176,2045314980,1867666367,8]⟩,⟨[fr29,fr1,fr3,fr31,fr66,fr7,fr33,fr13,fr35,fr36,fr37,fr52,fr63,fr15,fr54,fr55,fr65,fr16],[-4325637896,3918954024,9970013664,894198240,65446281,53626359280,13143847740,4045746800,806074224,70726832,372877152,2485205328,158169759,6730878288,1819384352,2781704340,4062564139,16]⟩,⟨[fr29,fr1,fr3,fr31,fr67,fr7,fr33,fr13,fr35,fr36,fr37,fr52,fr63,fr15,fr54,fr55,fr65,fr16],[-14058323162,14045526198,31093618788,2906144280,65446281,174285667660,45008124990,13148677100,2619741228,229862204,1211850744,6767991696,334074444,21875354436,4604073524,12640084560,11648984278,52]⟩,⟨[fr29,fr1,fr3,fr31,fr68,fr7,fr33,fr13,fr35,fr36,fr37,fr52,fr63,fr15,fr54,fr55,fr65,fr16],[-30279465272,27432678168,69790095648,6259387680,65446281,375384514960,98551562280,28320227600,5642519568,495087824,2610140064,17396437296,779956908,47116148016,12735690464,26016558480,26801791948,112]⟩,⟨[fr29,fr1,fr22,fr3,fr31,fr56,fr7,fr34,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr43,fr16],[-540704737,482959638,743137440,1161112653,111774780,27952005,6703294910,289835707,505718350,100759278,8840854,46609644,317560281,841359786,234332659,279520050,1666836645,2]⟩,⟨[fr29,fr22,fr3,fr31,fr57,fr7,fr24,fr33,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr65,fr16],[-540704737,743137440,1709869098,111774780,27952005,6703294910,690633714,1041999738,505718350,100759278,8840854,46609644,800519919,841359786,717292297,279520050,203407586,2]⟩,⟨[fr29,fr22,fr3,fr31,fr59,fr7,fr24,fr33,fr13,fr35,fr36,fr37,fr52,fr63,fr15,fr54,fr65,fr16],[-1081409474,927234780,3419738196,223549560,27952005,13406589820,822227328,2643039576,1011436700,201518556,17681708,93219288,1601039838,27952005,1682719572,1434584594,546575197,4]⟩,⟨[fr29,fr22,fr3,fr31,fr60,fr7,fr24,fr33,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr65,fr16],[-1081409474,1486274880,3419738196,223549560,9317335,13406589820,1381267428,2083999476,1011436700,201518556,17681708,93219288,1601039838,1682719572,1434584594,372693400,220468472,4]⟩,⟨[fr29,fr1,fr3,fr31,fr5,fr6,fr7,fr24,fr12,fr13,fr35,fr36,fr37,fr63,fr15,fr69,fr48,fr16],[-540704737,1601039838,591788898,111774780,654462810,83227622,6703294910,913415550,1601039838,505718350,100759278,8840854,46609644,27952005,841359786,838560150,419248073,2]⟩]
private theorem frk17000:FQ.allOk 17 frc17000=true:=by decide +kernel
@[reducible] private noncomputable def frc17001:List FQ.C:=[⟨[fr29,fr1,fr40,fr3,fr31,fr6,fr24,fr12,fr13,fr17,fr35,fr36,fr18,fr63,fr15,fr46,fr48,fr16],[-540704737,1601039838,184097340,591788898,111774780,83227622,1097512890,1601039838,505718350,6703294910,100759278,8840854,46609644,27952005,841359786,838560150,235150733,2]⟩,⟨[fr29,fr40,fr22,fr51,fr3,fr31,fr7,fr24,fr33,fr13,fr35,fr36,fr37,fr52,fr70,fr15,fr54,fr16],[-540704737,622687661,120449779,419280075,1989389148,111774780,6703294910,1249673814,622719663,505718350,100759278,8840854,46609644,800519919,27952005,841359786,717292297,2]⟩,⟨[fr29,fr40,fr22,fr51,fr3,fr31,fr24,fr33,fr13,fr17,fr35,fr36,fr18,fr52,fr70,fr15,fr54,fr16],[-540704737,622687661,120449779,419280075,1989389148,111774780,1249673814,622719663,505718350,6703294910,100759278,8840854,46609644,800519919,27952005,841359786,717292297,2]⟩,⟨[fr29,fr3,fr31,fr62,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr71,fr15,fr54,fr55,fr16],[-4325637896,17060185704,894198240,177254301,53626359280,2797350012,15753876144,4140014777,4045746800,806074224,70726832,372877152,6404159352,46361739,6730878288,5738338376,5481482130,16]⟩,⟨[fr29,fr40,fr3,fr31,fr57,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr16],[-540704737,743137440,1709869098,111774780,27952005,6703294910,690633714,1041999738,539729854,505718350,100759278,8840854,46609644,800519919,841359786,717292297,279520050,2]⟩,⟨[fr29,fr40,fr3,fr31,fr59,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr71,fr15,fr54,fr16],[-5947752107,7335951690,21044720478,1229522580,223616040,73736244010,11230731504,11461997118,9710549069,5562901850,1108352058,97249394,512706084,8805719109,83856015,9254957646,7890215267,22]⟩,⟨[fr29,fr40,fr3,fr31,fr60,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr16],[-1081409474,1486274880,3419738196,223549560,9317335,13406589820,1381267428,2083999476,1265806408,1011436700,201518556,17681708,93219288,1601039838,1682719572,1434584594,372693400,4]⟩,⟨[fr29,fr40,fr3,fr31,fr61,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr16],[-2162818948,2972549760,7584863192,447099120,9317335,26813179640,4253308456,4167998952,3276999616,2022873400,403037112,35363416,186438576,3202079676,3365439144,2869169188,372693400,8]⟩,⟨[fr29,fr1,fr3,fr31,fr64,fr7,fr33,fr13,fr35,fr36,fr37,fr52,fr71,fr15,fr54,fr55,fr58,fr16],[-4325637896,3918954024,9970013664,894198240,177254301,53626359280,12803718881,4045746800,806074224,70726832,372877152,2485205328,46361739,6730878288,1819384352,5481482130,2576289259,16]⟩,⟨[fr29,fr40,fr22,fr3,fr31,fr57,fr7,fr24,fr33,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr16],[-540704737,203407586,539729854,1709869098,111774780,27952005,6703294910,690633714,1041999738,505718350,100759278,8840854,46609644,800519919,841359786,717292297,279520050,2]⟩,⟨[fr29,fr22,fr3,fr31,fr59,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr71,fr15,fr54,fr16],[-5947752107,7335951690,21044720478,1229522580,223616040,73736244010,11230731504,11461997118,2374597379,5562901850,1108352058,97249394,512706084,8805719109,83856015,9254957646,7890215267,22]⟩,⟨[fr29,fr40,fr22,fr3,fr31,fr60,fr7,fr24,fr33,fr13,fr35,fr36,fr37,fr52,fr15,fr54,fr46,fr16],[-1081409474,220468472,1265806408,3419738196,223549560,9317335,13406589820,1381267428,2083999476,1011436700,201518556,17681708,93219288,1601039838,1682719572,1434584594,372693400,4]⟩,⟨[fr29,fr22,fr3,fr31,fr66,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr71,fr15,fr54,fr16],[-5947752107,7335951690,21044720478,1229522580,223616040,73736244010,11230731504,11461997118,2374597379,5562901850,1108352058,97249394,512706084,8805719109,83856015,9254957646,7890215267,22]⟩,⟨[fr29,fr1,fr3,fr31,fr67,fr7,fr33,fr13,fr35,fr36,fr37,fr52,fr71,fr15,fr54,fr55,fr58,fr16],[-27035236850,28038548670,58767499380,5588739000,177254301,335164745500,78029132120,25285917500,5037963900,442042700,2330482200,11987447280,334074444,42067989300,7826066180,33816127560,13664561230,100]⟩,⟨[fr29,fr1,fr3,fr31,fr68,fr7,fr33,fr13,fr35,fr36,fr37,fr52,fr71,fr15,fr54,fr55,fr58,fr16],[-56233292648,50946402312,129610177632,11624577120,177254301,697142670640,165562073948,52594708400,10478964912,919448816,4847402976,32307669264,779956908,87501417744,23651996576,69486724680,30832945852,208]⟩,⟨[fr29,fr1,fr40,fr31,fr5,fr6,fr12,fr13,fr17,fr35,fr36,fr18,fr45,fr71,fr15,fr46,fr48,fr16],[-26158084680,52099986900,69412122300,5588739000,38336883270,4161381100,24147981900,25285917500,335164745500,5037963900,442042700,2330482200,175430434,1134454599,42067989300,88124911410,9530307335,100]⟩,⟨[fr29,fr3,fr31,fr62,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr72,fr15,fr54,fr55,fr16],[-1081409474,4110507296,223549560,40450097,13406589820,467528808,4247547296,706608043,1011436700,201518556,17681708,93219288,1601039838,15453913,1682719572,1434584594,1486274880,4]⟩,⟨[fr29,fr40,fr3,fr31,fr59,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr72,fr15,fr54,fr16],[-1081409474,1486274880,3978778296,223549560,39132807,13406589820,2499347628,2083999476,2001875873,1011436700,201518556,17681708,93219288,1601039838,16771203,1682719572,1434584594,4]⟩,⟨[fr29,fr1,fr3,fr31,fr64,fr7,fr33,fr13,fr35,fr36,fr37,fr52,fr72,fr15,fr54,fr55,fr58,fr16],[-1081409474,979738506,2492503416,223549560,40450097,13406589820,3336151459,1011436700,201518556,17681708,93219288,621301332,15453913,1682719572,454846088,1486274880,740659271,4]⟩,⟨[fr29,fr22,fr3,fr31,fr59,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr72,fr15,fr54,fr16],[-1081409474,1486274880,3978778296,223549560,39132807,13406589820,2499347628,2083999476,515600993,1011436700,201518556,17681708,93219288,1601039838,16771203,1682719572,1434584594,4]⟩,⟨[fr29,fr22,fr3,fr31,fr66,fr7,fr24,fr33,fr34,fr13,fr35,fr36,fr37,fr52,fr72,fr15,fr54,fr16],[-1081409474,1486274880,3978778296,223549560,39132807,13406589820,2499347628,2083999476,515600993,1011436700,201518556,17681708,93219288,1601039838,16771203,1682719572,1434584594,4]⟩,⟨[fr29,fr1,fr3,fr31,fr67,fr7,fr33,fr13,fr35,fr36,fr37,fr52,fr72,fr15,fr54,fr55,fr58,fr16],[-20546780006,21042037434,44930559084,4247441640,121350291,254725206580,62375625296,19217297300,3828852564,335952452,1771166472,9377719488,334074444,31971671868,6215069852,28239222720,12656772754,76]⟩,⟨[fr29,fr1,fr3,fr31,fr68,fr7,fr33,fr13,fr35,fr36,fr37,fr52,fr72,fr15,fr54,fr55,fr58,fr16],[-43256378960,39189540240,99700136640,8941982400,121350291,536263592800,134255060300,40457468000,8060742240,707268320,3728771520,24852053280,779956908,67308782880,18193843520,59450995200,28817368900,160]⟩,⟨[fr29,fr1,fr40,fr3,fr31,fr5,fr6,fr12,fr13,fr17,fr35,fr36,fr18,fr72,fr15,fr46,fr48,fr16],[-540704737,1041999738,1322744850,32748798,111774780,579607410,83227622,482959638,505718350,6703294910,100759278,8840854,46609644,27952005,841359786,1956640350,214583423,2]⟩]
private theorem frk17001:FQ.allOk 17 frc17001=true:=by decide +kernel
@[reducible] private noncomputable def frc17002:List FQ.C:=[⟨[fr74,fr30,fr1,fr40,fr3,fr31,fr7,fr24,fr13,fr35,fr18,fr75,fr38,fr42,fr15,fr58,fr43,fr16],[-1078895902,70194209,1392970783,978902879,1600954377,223549560,13406589820,22269355,1011436700,201518556,93219288,17681708,41613811,278263264,1682719572,1252582365,3483336259,4]⟩,⟨[fr74,fr1,fr40,fr44,fr3,fr31,fr7,fr32,fr24,fr34,fr13,fr35,fr18,fr75,fr38,fr45,fr15,fr16],[-3517464542,2897757828,4621369653,854103014,18607112508,670648680,40219769460,823017286,27651761807,10590397195,3034310100,604555668,279657864,53045124,124841433,70194209,5048158716,12]⟩,⟨[fr74,fr1,fr40,fr31,fr5,fr6,fr7,fr12,fr13,fr35,fr18,fr75,fr45,fr15,fr46,fr47,fr48,fr16],[-2029517373,2083999476,2776484892,223549560,172129812,166455244,13406589820,965919276,1011436700,201518556,93219288,17681708,37269340,1682719572,3978778296,4537818396,456842600,4]⟩,⟨[fr74,fr22,fr3,fr31,fr7,fr24,fr33,fr34,fr13,fr35,fr18,fr75,fr52,fr53,fr15,fr54,fr46,fr16],[-540704737,743137440,2827949298,111774780,6703294910,2367754014,482959638,215872489,505718350,100759278,46609644,8840854,800519919,27952005,841359786,717292297,279520050,2]⟩,⟨[fr74,fr1,fr40,fr3,fr31,fr6,fr7,fr24,fr12,fr13,fr35,fr18,fr75,fr63,fr15,fr46,fr48,fr16],[-540704737,1601039838,184097340,591788898,111774780,83227622,6703294910,1097512890,1601039838,505718350,100759278,46609644,8840854,27952005,841359786,838560150,235150733,2]⟩,⟨[fr74,fr40,fr22,fr51,fr3,fr31,fr7,fr24,fr33,fr13,fr35,fr18,fr75,fr52,fr70,fr15,fr54,fr16],[-540704737,622687661,120449779,419280075,1989389148,111774780,6703294910,1249673814,622719663,505718350,100759278,46609644,8840854,800519919,27952005,841359786,717292297,2]⟩,⟨[fr74,fr1,fr40,fr31,fr5,fr6,fr7,fr12,fr13,fr35,fr18,fr75,fr45,fr71,fr15,fr46,fr48,fr16],[-26158084680,52099986900,69412122300,5588739000,38336883270,4161381100,335164745500,24147981900,25285917500,5037963900,2330482200,442042700,175430434,1134454599,42067989300,88124911410,9530307335,100]⟩,⟨[fr74,fr1,fr40,fr3,fr31,fr5,fr6,fr7,fr12,fr13,fr35,fr18,fr75,fr72,fr15,fr46,fr48,fr16],[-540704737,1041999738,1322744850,32748798,111774780,579607410,83227622,6703294910,482959638,505718350,100759278,46609644,8840854,27952005,841359786,1956640350,214583423,2]⟩,⟨[fr30,fr1,fr40,fr3,fr31,fr7,fr24,fr13,fr77,fr35,fr18,fr78,fr38,fr42,fr15,fr58,fr43,fr16],[70194209,1392970783,978902879,1600954377,223549560,13406589820,22269355,1011436700,17681708,201518556,93219288,1078895902,41613811,278263264,1682719572,1252582365,3483336259,4]⟩,⟨[fr1,fr40,fr44,fr3,fr31,fr7,fr32,fr24,fr34,fr13,fr77,fr35,fr18,fr78,fr38,fr45,fr15,fr16],[2897757828,4621369653,854103014,18607112508,670648680,40219769460,823017286,27651761807,10590397195,3034310100,53045124,604555668,279657864,3517464542,124841433,70194209,5048158716,12]⟩,⟨[fr1,fr40,fr31,fr5,fr6,fr7,fr12,fr13,fr77,fr35,fr18,fr78,fr45,fr15,fr46,fr47,fr48,fr16],[2083999476,2776484892,223549560,172129812,166455244,13406589820,965919276,1011436700,17681708,201518556,93219288,2029517373,37269340,1682719572,3978778296,4537818396,456842600,4]⟩,⟨[fr22,fr3,fr31,fr7,fr24,fr33,fr34,fr13,fr77,fr35,fr18,fr52,fr78,fr53,fr15,fr54,fr46,fr16],[743137440,2827949298,111774780,6703294910,2367754014,482959638,215872489,505718350,8840854,100759278,46609644,800519919,540704737,27952005,841359786,717292297,279520050,2]⟩,⟨[fr1,fr40,fr3,fr31,fr6,fr7,fr24,fr12,fr13,fr77,fr35,fr18,fr78,fr63,fr15,fr46,fr48,fr16],[1601039838,184097340,591788898,111774780,83227622,6703294910,1097512890,1601039838,505718350,8840854,100759278,46609644,540704737,27952005,841359786,838560150,235150733,2]⟩,⟨[fr40,fr22,fr51,fr3,fr31,fr7,fr24,fr33,fr13,fr77,fr35,fr18,fr52,fr78,fr70,fr15,fr54,fr16],[622687661,120449779,419280075,1989389148,111774780,6703294910,1249673814,622719663,505718350,8840854,100759278,46609644,800519919,540704737,27952005,841359786,717292297,2]⟩,⟨[fr1,fr40,fr31,fr5,fr6,fr7,fr12,fr13,fr77,fr35,fr18,fr78,fr45,fr71,fr15,fr46,fr48,fr16],[52099986900,69412122300,5588739000,38336883270,4161381100,335164745500,24147981900,25285917500,442042700,5037963900,2330482200,26158084680,175430434,1134454599,42067989300,88124911410,9530307335,100]⟩,⟨[fr1,fr40,fr3,fr31,fr5,fr6,fr7,fr12,fr13,fr77,fr35,fr18,fr78,fr72,fr15,fr46,fr48,fr16],[1041999738,1322744850,32748798,111774780,579607410,83227622,6703294910,482959638,505718350,8840854,100759278,46609644,540704737,27952005,841359786,1956640350,214583423,2]⟩,⟨[fr30,fr40,fr2,fr93,fr51,fr31,fr84,fr7,fr13,fr37,fr52,fr86,fr92,fr15,fr54,fr89,fr48,fr16],[111808020,979940928,1177182072,8199483396,4155645708,223549560,201518556,13406589820,1011436700,93219288,1601039838,17681708,1839431347,505537500,1434584594,1255814628,4411924720,4]⟩,⟨[fr2,fr93,fr51,fr31,fr84,fr5,fr7,fr13,fr37,fr52,fr86,fr92,fr63,fr15,fr54,fr89,fr48,fr16],[953566032,9988411716,4155645708,223549560,201518556,585371352,13406589820,1011436700,93219288,1601039838,17681708,1839431347,55904010,729153540,1434584594,3130219716,5224153618,4]⟩,⟨[fr2,fr93,fr51,fr31,fr84,fr5,fr7,fr13,fr37,fr52,fr86,fr92,fr71,fr15,fr54,fr89,fr48,fr16],[569956366,5460072608,1611956104,111774780,100759278,106338976,6703294910,505718350,46609644,800519919,8840854,1082769036,27952005,271403420,717292297,1192416458,2612076809,2]⟩,⟨[fr40,fr2,fr93,fr51,fr31,fr84,fr7,fr13,fr37,fr52,fr86,fr92,fr72,fr15,fr54,fr89,fr48,fr16],[160015448,1326259432,10733798516,3410258908,223549560,201518556,13406589820,1011436700,93219288,1601039838,17681708,2212124747,55904010,356460140,1434584594,1479430668,5064138170,4]⟩,⟨[fr31,fr84,fr5,fr7,fr13,fr96,fr97,fr37,fr85,fr86,fr92,fr38,fr15,fr98,fr89,fr99,fr48,fr16],[223549560,201518556,1197117600,13406589820,1011436700,6926139720,559040100,93219288,965919276,17681708,559040101,111808020,1682719572,280776836,6944483844,9010139196,3978714292,4]⟩,⟨[fr115,fr116,fr2,fr22,fr111,fr84,fr5,fr6,fr8,fr14,fr17,fr117,fr118,fr119,fr120,fr15,fr48,fr121],[4420427,23304822,1,935601038,800519919,55887390,769784579,41613811,3351647455,27952005,1089860361,50379639,575414496,800519920,252859175,420679892,1375913417,1]⟩,⟨[fr115,fr2,fr22,fr111,fr84,fr122,fr5,fr6,fr8,fr14,fr17,fr117,fr123,fr119,fr120,fr15,fr48,fr121],[4420427,191804833,168381710,800519919,55887390,47951208,2565251,41613811,3351647455,27952005,1473470025,50379639,23304822,992324752,252859175,228875060,1375913417,1]⟩,⟨[fr29,fr2,fr22,fr111,fr84,fr5,fr6,fr8,fr10,fr14,fr17,fr128,fr123,fr119,fr120,fr15,fr48,fr121],[-34689927,191804833,168381710,800519919,55887390,2565251,41613811,3351647455,50379639,27952005,1473470025,4420427,23304822,992324752,252859175,228875060,1375913417,1]⟩]
private theorem frk17002:FQ.allOk 17 frc17002=true:=by decide +kernel
@[reducible] private noncomputable def frc17003:List FQ.C:=[⟨[fr29,fr131,fr2,fr22,fr111,fr84,fr5,fr6,fr8,fr14,fr128,fr117,fr123,fr132,fr119,fr15,fr48,fr121],[-34689927,-252859175,191804833,168381710,800519919,55887390,2565251,41613811,3351647455,27952005,4420427,50379639,23304822,1473470025,992324752,228875060,1375913417,1]⟩,⟨[fr29,fr133,fr2,fr22,fr111,fr84,fr5,fr6,fr8,fr14,fr128,fr117,fr123,fr134,fr119,fr15,fr48,fr121],[-104069781,-4167550900,575414499,505145130,2401559757,167662170,7695753,124841433,10054942365,83856015,13261281,151138917,69914466,252859175,2976974256,686625180,4127740251,3]⟩,⟨[fr29,fr2,fr22,fr111,fr84,fr5,fr6,fr8,fr14,fr128,fr117,fr123,fr135,fr136,fr119,fr15,fr48,fr121],[-34689927,191804833,168381710,800519919,55887390,2565251,41613811,3351647455,27952005,4420427,50379639,23304822,1220610850,252859175,992324752,228875060,1375913417,1]⟩,⟨[fr139,fr2,fr111,fr5,fr6,fr8,fr9,fr12,fr14,fr117,fr123,fr140,fr141,fr120,fr15,fr142,fr48,fr121],[481145273,191804833,968901629,826508293,41613811,3351647455,55887390,168381710,27952005,50379639,23304822,47951208,4420427,252859175,228875060,511179479,894768144,1]⟩,⟨[fr171,fr149,fr2,fr111,fr5,fr6,fr8,fr12,fr13,fr14,fr167,fr181,fr162,fr168,fr169,fr15,fr48,fr121],[764038654,-138759708,191804833,968901629,826508293,41613811,3351647455,168381710,252859175,27952005,50379639,992324752,55887390,23304822,4420427,228875060,383588665,1]⟩,⟨[fr171,fr149,fr4,fr6,fr8,fr33,fr12,fr13,fr14,fr183,fr186,fr187,fr169,fr15,fr89,fr58,fr90,fr121],[764038654,-522369374,1210117959,41613811,3351647455,21001,409598040,252859175,27952005,23304822,50379639,55887390,4420427,420679893,1736120961,165795458,575414499,1]⟩,⟨[fr171,fr91,fr2,fr6,fr8,fr24,fr13,fr14,fr183,fr186,fr188,fr187,fr169,fr28,fr15,fr95,fr48,fr121],[764038654,1488487128,261184687,41613811,3351647455,1015747875,252859175,27952005,23304822,50379639,426782522,55887390,4420427,592598981,159495206,800519919,1375913417,1]⟩,⟨[fr171,fr149,fr189,fr2,fr6,fr8,fr13,fr14,fr183,fr186,fr187,fr169,fr15,fr89,fr95,fr48,fr58,fr121],[764038654,-138759708,826508293,191804833,41613811,3351647455,252859175,27952005,23304822,50379639,55887390,4420427,228875060,968901629,800519919,383588665,992324752,1]⟩,⟨[fr171,fr105,fr149,fr2,fr5,fr6,fr8,fr13,fr14,fr183,fr193,fr186,fr187,fr169,fr15,fr95,fr48,fr121],[764038654,968901629,-138759708,191804833,826508293,41613811,3351647455,252859175,27952005,23304822,992324752,50379639,55887390,4420427,228875060,800519919,383588665,1]⟩,⟨[fr233,fr171,fr234,fr2,fr84,fr5,fr6,fr8,fr10,fr13,fr14,fr151,fr235,fr15,fr89,fr95,fr48,fr121],[-34689927,764038654,992324752,191804833,55887390,826508293,41613811,3351647455,50379639,252859175,27952005,23304822,4420427,228875060,968901629,800519919,1375913417,1]⟩,⟨[fr318,fr319,fr324,fr2,fr44,fr320,fr5,fr6,fr8,fr24,fr12,fr14,fr268,fr127,fr321,fr15,fr48,fr322],[110082700,945642940,11694933192,7876854724,11694933192,1105839020,8358672832,821738280,2000,8565054328,19571787916,557766540,12899613084,954519637,597584820,896507456,27448222640,20]⟩,⟨[fr318,fr324,fr2,fr44,fr320,fr5,fr6,fr8,fr32,fr24,fr14,fr268,fr323,fr127,fr321,fr15,fr48,fr322],[330248100,35084799576,23630564172,15513011660,3317517060,25076018496,2465214840,6000,19571787916,6123375068,1673299620,38698839252,2836928820,5700487731,1792754460,2689522368,82344667920,60]⟩,⟨[fr271,fr324,fr2,fr44,fr320,fr5,fr6,fr8,fr32,fr24,fr14,fr268,fr325,fr323,fr321,fr15,fr48,fr322],[6691232031,35084799576,23630564172,15513011660,3317517060,25076018496,2465214840,6000,19571787916,6123375068,1673299620,38698839252,330248100,2836928820,1792754460,2689522368,82344667920,60]⟩,⟨[fr271,fr131,fr324,fr2,fr44,fr320,fr5,fr6,fr8,fr32,fr24,fr14,fr325,fr323,fr328,fr15,fr48,fr322],[6691232031,-1792754460,35084799576,23630564172,15513011660,3317517060,25076018496,2465214840,6000,19571787916,6123375068,1673299620,330248100,2836928820,38698839252,2689522368,82344667920,60]⟩,⟨[fr271,fr329,fr324,fr2,fr44,fr320,fr5,fr6,fr8,fr32,fr24,fr14,fr325,fr323,fr134,fr15,fr48,fr322],[6691232031,-38101254432,35084799576,23630564172,15513011660,3317517060,25076018496,2465214840,6000,19571787916,6123375068,1673299620,330248100,2836928820,597584820,2689522368,82344667920,60]⟩,⟨[fr271,fr324,fr2,fr44,fr320,fr5,fr6,fr8,fr32,fr24,fr14,fr325,fr323,fr330,fr331,fr15,fr48,fr322],[6691232031,35084799576,23630564172,15513011660,3317517060,25076018496,2465214840,6000,19571787916,6123375068,1673299620,330248100,2836928820,36906084792,1792754460,2689522368,82344667920,60]⟩,⟨[fr30,fr334,fr22,fr44,fr111,fr320,fr5,fr6,fr8,fr323,fr312,fr336,fr321,fr15,fr142,fr48,fr146,fr322],[111553308,558338440,4047963836,111553308,2767942408,221167804,5412287744,164347656,400,189128588,630759573,22016540,119516964,1754672436,2098050660,4819752780,3725765892,4]⟩,⟨[fr30,fr334,fr22,fr44,fr111,fr320,fr5,fr6,fr8,fr339,fr323,fr340,fr321,fr15,fr142,fr48,fr146,fr322],[111553308,558338440,4047963836,111553308,2767942408,221167804,5412287744,164347656,400,22016540,189128588,564709953,119516964,1754672436,2098050660,4819752780,3725765892,4]⟩,⟨[fr30,fr334,fr22,fr44,fr111,fr320,fr23,fr6,fr8,fr325,fr323,fr341,fr321,fr15,fr142,fr48,fr146,fr322],[111553308,558338440,4047963836,111553308,2767942408,221167804,5412287744,164347656,400,22016540,189128588,564709953,119516964,7166960180,2098050660,4819752780,3725765892,4]⟩,⟨[fr2,fr155,fr111,fr5,fr8,fr9,fr13,fr14,fr268,fr342,fr343,fr52,fr188,fr346,fr15,fr347,fr48,fr322],[341603337,485358802,1386953510,95481737,200,110583902,59758482,55776654,2789527252,94564294,11008270,82173828,56251029,974577766,535732881,974577766,3230181066,2]⟩,⟨[fr2,fr155,fr111,fr5,fr8,fr13,fr14,fr268,fr350,fr351,fr352,fr52,fr188,fr346,fr15,fr354,fr48,fr322],[341603337,485358802,1386953510,95481737,200,59758482,55776654,2789527252,94564294,110583902,11008270,82173828,56251029,974577766,535732881,974577766,3230181066,2]⟩,⟨[fr358,fr2,fr155,fr111,fr5,fr8,fr13,fr14,fr350,fr351,fr52,fr188,fr356,fr346,fr15,fr359,fr48,fr322],[1108783812,341603337,485358802,1386953510,95481737,200,59758482,55776654,94564294,110583902,82173828,56251029,11008270,974577766,535732881,974577766,3230181066,2]⟩,⟨[fr358,fr149,fr22,fr4,fr8,fr13,fr14,fr96,fr97,fr363,fr361,fr356,fr38,fr15,fr89,fr99,fr48,fr322],[1108783812,921225564,169278380,1140432026,200,59758482,35233197,2220735948,102717285,110583902,94564294,11008270,20543457,877336218,3294451396,2426170518,1501672953,2]⟩,⟨[fr358,fr105,fr2,fr22,fr6,fr8,fr13,fr14,fr188,fr363,fr361,fr356,fr346,fr15,fr359,fr95,fr48,fr322],[1108783812,1482435247,341603337,389877065,82173828,200,59758482,55776654,56251029,110583902,94564294,11008270,974577766,535732881,974577766,1551301166,2744822264,2]⟩]
private theorem frk17003:FQ.allOk 17 frc17003=true:=by decide +kernel
@[reducible] private noncomputable def frc17004:List FQ.C:=[⟨[fr307,fr377,fr2,fr44,fr220,fr378,fr23,fr8,fr9,fr24,fr13,fr14,fr268,fr323,fr379,fr52,fr48,fr322],[10677780121,-50428774684,4691474852,19417349140,6550276388,31011425544,29866204784,8400,4644523884,16752300132,2509856244,2342619468,54288629264,3971700348,462347340,3451300776,84271109544,84]⟩,⟨[fr385,fr358,fr377,fr386,fr2,fr378,fr320,fr5,fr6,fr8,fr13,fr14,fr342,fr308,fr89,fr95,fr48,fr322],[88060746,389561034,-359611389,1349803217,158113440,359611389,110583902,1375788570,82173828,200,59758482,55776654,94564294,11008270,1392830460,1551301166,2385210875,2]⟩,⟨[fr385,fr358,fr390,fr105,fr377,fr30,fr155,fr320,fr5,fr6,fr8,fr13,fr342,fr308,fr391,fr15,fr95,fr322],[-564709953,9669099408,3614212584,2197629888,3725765892,111553308,4729829664,221167804,6094153572,164347656,400,119516964,189128588,22016540,10107920884,1754672436,3102602332,4]⟩,⟨[fr385,fr377,fr2,fr111,fr320,fr5,fr8,fr13,fr14,fr94,fr268,fr97,fr342,fr308,fr15,fr104,fr48,fr322],[2230410677,-11694933192,7876854724,3129878864,1105839020,8358672832,2000,597584820,557766540,821738280,12302028264,11694933192,945642940,110082700,896507456,12383132796,27448222640,20]⟩,⟨[fr392,fr377,fr2,fr44,fr378,fr5,fr23,fr8,fr9,fr24,fr13,fr14,fr268,fr393,fr274,fr52,fr48,fr322],[6691232031,-35084799576,2415299696,13869535100,21215264476,6550276388,18525742108,6000,3317517060,4479898508,1792754460,1673299620,36906084792,2836928820,330248100,2465214840,61129403444,60]⟩,⟨[fr397,fr358,fr377,fr401,fr320,fr5,fr6,fr8,fr13,fr14,fr269,fr350,fr15,fr55,fr89,fr95,fr48,fr322],[-341603337,6991820016,2387126196,7876854724,221167804,4822476456,164347656,400,119516964,111553308,22016540,189128588,1754672436,2387126196,6927459552,3102602332,5489644528,4]⟩,⟨[fr397,fr377,fr2,fr320,fr5,fr6,fr8,fr13,fr14,fr402,fr268,fr269,fr350,fr15,fr89,fr95,fr48,fr322],[2230410677,-11694933192,7876854724,1105839020,8358672832,821738280,2000,597584820,557766540,11694933192,12302028264,110082700,945642940,896507456,3129878864,15513011660,27448222640,20]⟩,⟨[fr397,fr377,fr30,fr2,fr22,fr320,fr23,fr6,fr8,fr24,fr13,fr268,fr269,fr350,fr403,fr95,fr48,fr322],[4121892055,-12141146424,111553308,9373204016,495216240,221167804,7618531580,164347656,400,18807873020,119516964,22064725224,22016540,189128588,12252699732,3102602332,29883490684,4]⟩,⟨[fr397,fr358,fr390,fr105,fr377,fr410,fr320,fr5,fr6,fr8,fr13,fr14,fr269,fr350,fr15,fr95,fr48,fr322],[-341603337,6991820016,2387126196,6927459552,2387126196,7876854724,221167804,4822476456,164347656,400,119516964,111553308,22016540,189128588,1754672436,3102602332,5489644528,4]⟩,⟨[fr397,fr377,fr2,fr111,fr320,fr5,fr8,fr13,fr14,fr94,fr268,fr97,fr269,fr350,fr15,fr104,fr48,fr322],[2230410677,-11694933192,7876854724,3129878864,1105839020,8358672832,2000,597584820,557766540,821738280,12302028264,11694933192,110082700,945642940,896507456,12383132796,27448222640,20]⟩,⟨[fr422,fr358,fr377,fr423,fr189,fr8,fr9,fr13,fr424,fr339,fr425,fr38,fr426,fr427,fr89,fr95,fr48,fr322],[-1457136417,9014806128,9080324676,2840852712,3409149540,400,221167804,119516964,189128588,22016540,1987069252,111553308,281865576,1754672436,6927459552,2550800404,103956024,4]⟩,⟨[fr422,fr358,fr377,fr423,fr430,fr435,fr8,fr9,fr13,fr424,fr339,fr38,fr426,fr15,fr89,fr95,fr48,fr322],[-4371409251,23070279880,27240974028,9516092762,1982827434,2980603878,1200,663503412,358550892,567385764,66049620,334659924,845596728,7246844742,20782378656,7652401212,5279541202,12]⟩,⟨[fr422,fr358,fr377,fr430,fr441,fr8,fr9,fr13,fr424,fr339,fr38,fr426,fr15,fr89,fr95,fr48,fr442,fr322],[14186540865,53201699560,15513011660,197149676496,194514390220,4000,2211678040,1195169640,1891285880,220165400,3102602332,10766932768,214696400856,69274595520,21533865536,39383433620,1987069252,40]⟩,⟨[fr422,fr358,fr377,fr423,fr5,fr8,fr9,fr13,fr424,fr339,fr425,fr38,fr443,fr427,fr89,fr95,fr48,fr322],[-1457136417,9014806128,9080324676,2840852712,3409149540,400,221167804,119516964,189128588,22016540,1987069252,111553308,281865576,1754672436,6927459552,2550800404,103956024,4]⟩,⟨[fr422,fr358,fr377,fr30,fr8,fr9,fr24,fr13,fr424,fr339,fr425,fr38,fr427,fr444,fr445,fr95,fr249,fr322],[-9030349665,47188701048,19159215276,281865576,1600,884671216,74127962592,478067856,756514352,88066160,20854974256,164347656,7018689744,18055611420,21826914420,10766932768,25459450200,16]⟩,⟨[fr422,fr358,fr377,fr30,fr446,fr5,fr8,fr9,fr32,fr13,fr424,fr339,fr38,fr427,fr89,fr95,fr48,fr322],[1561907971,437138296,-1998998476,140932788,13394874004,12729725100,800,442335608,2550800404,239033928,378257176,44033080,82173828,3509344872,13854919104,5383466384,10427487128,8]⟩,⟨[fr422,fr358,fr377,fr423,fr30,fr447,fr448,fr8,fr9,fr13,fr424,fr339,fr38,fr427,fr89,fr95,fr48,fr322],[-2631546363,13791011144,16801796700,6616321282,187064466,3850535322,24334716,1200,663503412,358550892,567385764,66049620,123260742,5264017308,20782378656,8075199576,9049244126,12]⟩,⟨[fr422,fr358,fr377,fr430,fr441,fr8,fr9,fr13,fr424,fr339,fr425,fr38,fr426,fr15,fr89,fr95,fr48,fr322],[673503117,3333100704,557766540,10177035240,8522558136,400,221167804,119516964,189128588,22016540,1987069252,111553308,281865576,11931707676,6927459552,2550800404,2944808736,4]⟩,⟨[fr422,fr358,fr377,fr30,fr441,fr451,fr8,fr9,fr13,fr424,fr339,fr425,fr427,fr89,fr95,fr48,fr452,fr322],[12843386241,81898894128,6577148892,6577148892,146349549888,5094777336,12400,6856201924,3705025884,5862986228,682512740,83026374508,54394845516,214751246112,96180672292,80575456968,3118996344,124]⟩,⟨[fr422,fr358,fr377,fr30,fr430,fr441,fr8,fr9,fr13,fr424,fr339,fr425,fr38,fr15,fr89,fr95,fr48,fr322],[462103935,2769369552,275900964,70466394,4610190114,5422036800,400,221167804,119516964,189128588,22016540,2550800404,41086914,6364862550,6927459552,2691733192,2662943160,4]⟩,⟨[fr422,fr358,fr377,fr423,fr30,fr453,fr451,fr8,fr9,fr13,fr424,fr339,fr425,fr427,fr89,fr95,fr48,fr322],[-11363692773,99542126096,75269786292,24391591648,2095011348,247608120,3451300776,8400,4644523884,2509856244,3971700348,462347340,60964626276,36848121156,145476650592,65154648972,27831305816,84]⟩,⟨[fr422,fr358,fr377,fr430,fr441,fr453,fr8,fr9,fr13,fr424,fr339,fr425,fr38,fr15,fr89,fr95,fr48,fr322],[818508279,5256873528,410869140,13589296656,9293812932,140932788,800,442335608,239033928,378257176,44033080,5383466384,82173828,17098641528,13854919104,5383466384,5184953532,8]⟩,⟨[fr422,fr358,fr377,fr30,fr22,fr155,fr8,fr9,fr13,fr424,fr339,fr456,fr263,fr38,fr15,fr89,fr104,fr322],[-893405265,7106998992,275900964,70466394,221567766,590278920,400,221167804,119516964,189128588,22016540,3635207764,1084407360,41086914,1754672436,6115612866,2691733192,4]⟩,⟨[fr422,fr358,fr377,fr423,fr155,fr8,fr9,fr13,fr424,fr339,fr425,fr52,fr457,fr15,fr54,fr444,fr89,fr322],[-899369877,7904885664,4618192356,887266668,181943016,400,221167804,119516964,189128588,22016540,4784320876,1551301166,55776654,1754672436,1386953510,1398625812,6745516536,4]⟩]
private theorem frk17004:FQ.allOk 17 frc17004=true:=by decide +kernel
@[reducible] private noncomputable def frc17005:List FQ.C:=[⟨[fr422,fr358,fr377,fr22,fr458,fr8,fr9,fr24,fr13,fr424,fr339,fr52,fr457,fr15,fr54,fr48,fr459,fr322],[-8933934197,47566348120,22674390248,31265313156,14082059388,400,221167804,24337853604,119516964,189128588,22016540,1551301166,859233086,1754672436,1386953510,19571703916,1606912864,4]⟩,⟨[fr422,fr358,fr377,fr447,fr460,fr22,fr8,fr9,fr13,fr424,fr339,fr52,fr461,fr15,fr54,fr89,fr48,fr322],[-1024810011,5221750600,-715476136,8592330860,334659924,1286280080,1200,663503412,358550892,567385764,66049620,4653903498,7876854724,5264017308,4160860530,11619243852,715224136,12]⟩,⟨[fr422,fr358,fr390,fr105,fr377,fr22,fr6,fr8,fr9,fr13,fr424,fr339,fr457,fr15,fr95,fr48,fr249,fr322],[-2698109631,14146015240,2073356564,-22317654800,3746656184,2668349920,493042968,1200,663503412,358550892,567385764,66049620,167329962,5264017308,9307806996,16468933584,10107920884,12]⟩,⟨[fr422,fr358,fr377,fr446,fr5,fr8,fr9,fr32,fr13,fr424,fr339,fr52,fr464,fr427,fr54,fr89,fr48,fr322],[1564890277,460996744,-1987069252,13454520124,12931191168,800,442335608,871536172,239033928,378257176,44033080,3102602332,111553308,3509344872,2773907020,16085985264,15441421376,8]⟩,⟨[fr422,fr358,fr377,fr423,fr155,fr8,fr9,fr24,fr13,fr424,fr339,fr52,fr467,fr468,fr15,fr54,fr48,fr322],[-4371409251,23070279880,33202181784,12496696640,30050518956,1200,663503412,9268140300,358550892,567385764,66049620,4653903498,5961207756,334659924,5264017308,4160860530,14675151184,12]⟩,⟨[fr358,fr377,fr423,fr30,fr22,fr44,fr111,fr320,fr8,fr13,fr323,fr469,fr341,fr38,fr15,fr48,fr249,fr322],[42151744344,41882880124,15393031130,634197546,14085942116,6779321942,3887632902,1990510236,3600,1075652676,1702157292,198148860,8040647385,369782226,15792051924,31530660946,9398559752,36]⟩,⟨[fr358,fr377,fr22,fr320,fr8,fr24,fr13,fr323,fr469,fr52,fr341,fr461,fr457,fr15,fr54,fr48,fr249,fr322],[14146015240,3746656184,4741706484,663503412,1200,18170941672,358550892,567385764,66049620,4653903498,2698109631,2073356564,167329962,5264017308,4160860530,12322220456,8034564320,12]⟩,⟨[fr358,fr377,fr423,fr155,fr320,fr8,fr13,fr323,fr469,fr52,fr263,fr341,fr464,fr15,fr54,fr48,fr249,fr322],[14146015240,1193311770,955537130,4741706484,663503412,1200,358550892,567385764,66049620,4653903498,2232209337,2698109631,167329962,5264017308,4160860530,22483882744,4846817853,12]⟩,⟨[fr358,fr377,fr423,fr155,fr320,fr8,fr24,fr13,fr323,fr469,fr52,fr341,fr467,fr468,fr15,fr54,fr48,fr322],[23070279880,33202181784,12496696640,30050518956,663503412,1200,9268140300,358550892,567385764,66049620,4653903498,4371409251,5961207756,334659924,5264017308,4160860530,14675151184,12]⟩,⟨[fr358,fr377,fr423,fr30,fr22,fr44,fr111,fr320,fr8,fr13,fr325,fr323,fr470,fr38,fr15,fr48,fr249,fr322],[42151744344,41882880124,15393031130,634197546,14085942116,6779321942,3887632902,1990510236,3600,1075652676,198148860,1702157292,8040647385,369782226,15792051924,31530660946,9398559752,36]⟩,⟨[fr358,fr377,fr22,fr320,fr8,fr24,fr13,fr325,fr323,fr52,fr470,fr461,fr457,fr15,fr54,fr48,fr249,fr322],[14146015240,3746656184,4741706484,663503412,1200,18170941672,358550892,66049620,567385764,4653903498,2698109631,2073356564,167329962,5264017308,4160860530,12322220456,8034564320,12]⟩,⟨[fr358,fr377,fr423,fr155,fr320,fr8,fr13,fr325,fr323,fr52,fr263,fr470,fr464,fr15,fr54,fr48,fr249,fr322],[14146015240,1193311770,955537130,4741706484,663503412,1200,358550892,66049620,567385764,4653903498,2232209337,2698109631,167329962,5264017308,4160860530,22483882744,4846817853,12]⟩,⟨[fr358,fr377,fr423,fr155,fr320,fr8,fr24,fr13,fr325,fr323,fr52,fr470,fr467,fr468,fr15,fr54,fr48,fr322],[23070279880,33202181784,12496696640,30050518956,663503412,1200,9268140300,358550892,66049620,567385764,4653903498,4371409251,5961207756,334659924,5264017308,4160860530,14675151184,12]⟩,⟨[fr471,fr377,fr131,fr2,fr44,fr378,fr320,fr5,fr23,fr8,fr24,fr14,fr393,fr274,fr52,fr472,fr48,fr322],[-38698839252,-35084799576,-1792754460,2415299696,13869535100,21215264476,3317517060,6550276388,18525742108,6000,4479898508,1673299620,2836928820,330248100,2465214840,6691232031,61129403444,60]⟩,⟨[fr473,fr471,fr377,fr131,fr2,fr44,fr378,fr5,fr23,fr8,fr9,fr24,fr14,fr393,fr274,fr52,fr48,fr322],[6691232031,-38698839252,-35084799576,-1792754460,2415299696,13869535100,21215264476,6550276388,18525742108,6000,3317517060,4479898508,1673299620,2836928820,330248100,2465214840,61129403444,60]⟩,⟨[fr471,fr377,fr131,fr423,fr30,fr22,fr44,fr320,fr8,fr393,fr274,fr474,fr38,fr15,fr89,fr48,fr249,fr322],[13692030556,14824878464,-358550892,5562969588,211399182,5127273250,2691733192,663503412,1200,567385764,66049620,2680215795,123260742,5264017308,3887632902,10078261104,2268934828,12]⟩,⟨[fr471,fr377,fr131,fr22,fr320,fr458,fr8,fr24,fr393,fr274,fr474,fr52,fr461,fr457,fr15,fr54,fr475,fr322],[142340493468,68023170744,-358550892,132939347300,663503412,22674474248,1200,131728672560,567385764,66049620,26801802591,4653903498,19571703916,2577699258,5264017308,4160860530,4820738592,12]⟩,⟨[fr471,fr377,fr131,fr476,fr44,fr320,fr6,fr8,fr12,fr393,fr274,fr474,fr461,fr457,fr15,fr48,fr249,fr322],[404672589476,-29498303192,-26413249044,22912648156,475549622628,48878084684,36320831976,88400,740973752512,41797417948,4865655340,84197502037,437348154876,870316456,387782608356,338515130936,154517695872,884]⟩,⟨[fr471,fr377,fr131,fr423,fr320,fr8,fr32,fr254,fr393,fr274,fr474,fr52,fr464,fr15,fr54,fr89,fr48,fr322],[13787464348,17201176308,-358550892,6727260062,663503412,1200,1307304258,3024505371,567385764,66049620,2698109631,4653903498,167329962,5264017308,4160860530,27153483267,25508388115,12]⟩,⟨[fr471,fr377,fr131,fr423,fr155,fr320,fr8,fr24,fr393,fr274,fr474,fr52,fr467,fr468,fr15,fr54,fr48,fr322],[22711728988,33202181784,-358550892,12496696640,30050518956,663503412,1200,9268140300,567385764,66049620,4371409251,4653903498,5961207756,334659924,5264017308,4160860530,14675151184,12]⟩,⟨[fr329,fr377,fr2,fr44,fr378,fr320,fr5,fr23,fr8,fr24,fr14,fr393,fr274,fr134,fr52,fr477,fr48,fr322],[-38101254432,-35084799576,2415299696,13869535100,21215264476,3317517060,6550276388,18525742108,6000,4479898508,1673299620,2836928820,330248100,597584820,2465214840,6691232031,61129403444,60]⟩,⟨[fr478,fr329,fr377,fr423,fr2,fr44,fr378,fr5,fr23,fr8,fr9,fr14,fr393,fr274,fr134,fr52,fr48,fr322],[7357493661,-42137586512,-38069850834,1119974627,2226374859,16643442120,24786332595,9204301218,20214936201,7200,3981020472,2007959544,3404314584,396297720,717101784,2958257808,72907294282,72]⟩,⟨[fr329,fr377,fr423,fr30,fr22,fr44,fr320,fr6,fr8,fr32,fr393,fr274,fr479,fr134,fr15,fr48,fr249,fr322],[59866957696,65019350288,28766856372,2342619468,70871500492,21718216324,4644523884,3451300776,8400,1905621972,3971700348,462347340,11858909013,836618748,36848121156,84173059248,13221733444,84]⟩,⟨[fr377,fr423,fr2,fr44,fr378,fr320,fr5,fr8,fr14,fr393,fr274,fr52,fr330,fr331,fr15,fr48,fr249,fr322],[-2879958730,2008323467,742124953,5547814040,3357115091,1327006824,9806412473,2400,669319848,1134771528,132099240,986085936,487805584,717101784,3071679481,27572428610,4904995774,24]⟩]
private theorem frk17005:FQ.allOk 17 frc17005=true:=by decide +kernel
@[reducible] private noncomputable def frc17006:List FQ.C:=[⟨[fr483,fr484,fr22,fr3,fr485,fr7,fr24,fr34,fr13,fr14,fr486,fr487,fr488,fr52,fr42,fr15,fr54,fr480],[-1771721276,751309407,31143917629,8732123870,99195466,298288160,45172647883,6761816663,547170252,55354550,77216016,11884996,49714660,751309407,751309407,996574956,614543549,2]⟩,⟨[fr483,fr1,fr40,fr485,fr5,fr6,fr7,fr12,fr13,fr486,fr487,fr488,fr45,fr15,fr46,fr47,fr48,fr480],[-1552721743,1423609971,2306056287,148793199,230172645,205148787,447432240,593291721,820755378,115824024,17827494,74571990,27677275,1494862434,3074022075,3489181200,214372288,3]⟩,⟨[fr483,fr22,fr3,fr485,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr53,fr15,fr54,fr55,fr480],[-545875212,553604178,2879666300,99195466,298288160,2323873792,949073314,296436061,547170252,77216016,11884996,49714660,751309407,27677275,996574956,614543549,276772750,2]⟩,⟨[fr483,fr40,fr3,fr485,fr56,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr480],[-545875212,830376928,2879666300,99195466,27677275,298288160,2600646542,395527814,2372290364,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,2]⟩,⟨[fr483,fr1,fr22,fr3,fr485,fr57,fr6,fr7,fr24,fr12,fr13,fr486,fr487,fr488,fr15,fr46,fr43,fr480],[-545875212,949073314,830376928,942225050,99195466,27677275,136765858,298288160,1177456170,395527814,547170252,77216016,11884996,49714660,996574956,276772750,830350250,2]⟩,⟨[fr483,fr22,fr51,fr3,fr485,fr59,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr480],[-545875212,830376928,415159125,2049348050,99195466,27677275,298288160,1493555542,533914189,711595186,547170252,77216016,11884996,49714660,751309407,996574956,614543549,2]⟩,⟨[fr483,fr1,fr22,fr3,fr485,fr60,fr7,fr24,fr33,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr480],[-3275251272,158792884,4982261568,10635451800,595172796,27677275,1789728960,5957646020,5535647000,3283021512,463296096,71309976,298287960,4349063558,5979449736,3528468410,1107091000,12]⟩,⟨[fr483,fr22,fr3,fr485,fr61,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr480],[-6550502544,9964523136,23485085600,1190345592,27677275,3579457920,15708484504,11388879768,1896596232,6566043024,926592192,142619952,596575920,9015712884,11958899472,7374522588,1107091000,24]⟩,⟨[fr483,fr1,fr3,fr485,fr5,fr6,fr7,fr33,fr12,fr13,fr486,fr487,fr488,fr63,fr15,fr55,fr65,fr480],[-545875212,1052274443,665484300,99195466,553486822,136765858,298288160,2110980871,601930072,547170252,77216016,11884996,49714660,27677275,996574956,830318250,865471496,2]⟩,⟨[fr483,fr22,fr3,fr485,fr56,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr480],[-545875212,830376928,2879666300,99195466,27677275,298288160,2600646542,395527814,1541913436,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,2]⟩,⟨[fr483,fr22,fr3,fr485,fr57,fr7,fr24,fr33,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr65,fr480],[-545875212,830376928,1772575300,99195466,27677275,298288160,940010042,949073314,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,118723064,2]⟩,⟨[fr483,fr22,fr3,fr485,fr59,fr7,fr24,fr33,fr13,fr486,fr487,fr488,fr52,fr63,fr15,fr54,fr65,fr480],[-1091750424,1107208356,3545150600,198390932,27677275,596576320,1326474584,2451692128,1094340504,154432032,23769992,99429320,1502618814,27677275,1993149912,1229087098,375832503,4]⟩,⟨[fr483,fr22,fr3,fr485,fr60,fr7,fr24,fr33,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr65,fr480],[-3275251272,4982261568,10635451800,595172796,27677275,1789728960,5640060252,5694439884,3283021512,463296096,71309976,298287960,4507856442,5979449736,3687261294,1107091000,158792884,12]⟩,⟨[fr483,fr1,fr3,fr485,fr5,fr6,fr7,fr24,fr12,fr13,fr486,fr487,fr488,fr63,fr15,fr69,fr48,fr480],[-545875212,1502618814,665484300,99195466,553486822,136765858,298288160,900688742,1502618814,547170252,77216016,11884996,49714660,27677275,996574956,830318250,415127125,2]⟩,⟨[fr483,fr40,fr51,fr3,fr485,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr70,fr15,fr54,fr480],[-545875212,830376928,415159125,2049348050,99195466,298288160,1493555542,533914189,296494739,547170252,77216016,11884996,49714660,751309407,27677275,996574956,614543549,2]⟩,⟨[fr483,fr3,fr485,fr62,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr71,fr15,fr54,fr55,fr480],[-21835008480,81970401320,3967818640,830288911,11931526400,9914324980,82251266800,16004192755,21886810080,3088640640,475399840,1988586400,30052376280,276802089,39862998240,24581741960,30447056230,80]⟩,⟨[fr483,fr40,fr22,fr3,fr485,fr57,fr7,fr24,fr33,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr480],[-545875212,118723064,711653864,1772575300,99195466,27677275,298288160,940010042,949073314,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,2]⟩,⟨[fr483,fr22,fr3,fr485,fr59,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr71,fr15,fr54,fr480],[-6004627332,8303827958,21712510300,1091150126,221418200,3281169760,13938156212,10439806454,3260796671,6018872772,849376176,130734956,546861260,8264403477,83031825,10962324516,6759979039,22]⟩,⟨[fr483,fr22,fr3,fr485,fr60,fr7,fr24,fr33,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr58,fr480],[-3275251272,4982261568,10635451800,595172796,27677275,1789728960,5640060252,5535647000,3283021512,463296096,71309976,298287960,4507856442,5979449736,3687261294,1107091000,158792884,12]⟩,⟨[fr483,fr3,fr485,fr64,fr7,fr33,fr13,fr486,fr487,fr488,fr52,fr71,fr15,fr54,fr55,fr89,fr58,fr480],[-21835008480,48758844880,3967818640,830288911,11931526400,65043903115,21886810080,3088640640,475399840,1988586400,30052376280,276802089,39862998240,24581741960,30447056230,39903009680,33813141905,80]⟩,⟨[fr483,fr40,fr22,fr3,fr485,fr60,fr7,fr24,fr33,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr480],[-3275251272,158792884,4823468684,10635451800,595172796,27677275,1789728960,5640060252,5694439884,3283021512,463296096,71309976,298287960,4507856442,5979449736,3687261294,1107091000,12]⟩,⟨[fr483,fr22,fr3,fr485,fr66,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr71,fr15,fr54,fr480],[-6004627332,8303827958,21712510300,1091150126,221418200,3281169760,13938156212,10439806454,3260796671,6018872772,849376176,130734956,546861260,8264403477,83031825,10962324516,6759979039,22]⟩,⟨[fr483,fr3,fr485,fr67,fr7,fr33,fr13,fr486,fr487,fr488,fr52,fr71,fr15,fr54,fr55,fr89,fr58,fr480],[-136468803000,288137002280,24798866500,830288911,74572040000,397183644220,136792563000,19304004000,2971249000,12428665000,187827351750,1937585284,249143739000,153635887250,188218379160,282605366940,216521442600,500]⟩,⟨[fr483,fr3,fr485,fr68,fr7,fr33,fr13,fr486,fr487,fr488,fr52,fr71,fr15,fr54,fr55,fr89,fr58,fr480],[-283855110240,633864983440,51581642320,830288911,155109843200,841419295940,284528531040,40152328320,6180197920,25851623200,390680891640,4428716068,518218977120,319562645480,387508841880,518739125840,427116511100,1040]⟩]
private theorem frk17006:FQ.allOk 17 frc17006=true:=by decide +kernel
@[reducible] private noncomputable def frc17007:List FQ.C:=[⟨[fr483,fr390,fr105,fr106,fr485,fr5,fr6,fr7,fr107,fr13,fr489,fr486,fr487,fr488,fr71,fr15,fr95,fr480],[-545875212,2214182000,3435517486,2583230239,99195466,1218971122,136765858,298288160,441606700,547170252,4935830614,77216016,11884996,49714660,27677275,996574956,1502618814,2]⟩,⟨[fr483,fr1,fr485,fr62,fr5,fr6,fr7,fr33,fr12,fr34,fr13,fr486,fr487,fr488,fr15,fr46,fr490,fr480],[-545875212,1994531493,99195466,27677275,2049289372,136765858,298288160,1280662621,2486444172,656778629,547170252,77216016,11884996,49714660,996574956,276772750,2879666300,2]⟩,⟨[fr483,fr1,fr4,fr485,fr64,fr6,fr7,fr33,fr12,fr34,fr13,fr486,fr487,fr488,fr15,fr46,fr490,fr480],[-545875212,1717758743,942198372,99195466,27677275,136765858,298288160,61691499,2875097044,768658751,547170252,77216016,11884996,49714660,996574956,276772750,1772575300,2]⟩,⟨[fr483,fr1,fr485,fr66,fr5,fr6,fr7,fr32,fr33,fr12,fr34,fr13,fr486,fr487,fr488,fr15,fr490,fr480],[-545875212,1717758743,99195466,27677275,1218971122,136765858,298288160,830318250,450344371,1932898672,380005879,547170252,77216016,11884996,49714660,996574956,2879666300,2]⟩,⟨[fr483,fr1,fr4,fr485,fr67,fr6,fr7,fr33,fr12,fr34,fr13,fr486,fr487,fr488,fr15,fr46,fr490,fr480],[-3275251272,10306552458,5653190232,595172796,27677275,820595148,1789728960,370148994,17250582264,5165498006,3283021512,463296096,71309976,298287960,5979449736,1107091000,10635451800,12]⟩,⟨[fr483,fr1,fr4,fr485,fr68,fr6,fr7,fr33,fr12,fr34,fr13,fr486,fr487,fr488,fr15,fr46,fr490,fr480],[-6550502544,20613104916,13520562464,1190345592,27677275,1641190296,3579457920,740297988,36715346528,12545178012,6566043024,926592192,142619952,596575920,11958899472,1107091000,23485085600,24]⟩,⟨[fr483,fr3,fr485,fr62,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr72,fr15,fr54,fr55,fr480],[-5458752120,19569926700,991954660,184505387,2982881600,1094570800,22408163960,2040366725,5471702520,772160160,118849960,497146600,7513094070,92267363,9965749560,6145435490,8303769280,20]⟩,⟨[fr483,fr22,fr3,fr485,fr57,fr7,fr24,fr33,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr58,fr480],[-545875212,830376928,1772575300,99195466,27677275,298288160,940010042,830350250,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,118723064,2]⟩,⟨[fr483,fr22,fr3,fr485,fr59,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr72,fr15,fr54,fr480],[-1091750424,1660753856,4098696100,198390932,38748185,596576320,2987111084,1898146628,675903947,1094340504,154432032,23769992,99429320,1502618814,16606365,1993149912,1229087098,4]⟩,⟨[fr483,fr40,fr3,fr485,fr60,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr480],[-3275251272,4982261568,10635451800,595172796,27677275,1789728960,5640060252,5694439884,4823468684,3283021512,463296096,71309976,298287960,4507856442,5979449736,3687261294,1107091000,12]⟩,⟨[fr483,fr40,fr3,fr485,fr61,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr480],[-6550502544,9964523136,23485085600,1190345592,27677275,3579457920,15708484504,11388879768,11861119368,6566043024,926592192,142619952,596575920,9015712884,11958899472,7374522588,1107091000,24]⟩,⟨[fr483,fr1,fr3,fr485,fr64,fr7,fr33,fr13,fr486,fr487,fr488,fr52,fr72,fr15,fr54,fr55,fr58,fr480],[-5458752120,4987876210,12189711220,991954660,184505387,2982881600,17068315205,5471702520,772160160,118849960,497146600,2525217860,92267363,9965749560,1157559280,8303769280,4042080285,20]⟩,⟨[fr483,fr40,fr3,fr485,fr57,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr15,fr54,fr46,fr480],[-545875212,830376928,1772575300,99195466,27677275,298288160,940010042,949073314,711653864,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,2]⟩,⟨[fr483,fr40,fr3,fr485,fr59,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr72,fr15,fr54,fr480],[-1091750424,1660753856,4098696100,198390932,38748185,596576320,2987111084,1898146628,2336657803,1094340504,154432032,23769992,99429320,1502618814,16606365,1993149912,1229087098,4]⟩,⟨[fr483,fr40,fr3,fr485,fr66,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr52,fr72,fr15,fr54,fr480],[-1091750424,1660753856,4098696100,198390932,38748185,596576320,2987111084,1898146628,2336657803,1094340504,154432032,23769992,99429320,1502618814,16606365,1993149912,1229087098,4]⟩,⟨[fr483,fr1,fr3,fr485,fr67,fr7,fr33,fr13,fr486,fr487,fr488,fr52,fr72,fr15,fr54,fr55,fr58,fr480],[-103716290280,105839971210,220534189960,18847138540,553516161,56674750400,319685354220,103962347880,14671043040,2258149240,9445785400,36908816120,1937585284,189349241640,10923303100,157771616320,70341836870,380]⟩,⟨[fr483,fr1,fr3,fr485,fr68,fr7,fr33,fr13,fr486,fr487,fr488,fr52,fr72,fr15,fr54,fr55,fr58,fr480],[-218350084800,199515048400,487588448800,39678186400,553516161,119315264000,686422715940,218868100800,30886406400,4753998400,19885864000,101008714400,4428716068,398629982400,46302371200,332150771200,157993103660,800]⟩,⟨[fr483,fr30,fr1,fr22,fr44,fr3,fr485,fr7,fr24,fr33,fr34,fr13,fr486,fr487,fr488,fr38,fr15,fr480],[-1306686556,42326171,584342945,315846757,384240816,7048949392,198390932,596576320,9095637275,883931419,2574299925,1094340504,154432032,23769992,99429320,68382929,1993149912,4]⟩,⟨[fr483,fr30,fr1,fr40,fr3,fr485,fr32,fr24,fr33,fr34,fr13,fr481,fr486,fr487,fr482,fr491,fr15,fr480],[-4831270460,459105813,9426010458,20495237230,24240603096,1190345592,459105813,46602254506,2666016318,21961557229,6566043024,3579457920,926592192,142619952,596575920,68382929,11958899472,24]⟩,⟨[fr492,fr30,fr1,fr22,fr44,fr3,fr485,fr7,fr24,fr33,fr34,fr13,fr486,fr482,fr493,fr38,fr15,fr480],[-1306686556,42326171,584342945,315846757,384240816,7048949392,198390932,596576320,9095637275,883931419,2574299925,1094340504,154432032,99429320,23769992,68382929,1993149912,4]⟩,⟨[fr30,fr1,fr40,fr44,fr3,fr485,fr7,fr24,fr13,fr495,fr486,fr482,fr496,fr38,fr15,fr58,fr43,fr480],[42326171,584342945,315846757,384240816,3274871291,198390932,596576320,1547481073,1094340504,23769992,154432032,99429320,1306686556,68382929,1993149912,883931419,3774078101,4]⟩,⟨[fr1,fr40,fr44,fr3,fr485,fr6,fr7,fr24,fr33,fr34,fr13,fr495,fr486,fr482,fr496,fr45,fr15,fr480],[504225423,2491042767,415159125,3489181200,148793199,205148787,447432240,5739738909,89066298,2540410844,820755378,17827494,115824024,74571990,680426443,27677275,1494862434,3]⟩,⟨[fr2,fr93,fr51,fr485,fr500,fr5,fr7,fr13,fr14,fr488,fr52,fr86,fr504,fr15,fr54,fr89,fr48,fr480],[1219029800,11453772484,5726886242,297586398,231648048,4706190416,894864480,1641510756,166063650,149143980,2253928221,35654988,2558685671,1770695068,1843630647,5430433258,8164849842,6]⟩,⟨[fr2,fr93,fr51,fr485,fr500,fr5,fr7,fr13,fr488,fr52,fr86,fr504,fr63,fr15,fr54,fr89,fr48,fr480],[997201700,9665515156,4002439328,198390932,154432032,443538844,596576320,1094340504,99429320,1502618814,23769992,1751919239,55354550,995948212,1229087098,2882228172,5166460478,4]⟩]
private theorem frk17007:FQ.allOk 17 frc17007=true:=by decide +kernel
@[reducible] private noncomputable def frc17008:List FQ.C:=[⟨[fr2,fr93,fr51,fr485,fr500,fr5,fr7,fr13,fr488,fr52,fr86,fr504,fr71,fr15,fr54,fr89,fr48,fr480],[1772575300,15882136484,4619795242,297586398,231648048,111762766,894864480,1641510756,149143980,2253928221,35654988,3112231171,83031825,1217149568,1843630647,3216251258,7749690717,6]⟩,⟨[fr40,fr2,fr93,fr51,fr485,fr500,fr7,fr13,fr488,fr52,fr86,fr504,fr72,fr15,fr54,fr89,fr48,fr480],[883565468,4098696100,31210727468,9793135984,595172796,463296096,1789728960,3283021512,298287960,4507856442,71309976,6362848717,166063650,1880753636,3687261294,3334755048,14615815966,12]⟩,⟨[fr485,fr500,fr5,fr7,fr13,fr96,fr97,fr488,fr501,fr86,fr504,fr38,fr15,fr98,fr89,fr99,fr48,fr480],[49597733,38608008,249066136,149144080,273585126,1795614743,138386375,24857330,197763907,5942498,138386375,27677275,498287478,42326171,1717758743,2270151400,1024658025,1]⟩,⟨[fr511,fr512,fr22,fr155,fr111,fr500,fr5,fr8,fr14,fr481,fr513,fr52,fr119,fr514,fr15,fr99,fr515],[5942498,24857330,1664113984,48616110,5028649,49597733,1542614123,149144080,27677275,1035652550,38608008,68382929,751309407,273585126,498287478,609514900,1]⟩,⟨[fr511,fr2,fr22,fr155,fr111,fr500,fr122,fr5,fr8,fr14,fr481,fr513,fr516,fr52,fr119,fr514,fr15,fr515],[17827494,609514900,725737652,145848330,1843630647,148793199,152378725,361238069,447432240,83031825,4325987450,115824024,74571990,205148787,2863443121,820755378,885347534,3]⟩,⟨[fr483,fr2,fr22,fr155,fr111,fr500,fr6,fr8,fr10,fr14,fr481,fr517,fr516,fr52,fr119,fr514,fr15,fr515],[-197792486,1219029800,728999166,291696660,4409737432,297586398,361238069,894864480,231648048,166063650,8651974900,35654988,149143980,49059505,5726886242,1641510756,1770695068,6]⟩,⟨[fr483,fr131,fr2,fr22,fr155,fr111,fr500,fr5,fr8,fr14,fr517,fr513,fr516,fr520,fr52,fr119,fr15,fr515],[-98896243,-820755378,609514900,725737652,145848330,1843630647,148793199,361238069,447432240,83031825,17827494,115824024,74571990,4325987450,205148787,2863443121,885347534,3]⟩,⟨[fr483,fr521,fr2,fr22,fr155,fr111,fr500,fr5,fr8,fr14,fr517,fr513,fr516,fr134,fr52,fr119,fr15,fr515],[-98896243,-4052402324,609514900,725737652,145848330,1843630647,148793199,361238069,447432240,83031825,17827494,115824024,74571990,273585126,205148787,2863443121,885347534,3]⟩,⟨[fr483,fr2,fr22,fr155,fr111,fr500,fr5,fr8,fr14,fr517,fr513,fr516,fr52,fr522,fr523,fr119,fr15,fr515],[-98896243,609514900,725737652,145848330,1843630647,148793199,361238069,447432240,83031825,17827494,115824024,74571990,205148787,3505232072,820755378,2863443121,885347534,3]⟩,⟨[fr2,fr22,fr155,fr111,fr5,fr8,fr9,fr14,fr481,fr513,fr516,fr526,fr52,fr119,fr527,fr514,fr15,fr515],[609514900,725737652,145848330,1843630647,361238069,447432240,148793199,83031825,4325987450,115824024,74571990,152378725,205148787,2863443121,17827494,820755378,885347534,3]⟩,⟨[fr551,fr149,fr2,fr155,fr23,fr8,fr24,fr13,fr14,fr547,fr559,fr542,fr52,fr548,fr549,fr560,fr104,fr515],[1481102780,-2346301379,2488921331,4088772365,1492346375,298288160,10608940203,547170252,55354550,77216016,3991540145,99195466,136765858,49714660,11884996,6247734193,1229087098,2]⟩,⟨[fr551,fr149,fr561,fr5,fr8,fr34,fr13,fr14,fr547,fr559,fr542,fr52,fr548,fr549,fr15,fr54,fr89,fr515],[1481102780,142619952,1219029800,2381416672,298288160,1599851034,547170252,55354550,77216016,1502618814,99195466,751309407,49714660,11884996,996574956,614543549,3435517486,2]⟩,⟨[fr551,fr149,fr561,fr5,fr8,fr34,fr13,fr14,fr547,fr559,fr542,fr548,fr507,fr549,fr15,fr89,fr104,fr515],[740551390,71309976,609514900,1190708336,149144080,799925517,273585126,27677275,38608008,751309407,49597733,24857330,68382929,5942498,498287478,1717758743,614543549,1]⟩,⟨[fr551,fr105,fr149,fr2,fr155,fr5,fr6,fr8,fr13,fr14,fr547,fr559,fr542,fr548,fr549,fr15,fr95,fr515],[2221654170,-294074822,-395584972,609514900,3009291451,5362386659,205148787,447432240,820755378,83031825,115824024,2863443121,148793199,74571990,17827494,885347534,2253928221,3]⟩,⟨[fr551,fr149,fr2,fr5,fr6,fr8,fr12,fr34,fr13,fr14,fr565,fr206,fr566,fr569,fr570,fr549,fr15,fr515],[4443308340,-791169944,1219029800,1694520803,410297574,894864480,1515482784,291696660,1641510756,166063650,149143980,2715216629,3011669613,231648048,297586398,35654988,1770695068,6]⟩]
private theorem frk17008:FQ.allOk 17 frc17008=true:=by decide +kernel
@[reducible] private noncomputable def frc18000:List FQ.C:=[⟨[fr83,fr2,fr31,fr84,fr5,fr7,fr13,fr14,fr37,fr85,fr52,fr86,fr87,fr15,fr54,fr88,fr89,fr47,fr16],[-575398497,460344400,223549560,201518556,3919783036,13406589820,1011436700,111808020,93219288,5503673668,1601039838,17681708,920624796,1222375172,1434584594,920624796,5103106244,920624796,4]⟩,⟨[fr115,fr116,fr124,fr2,fr125,fr84,fr5,fr6,fr8,fr126,fr24,fr14,fr17,fr117,fr127,fr120,fr15,fr48,fr121],[22102135,116524110,2976974256,1951348917,1334199865,279436950,2147891961,208069055,16758237275,1642774391,458990728,139760025,3398051117,251898195,256406336,1264295875,152050548,6879567085,5]⟩,⟨[fr115,fr124,fr2,fr125,fr84,fr5,fr6,fr8,fr126,fr24,fr14,fr17,fr117,fr123,fr127,fr120,fr15,fr48,fr121],[22102135,2976974256,1951348917,1334199865,279436950,2147891961,208069055,16758237275,1642774391,458990728,139760025,3398051117,251898195,116524110,256406336,1264295875,152050548,6879567085,5]⟩,⟨[fr29,fr124,fr2,fr125,fr84,fr5,fr6,fr8,fr10,fr126,fr24,fr14,fr17,fr128,fr123,fr120,fr15,fr48,fr121],[322712741,2976974256,1951348917,1334199865,279436950,2147891961,208069055,16758237275,251898195,1642774391,458990728,139760025,3398051117,22102135,116524110,1264295875,152050548,6879567085,5]⟩,⟨[fr29,fr131,fr124,fr2,fr125,fr84,fr5,fr6,fr8,fr126,fr24,fr14,fr128,fr117,fr123,fr132,fr15,fr48,fr121],[322712741,-1264295875,2976974256,1951348917,1334199865,279436950,2147891961,208069055,16758237275,1642774391,458990728,139760025,22102135,251898195,116524110,3398051117,152050548,6879567085,5]⟩,⟨[fr29,fr133,fr124,fr2,fr125,fr84,fr5,fr6,fr8,fr126,fr24,fr14,fr128,fr117,fr123,fr134,fr15,fr48,fr121],[968138223,-8929857476,8930922768,5854046751,4002599595,838310850,6443675883,624207165,50274711825,4928323173,1376972184,419280075,66306405,755694585,349572330,1264295875,456151644,20638701255,15]⟩,⟨[fr29,fr124,fr2,fr125,fr84,fr5,fr6,fr8,fr126,fr24,fr14,fr128,fr117,fr123,fr135,fr136,fr15,fr48,fr121],[322712741,2976974256,1951348917,1334199865,279436950,2147891961,208069055,16758237275,1642774391,458990728,139760025,22102135,251898195,116524110,2133755242,1264295875,152050548,6879567085,5]⟩,⟨[fr145,fr139,fr22,fr125,fr111,fr84,fr23,fr6,fr8,fr117,fr123,fr78,fr141,fr120,fr15,fr142,fr48,fr146,fr121],[55904010,355064840,1983010104,55904010,1433327808,111774780,2670221712,83227622,6703294910,100759278,46609644,399515269,8840854,505718350,3511581498,1022358958,2340857984,1821677118,2]⟩,⟨[fr145,fr139,fr22,fr125,fr111,fr84,fr23,fr6,fr8,fr117,fr37,fr123,fr147,fr120,fr15,fr142,fr48,fr146,fr121],[55904010,355064840,1983010104,55904010,1433327808,111774780,2670221712,83227622,6703294910,100759278,8840854,46609644,372992707,505718350,3511581498,1022358958,2340857984,1821677118,2]⟩,⟨[fr145,fr139,fr22,fr125,fr111,fr84,fr23,fr6,fr8,fr128,fr117,fr123,fr148,fr120,fr15,fr142,fr48,fr146,fr121],[55904010,355064840,1983010104,55904010,1433327808,111774780,2670221712,83227622,6703294910,8840854,100759278,46609644,372992707,505718350,3511581498,1022358958,2340857984,1821677118,2]⟩,⟨[fr149,fr2,fr155,fr111,fr150,fr5,fr6,fr8,fr9,fr13,fr14,fr17,fr151,fr152,fr156,fr15,fr157,fr48,fr121],[-138759708,191804833,168381710,800519919,50379639,2565251,41613811,3351647455,55887390,252859175,27952005,1220610850,23304822,4420427,496162376,228875060,496162376,1544295127,1]⟩,⟨[fr149,fr2,fr155,fr111,fr5,fr6,fr8,fr10,fr13,fr14,fr17,fr161,fr162,fr163,fr156,fr15,fr165,fr48,fr121],[-138759708,191804833,168381710,800519919,2565251,41613811,3351647455,50379639,252859175,27952005,1220610850,23304822,55887390,4420427,496162376,228875060,496162376,1544295127,1]⟩,⟨[fr171,fr149,fr2,fr22,fr8,fr13,fr14,fr167,fr162,fr52,fr168,fr169,fr156,fr172,fr15,fr54,fr173,fr48,fr121],[1528077308,-277519416,383609666,1937803258,6703294910,505718350,55904010,100759278,111774780,800519919,46609644,8840854,1795409922,1606170340,457750120,717292297,1795409922,4357997174,2]⟩,⟨[fr171,fr149,fr179,fr2,fr22,fr8,fr24,fr13,fr14,fr94,fr167,fr162,fr168,fr169,fr156,fr173,fr104,fr48,fr121],[764038654,318990412,686625180,420679893,165816459,3351647455,112415070,252859175,27952005,41613811,50379639,55887390,23304822,4420427,267287316,267287316,800519919,1375913417,1]⟩,⟨[fr171,fr149,fr179,fr180,fr2,fr155,fr8,fr24,fr13,fr14,fr167,fr162,fr168,fr169,fr156,fr173,fr104,fr48,fr121],[764038654,318990412,686625180,41613811,420679893,165816459,3351647455,112415070,252859175,27952005,50379639,55887390,23304822,4420427,267287316,267287316,800519919,1541729876,1]⟩,⟨[fr171,fr149,fr2,fr22,fr8,fr13,fr14,fr183,fr52,fr186,fr187,fr169,fr156,fr15,fr173,fr89,fr104,fr48,fr121],[764038654,-138759708,191804833,165816459,3351647455,252859175,27952005,23304822,41613811,50379639,55887390,4420427,496162376,228875060,496162376,803085170,717292297,1375913417,1]⟩,⟨[fr171,fr149,fr22,fr4,fr8,fr13,fr14,fr96,fr190,fr183,fr186,fr187,fr169,fr174,fr15,fr89,fr99,fr48,fr121],[3056154616,1044456720,330355348,2369803456,13406589820,1011436700,70194209,4382348546,208069055,93219288,201518556,223549560,17681708,41613811,1682719572,6614128496,4798486656,2925781157,4]⟩,⟨[fr171,fr105,fr149,fr2,fr22,fr6,fr8,fr13,fr14,fr183,fr186,fr187,fr169,fr156,fr15,fr173,fr95,fr48,fr121],[764038654,803085170,-138759708,191804833,165816459,41613811,3351647455,252859175,27952005,23304822,50379639,55887390,4420427,496162376,228875060,496162376,800519919,1375913417,1]⟩,⟨[fr74,fr219,fr2,fr125,fr220,fr221,fr23,fr8,fr9,fr24,fr13,fr14,fr17,fr117,fr123,fr222,fr52,fr48,fr121],[1666466761,-12814365124,1024492904,5021046079,1555366244,7793319045,7776853241,70384596555,1173635190,3833753694,5310042675,586992105,9583918514,1057972419,489401262,92828967,873890031,21100862712,21]⟩,⟨[fr223,fr219,fr2,fr125,fr221,fr84,fr5,fr23,fr8,fr24,fr13,fr14,fr17,fr117,fr18,fr161,fr52,fr48,fr121],[968138223,-8930922768,509585468,3586461485,5344461283,838310850,1555366244,4888309639,50274711825,960834074,3792887625,419280075,6401265726,755694585,66306405,349572330,624207165,15294239972,15]⟩,⟨[fr224,fr219,fr2,fr125,fr221,fr150,fr5,fr23,fr8,fr9,fr24,fr13,fr14,fr17,fr225,fr52,fr168,fr48,fr121],[968138223,-8930922768,509585468,3586461485,5344461283,755694585,1555366244,4888309639,50274711825,838310850,960834074,3792887625,419280075,6401265726,66306405,624207165,349572330,15294239972,15]⟩,⟨[fr233,fr171,fr243,fr105,fr219,fr145,fr155,fr84,fr5,fr6,fr8,fr10,fr13,fr151,fr235,fr244,fr15,fr95,fr121],[-372992707,5171431544,1765773108,1147386712,1821677118,55904010,2324855210,111774780,3012066818,83227622,6703294910,100759278,505718350,46609644,8840854,5020778034,841359786,1601039838,2]⟩,⟨[fr233,fr219,fr2,fr111,fr84,fr5,fr8,fr10,fr13,fr14,fr94,fr190,fr17,fr151,fr235,fr15,fr104,fr48,fr121],[322712741,-2976974256,1951348917,875209137,279436950,2147891961,16758237275,251898195,1264295875,139760025,208069055,2976974256,2133755242,116524110,22102135,152050548,3127390458,6879567085,5]⟩,⟨[fr245,fr171,fr219,fr246,fr145,fr125,fr8,fr9,fr126,fr13,fr117,fr37,fr123,fr174,fr247,fr15,fr89,fr48,fr121],[-29132134845,148934504116,158557923234,56944089341,357078981,17434148116,261428501490,4359216420,4313162699,19723015650,3929611842,344793306,1817776116,1823177409,4046832378,32813031654,117983286842,40904191159,78]⟩]
private theorem frk18000:FQ.allOk 18 frc18000=true:=by decide +kernel
@[reducible] private noncomputable def frc18001:List FQ.C:=[⟨[fr245,fr171,fr219,fr246,fr145,fr22,fr125,fr8,fr9,fr24,fr13,fr117,fr37,fr123,fr248,fr15,fr48,fr249,fr121],[-1118978121,5472738564,3866505088,1711125884,167712030,4670269094,1434584594,20109884730,335324340,2082232986,1517155050,302277834,26522562,139828932,249682866,2524079358,6376642588,1598526266,6]⟩,⟨[fr245,fr171,fr219,fr22,fr155,fr8,fr9,fr24,fr13,fr117,fr37,fr123,fr52,fr250,fr251,fr15,fr54,fr252,fr121],[-23070466805,122217248380,57288430920,93069036734,57288640930,33516474550,558873900,168520355604,2528591750,503796390,44204270,233048220,4002599595,35523887550,2176454337,4206798930,3586461485,4073388624,10]⟩,⟨[fr245,fr171,fr219,fr253,fr125,fr6,fr8,fr9,fr12,fr13,fr117,fr37,fr123,fr250,fr251,fr15,fr48,fr249,fr121],[-63080532977,299953846108,-18875619480,11283042780,241956165840,18393304462,1481428175110,24702226380,372038693322,111763755350,22267800438,1953828734,10300731324,217721829210,535871715,185940512706,172710071894,76921867428,442]⟩,⟨[fr245,fr171,fr219,fr246,fr8,fr9,fr126,fr13,fr254,fr117,fr37,fr123,fr52,fr255,fr15,fr54,fr89,fr48,fr121],[-1081409474,5437420696,5655898596,2232632778,13406589820,223549560,482959638,1011436700,984617259,201518556,17681708,93219288,1601039838,55904010,1682719572,1434584594,9047181303,8461033067,4]⟩,⟨[fr245,fr171,fr219,fr246,fr22,fr155,fr8,fr9,fr24,fr13,fr117,fr37,fr123,fr52,fr260,fr261,fr15,fr54,fr121],[-820224787,4209483948,5547069336,2103183008,2433781004,2629516312,6703294910,111774780,1591055394,505718350,100759278,8840854,46609644,800519919,1041999738,55904010,841359786,717292297,2]⟩,⟨[fr171,fr219,fr246,fr145,fr22,fr125,fr111,fr84,fr8,fr13,fr117,fr123,fr262,fr148,fr174,fr15,fr48,fr249,fr121],[48816134808,41205996002,15275312185,631747881,13430066464,7124309929,3700544307,2011946040,120659308380,9102930300,1813667004,838973592,159135372,9710063118,374524299,15144476148,31753201451,9561358474,36]⟩,⟨[fr171,fr219,fr22,fr84,fr8,fr24,fr13,fr117,fr123,fr262,fr52,fr148,fr250,fr251,fr15,fr54,fr48,fr249,fr121],[2718710348,595316520,743137440,111774780,6703294910,3017876820,505718350,100759278,46609644,8840854,800519919,540704737,315796470,27952005,841359786,717292297,2120233894,1357796208,2]⟩,⟨[fr171,fr219,fr246,fr155,fr84,fr8,fr13,fr117,fr123,fr262,fr52,fr263,fr148,fr255,fr15,fr54,fr48,fr249,fr121],[5437420696,621061230,393367110,1486274880,223549560,13406589820,1011436700,201518556,93219288,17681708,1601039838,678153015,1081409474,55904010,1682719572,1434584594,7476415808,1644072291,4]⟩,⟨[fr171,fr219,fr246,fr22,fr155,fr84,fr8,fr24,fr13,fr117,fr123,fr262,fr52,fr148,fr260,fr261,fr15,fr54,fr121],[4209483948,5547069336,2103183008,2433781004,2629516312,111774780,6703294910,1591055394,505718350,100759278,46609644,8840854,800519919,820224787,1041999738,55904010,841359786,717292297,2]⟩,⟨[fr171,fr219,fr246,fr145,fr22,fr125,fr111,fr84,fr8,fr13,fr128,fr117,fr123,fr264,fr174,fr15,fr48,fr249,fr121],[48816134808,41205996002,15275312185,631747881,13430066464,7124309929,3700544307,2011946040,120659308380,9102930300,159135372,1813667004,838973592,9710063118,374524299,15144476148,31753201451,9561358474,36]⟩,⟨[fr171,fr219,fr22,fr84,fr8,fr24,fr13,fr128,fr117,fr123,fr52,fr264,fr250,fr251,fr15,fr54,fr48,fr249,fr121],[2718710348,595316520,743137440,111774780,6703294910,3017876820,505718350,8840854,100759278,46609644,800519919,540704737,315796470,27952005,841359786,717292297,2120233894,1357796208,2]⟩,⟨[fr171,fr219,fr246,fr22,fr84,fr8,fr13,fr128,fr117,fr123,fr52,fr263,fr264,fr255,fr15,fr54,fr48,fr249,fr121],[5437420696,621061230,393367110,1486274880,223549560,13406589820,1011436700,17681708,201518556,93219288,1601039838,678153015,1081409474,55904010,1682719572,1434584594,5990140928,1644072291,4]⟩,⟨[fr171,fr219,fr246,fr22,fr155,fr84,fr8,fr24,fr13,fr128,fr117,fr123,fr52,fr264,fr260,fr261,fr15,fr54,fr121],[4209483948,5547069336,2103183008,2433781004,2629516312,111774780,6703294910,1591055394,505718350,8840854,100759278,46609644,800519919,820224787,1041999738,55904010,841359786,717292297,2]⟩,⟨[fr265,fr219,fr131,fr246,fr2,fr125,fr221,fr84,fr5,fr23,fr8,fr14,fr117,fr225,fr266,fr52,fr48,fr249,fr121],[-4024599596,-3854529086,-3034310100,612423793,311584967,2869169188,2822631277,670648680,4150168494,908688805,40219769460,335424060,604555668,53045124,279657864,499365732,13075905934,1356854342,12]⟩,⟨[fr133,fr219,fr246,fr2,fr125,fr221,fr84,fr5,fr23,fr8,fr14,fr117,fr225,fr266,fr134,fr52,fr48,fr249,fr121],[-3013162896,-3854529086,612423793,311584967,2869169188,2822631277,670648680,4150168494,908688805,40219769460,335424060,604555668,53045124,279657864,1011436700,499365732,13075905934,1356854342,12]⟩,⟨[fr219,fr246,fr2,fr125,fr221,fr84,fr5,fr23,fr8,fr14,fr117,fr225,fr266,fr52,fr135,fr136,fr48,fr249,fr121],[-3854529086,612423793,311584967,2869169188,2822631277,670648680,4150168494,908688805,40219769460,335424060,604555668,53045124,279657864,499365732,990289496,3034310100,13075905934,1356854342,12]⟩,⟨[fr2,fr44,fr5,fr6,fr8,fr9,fr32,fr24,fr13,fr14,fr268,fr342,fr343,fr188,fr344,fr15,fr345,fr48,fr322],[5124050055,7756505830,5846777217,1232607420,3000,1658758530,9785893958,3061687534,896377230,836649810,18453042396,1418464410,165124050,6691232031,4385599947,8035993215,4385599947,41172333960,30]⟩,⟨[fr2,fr44,fr5,fr6,fr8,fr32,fr24,fr13,fr14,fr268,fr350,fr351,fr352,fr188,fr344,fr15,fr353,fr48,fr322],[5124050055,7756505830,5846777217,1232607420,3000,9785893958,3061687534,896377230,836649810,18453042396,1418464410,1658758530,165124050,6691232031,4385599947,8035993215,4385599947,41172333960,30]⟩,⟨[fr2,fr44,fr5,fr6,fr8,fr32,fr24,fr13,fr14,fr268,fr350,fr351,fr188,fr344,fr356,fr15,fr357,fr48,fr322],[5124050055,7756505830,5846777217,1232607420,3000,9785893958,3061687534,896377230,836649810,18453042396,1418464410,1658758530,6691232031,4385599947,165124050,8035993215,4385599947,41172333960,30]⟩,⟨[fr358,fr2,fr44,fr4,fr5,fr6,fr8,fr12,fr13,fr14,fr206,fr188,fr344,fr361,fr356,fr362,fr15,fr48,fr322],[672337788,1024810011,1327006824,2375494716,975333861,246521484,600,1702611690,179275446,167329962,1260293840,611088695,331751706,283692882,33024810,331751706,1607198643,5858972076,6]⟩,⟨[fr371,fr369,fr2,fr155,fr111,fr6,fr8,fr14,fr328,fr52,fr188,fr346,fr156,fr321,fr372,fr15,fr359,fr48,fr322],[189128588,22016540,683206674,779754130,2964870494,95481737,400,111553308,563847740,68865919,112502058,1883105912,66049620,119516964,221167804,1071465762,1283680932,6269398658,4]⟩,⟨[fr371,fr369,fr2,fr111,fr4,fr5,fr8,fr14,fr328,fr206,fr52,fr188,fr207,fr373,fr156,fr321,fr15,fr48,fr322],[94564294,11008270,341603337,293335836,1093617674,399611173,200,55776654,281923870,789488238,82173828,56251029,110583902,189128588,33024810,59758482,535732881,1651204590,2]⟩,⟨[fr499,fr503,fr485,fr500,fr5,fr7,fr13,fr14,fr488,fr52,fr86,fr87,fr15,fr54,fr88,fr89,fr47,fr48,fr480],[-609514900,3940678414,99195466,77216016,2381416672,298288160,547170252,55354550,49714660,751309407,11884996,1219029800,996574956,614543549,1219029800,3435517486,1219029800,2721616614,2]⟩,⟨[fr511,fr512,fr124,fr2,fr125,fr500,fr5,fr6,fr8,fr126,fr24,fr34,fr14,fr481,fr513,fr127,fr514,fr15,fr515],[59424980,248573300,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,276772750,6784109844,386080080,446551957,2735851260,1042196366,10]⟩]
private theorem frk18001:FQ.allOk 18 frc18001=true:=by decide +kernel
@[reducible] private noncomputable def frc18002:List FQ.C:=[⟨[fr511,fr124,fr2,fr125,fr500,fr5,fr6,fr8,fr126,fr24,fr34,fr14,fr481,fr513,fr516,fr127,fr514,fr15,fr515],[59424980,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,276772750,6784109844,386080080,248573300,446551957,2735851260,1042196366,10]⟩,⟨[fr483,fr124,fr2,fr125,fr500,fr5,fr6,fr8,fr10,fr126,fr24,fr34,fr14,fr481,fr517,fr516,fr514,fr15,fr515],[624826897,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,386080080,3222521552,1089490916,486161100,276772750,6784109844,59424980,248573300,2735851260,1042196366,10]⟩,⟨[fr483,fr131,fr124,fr2,fr125,fr500,fr5,fr6,fr8,fr126,fr24,fr34,fr14,fr517,fr513,fr516,fr520,fr15,fr515],[624826897,-2735851260,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,276772750,59424980,386080080,248573300,6784109844,1042196366,10]⟩,⟨[fr483,fr521,fr124,fr2,fr125,fr500,fr5,fr6,fr8,fr126,fr24,fr34,fr14,fr517,fr513,fr516,fr134,fr15,fr515],[624826897,-5872159424,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,276772750,59424980,386080080,248573300,911950420,1042196366,10]⟩,⟨[fr483,fr124,fr2,fr125,fr500,fr5,fr6,fr8,fr126,fr24,fr34,fr14,fr517,fr513,fr516,fr522,fr523,fr15,fr515],[624826897,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,276772750,59424980,386080080,248573300,4048258584,2735851260,1042196366,10]⟩,⟨[fr124,fr155,fr125,fr5,fr6,fr8,fr9,fr12,fr34,fr14,fr481,fr513,fr516,fr526,fr527,fr514,fr15,fr528,fr515],[7229505056,1056403690,7229505056,5904285152,957361006,2088017120,694368262,11170183470,3564900264,387481850,7921482416,540512112,348002620,162962943,83194972,3830191764,3035346278,3940678414,14]⟩,⟨[fr145,fr531,fr22,fr155,fr125,fr111,fr500,fr5,fr8,fr513,fr516,fr52,fr496,fr527,fr514,fr15,fr142,fr146,fr515],[27677275,173634043,908642316,249927428,27677275,531511724,49597733,1491282555,149144080,38608008,24857330,68382929,207733275,5942498,273585126,498287478,466966264,941642200,1]⟩,⟨[fr145,fr531,fr22,fr155,fr125,fr111,fr500,fr5,fr8,fr513,fr488,fr516,fr52,fr532,fr514,fr15,fr142,fr146,fr515],[27677275,173634043,908642316,249927428,27677275,531511724,49597733,1491282555,149144080,38608008,5942498,24857330,68382929,189905781,273585126,498287478,466966264,941642200,1]⟩,⟨[fr145,fr531,fr22,fr155,fr125,fr111,fr500,fr5,fr8,fr517,fr513,fr516,fr52,fr533,fr514,fr15,fr142,fr146,fr515],[27677275,173634043,908642316,249927428,27677275,531511724,49597733,1491282555,149144080,5942498,38608008,24857330,68382929,189905781,273585126,498287478,466966264,941642200,1]⟩,⟨[fr149,fr2,fr22,fr155,fr111,fr534,fr6,fr8,fr9,fr13,fr14,fr481,fr535,fr536,fr52,fr156,fr15,fr538,fr515],[-791169944,1219029800,728999166,291696660,4409737432,231648048,361238069,894864480,297586398,1641510756,166063650,7010464144,149143980,35654988,49059505,2863443121,1770695068,2863443121,6]⟩,⟨[fr149,fr2,fr22,fr155,fr111,fr6,fr8,fr10,fr13,fr14,fr481,fr541,fr542,fr543,fr52,fr156,fr15,fr545,fr515],[-791169944,1219029800,728999166,291696660,4409737432,361238069,894864480,231648048,1641510756,166063650,7010464144,149143980,297586398,35654988,49059505,2863443121,1770695068,2863443121,6]⟩,⟨[fr551,fr149,fr2,fr22,fr8,fr13,fr14,fr547,fr542,fr52,fr548,fr549,fr156,fr552,fr15,fr54,fr553,fr48,fr515],[4443308340,-791169944,1219029800,5430433258,894864480,1641510756,166063650,231648048,297586398,2253928221,149143980,35654988,5068311837,4409737432,1770695068,1843630647,5068311837,4118040772,6]⟩,⟨[fr551,fr149,fr561,fr562,fr125,fr5,fr8,fr34,fr13,fr547,fr559,fr542,fr548,fr549,fr563,fr15,fr89,fr104,fr515],[740551390,624855476,2270151400,27677275,138386375,1190708336,149144080,384766392,273585126,38608008,197763907,49597733,24857330,5942498,429808021,498287478,1579372368,918993574,1]⟩,⟨[fr492,fr219,fr2,fr155,fr125,fr220,fr23,fr6,fr8,fr9,fr126,fr24,fr13,fr14,fr481,fr513,fr516,fr584,fr515],[930304538,-3991540145,3475223848,291696660,1502618814,2777041999,485498980,410297574,894864480,297586398,2488921331,5388658408,1641510756,166063650,3539771950,231648048,149143980,35654988,6]⟩,⟨[fr585,fr219,fr2,fr125,fr500,fr5,fr6,fr8,fr126,fr24,fr34,fr13,fr14,fr481,fr513,fr482,fr541,fr15,fr515],[624826897,-5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,2735851260,276772750,4048258584,386080080,59424980,248573300,1042196366,10]⟩,⟨[fr586,fr219,fr2,fr125,fr534,fr5,fr6,fr8,fr9,fr126,fr24,fr34,fr13,fr14,fr481,fr587,fr548,fr15,fr515],[624826897,-5726886242,3940678414,2504364690,386080080,4025726532,683829290,1491440800,495977330,3222521552,1089490916,486161100,2735851260,276772750,4048258584,59424980,248573300,1042196366,10]⟩,⟨[fr590,fr219,fr591,fr125,fr221,fr500,fr23,fr8,fr10,fr126,fr24,fr13,fr14,fr481,fr535,fr592,fr52,fr593,fr515],[918878949,-7886783526,3959514036,2458174196,5066987442,595172796,4154525148,1789728960,463296096,361621888,2113019048,3283021512,332127300,6886950372,298287960,71309976,820595148,5650380762,12]⟩,⟨[fr590,fr551,fr219,fr2,fr155,fr125,fr500,fr5,fr8,fr10,fr34,fr13,fr14,fr535,fr592,fr594,fr52,fr15,fr515],[21166091,5955402432,-3687261294,4886176498,7687690088,3687261294,892759194,19348087140,2684593440,694944144,4222623128,4924532268,498190950,447431940,106964964,11035223236,1230892722,4082998106,18]⟩,⟨[fr595,fr551,fr219,fr246,fr145,fr155,fr125,fr111,fr5,fr8,fr9,fr13,fr513,fr488,fr516,fr174,fr15,fr249,fr515],[-35280537012,180431700624,168641742488,59207833618,1142806617,74832875530,19356260398,4609243932,57323254725,16107560640,5356555164,29547193608,4169664864,641789784,2684591640,1846339083,53815047624,21679891096,108]⟩,⟨[fr595,fr551,fr219,fr611,fr612,fr8,fr9,fr13,fr513,fr488,fr516,fr52,fr250,fr613,fr15,fr54,fr89,fr614,fr515],[-559699180,3862519452,1190708336,55354550,5171976042,298288160,99195466,547170252,77216016,11884996,49714660,751309407,1190708336,2478648892,996574956,614543549,2244809150,1162386872,2]⟩,⟨[fr595,fr551,fr615,fr8,fr9,fr126,fr13,fr513,fr488,fr516,fr52,fr251,fr613,fr15,fr54,fr89,fr48,fr616,fr515],[748754748,31103158380,73227959240,6264051360,2083104786,11907083360,11490575292,1621536336,249584916,1044007860,15777497547,1190708336,16073338346,20928074076,12905414529,72145867206,14031461726,1218971122,42]⟩,⟨[fr595,fr551,fr219,fr155,fr617,fr5,fr8,fr9,fr13,fr513,fr488,fr516,fr618,fr52,fr251,fr15,fr54,fr89,fr515],[-545875212,4083996330,1301446775,1046305534,1024674025,2265276656,298288160,99195466,547170252,77216016,11884996,49714660,1973747339,751309407,27677275,996574956,614543549,2389211952,2]⟩,⟨[fr595,fr551,fr219,fr619,fr612,fr8,fr9,fr13,fr513,fr488,fr516,fr52,fr250,fr251,fr613,fr15,fr54,fr89,fr515],[-3874905748,31566111170,9118093075,207594232,34488020581,2684593440,892759194,4924532268,694944144,106964964,447431940,6761784663,7665109485,145298359,16205308950,8969174604,5530891941,23254547889,18]⟩,⟨[fr595,fr551,fr219,fr619,fr617,fr5,fr8,fr9,fr34,fr13,fr513,fr488,fr516,fr618,fr52,fr15,fr54,fr89,fr515],[-269102462,2700132580,609514900,55354550,609514900,2381416672,298288160,99195466,1599851034,547170252,77216016,11884996,49714660,2112133714,751309407,996574956,614543549,3435517486,2]⟩]
private theorem frk18002:FQ.allOk 18 frc18002=true:=by decide +kernel
@[reducible] private noncomputable def frc18003:List FQ.C:=[⟨[fr595,fr551,fr243,fr105,fr219,fr22,fr155,fr6,fr8,fr9,fr13,fr513,fr488,fr516,fr251,fr15,fr95,fr249,fr515],[-1637625636,8304494312,1100274736,-11275381246,1930592986,1099159388,291696660,410297574,894864480,297586398,1641510756,231648048,35654988,149143980,83031825,2989724868,4507856442,5047769414,6]⟩,⟨[fr595,fr551,fr219,fr615,fr5,fr8,fr9,fr126,fr13,fr513,fr488,fr516,fr52,fr255,fr427,fr54,fr89,fr48,fr515],[1170702109,2128117864,-1898146628,13416811828,13290548312,1193152640,396781864,791055628,2188681008,308864064,47539984,198858640,3005237628,110709100,3986299824,2458174196,15956251944,4039435120,8]⟩,⟨[fr595,fr551,fr219,fr246,fr155,fr8,fr9,fr24,fr34,fr13,fr513,fr488,fr516,fr52,fr260,fr261,fr15,fr54,fr515],[-822647962,4244286104,5489376114,2053892226,4942705556,298288160,99195466,1507188070,371674204,547170252,77216016,11884996,49714660,751309407,949073314,55354550,996574956,614543549,2]⟩,⟨[fr551,fr219,fr246,fr145,fr155,fr125,fr111,fr500,fr5,fr8,fr13,fr513,fr516,fr622,fr533,fr174,fr15,fr249,fr515],[180431700624,168641742488,59207833618,1142806617,74832875530,19356260398,4609243932,5356555164,57323254725,16107560640,29547193608,4169664864,2684591640,641789784,35280537012,1846339083,53815047624,21679891096,108]⟩,⟨[fr551,fr219,fr155,fr500,fr617,fr8,fr24,fr13,fr513,fr516,fr622,fr52,fr533,fr250,fr251,fr15,fr54,fr249,fr515],[8304494312,1930592986,2488900088,297586398,1115348,894864480,9071485730,1641510756,231648048,149143980,35654988,2253928221,1637625636,1099159388,83031825,2989724868,1843630647,3947494678,6]⟩,⟨[fr551,fr219,fr246,fr155,fr500,fr8,fr13,fr513,fr516,fr622,fr52,fr263,fr533,fr255,fr15,fr54,fr48,fr249,fr515],[16608988624,715657698,792098066,4982261568,595172796,1789728960,3283021512,463296096,298287960,71309976,4507856442,2364862203,3275251272,166063650,5979449736,3687261294,5519591776,4738029087,12]⟩,⟨[fr551,fr219,fr246,fr155,fr500,fr8,fr24,fr34,fr13,fr513,fr516,fr622,fr52,fr533,fr260,fr261,fr15,fr54,fr515],[4244286104,5489376114,2053892226,4942705556,99195466,298288160,1507188070,371674204,547170252,77216016,49714660,11884996,751309407,822647962,949073314,55354550,996574956,614543549,2]⟩,⟨[fr551,fr219,fr246,fr145,fr155,fr125,fr111,fr500,fr5,fr8,fr13,fr517,fr513,fr516,fr623,fr174,fr15,fr249,fr515],[180431700624,168641742488,59207833618,1142806617,74832875530,19356260398,4609243932,5356555164,57323254725,16107560640,29547193608,641789784,4169664864,2684591640,35280537012,1846339083,53815047624,21679891096,108]⟩,⟨[fr551,fr219,fr155,fr500,fr617,fr8,fr24,fr13,fr517,fr513,fr516,fr52,fr623,fr250,fr251,fr15,fr54,fr249,fr515],[8304494312,1930592986,2488900088,297586398,1115348,894864480,9071485730,1641510756,35654988,231648048,149143980,2253928221,1637625636,1099159388,83031825,2989724868,1843630647,3947494678,6]⟩,⟨[fr551,fr219,fr246,fr155,fr500,fr8,fr13,fr517,fr513,fr516,fr52,fr263,fr623,fr255,fr15,fr54,fr48,fr249,fr515],[16608988624,715657698,792098066,4982261568,595172796,1789728960,3283021512,71309976,463296096,298287960,4507856442,2364862203,3275251272,166063650,5979449736,3687261294,5519591776,4738029087,12]⟩,⟨[fr551,fr219,fr246,fr155,fr500,fr8,fr24,fr34,fr13,fr517,fr513,fr516,fr52,fr623,fr260,fr261,fr15,fr54,fr515],[4244286104,5489376114,2053892226,4942705556,99195466,298288160,1507188070,371674204,547170252,11884996,77216016,49714660,751309407,822647962,949073314,55354550,996574956,614543549,2]⟩,⟨[fr624,fr219,fr131,fr246,fr2,fr125,fr500,fr5,fr6,fr8,fr12,fr34,fr14,fr513,fr587,fr625,fr15,fr249,fr515],[-7248569426,-4940499969,-5745287646,1793465258,5651151702,10320895743,1041552393,7535318115,1436041509,3132025680,15185189682,2814403568,581222775,810768168,124792458,522003930,4812885336,786857763,21]⟩,⟨[fr521,fr219,fr246,fr2,fr125,fr500,fr5,fr6,fr8,fr12,fr34,fr14,fr513,fr587,fr625,fr134,fr15,fr249,fr515],[-5333473544,-4940499969,1793465258,5651151702,10320895743,1041552393,7535318115,1436041509,3132025680,15185189682,2814403568,581222775,810768168,124792458,522003930,1915095882,4812885336,786857763,21]⟩,⟨[fr219,fr246,fr2,fr125,fr500,fr5,fr6,fr8,fr12,fr34,fr14,fr513,fr587,fr625,fr522,fr523,fr15,fr249,fr515],[-4940499969,1793465258,5651151702,10320895743,1041552393,7535318115,1436041509,3132025680,15185189682,2814403568,581222775,810768168,124792458,522003930,1503281780,5745287646,4812885336,786857763,21]⟩]
private theorem frk18003:FQ.allOk 18 frc18003=true:=by decide +kernel
@[reducible] private noncomputable def frc19000:List FQ.C:=[⟨[fr149,fr2,fr125,fr150,fr5,fr6,fr8,fr9,fr126,fr24,fr13,fr14,fr17,fr151,fr152,fr153,fr15,fr154,fr48,fr121],[1290850964,1951348917,1334199865,251898195,2147891961,208069055,16758237275,279436950,1642774391,458990728,1264295875,139760025,2133755242,116524110,22102135,744243564,152050548,744243564,6879567085,5]⟩,⟨[fr149,fr2,fr125,fr5,fr6,fr8,fr10,fr126,fr24,fr13,fr14,fr17,fr161,fr162,fr163,fr153,fr15,fr164,fr48,fr121],[1290850964,1951348917,1334199865,2147891961,208069055,16758237275,251898195,1642774391,458990728,1264295875,139760025,2133755242,116524110,279436950,22102135,744243564,152050548,744243564,6879567085,5]⟩,⟨[fr149,fr2,fr125,fr5,fr6,fr8,fr126,fr24,fr13,fr14,fr17,fr167,fr162,fr168,fr153,fr169,fr15,fr170,fr48,fr121],[1290850964,1951348917,1334199865,2147891961,208069055,16758237275,1642774391,458990728,1264295875,139760025,2133755242,251898195,279436950,116524110,744243564,22102135,152050548,744243564,6879567085,5]⟩,⟨[fr171,fr149,fr22,fr125,fr111,fr8,fr13,fr167,fr162,fr168,fr169,fr174,fr175,fr172,fr15,fr176,fr177,fr48,fr178,fr121],[1528077308,-3280899148,2989282284,279520050,203439588,6703294910,505718350,100759278,111774780,46609644,8840854,55904010,4046455341,3104881446,841359786,140388418,4046455341,5577188230,4505069598,2]⟩,⟨[fr171,fr149,fr155,fr125,fr111,fr8,fr13,fr14,fr167,fr162,fr168,fr169,fr174,fr175,fr172,fr15,fr177,fr48,fr178,fr121],[3056154616,-3754029936,4574680388,208069055,2161734401,13406589820,1011436700,70194209,201518556,223549560,93219288,17681708,41613811,5706307576,4244325040,1682719572,5706307576,14114590041,4798486656,4]⟩,⟨[fr149,fr2,fr125,fr4,fr5,fr6,fr8,fr126,fr12,fr13,fr14,fr17,fr183,fr153,fr169,fr184,fr185,fr15,fr48,fr121],[144619036,333494205,402144141,283877892,259251657,41613811,3351647455,22923975,689790396,252859175,27952005,86097578,23304822,106267029,4420427,55887390,50379639,87185688,1092035525,1]⟩,⟨[fr149,fr199,fr202,fr2,fr155,fr111,fr5,fr6,fr8,fr14,fr132,fr156,fr175,fr120,fr203,fr204,fr15,fr173,fr48,fr121],[-138759708,4420427,23304822,191804833,168381710,800519919,2565251,41613811,3351647455,27952005,153372337,482901095,13261281,252859175,55887390,50379639,228875060,330024422,1544295127,1]⟩,⟨[fr149,fr131,fr199,fr202,fr2,fr111,fr4,fr5,fr8,fr14,fr132,fr206,fr52,fr207,fr208,fr175,fr204,fr15,fr48,fr121],[-416279124,-758577525,13261281,69914466,575414499,471881843,1679995048,719962145,10054942365,83856015,460117011,1217411522,124841433,167662170,290967849,39783843,151138917,686625180,2447745203,3]⟩,⟨[fr133,fr149,fr199,fr202,fr2,fr22,fr8,fr14,fr134,fr52,fr207,fr208,fr175,fr204,fr15,fr177,fr89,fr104,fr48,fr121],[-207257836,-416279124,13261281,69914466,575414499,497449377,10054942365,83856015,252859175,124841433,167662170,290967849,1488487128,151138917,686625180,1448703285,2409255510,2151876891,4127740251,3]⟩,⟨[fr133,fr149,fr209,fr195,fr4,fr6,fr8,fr33,fr12,fr14,fr134,fr207,fr208,fr210,fr204,fr15,fr89,fr58,fr90,fr121],[-207257836,-1567108122,13261281,69914466,3630353877,124841433,10054942365,63003,1228794120,83856015,252859175,167662170,190922760,139828932,151138917,1262039679,5208362883,497386374,1726243497,3]⟩,⟨[fr133,fr91,fr209,fr195,fr2,fr6,fr8,fr24,fr14,fr134,fr188,fr207,fr208,fr210,fr204,fr28,fr15,fr95,fr48,fr121],[-207257836,4465461384,13261281,69914466,783554061,124841433,10054942365,3047243625,83856015,252859175,1280347566,167662170,190922760,139828932,151138917,1777796943,478485618,2401559757,4127740251,3]⟩,⟨[fr133,fr149,fr189,fr209,fr195,fr2,fr6,fr8,fr14,fr134,fr207,fr208,fr210,fr204,fr15,fr89,fr95,fr48,fr58,fr121],[-207257836,-416279124,2479524879,13261281,69914466,575414499,124841433,10054942365,83856015,252859175,167662170,190922760,139828932,151138917,686625180,2906704887,2401559757,1150765995,2976974256,3]⟩,⟨[fr133,fr105,fr149,fr199,fr202,fr2,fr22,fr6,fr8,fr14,fr134,fr207,fr208,fr175,fr204,fr15,fr177,fr95,fr48,fr121],[-207257836,2409255510,-416279124,13261281,69914466,575414499,497449377,124841433,10054942365,83856015,252859175,167662170,290967849,1488487128,151138917,686625180,1448703285,2401559757,4127740251,3]⟩,⟨[fr133,fr105,fr149,fr209,fr195,fr2,fr5,fr6,fr8,fr14,fr193,fr134,fr207,fr208,fr210,fr204,fr15,fr95,fr48,fr121],[-207257836,2906704887,-416279124,13261281,69914466,575414499,2479524879,124841433,10054942365,83856015,2976974256,252859175,167662170,190922760,139828932,151138917,686625180,2401559757,1150765995,3]⟩,⟨[fr149,fr199,fr202,fr2,fr111,fr4,fr5,fr8,fr14,fr206,fr52,fr136,fr207,fr208,fr175,fr120,fr204,fr15,fr48,fr121],[-416279124,13261281,69914466,575414499,471881843,1679995048,719962145,10054942365,83856015,1217411522,124841433,460117011,167662170,290967849,39783843,298460514,151138917,686625180,2447745203,3]⟩,⟨[fr364,fr365,fr2,fr44,fr5,fr6,fr8,fr9,fr32,fr24,fr14,fr328,fr188,fr344,fr366,fr321,fr362,fr15,fr48,fr322],[1418464410,165124050,5124050055,7756505830,5846777217,1232607420,3000,605459553,9785893958,3061687534,836649810,19349419626,6691232031,3890227797,495372150,896377230,1053298977,8035993215,41172333960,30]⟩,⟨[fr364,fr365,fr2,fr44,fr5,fr6,fr8,fr32,fr24,fr14,fr328,fr188,fr344,fr175,fr321,fr362,fr367,fr15,fr48,fr322],[1985850174,231173670,7173670077,10859108162,7216752819,1725650388,4200,12247148614,2348891978,1171309734,29026658046,8883357201,5776564194,1210919106,1254928122,1804863846,517398096,11250390501,57641267544,42]⟩,⟨[fr149,fr368,fr369,fr2,fr22,fr44,fr5,fr6,fr8,fr12,fr14,fr328,fr344,fr175,fr321,fr362,fr15,fr370,fr48,fr322],[743187935,141846441,16512405,883998973,797946500,861652272,1159159718,123260742,300,258005067,83664981,1284538077,215413068,743823089,89637723,165875853,432005354,460130207,4117233396,3]⟩,⟨[fr368,fr369,fr2,fr44,fr4,fr5,fr6,fr8,fr12,fr14,fr328,fr206,fr188,fr344,fr210,fr321,fr362,fr15,fr48,fr322],[283692882,33024810,1024810011,1723304544,2177345856,777185001,246521484,600,2693355990,167329962,2569076154,797946500,743187935,430826136,567385764,179275446,331751706,1607198643,6057120936,6]⟩,⟨[fr149,fr2,fr125,fr534,fr5,fr6,fr8,fr9,fr126,fr24,fr34,fr13,fr14,fr481,fr535,fr536,fr153,fr15,fr537,fr515],[4998615176,7881356828,5008729380,772160160,8051453064,1367658580,2982881600,991954660,6445043104,2178981832,972322200,5471702520,553545500,8096517168,497146600,118849960,2863443121,2084392732,2863443121,20]⟩,⟨[fr149,fr2,fr125,fr5,fr6,fr8,fr10,fr126,fr24,fr34,fr13,fr14,fr481,fr541,fr542,fr543,fr153,fr15,fr544,fr515],[4998615176,7881356828,5008729380,8051453064,1367658580,2982881600,772160160,6445043104,2178981832,972322200,5471702520,553545500,8096517168,497146600,991954660,118849960,2863443121,2084392732,2863443121,20]⟩,⟨[fr149,fr2,fr125,fr5,fr6,fr8,fr126,fr24,fr34,fr13,fr14,fr481,fr547,fr542,fr548,fr153,fr549,fr15,fr550,fr515],[4998615176,7881356828,5008729380,8051453064,1367658580,2982881600,6445043104,2178981832,972322200,5471702520,553545500,8096517168,772160160,991954660,497146600,2863443121,118849960,2084392732,2863443121,20]⟩,⟨[fr551,fr149,fr22,fr125,fr8,fr13,fr14,fr547,fr542,fr548,fr549,fr174,fr175,fr552,fr15,fr554,fr104,fr48,fr555,fr515],[5924411120,-9776273712,13058240654,683829290,1193152640,2188681008,84652342,308864064,396781864,198858640,47539984,136765858,14574334263,12791439750,3986299824,14574334263,2591328806,11718681580,13082070680,8]⟩,⟨[fr551,fr149,fr2,fr125,fr5,fr6,fr8,fr12,fr34,fr13,fr14,fr565,fr206,fr566,fr153,fr549,fr567,fr568,fr15,fr515],[69810924,206707304,641558576,705645928,447232613,136765858,298288160,1916452784,97232220,547170252,55354550,49714660,81818627,651066907,176411482,11884996,99195466,77216016,355016380,2]⟩]
private theorem frk19000:FQ.allOk 19 frc19000=true:=by decide +kernel
@[reducible] private noncomputable def frc19001:List FQ.C:=[⟨[fr149,fr574,fr577,fr2,fr22,fr155,fr111,fr6,fr8,fr14,fr520,fr52,fr156,fr175,fr514,fr578,fr579,fr15,fr553,fr515],[-791169944,35654988,149143980,1219029800,728999166,291696660,4409737432,361238069,894864480,166063650,936151896,49059505,2756478157,106964964,1641510756,297586398,231648048,1770695068,1928955751,6]⟩,⟨[fr149,fr131,fr574,fr577,fr2,fr5,fr6,fr8,fr12,fr34,fr14,fr520,fr206,fr566,fr207,fr208,fr175,fr579,fr15,fr515],[-791169944,-1641510756,35654988,149143980,1219029800,1694520803,410297574,894864480,1087622928,291696660,166063650,936151896,2715216629,2797739685,297586398,529936008,106964964,231648048,1770695068,6]⟩,⟨[fr521,fr149,fr574,fr577,fr2,fr5,fr6,fr8,fr12,fr34,fr14,fr134,fr206,fr566,fr207,fr208,fr175,fr579,fr15,fr515],[-388981644,-791169944,35654988,149143980,1219029800,1694520803,410297574,894864480,1087622928,291696660,166063650,547170252,2715216629,2797739685,297586398,529936008,106964964,231648048,1770695068,6]⟩,⟨[fr149,fr580,fr572,fr2,fr155,fr5,fr6,fr8,fr14,fr206,fr566,fr52,fr523,fr207,fr156,fr175,fr514,fr579,fr15,fr515],[-791169944,35654988,149143980,1219029800,291696660,1840369133,40085352,894864480,166063650,2569368299,1883715999,370212222,936151896,297586398,338613012,298287960,705358860,231648048,1770695068,6]⟩]
private theorem frk19001:FQ.allOk 19 frc19001=true:=by decide +kernel
@[reducible] private noncomputable def frc20000:List FQ.C:=[⟨[fr194,fr195,fr2,fr125,fr150,fr5,fr6,fr8,fr126,fr24,fr14,fr132,fr188,fr153,fr196,fr120,fr184,fr185,fr15,fr48,fr121],[22102135,116524110,1305923435,1334199865,86446206,1502466479,208069055,16758237275,1642774391,458990728,139760025,3398051117,645425482,677937159,66306405,1264295875,279436950,165451989,797476030,6879567085,5]⟩,⟨[fr149,fr194,fr195,fr2,fr125,fr5,fr6,fr8,fr126,fr24,fr14,fr132,fr153,fr197,fr120,fr184,fr185,fr198,fr15,fr48,fr121],[238411060,4420427,23304822,380390217,266839973,399939693,41613811,3351647455,298916179,52279880,27952005,719128489,141439038,24698916,252859175,55887390,38942004,11437635,40289676,1375913417,1]⟩,⟨[fr199,fr200,fr2,fr125,fr5,fr6,fr8,fr126,fr12,fr14,fr132,fr188,fr153,fr197,fr120,fr184,fr185,fr15,fr201,fr48,fr121],[4420427,23304822,261184687,331417309,222305555,41613811,3351647455,146695931,193732008,27952005,631485577,89991226,119528310,97734676,252859175,55887390,50379639,159495206,51125032,1375913417,1]⟩,⟨[fr199,fr200,fr2,fr125,fr4,fr5,fr6,fr8,fr126,fr12,fr14,fr132,fr188,fr153,fr205,fr120,fr184,fr185,fr15,fr48,fr121],[4420427,23304822,261184687,331417309,195469352,222305555,41613811,3351647455,146695931,389201360,27952005,631485577,89991226,119528310,46609644,252859175,55887390,50379639,159495206,1180444065,1]⟩,⟨[fr133,fr149,fr209,fr195,fr22,fr4,fr8,fr14,fr96,fr211,fr134,fr207,fr208,fr210,fr212,fr204,fr15,fr89,fr99,fr48,fr121],[-829031344,3133370160,53045124,279657864,991066044,7109410368,40219769460,210582627,13147045638,624207165,1011436700,670648680,763691040,559315728,124841433,604555668,5048158716,19842385488,14395459968,8777343471,12]⟩,⟨[fr149,fr571,fr572,fr2,fr125,fr534,fr5,fr6,fr8,fr126,fr24,fr34,fr14,fr520,fr153,fr196,fr514,fr567,fr568,fr15,fr515],[4998615176,118849960,497146600,7881356828,5008729380,251514779,8051453064,1367658580,2982881600,6445043104,2178981832,972322200,553545500,13568219688,2506893241,356549880,5471702520,991954660,520645381,2084392732,20]⟩,⟨[fr149,fr571,fr572,fr2,fr125,fr5,fr6,fr8,fr126,fr24,fr34,fr14,fr520,fr153,fr197,fr514,fr567,fr568,fr573,fr15,fr515],[3297818800,83194972,348002620,5416343868,3506110566,5334199410,957361006,2088017120,4209712438,1122863636,680625540,387481850,9900177428,1928955751,251514779,3830191764,694368262,538582249,1929863,1559680824,14]⟩,⟨[fr149,fr574,fr575,fr2,fr125,fr5,fr8,fr126,fr12,fr34,fr14,fr520,fr52,fr153,fr197,fr514,fr567,fr568,fr15,fr576,fr515],[301787272,11884996,49714660,689098560,679123246,508033938,298288160,169142634,808282640,97232220,55354550,1160316512,136765858,212066470,247592807,547170252,99195466,77216016,307476396,148163487,2]⟩,⟨[fr149,fr574,fr575,fr2,fr125,fr5,fr6,fr8,fr126,fr12,fr34,fr14,fr520,fr566,fr153,fr197,fr514,fr567,fr568,fr15,fr515],[150893636,5942498,24857330,344549280,339561623,254016969,68382929,149144080,84571317,563702436,48616110,27677275,580158256,148163487,106033235,49714660,273585126,49597733,38608008,153738198,1]⟩]
private theorem frk20000:FQ.allOk 20 frc20000=true:=by decide +kernel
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
theorem cashG512x68p279d7c6de0:MixRules62 .aux 512 ⟨1630797852,1210117959,-1736120961,522369374,853565044,-1375918417,-53045125,0,252859175,5000,27952005,41613811,-764038654,3351647455,55887390,50379639,4420427⟩ 23304822:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 0 z0x0 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz z0x1 z0x2 z0x3 d0x3 un h.q.hc h.pay.pos h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 1 z0x0 ezr h.so erz ue h.q.hi h.pay.pole.1 z0x1 z0x2 z0x3 un h.q.hc h.pay.pos d0x3 d0x4 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 0 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (258) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 0 z0x0 h.pay.floor ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 d1x1 d3x0 h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 1 z0x0 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 un h.q.hc h.q.hX z0x1 d2x1 d3x0 az h.bi hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 2 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 h.q.hX z0x1 d2x2 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 3 z0x0 ezr ez av erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 d3x1 d2x1 d0x0 h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 4 z0x0 ezr ez av erz h.q.hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc d3x1 h.q.hX z0x1 d3x2 d2x1 d0x0 h.bi ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 5 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX z0x1 d2x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 6 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 h.q.hX z0x1 d2x2 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 7 z0x0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 9 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 10 z0x0 h.q.hv.2 d1x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 11 z0x0 ezr h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 13 z0x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 h.q.hX z0x1 d2x2 ut d1x3 h.bi d1x0 h.limit ζ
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 14 z0x0 erz h.q.hL d5x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 15 z0x0 ezr erz h.q.hL d5x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 16 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 17 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 18 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 19 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 20 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 22 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 23 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX z0x1 d2x1 d1x3 h.bi d3x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 0 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc d2x1 h.q.hX z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 1 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 2 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d2x1 h.q.hX z0x1 d2x2 ut d1x3 h.bi d1x0 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 3 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 4 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 5 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 6 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 8 z0x0 ezr erz h.q.hL d3x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 12 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 13 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 15 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 h.q.hX z0x1 d2x2 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 16 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 4 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 17 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 6 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 18 z0x0 ezr erz h.q.hL d3x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 20 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 21 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 22 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 23 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 h.q.hX z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 1 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 0 z0x0 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX d2x1 z0x1 d1x1 az h.bi re hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 1 z0x0 ezr ez av erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.q.hX d3x1 z0x1 d2x1 d0x0 h.bi ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 2 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 3 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 4 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 5 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 6 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX d2x1 z0x1 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 7 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 2 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 8 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hc z0x1 h.q.hX d2x1 z0x0 d1x1 az h.bi re hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 9 ezr ez av erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc z0x1 h.q.hX d3x1 z0x0 d2x1 d0x0 h.bi ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 10 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 h.q.hX d2x1 z0x0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 11 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 h.q.hX d2x1 ut z0x0 d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 12 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc z0x1 h.q.hX d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 13 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 h.q.hX d2x1 ut z0x0 d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 14 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 h.q.hX d2x1 z0x0 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 15 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 h.q.hX d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 0 ez kwz h.q.hv.1 z0x0 d3x0)
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d2x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 0 d0x0 h.so h.q.hL d0x1 h.q.hi h.cz h.q.hc h.pay.pos d0x2 d3x0 ut z0x1 d5x0 h.bi d2x0 ay d1x0 d4x1 ζ
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 d0x0 h.so h.q.hL d0x1 h.q.hi h.cz h.q.hc h.pay.pos d0x2 d3x0 ut z0x1 h.bi d2x0 d1x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 3 ez d6x0 h.so h.q.hL d0x1 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos d0x2 ut z0x1 z0x0 d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 16 h.pay.floor ez h.so d4x1 d4x2 h.q.hL d0x1 h.cz h.q.hc d0x2 ut z0x1 z0x0 h.bi d2x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 17 h.so d4x1 d4x2 h.q.hL d0x1 h.q.hi h.cz h.q.hc d0x2 ut z0x1 z0x0 d4x3 h.bi d2x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 16 h.pay.floor ez h.so d4x1 d4x2 h.q.hL d0x1 h.cz h.q.hc d0x2 ut z0x1 z0x0 h.bi d2x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 18 h.so d4x1 d4x2 h.q.hL d0x1 h.q.hi h.cz h.q.hc d0x2 ut z0x1 z0x0 d4x3 h.bi d2x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 19 ez h.so d4x1 d4x2 h.q.hL d0x1 h.cz h.q.hc d0x2 ut z0x1 z0x0 d4x3 h.bi d2x0 d1x0 h.q.he.2 ζ
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d2x0 d3x0)
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
        ·exact False.elim (FQ.f6 frk6000 0 ez kwz h.q.hv.1 z0x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 d0x0 h.so h.q.hL d0x1 h.q.hi h.cz h.q.hc h.pay.pos d2x0 d0x2 d5x0 z0x1 h.bi d1x0 d4x0 h.q.he.2 ζ
       ·rcases splitGap53 h.q.hp (by decide) (63) with d5x0|d5x0
        ·exact False.elim (FQ.f6 frk6000 0 ez kwz h.q.hv.1 z0x0 d5x0)
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 20 h.q.hL d0x1 h.q.hi h.cz h.q.hc d4x0 d4x2 d0x2 d5x0 z0x1 z0x0 d3x1 h.bi d6x0 d1x0 uk h.q.he.2 ζ
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exact False.elim (FQ.f2 frk2000 0 d6x0 d7x0 um)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 5 h.q.hL d0x1 h.q.hi h.cz h.q.hc h.pay.pos d0x2 d5x0 z0x1 d7x0 z0x0 h.bi d1x0 uk um h.q.he.2 ζ
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 d1x0 ve h.q.hL d0x1 h.q.hi h.pay.pole.1 h.cz d2x0 h.q.hc h.pay.pos d1x3 d0x2 z0x1 z0x0 h.bi d1x5 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 d1x0 ve h.q.hL d0x1 h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d0x2 kz z0x1 z0x0 h.bi d2x1 d1x5 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos d0x1 h.q.hX d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 9 ez d0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut z0x1 d0x0 h.bi uk ζ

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 21 z0x1 d1x1 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX h.q.hK d0x0 cm h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 22 z0x1 h.so h.q.hv.2 uv h.q.hL d1x0 h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX d1x2 d0x0 cm h.bi h.q.he.2 ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 1 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX z0x0 cm h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 2 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX d1x2 z0x0 cm h.bi h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 23 z0x0 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz d1x0 h.pay.pos hg z0x1 d2x2 d0x0 cm h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 0 z0x0 d2x1 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos z0x1 h.q.hX d3x2 d1x0 d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 1 z0x0 d2x0 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos z0x1 h.q.hX d3x2 d2x1 d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 2 z0x0 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos z0x1 h.q.hX d3x2 d2x0 d2x1 d0x0 h.bi h.q.he.2 ζ
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 3 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz d1x0 h.q.ha h.q.hv.1 h.pay.pos hg z0x1 d2x2 cm h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 4 z0x0 d2x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 h.q.hX d3x2 d1x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 5 z0x0 d2x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 h.q.hX d3x2 d2x1 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 6 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 h.q.hX d3x2 d2x0 d2x1 h.bi h.q.he.2 ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 3 her h.so uv h.q.hi h.pay.pole.1 h.cz d0x1 un h.pay.pos h.q.hX d1x2 z0x0 z0x2 cm h.bi gr h.q.he.2 ζ
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 0 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 0 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 7 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hX d1x1 d0x0 z0x2 cm h.bi gr h.q.he.2 hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 8 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hX z0x2 d0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 9 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz z0x1 h.q.hX d0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ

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
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 0 hk h.so av hX h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x1 wax1 d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 10 hk h.so ie uv hX h.q.hi h.pay.pole.1 h.cz hL h.q.hc h.pay.pos hg d3x1 wax1 d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 1 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 1 hk h.so av h.q.hi h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 11 hk h.so ie uv h.q.hi h.pay.pole.1 h.cz wax2 h.q.hc h.pay.pos hg d3x3 wax1 wax3 d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 2 hk h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 d2x3 d0x0 wax3 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 12 g0x0 hk h.so h.q.hv.2 h.cz h.q.hc h.pay.pos wax2 wax1 ut d3x3 wax3 d0x0 d4x0 h.bi d5x0 d1x0 h.q.he.2 ζ
       ·rcases step53 T (2) with d6x0|d6x0
        ·rcases step53 w (170) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 3 g0x0 hk h.q.hv.2 av uv h.cz h.q.hc wax2 wax1 d3x3 wax3 d5x1 d0x0 d4x0 h.bi d6x0 d1x0 h.q.he.2 d7x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 13 g0x0 hk d7x0 h.so h.q.hv.2 h.cz h.q.hv.1 h.q.hc h.pay.pos d5x0 wax2 wax1 d3x3 wax3 d0x0 d1x0 um h.q.he.2 ζ
        ·rcases step53 w (170) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 4 g0x0 hk ie av uv h.cz h.q.hc h.pay.pos wax2 wax1 d3x3 wax3 d5x1 d0x0 d4x0 h.bi d1x0 h.q.he.2 d7x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 14 g0x0 hk d7x0 d6x0 h.so ie h.cz h.q.hv.1 h.q.hc h.pay.pos wax2 wax1 d3x3 wax3 d0x0 d1x0 um h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 4 g0x0 hk h.so uv h.q.hi h.pay.pole.1 h.cz un h.q.hc h.pay.pos wax2 d4x0 wax1 d3x3 wax3 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 3 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 5 hk h.so av ue h.q.hi h.pay.pole.1 h.cz h.q.ha un h.q.hc h.pay.pos hg d2x2 d0x0 wax2 lmu2 xmu2 h.bi h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 15 g0x0 hk h.so h.q.hv.2 h.cz h.q.hc h.pay.pos d2x2 ut wax1 wax0 wax2 d0x0 h.bi d4x0 d3x0 um h.q.he.2 ζ
      ·rcases step53 w (0) with d6x0|d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 5 g0x0 hk ue h.pay.pole.1 h.cz h.q.hr un h.q.hc h.pay.pos d2x2 wax1 wax0 wax2 h.bi d3x0 re d6x0 ζ
       ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
        ·rcases step53 i (0) with d8x0|d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 6 g0x0 d6x0 h.so h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos d2x2 wax1 hs wax0 wax2 d8x0 h.bi d7x0 h.q.he.2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 7 g0x0 hk d8x0 h.so h.pay.pole.1 h.cz h.q.hc h.pay.pos d2x2 wax1 wax0 wax2 h.bi d3x0 d7x0 h.q.he.2 re ζ
        ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
         ·exact False.elim (FQ.f1 frk1000 0 d7x1 d8x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 16 g0x0 hk h.q.hv.2 ue h.cz h.q.hc h.pay.pos d7x0 d7x2 d2x2 wax1 wax0 wax2 d8x1 h.bi d3x0 uk h.q.he.2 ζ
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 17 g0x0 d3x0 hk h.so h.q.hv.2 h.pay.pole.1 h.cz h.q.hc h.pay.pos d2x2 wax1 wax0 wax2 d0x0 h.bi d4x0 d3x5 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
       ·exact False.elim (FQ.f2 frk2000 1 vr d6x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 8 g0x0 d3x0 hk h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d2x2 d6x0 wax1 wax0 wax2 h.bi d3x5 h.q.he.2 ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20000 0 y y2 h.so av hX h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 xmu2 h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20000 1 hk y y2 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 d0x0 d1x0 cm lmu2 xmu2 xmu h.bi h.q.he.2 ζ
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20000 2 y y2 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha un h.pay.pos g0x0 hs d2x0 d0x0 cm lmu xmu h.bi d1x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 6 hk y y2 h.so ie uv h.q.hi h.pay.pole.1 h.cz h.pay.pos g0x0 d0x0 d2x0 cm lmu2 xmu2 h.bi d1x0 h.q.he.2 ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20000 3 y y2 h.so av ue h.q.hi h.pay.pole.1 h.cz h.q.ha un h.pay.pos g0x0 hs d2x0 d1x1 cm lmu xmu h.bi h.q.he.2 ζ
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 1 d3x0 g0x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 7 hk d3x1 y y2 h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ut d1x0 d1x1 d2x0 xmu2 h.bi h.q.he.2 ζ
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 8 d3x0 hk y y2 h.so h.q.hv.2 h.cz h.pay.pos d3x1 ut d1x0 d1x1 d2x0 xmu2 h.bi d5x0 d4x0 um h.q.he.2 ζ
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 9 d3x0 hk y y2 ue h.pay.pole.1 h.cz h.q.hr un h.pay.pos d3x1 d5x0 d5x1 d1x1 xmu h.bi d4x0 re d6x0 ζ
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 10 d3x0 d6x0 y y2 h.so h.pay.pole.1 h.cz h.q.hv.1 h.pay.pos d3x1 hs d5x0 d5x1 d1x1 xmu d8x0 h.bi d7x0 h.q.he.2 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 11 d3x0 hk d8x0 y y2 h.so h.pay.pole.1 h.cz h.pay.pos d3x1 d5x0 d5x1 d1x1 xmu h.bi d4x0 d7x0 h.q.he.2 re ζ
          ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
           ·exact False.elim (FQ.f1 frk1000 0 d7x1 d8x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20000 4 d3x0 hk y y2 h.q.hv.2 ue h.cz h.pay.pos d7x0 d7x2 d3x1 d5x0 d5x1 d1x1 d8x1 xmu h.bi d4x0 uk h.q.he.2 ζ
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 12 d3x0 d4x0 hk y y2 h.so h.q.hv.2 h.pay.pole.1 h.cz h.pay.pos d3x1 d1x0 d1x1 d2x0 xmu2 h.bi d5x0 d4x5 h.q.he.2 ζ
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (FQ.f2 frk2000 1 vr d6x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 13 d3x0 d4x0 hk y y2 h.so h.q.hi h.pay.pole.1 h.cz h.pay.pos d6x0 d3x1 d5x0 d5x1 d1x1 xmu h.bi d4x5 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 14 hk y y2 h.so uv ue h.q.hi h.cz h.pay.pos rv ut d3x1 d1x0 d1x1 d2x0 cm xmu2 h.bi h.q.he.2 ζ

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
   ·exact False.elim (FQ.f8 frk8000 3 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 4 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 18 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX d0x2 wax2 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 19 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 d0x1 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 20 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut d0x3 h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (358) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 4 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d3x0 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 5 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d3x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 9 wax0 g0x0 d2x0 h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos d0x2 wax2 h.bi d3x0 d1x0 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (179) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 6 wax0 high.eq d3x1 d3x3 hg d4x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 21 wax0 g0x0 d3x1 d3x0 high.eq h.pay.floor ie h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc d0x2 wax2 d4x0 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 22 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos d1x1 d1x2 hg d0x2 wax2 h.bi um h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.modT (by decide) (174) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 23 wax0 g0x0 high.eq lm h.pay.floor av h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 d2x2 d1x1 d4x0 h.bi d3x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 0 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 d2x2 d4x0 h.bi h.q.he.2 high.w2 ζ
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d3x4)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (1653) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 1 wax0 g0x0 high.eq h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 d1x2 ut d0x2 d0x3 h.bi d0x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 2 wax0 g0x0 high.eq d2x0 av h.pay.pole.1 h.cz wax1 un h.q.hc h.q.hX wax2 d1x2 d0x2 d0x3 h.bi h.q.he.2 high.w2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 3 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc d0x1 h.q.hX wax2 d1x2 ut d0x3 h.bi d0x0 d2x0 h.q.he.2 ζ
     ·exact False.elim (FQ.f6 frk6000 1 d2x0 d2x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 4 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 d1x2 ut d0x1 d0x3 h.bi d0x0 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 4 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 d1x2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 5 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc h.q.hX d2x1 y7 wax0 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 6 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX d1x1 y7 ut wax0 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 7 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc h.q.hX d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 8 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 8 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 9 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 h.q.hX d2x1 ge8 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 10 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX d1x1 ut ge8 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 11 g0x0 high.eq lm h.q.hv.2 h.q.hL h.cz h.q.hc wax1 h.q.hX d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 12 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 12 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 13 g0x0 high.eq g0x1 lm h.so av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.q.hX y y2 ut h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 14 g0x0 high.eq lm h.so av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.q.hX y y2 g0x1 ut h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 15 high.eq lm h.so av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.q.hX y y2 ut g0x0 g0x1 h.q.he.2 high.w2 ζ
theorem cashG256x68p6cace8e338:MixRules62 .psi 256 ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147:=by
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
   ·exact False.elim (FQ.f8 frk8000 5 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (130) with d3x0|d3x0
      ·rcases step53 k (63) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 10 z0x0 ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 d3x0 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 h.pay.floor ezr d4x0 av erz ue h.q.hL h.cz h.q.hv.1 h.q.hc d2x1 z0x1 d1x1 h.bi re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d3x0 h.bi hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 13 z0x0 h.pay.floor ezr ez av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 ezr ez erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d3x2 d2x1 d0x0 az h.bi hz.hw ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 18 z0x0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 20 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 21 z0x0 h.q.hv.2 d1x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 22 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 h.limit ζ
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 1 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 ezr erz h.q.hL d5x1 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 3 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 4 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 5 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 7 z0x0 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi d3x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc d2x1 z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 12 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 13 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 14 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 15 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 18 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 19 z0x0 ezr erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 23 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 0 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 2 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 3 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 4 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 15 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 5 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 18 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 6 z0x0 ezr erz h.q.hL d3x1 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 8 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 9 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 10 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 11 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 6 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 12 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 13 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 14 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 15 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 16 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 17 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 18 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 19 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 7 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 20 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 z0x0 d1x1 h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d3x1 z0x0 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 22 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 23 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 1 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 3 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x1 d1x1 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg d0x0 cm h.bi uk h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x1 h.so h.q.hv.2 uv h.q.hL d1x0 h.pay.pole.1 h.cz h.pay.pos hg d1x2 ut d0x0 cm h.bi h.q.he.2 ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 10 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.pay.pos hg z0x0 cm h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 11 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg d1x2 z0x0 cm h.bi h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 z0x0 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg z0x1 d2x2 ut d0x0 cm h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 2 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 z0x0 d2x1 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d1x0 ut d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 8 z0x0 d2x0 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d2x1 ut d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 z0x0 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d0x0 h.bi h.q.he.2 ζ
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 12 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg z0x1 d2x2 cm h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 2 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 13 z0x0 d2x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d1x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 14 z0x0 d2x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d2x1 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 15 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi h.q.he.2 ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 2 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 her h.so h.q.hv.2 uv h.q.hi h.pay.pole.1 h.cz d0x1 h.pay.pos d1x2 z0x0 z0x2 cm h.bi gr h.q.he.2 ζ
    ·exact False.elim (FQ.f3 frk3000 3 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 frk3000 3 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 16 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz d1x1 d0x0 z0x2 cm h.bi gr h.q.he.2 hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 17 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x2 d0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 18 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz z0x1 d0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ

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
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 16 h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x1 wax1 hs d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 19 h.so ie uv h.q.hi h.cz hL h.q.hc h.pay.pos hg d3x1 wax1 ut hs d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 17 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 20 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 3 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 18 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 21 g0x0 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 4 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 19 g0x0 h.so av ue h.q.hi h.pay.pole.1 h.cz un h.q.hc h.pay.pos rv hs d0x0 d2x2 wax2 lmu2 h.bi h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 g0x0 hk ue h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax0 d2x2 wax2 h.bi d3x0 uk re d4x0 ζ
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 12 g0x0 d4x0 h.so h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hs wax0 d2x2 wax2 d6x0 h.bi d5x0 h.q.he.2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 g0x0 hk d6x0 h.so h.pay.pole.1 h.cz h.q.hc h.pay.pos wax0 d2x2 wax2 h.bi d3x0 d5x0 h.q.he.2 re ζ
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d5x1 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 22 g0x0 hk h.q.hv.2 ue h.cz h.q.hc h.pay.pos d5x0 d5x2 wax0 d2x2 wax2 d6x1 h.bi d3x0 uk h.q.he.2 ζ
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 23 g0x0 d3x0 h.so h.q.hv.2 h.pay.pole.1 h.cz h.q.hc h.pay.pos hs wax0 d2x2 wax2 d0x0 h.bi d4x0 d3x5 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 frk2000 1 vr d5x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 14 g0x0 d3x0 h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d5x0 hs wax0 d2x2 wax2 h.bi d3x5 h.q.he.2 ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 15 y2 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 16 y2 y h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 lmu h.bi h.q.he.2 ζ
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 17 hk y2 y h.so h.q.hv.2 av h.q.hi h.pay.pole.1 h.cz un h.pay.pos g0x0 d2x0 d0x0 cm lmu h.bi d1x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 20 y2 y h.so ie uv h.pay.pole.1 h.cz h.pay.pos g0x0 ut hs d0x0 d2x0 cm lmu2 h.bi d1x0 h.q.he.2 ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 18 y2 y h.so av ue h.q.hi h.pay.pole.1 h.cz un h.pay.pos g0x0 rv hs d2x0 d1x1 cm lmu h.bi h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 21 y2 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ut hs d1x0 d1x1 d2x0 cm h.bi h.q.he.2 ζ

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
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 0 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (230) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 7 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d3x0 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 8 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d3x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 1 wax0 g0x0 high.eq d2x0 h.so la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d0x1 wax1 d3x0 d1x0 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 9 wax0 high.eq d3x1 hg d3x3 d4x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 2 wax0 g0x0 d3x1 d3x0 high.eq h.pay.floor ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc d0x1 wax1 d4x0 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 3 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos d1x1 hg d1x2 d0x1 wax1 h.bi um h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 4 wax0 high.eq h.so av la h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x3 wax3 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (179) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 10 wax0 high.eq h.so h.b0 h.q.hv.1 h.q.ha hg d3x0 d2x0)
      ·rcases step53 r (178) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 11 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d4x0)
       ·rcases step53 w (333) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 d0x0 g0x0 d3x0 d4x0 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 d0x2 h.bi d1x0 h.q.he.2 d5x0 ζ
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 12 wax0 d5x0 h.so h.q.hv.2 h.b0 h.q.hv.1 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 16 wax0 g0x0 d2x0 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos d4x0 wax2 d0x2 h.bi d3x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 5 wax0 g0x0 high.eq d2x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 d0x2 h.bi d4x0 d3x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 6 wax0 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d4x1 hg wax2 d0x2 h.bi d3x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 7 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc hg wax2 d0x2 d4x2 d1x0 h.q.he.2 ζ
      ·rcases step53 r (180) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 13 wax0 high.eq d3x1 hg d3x3 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 8 wax0 g0x0 d3x1 d3x0 high.eq d4x0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 d0x2 h.bi d1x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 9 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos d1x1 hg d1x2 wax2 d0x2 h.bi um h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 14 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d4x0 h.q.he.2)
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 T (355) with d6x0|d6x0
         ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
          ·rcases step53 p (286) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·rcases step53 i (0) with d10x0|d10x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 15 wax0 high.eq g0x0 lm h.pay.floor h.q.he.1 high.w5 d10x0 d8x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 10 wax0 g0x0 high.eq lm d10x0 h.cz wax1 h.q.hc d2x2 wax2 d4x0 d1x1 d7x0 d9x0 d3x0 d5x0 h.q.he.2 ζ
            ·rcases step53 p (283) with d10x0|d10x0
             ·rcases step53 a (1) with d11x0|d11x0
              ·exact False.elim (FQ.f12 frk12000 0 wax0 g0x0 high.eq d9x0 ie h.q.hv.1 un d4x0 d1x1 d7x0 h.bi d11x0 d10x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 11 wax0 g0x0 high.eq lm d9x0 d11x0 h.cz wax1 h.q.hc d2x2 wax2 d1x1 d7x0 h.bi d3x0 d5x0 h.q.he.2 ζ
             ·rcases step53 k (212) with d11x0|d11x0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 16 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d11x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 12 wax0 g0x0 high.eq d9x0 d11x0 h.cz wax1 h.q.hc d2x2 wax2 d1x1 d7x0 h.bi d3x0 d5x0 h.q.he.2 d8x0 ζ
           ·rcases step53 b (0) with d9x0|d9x0
            ·rcases splitGap53 h.modT (by decide) (86) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 13 wax0 g0x0 high.eq lm h.q.hi h.cz wax1 h.q.hc d2x2 wax2 d4x0 d1x1 d10x0 d9x0 d3x0 d5x0 h.q.he.2 ζ
             ·rcases step53 a (0) with d11x0|d11x0
              ·rcases step53 k (213) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 14 wax0 g0x0 high.eq h.pay.floor h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d4x0 d1x1 d9x0 d11x0 d12x0 d5x0 high.w2 ζ
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 15 wax0 g0x0 high.eq h.pay.floor d12x0 h.q.hi h.cz wax1 h.q.ha h.q.hc d2x2 wax2 d1x1 d9x0 d3x0 d5x0 h.q.he.2 ζ
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 16 wax0 g0x0 high.eq lm h.pay.floor d11x0 d8x0 h.cz wax1 h.q.hc d2x2 wax2 d1x1 d9x0 d3x0 d5x0 h.q.he.2 ζ
            ·rcases step53 k (212) with d10x0|d10x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 16 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d10x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 17 wax0 g0x0 high.eq d9x0 d10x0 h.cz wax1 h.q.hc d2x2 wax2 d4x0 d1x1 d7x0 h.bi d3x0 d5x0 h.q.he.2 ζ
          ·exact False.elim (FQ.f2 frk2000 5 un d7x0 d6x0)
         ·rcases step53 k (212) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 16 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d7x0)
          ·rcases step53 p (283) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 18 wax0 g0x0 high.eq h.pay.floor d7x0 d6x0 h.cz wax1 h.q.hc d2x2 wax2 d4x0 d9x0 d3x0 d5x0 h.q.he.2 d8x0 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 19 wax0 g0x0 high.eq h.pay.floor d9x0 d7x0 h.cz wax1 h.q.hc d2x2 wax2 d4x0 d1x1 h.bi d3x0 d5x0 h.q.he.2 ζ
           ·rcases step53 b (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 20 wax0 g0x0 high.eq lm h.pay.floor d8x0 d6x0 h.cz wax1 h.q.hc d2x2 wax2 d4x0 d9x0 d3x0 d5x0 h.q.he.2 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 21 wax0 g0x0 high.eq d9x0 d7x0 d8x0 h.cz wax1 h.q.hc d2x2 wax2 d4x0 d1x1 h.bi d3x0 d5x0 h.q.he.2 ζ
        ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 17 lm h.q.hv.2 h.q.hv.1 hg d5x2 d6x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 22 wax0 g0x0 high.eq h.pay.floor h.q.hv.2 ie h.cz wax1 h.q.hc d2x2 wax2 d6x0 high.w5 d1x1 h.bi d3x0 um ζ
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d3x4)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 14 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 23 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc d1x2 wax2 d2x0 ut d0x3 h.bi d0x0 d4x0 d3x0 ζ
       ·rcases step53 p (798) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 0 wax0 g0x0 high.eq h.q.hv.2 d0x1 h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x3 h.bi d0x0 h.q.he.2 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 1 wax0 g0x0 high.eq d4x0 d5x0 h.q.hv.2 h.cz wax1 h.q.hc d1x2 wax2 ut d0x2 h.bi d0x0 d3x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 2 wax0 g0x0 d3x1 d3x0 high.eq h.q.hv.2 h.pay.pole.1 h.cz wax1 h.q.hc d1x2 wax2 d0x3 h.bi d3x5 h.q.he.2 high.w2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (213) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 18 wax0 high.eq g0x0 lm d0x1 d4x0 d2x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 3 wax0 g0x0 high.eq d5x0 h.q.hi h.cz wax1 h.q.ha h.q.hc d1x2 wax2 ut d0x3 d3x0 d0x0 d2x0 h.q.he.2 ζ
       ·exact False.elim (FQ.f3 frk3000 4 d4x0 d0x1 d2x0 h.q.he.2)
      ·exact False.elim (FQ.f4 frk4000 0 d3x0 d0x1 h.bi d2x0 h.q.he.2)
     ·exact False.elim (FQ.f6 frk6000 1 d2x0 d2x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 4 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 4 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 5 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc d2x1 y7 wax0 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 6 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 7 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 8 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 8 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 9 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 d2x1 ge8 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 10 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 11 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 12 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 12 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 13 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 14 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz d0x1 h.q.hv.1 h.pay.pos y2 y ut h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 15 g0x0 high.eq g0x1 lm h.pay.floor h.q.hv.2 av h.q.hL h.cz y2 y d0x0 d2x1 h.bi d3x0 h.q.he.2 high.w2 ζ
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d3x4)
    ·rcases step53 p (373) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 16 g0x0 high.eq g0x1 h.q.hv.2 h.q.hL d1x1 h.cz h.q.hv.1 y2 y d0x0 ut d1x2 d1x3 h.bi d1x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 17 g0x0 high.eq g0x1 d2x0 av h.q.hL h.pay.pole.1 h.cz un y2 y d0x0 d1x2 d1x3 h.bi h.q.he.2 high.w2 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 18 g0x0 high.eq g0x1 lm h.q.hL h.cz h.q.ha d1x1 y2 y d0x0 ut d1x3 h.bi d1x0 d2x0 h.q.he.2 ζ
     ·exact False.elim (FQ.f6 frk6000 1 d2x0 d2x1 h.q.hi d1x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 19 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 19 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 20 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y g0x1 ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 21 d0x0 g0x0 high.eq lm h.so av la h.q.hi h.b0 h.cz d0x1 h.pay.pos y2 y g0x1 ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 22 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha y2 y d0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 23 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos y2 y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
theorem cashG64x68p81fa6ae574:MixRules62 .aux 64 ⟨1688995814,1190708336,-1717758743,538204924,822619383,-1360808307,-71309976,0,273585126,1409424417,27677275,68382929,-740551390,149144080,49597733,38608008,5942498⟩ 24857330:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 17 z0x0 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz z0x1 z0x2 z0x3 d0x3 un h.q.hc h.pay.pos h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 z0x0 ezr h.so erz ue h.q.hi h.pay.pole.1 z0x1 z0x2 z0x3 un h.q.hc h.pay.pos d0x3 d0x4 h.bi ζ
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 0 z0x0 d2x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX z0x1 d0x1 ut az h.bi d1x0 ζ
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 1 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX z0x1 d0x1 d2x0 h.bi h.limit d3x1 h.q.he.2 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 2 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 4 z0x0 ezr h.q.hv.2 erz h.q.hL d4x1 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX z0x1 d0x1 h.bi h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 5 z0x0 h.q.hv.2 d3x2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 6 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 8 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX z0x1 d0x1 d3x3 h.bi d5x0 d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 10 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 11 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 12 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 13 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX z0x1 d0x1 d3x3 h.bi d4x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 14 z0x0 ez d3x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 ζ
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d1x0)
         ·exact False.elim (FQ.f3 frk3000 0 d3x1 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 15 z0x0 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 d7x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 z0x0 ez h.q.hv.2 erz h.q.hL d7x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 18 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 19 z0x0 erz h.q.hL d6x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 d7x0 d5x0 re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 z0x0 ez h.q.hv.2 erz h.q.hL d7x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 z0x0 ez h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 21 z0x0 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 22 z0x0 erz h.q.hL d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 d7x0 d5x0 re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 z0x0 ez h.q.hv.2 erz h.q.hL d7x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 z0x0 ez h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 23 z0x0 erz h.q.hL d6x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 d7x0 d5x0 re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 z0x0 ez h.q.hv.2 erz h.q.hL d7x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 z0x0 ez h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 0 d0x0 d5x1 d5x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz d4x0 h.q.hc vr h.q.hX z0x1 d0x1 d3x3 h.bi d5x5 ζ
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 1 z0x0 ezr h.q.hL d5x0 h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 h.bi h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 2 z0x0 ezr ue h.q.hL d5x1 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 h.bi h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 3 z0x0 ezr h.q.hL d5x0 h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 h.bi d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 4 z0x0 ezr ue h.q.hL d5x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 h.bi h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 5 z0x0 ezr ue h.q.hL d5x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 h.bi h.limit d4x0 ζ
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 6 z0x0 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 7 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 8 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 9 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 10 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 11 z0x0 ezr erz h.q.hL d4x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 12 z0x0 ez erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 13 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 9 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 10 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 14 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 15 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 12 z0x0 ez erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 13 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 9 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 10 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 16 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 12 z0x0 ez erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 13 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut d3x3 h.bi d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 9 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 10 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 ut h.bi d1x0 h.limit ζ
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 17 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d0x1 d2x1 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 18 z0x0 h.pay.floor ezr ez erz h.q.hL h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 h.q.hX z0x1 d0x2 rb h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 19 z0x0 ez h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX d1x1 z0x1 ut rb h.bi d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 19 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX d2x1 z0x1 d1x1 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 10 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 20 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hc z0x1 h.q.hX d2x1 z0x0 d1x1 h.bi re hz.hw ζ
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 21 ezr ez av erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 h.q.hX d1x1 z0x0 d0x0 h.bi ζ
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 2 ez kwz h.q.hv.1 z0x0 d3x0)
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d2x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (16) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 d0x0 h.so h.q.hL d0x1 h.q.hi h.cz h.q.hc h.pay.pos d0x2 d3x0 ut z0x1 h.bi d2x0 d1x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 22 d0x0 d6x0 h.q.hL d0x1 h.q.hi h.cz h.q.hc h.pay.pos d0x2 ut z0x1 d5x0 h.bi d2x0 ay d1x0 d4x1 h.q.he.2 ζ
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 21 d0x0 h.q.hL d0x1 kwz h.q.hi h.cz h.q.hc h.pay.pos d0x2 d3x0 ut z0x1 h.bi d2x0 d1x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 22 ez d6x0 h.so h.q.hL d0x1 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos d0x2 ut z0x1 z0x0 d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 22 h.so d4x1 d4x2 h.q.hL d0x1 h.q.hi h.cz h.q.hc h.pay.pos d0x2 ut z0x1 z0x0 h.bi d2x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 23 h.so d4x1 d4x2 h.q.hL d0x1 h.q.hi h.cz h.q.hc d0x2 ut z0x1 z0x0 d4x3 h.bi d2x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 22 h.so d4x1 d4x2 h.q.hL d0x1 h.q.hi h.cz h.q.hc h.pay.pos d0x2 ut z0x1 z0x0 h.bi d2x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 0 h.so d4x1 d4x2 h.q.hL d0x1 h.q.hi h.cz h.q.hc d0x2 ut z0x1 z0x0 d4x3 h.bi d2x0 d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 1 ez h.so d4x1 d4x2 h.q.hL d0x1 h.cz h.q.hc d0x2 ut z0x1 z0x0 d4x3 h.bi d2x0 d1x0 h.q.he.2 ζ
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exact False.elim (FQ.f6 frk6000 2 ez kwz h.q.hv.1 z0x0 d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 frk2000 6 d2x0 d5x0 d3x0)
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 d0x0 h.q.hL d0x1 kwz h.q.hi h.cz h.q.hc h.pay.pos d0x2 d4x0 z0x1 d5x0 h.bi d1x0 d3x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 0 ez d6x0 h.so h.q.hL d0x1 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos d0x2 z0x1 d5x0 z0x0 d3x0 h.q.he.2 ζ
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exact False.elim (FQ.f1 frk1000 0 d2x0 d4x0)
       ·rcases splitGap53 h.q.hp (by decide) (7) with d5x0|d5x0
        ·exact False.elim (FQ.f6 frk6000 2 ez kwz h.q.hv.1 z0x0 d5x0)
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 2 h.q.hL d0x1 h.q.hi h.cz h.q.hc d3x0 d3x2 d0x2 d5x0 z0x1 z0x0 d4x1 h.bi d6x0 d1x0 uk h.q.he.2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 1 d6x0 h.q.hL d0x1 h.q.hi h.cz h.q.hc h.pay.pos d0x2 d5x0 z0x1 h.bi d1x0 uk um h.q.he.2 ζ
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 2 d1x0 ve h.q.hL d0x1 h.q.hi h.pay.pole.1 h.cz d2x0 h.q.hc h.pay.pos d1x3 d0x2 z0x1 z0x0 h.bi d1x5 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 d1x0 ve h.q.hL d0x1 h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d0x2 kz z0x1 z0x0 h.bi d2x1 d1x5 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 4 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos d0x1 h.q.hX d0x2 kz ut z0x1 z0x0 h.bi uk ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 ez d0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut z0x1 d0x0 h.bi uk ζ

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 3 z0x1 d1x1 h.q.hv.2 ie uv h.q.hL h.q.hi h.cz h.pay.pos hg h.q.hX ut d0x0 cm h.bi uk ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 4 z0x1 h.so h.q.hv.2 ie uv h.q.hL d1x0 h.q.hi h.cz h.pay.pos hg h.q.hX d1x2 ut d0x0 cm h.bi ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 23 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg h.q.hX z0x0 cm h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 0 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg h.q.hX d1x2 z0x0 cm h.bi ζ
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 5 z0x0 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz d0x0 h.pay.pos hg z0x1 d1x2 ut d2x0 cm h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 1 z0x0 d2x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz d0x0 h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x1 d1x2 cm h.bi ζ
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 3 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 6 z0x0 d2x1 h.so h.q.hv.2 ie uv h.q.hL h.q.hi h.cz h.pay.pos z0x1 h.q.hX d3x2 d0x0 ut d1x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 7 z0x0 d2x0 h.so h.q.hv.2 ie uv h.q.hL h.q.hi h.cz h.pay.pos z0x1 h.q.hX d3x2 d2x1 ut d1x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 8 z0x0 h.so h.q.hv.2 ie uv h.q.hL h.q.hi h.cz h.pay.pos z0x1 h.q.hX d3x2 ut d2x0 d2x1 d1x0 h.bi ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 3 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 2 z0x0 d2x1 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 h.q.hX d3x2 d0x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 3 z0x0 d2x0 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 h.q.hX d3x2 d2x1 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 4 z0x0 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 h.q.hX d3x2 d2x0 d2x1 h.bi ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 5 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 9 h.so h.q.hv.2 ie uv h.q.hi h.cz d0x1 h.pay.pos hg h.q.hX d1x2 z0x0 ut d2x0 z0x2 cm h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 5 d2x0 ie av h.q.hi h.pay.pole.1 h.cz d0x1 un h.q.he.1 h.pay.pos hg h.q.hX d1x2 z0x0 z0x2 cm h.bi ef ζ
    ·exact False.elim (FQ.f3 frk3000 6 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 frk3000 6 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 6 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.cz h.q.hX d1x1 ut d0x0 z0x2 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 7 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.cz h.q.hX z0x2 d0x1 ut z0x0 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 8 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.cz z0x1 h.q.hX d0x1 ut z0x0 cm h.bi gr hw ζ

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
    ·obtain ⟨d2x0,d2x1⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 19 hk h.so av hX h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x1 wax1 d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 9 hk h.so h.q.hv.2 ie uv hX h.pay.pole.1 h.cz hL h.q.hc h.pay.pos hg d3x1 wax1 ut d0x0 h.bi d3x0 ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 7 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 20 hk h.so av h.q.hi h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 10 hk h.so h.q.hv.2 ie uv h.pay.pole.1 h.cz wax2 h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut d0x0 h.bi d3x0 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 8 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 21 hk h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax2 wax1 d2x3 d0x0 wax3 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 11 g0x0 hk h.so h.q.hv.2 h.cz h.q.hc h.pay.pos wax2 wax1 ut d3x3 wax3 d0x0 d4x0 h.bi d5x0 d1x0 h.q.he.2 ζ
       ·rcases step53 w (21) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 22 g0x0 hk h.q.hv.2 av h.cz h.q.hc h.pay.pos wax2 wax1 d3x3 wax3 d5x1 d0x0 d4x0 h.bi d1x0 um h.q.he.2 d6x0 ζ
        ·exact False.elim (FQ.f5 frk5000 0 d6x0 h.q.hv.2 h.q.hv.1 hs d4x0 h.q.he.2)
      ·rcases step53 k (10) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 10 g0x0 hk h.so ie h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos wax2 d4x0 wax1 ut d3x3 wax3 d5x0 um ζ
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 11 g0x0 hk d5x0 h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d4x0 wax1 ut d3x3 wax3 h.bi d7x0 d6x0 ζ
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d8x0)
          ·rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 12 g0x0 hk d5x0 d7x2 av h.q.hi h.cz h.q.he.1 h.q.hc wax2 d4x0 wax1 d3x3 wax3 d9x0 h.bi d6x0 um ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 12 g0x0 hk d5x0 h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d4x0 wax1 d3x3 d9x0 wax3 h.bi d6x0 um ζ
        ·have vr:=hv d6x0
         exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 13 g0x0 d6x0 hk h.so ie h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 d4x0 wax1 d3x3 wax3 h.bi d6x5 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 9 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 23 g0x0 hk h.so av h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.pay.pos d2x2 rv ur d0x0 wax2 lmu2 xmu2 h.bi ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 14 g0x0 hk h.so h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.pay.pos d2x2 rv ur wax1 wax0 wax2 h.bi ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20000 5 hk y y2 h.so av hX h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 d0x0 d1x0 cm lmu2 xmu2 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20000 6 hk y y2 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 d0x0 d1x0 cm lmu2 xmu2 xmu h.bi ζ
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20000 7 hk y y2 h.so av h.q.hi h.cz h.q.ha un h.q.he.1 h.pay.pos g0x0 ut d2x0 d0x0 cm lmu xmu h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19001 0 hk y y2 h.so h.q.hv.2 ie uv h.pay.pole.1 h.cz h.pay.pos g0x0 ut d0x0 d2x0 cm lmu2 xmu2 h.bi d1x0 ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20000 8 hk y y2 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha un h.q.he.1 h.pay.pos g0x0 ur d2x0 d0x0 cm lmu xmu h.bi ζ
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 3 d3x0 g0x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19001 1 hk d3x1 y y2 h.so h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos g0x0 rv ur d1x0 d1x1 d2x0 xmu2 h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19001 2 d3x0 hk y y2 h.so h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos d3x1 rv ur d1x0 d1x1 d2x0 xmu2 h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19001 3 hk y y2 h.so ie h.q.hi h.pay.pole.1 h.cz h.pay.pos rv ur ut d3x1 d1x0 d2x0 d0x0 cm xmu h.bi ζ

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
   ·exact False.elim (FQ.f8 frk8000 11 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 12 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 13 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX d0x2 wax2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 14 wax0 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg h.q.hX wax1 d0x1 h.bi ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 15 wax0 high.eq h.so av wax2 h.q.hi h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax3 d0x3 h.bi ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exact False.elim (FQ.f8 frk8000 13 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 16 wax0 high.eq d2x0 av la h.q.hL h.b0 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ut d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 17 wax0 g0x0 high.eq h.so ie av h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos d0x2 wax2 d1x0 ut h.bi ζ
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 18 wax0 g0x0 high.eq lm h.pay.floor ie av uv h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 d0x2 d2x1 h.bi high.w2 ζ
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·exact False.elim (FQ.f6 frk6000 3 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
     ·rcases step53 r (42) with d3x0|d3x0
      ·exact False.elim (FQ.f5 frk5000 1 high.eq d1x1 h.q.ha hg d2x0 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (185) with d5x0|d5x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
         ·rcases step53 p (158) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 19 wax0 high.eq g0x0 h.q.hv.2 d1x1 h.q.hv.1 d1x3 d6x0 h.q.he.2 d7x0)
          ·rcases step53 k (53) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 19 wax0 g0x0 high.eq d7x0 d3x0 h.cz wax1 h.q.hc h.q.hX wax2 d0x2 ut d1x2 d6x0 h.bi d1x0 d4x0 d8x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 20 d0x0 g0x0 d8x0 h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 d0x2 ut d1x3 d6x0 h.bi d1x0 d4x0 h.q.he.2 d5x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 21 wax0 g0x0 high.eq ie d1x1 h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 d0x2 d6x0 ut d1x3 h.bi d1x0 d4x0 ζ
        ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 22 wax0 g0x0 high.eq d5x0 d3x0 h.cz wax1 h.q.hc h.q.hX wax2 d0x2 ut d1x2 d1x3 d6x0 h.bi d1x0 d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18002 23 wax0 g0x0 high.eq d5x0 d1x1 h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 d0x2 d6x0 ut h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 0 wax0 g0x0 d4x1 d4x0 high.eq h.q.hv.2 ie h.pay.pole.1 h.cz wax1 h.q.hc h.q.hX wax2 d0x2 d1x3 h.bi d4x5 high.w2 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 k (53) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 20 wax0 high.eq g0x0 lm d1x1 d2x0 d4x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 1 wax0 g0x0 high.eq d4x0 h.q.hi h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 d0x2 ut d1x3 d3x0 d1x0 d2x0 h.q.he.2 ζ
      ·exact False.elim (FQ.f4 frk4000 0 d3x0 d1x1 h.bi d2x0 h.q.he.2)
     ·exact False.elim (FQ.f6 frk6000 1 d2x0 d2x1 h.q.hi d1x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 2 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.q.hX wax2 d0x2 ut d1x1 d1x3 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 2 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.q.hX wax2 d0x2 ut d1x1 d1x3 h.bi d1x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 3 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz h.q.hc h.q.hX d2x1 y7 wax0 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 4 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.hc h.q.hX d1x1 y7 ut wax0 d0x2 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 5 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc h.q.hX d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 6 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 6 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 7 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz h.q.hc wax1 h.q.hX d2x1 ge8 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 8 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.hc wax1 h.q.hX d1x1 ut ge8 d0x2 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 9 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 h.q.hX d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 10 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 h.q.hX d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 10 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 h.q.hX d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 11 g0x0 high.eq g0x1 lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos h.q.hX y y2 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 12 g0x0 high.eq lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos h.q.hX y y2 g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk18003 13 high.eq lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos h.q.hX y y2 g0x0 g0x1 h.bi high.w2 ζ
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
