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
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr10:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr14:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr15:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1734708982 (.sub (.v 0) (.v 1))) (.mul 1175492085 (.v 1))) (.mul (-1643753933) (.v 2))) (.mul 390097254 (.v 3))) (.mul 958865701 (.sub (.v 4) (.v 5)))) (.mul (-514571812) (.v 6))) (.mul (-343501516) (.sub (.v 7) (.v 5)))) (.mul 92622134 (.v 8))) (.mul 27461387 (.v 9))) (.mul 40756444 (.v 10))) (.mul 100 (.v 11))) (.mul 18872519 (.v 12))) (.mul 34686396 (.v 13))) (.mul 46789896 (.v 14))) (.k 0)
private noncomputable def fr16:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def fr18:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 256)
private noncomputable def fr19:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr20:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr21:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr23:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr24:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr25:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr26:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr27:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fr28:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr29:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr30:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr31:FQ.R:=.le (.k (-256)) (.v 12)
private noncomputable def fr32:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr33:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def fr34:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def fr35:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr36:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr37:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr38:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr39:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr40:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr41:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr42:FQ.R:=.le (.add (.sub (.v 2) (.mul 2 (.v 1))) (.k 1)) (.v 0)
private noncomputable def fr43:FQ.R:=.le (.v 0) (.sub (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr44:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr45:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr46:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr47:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr48:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr49:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr54:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr56:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr58:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr60:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr61:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr64:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr65:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr66:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr67:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr68:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr69:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr70:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr71:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr72:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr73:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr74:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr75:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def fr76:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr77:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-256))
private noncomputable def fr78:FQ.R:=.le (.k (-256)) (.v 13)
private noncomputable def fr79:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr80:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def fr81:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr82:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr83:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr84:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def fr85:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr86:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr87:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr88:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def fr89:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr90:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1734708982 (.sub (.v 0) (.v 1))) (.mul 1175492085 (.v 1))) (.mul (-1643753933) (.v 2))) (.mul 390097254 (.v 3))) (.mul 958865701 (.sub (.v 4) (.v 5)))) (.mul (-514571812) (.v 6))) (.mul (-343501516) (.sub (.v 7) (.v 5)))) (.mul 92622134 (.v 8))) (.mul 5000 (.v 6))) (.mul 27461387 (.v 9))) (.mul 40756444 (.v 10))) (.mul (-460282642) (.v 11))) (.mul 100 (.v 12))) (.mul 18872519 (.v 13))) (.mul 34686396 (.v 14))) (.mul 46789896 (.v 15))) (.k 0)
private noncomputable def fr91:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr92:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr93:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr94:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr95:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fr96:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def fr97:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fr98:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr99:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 256))
private noncomputable def fr100:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr101:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr102:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr103:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr104:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr105:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr106:FQ.R:=.le (.k (-256)) (.v 14)
private noncomputable def fr107:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def fr108:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr109:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr110:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fr111:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr112:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr113:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def fr114:FQ.R:=.le (.mul 1 (.k 256)) (.v 15)
private noncomputable def fr115:FQ.R:=.le (.mul 2 (.k 256)) (.v 13)
private noncomputable def fr116:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def fr117:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def fr118:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def fr119:FQ.R:=.le (.mul 6 (.k 256)) (.v 15)
private noncomputable def fr120:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def fr121:FQ.R:=.le (.v 16) (.mul 3 (.k 256))
private noncomputable def fr122:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def fr123:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr124:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr126:FQ.R:=.le (.mul 3 (.k 256)) (.v 14)
private noncomputable def fr127:FQ.R:=.le (.mul 4 (.k 256)) (.v 13)
private noncomputable def fr128:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr129:FQ.R:=.le (.mul 2 (.k 256)) (.v 11)
private noncomputable def fr130:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def fr131:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 256))) (.v 14)
private noncomputable def fr132:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr133:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def fr134:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 14)
private noncomputable def fr135:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 256))
private noncomputable def fr136:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr137:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr138:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr139:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr140:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fr141:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 256))
private noncomputable def fr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 256))
private noncomputable def fr143:FQ.R:=.le (.v 4) (.k 255)
private noncomputable def fr144:FQ.R:=.le (.add (.k 255) (.k 1)) (.v 4)
private noncomputable def fr145:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr146:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fr147:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 256))
private noncomputable def fr148:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr149:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr150:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def fr151:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 256))
private noncomputable def fr152:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def fr153:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr154:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr155:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 256))
private noncomputable def fr156:FQ.R:=.le (.v 4) (.k 179)
private noncomputable def fr157:FQ.R:=.le (.v 4) (.k 178)
private noncomputable def fr158:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def fr159:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr160:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def fr161:FQ.R:=.le (.mul 0 (.k 256)) (.v 15)
private noncomputable def fr162:FQ.R:=.le (.v 7) (.k 333)
private noncomputable def fr163:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 5)
private noncomputable def fr164:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 4)
private noncomputable def fr165:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr166:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr167:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 256))
private noncomputable def fr169:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr170:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr171:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def fr172:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr173:FQ.R:=.le (.v 1) (.k 180)
private noncomputable def fr174:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def fr176:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr177:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr178:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr179:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr180:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def fr181:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def fr182:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr183:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr184:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr185:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 215))
private noncomputable def fr186:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def fr187:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr188:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr189:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 4)
private noncomputable def fr190:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr191:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 85))
private noncomputable def fr192:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr193:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr194:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 1)
private noncomputable def fr195:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 213))
private noncomputable def fr196:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 7)
private noncomputable def fr197:FQ.R:=.le (.mul 4 (.add (.k 213) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr198:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr199:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr200:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr201:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr202:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr203:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr204:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def fr205:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fr206:FQ.R:=.le (.mul 4 (.add (.k 215) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr207:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr208:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr209:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 216))
private noncomputable def fr210:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def fr211:FQ.R:=.eq (.v 9) (.k 256)
private noncomputable def fr212:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def fr213:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 5))
private noncomputable def fr214:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def fr215:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 7)
private noncomputable def fr216:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 216))
private noncomputable def fr217:FQ.R:=.le (.v 10) (.k 1)
private noncomputable def fr218:FQ.R:=.le (.v 7) (.k 795)
private noncomputable def fr219:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr220:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr221:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr222:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr223:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def fr224:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr225:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr226:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr227:FQ.R:=.le (.v 2) (.k 276)
private noncomputable def fr228:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 256))
private noncomputable def fr229:FQ.R:=.le (.add (.k 276) (.k 1)) (.v 3)
private noncomputable def fr230:FQ.R:=.le (.v 9) (.k 795)
private noncomputable def fr231:FQ.R:=.le (.mul 4 (.add (.k 216) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr232:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 217))
private noncomputable def fr233:FQ.R:=.le (.mul 4 (.add (.k 217) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr234:FQ.R:=.le (.v 1) (.k 871)
private noncomputable def fr235:FQ.R:=.le (.add (.k 871) (.k 1)) (.v 10)
private noncomputable def fr236:FQ.R:=.le (.add (.k 795) (.k 1)) (.v 9)
private noncomputable def fr237:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr238:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5))
private noncomputable def fr239:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr240:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr241:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr242:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 213))
private noncomputable def fr243:FQ.R:=.le (.v 2) (.k 277)
private noncomputable def fr244:FQ.R:=.le (.v 7) (.k 817)
private noncomputable def fr245:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def fr246:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr247:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 213))
private noncomputable def fr248:FQ.R:=.le (.v 9) (.k 817)
private noncomputable def fr249:FQ.R:=.le (.v 3) (.k 277)
private noncomputable def fr250:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr251:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def fr252:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def fr253:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 1))
private noncomputable def fr254:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 5)
private noncomputable def fr255:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr256:FQ.R:=.le (.v 2) (.k 172)
private noncomputable def fr257:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def fr258:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr259:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 4))
private noncomputable def fr260:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr261:FQ.R:=.le (.v 0) (.k 170)
private noncomputable def fr262:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr263:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr264:FQ.R:=.le (.v 9) (.k 2078)
private noncomputable def fr265:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr266:FQ.R:=.le (.add (.k 2078) (.k 1)) (.v 9)
private noncomputable def fr267:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr268:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr269:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr270:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr271:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr272:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr273:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr274:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr275:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr276:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr277:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr278:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr279:FQ.R:=.eq (.v 11) (.mul 2 (.k 256))
private noncomputable def fr280:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr281:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 256))
private noncomputable def fr282:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 256))
private noncomputable def fr283:FQ.R:=.le (.mul 11 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr284:FQ.R:=.eq (.v 11) (.mul 3 (.k 256))
private noncomputable def fr285:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr286:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 256))
private noncomputable def fr287:FQ.R:=.eq (.v 4) (.mul 3 (.k 256))
private noncomputable def fr288:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 255))
private noncomputable def fr289:FQ.R:=.le (.mul 2 (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr290:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 256))
private noncomputable def fr291:FQ.R:=.le (.mul 17 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr292:FQ.R:=.le (.mul 4 (.k 256)) (.v 8)
private noncomputable def fr293:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1566444763 (.sub (.v 0) (.v 1))) (.mul 1231609945 (.v 1))) (.mul (-1696843493) (.v 2))) (.mul 363079448 (.v 3))) (.mul 1029570447 (.sub (.v 4) (.v 5)))) (.mul (-1392633895) (.v 6))) (.mul (-115391810) (.sub (.v 7) (.v 5)))) (.mul 248892663 (.v 8))) (.mul 28255695 (.v 9))) (.mul 41628075 (.v 10))) (.mul 100 (.v 11))) (.mul 54046862 (.v 12))) (.mul 21477819 (.v 13))) (.mul 14423976 (.v 14))) (.k 0)
private noncomputable def fr294:FQ.R:=.le (.k 256) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr295:FQ.R:=.le (.k 256) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr296:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr297:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 130))
private noncomputable def fr298:FQ.R:=.le (.v 3) (.k 63)
private noncomputable def fr299:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 3)
private noncomputable def fr300:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr301:FQ.R:=.le (.mul 4 (.add (.k 130) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr302:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def fr303:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr304:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr305:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr306:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-256))
private noncomputable def fr307:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 31))
private noncomputable def fr308:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr309:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 256 (.k (-2)))
private noncomputable def fr310:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr311:FQ.R:=.le (.mul 256 (.add (.k (-2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr312:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr313:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-256))
private noncomputable def fr314:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr315:FQ.R:=.le (.v 7) (.k (-1))
private noncomputable def fr316:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr317:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr318:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr319:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr320:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr321:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr322:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def fr323:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def fr324:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 2))
private noncomputable def fr325:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr326:FQ.R:=.le (.mul 4 (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr327:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 3))
private noncomputable def fr328:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr329:FQ.R:=.le (.mul 4 (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr330:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def fr331:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def fr332:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 3))
private noncomputable def fr333:FQ.R:=.le (.mul 4 (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr334:FQ.R:=.le (.add (.v 16) (.mul 2 (.v 11))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr335:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 256))) (.v 15)
private noncomputable def fr336:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1566444763 (.sub (.v 0) (.v 1))) (.mul 1231609945 (.v 1))) (.mul (-1696843493) (.v 2))) (.mul 363079448 (.v 3))) (.mul 1029570447 (.sub (.v 4) (.v 5)))) (.mul (-1392633895) (.v 6))) (.mul (-115391810) (.sub (.v 7) (.v 5)))) (.mul 248892663 (.v 8))) (.mul 2245028980 (.v 6))) (.mul 28255695 (.v 9))) (.mul 41628075 (.v 10))) (.mul (-713334192) (.v 11))) (.mul 100 (.v 12))) (.mul 54046862 (.v 13))) (.mul 21477819 (.v 14))) (.mul 14423976 (.v 15))) (.k 0)
private noncomputable def fr337:FQ.R:=.le (.sub (.add (.mul 2 (.v 11)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr338:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr339:FQ.R:=.le (.mul (-15) (.k 256)) (.v 15)
private noncomputable def fr340:FQ.R:=.le (.mul (-10) (.k 256)) (.v 15)
private noncomputable def fr341:FQ.R:=.le (.mul 30 (.k 256)) (.v 15)
private noncomputable def fr342:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 5 (.v 17))) (.v 15)
private noncomputable def fr343:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 5 (.v 16))) (.v 15)
private noncomputable def fr344:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def fr345:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def fr346:FQ.R:=.le (.mul 2 (.k 256)) (.v 0)
private noncomputable def fr347:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr348:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr349:FQ.R:=.le (.mul (-13) (.k 256)) (.v 15)
private noncomputable def fr350:FQ.R:=.le (.v 3) (.k 165)
private noncomputable def fr351:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def fr352:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def fr353:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr354:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def fr355:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 87))
private noncomputable def fr356:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def fr357:FQ.R:=.le (.mul 4 (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr358:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 88))
private noncomputable def fr359:FQ.R:=.le (.mul 4 (.add (.k 88) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr360:FQ.R:=.le (.mul 4 (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr361:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 256))
private noncomputable def fr362:FQ.R:=.le (.v 2) (.k 213)
private noncomputable def fr363:FQ.R:=.le (.v 7) (.k 304)
private noncomputable def fr364:FQ.R:=.le (.v 8) (.k 340)
private noncomputable def fr365:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fr366:FQ.R:=.le (.v 10) (.k 340)
private noncomputable def fr367:FQ.R:=.le (.v 9) (.k 304)
private noncomputable def fr368:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def fr369:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 9)
private noncomputable def fr370:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr371:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def fr372:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr373:FQ.R:=.le (.mul (-9) (.k 256)) (.v 15)
private noncomputable def fr374:FQ.R:=.le (.mul 4 (.k 256)) (.v 11)
private noncomputable def fr375:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1731242079 (.sub (.v 0) (.v 1))) (.mul 1176648334 (.v 1))) (.mul (-1644847786) (.v 2))) (.mul 389837557 (.v 3))) (.mul 960025521 (.sub (.v 4) (.v 5)))) (.mul (-1349847078) (.v 6))) (.mul (-337864643) (.sub (.v 7) (.v 5)))) (.mul 88595797 (.v 8))) (.mul 27477753 (.v 9))) (.mul 41094374 (.v 10))) (.mul 3345678127 (.v 11))) (.mul 19233006 (.v 12))) (.mul 36643033 (.v 13))) (.mul 46410039 (.v 14))) (.k 0)
private noncomputable def fr376:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def fr377:FQ.R:=.le (.mul 0 (.k 512)) (.v 14)
private noncomputable def fr378:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 512)
private noncomputable def fr379:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def fr380:FQ.R:=.le (.k (-512)) (.v 12)
private noncomputable def fr381:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def fr382:FQ.R:=.le (.mul (-3) (.k 512)) (.v 14)
private noncomputable def fr383:FQ.R:=.le (.mul 2 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr384:FQ.R:=.le (.mul (-6) (.k 512)) (.v 14)
private noncomputable def fr385:FQ.R:=.le (.mul 2 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr386:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-512))
private noncomputable def fr387:FQ.R:=.le (.k (-512)) (.v 13)
private noncomputable def fr388:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def fr389:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr390:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def fr391:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr392:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def fr393:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1731242079 (.sub (.v 0) (.v 1))) (.mul 1176648334 (.v 1))) (.mul (-1644847786) (.v 2))) (.mul 389837557 (.v 3))) (.mul 960025521 (.sub (.v 4) (.v 5)))) (.mul (-1349847078) (.v 6))) (.mul (-337864643) (.sub (.v 7) (.v 5)))) (.mul 88595797 (.v 8))) (.mul 5000 (.v 6))) (.mul 27477753 (.v 9))) (.mul 41094374 (.v 10))) (.mul (-465315356) (.v 11))) (.mul 3345678127 (.v 12))) (.mul 19233006 (.v 13))) (.mul 36643033 (.v 14))) (.mul 46410039 (.v 15))) (.k 0)
private noncomputable def fr394:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def fr395:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def fr396:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def fr397:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 512))
private noncomputable def fr398:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def fr399:FQ.R:=.le (.v 3) (.k 256)
private noncomputable def fr400:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 3)
private noncomputable def fr401:FQ.R:=.le (.add (.mul 2 (.v 3)) (.v 4)) (.add (.v 2) (.v 0))
private noncomputable def fr402:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr403:FQ.R:=.le (.k 512) (.v 3)
private noncomputable def fr404:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 256))
private noncomputable def fr405:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr406:FQ.R:=.le (.v 2) (.v 0)
private noncomputable def fr407:FQ.R:=.le (.mul 2 (.add (.k 256) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr408:FQ.R:=.eq (.v 11) (.mul 2 (.k 512))
private noncomputable def fr409:FQ.R:=.eq (.v 11) (.mul 3 (.k 512))
private noncomputable def fr410:FQ.R:=.le (.mul 4 (.k 512)) (.v 11)
private noncomputable def fr411:FQ.R:=.le (.mul 4 (.k 512)) (.v 8)
private noncomputable def fr412:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 512))
private noncomputable def fr413:FQ.R:=.le (.add (.mul 2 (.v 3)) (.v 4)) (.add (.v 2) (.v 1))
private noncomputable def fr414:FQ.R:=.le (.v 1) (.k 513)
private noncomputable def fr415:FQ.R:=.le (.add (.k 513) (.k 1)) (.v 0)
private noncomputable def fr416:FQ.R:=.le (.mul 3 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr417:FQ.R:=.le (.k (-512)) (.v 14)
private noncomputable def fr418:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def fr419:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def fr420:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def fr421:FQ.R:=.le (.mul 1 (.k 512)) (.v 15)
private noncomputable def fr422:FQ.R:=.le (.mul 2 (.k 512)) (.v 13)
private noncomputable def fr423:FQ.R:=.le (.v 17) (.mul 2 (.k 512))
private noncomputable def fr424:FQ.R:=.le (.v 16) (.mul 2 (.k 512))
private noncomputable def fr425:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def fr426:FQ.R:=.le (.mul 6 (.k 512)) (.v 15)
private noncomputable def fr427:FQ.R:=.le (.v 17) (.mul 3 (.k 512))
private noncomputable def fr428:FQ.R:=.le (.v 16) (.mul 3 (.k 512))
private noncomputable def fr429:FQ.R:=.le (.mul 3 (.k 512)) (.v 14)
private noncomputable def fr430:FQ.R:=.le (.mul 4 (.k 512)) (.v 13)
private noncomputable def fr431:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr432:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr433:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr434:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr435:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr436:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr437:FQ.R:=.le (.mul 2 (.k 512)) (.v 11)
private noncomputable def fr438:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def fr439:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 512))) (.v 14)
private noncomputable def fr440:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr441:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def fr442:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 512))) (.v 14)
private noncomputable def fr443:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 512))
private noncomputable def fr444:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def fr445:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 512))
private noncomputable def fr446:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 512))
private noncomputable def fr447:FQ.R:=.le (.v 4) (.k 511)
private noncomputable def fr448:FQ.R:=.le (.add (.k 511) (.k 1)) (.v 0)
private noncomputable def fr449:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 255))
private noncomputable def fr450:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 512))
private noncomputable def fr451:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr452:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr453:FQ.R:=.le (.mul 2 (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr454:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 512))
private noncomputable def fr455:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def fr456:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 512))
private noncomputable def fr457:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def fr458:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 204))
private noncomputable def fr459:FQ.R:=.le (.mul 2 (.add (.k 204) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr460:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 512))
private noncomputable def fr461:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr462:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def fr463:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 178))
private noncomputable def fr464:FQ.R:=.le (.mul 2 (.add (.k 178) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr465:FQ.R:=.le (.v 4) (.k 358)
private noncomputable def fr466:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 512))
private noncomputable def fr467:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def fr468:FQ.R:=.le (.mul 0 (.k 512)) (.v 15)
private noncomputable def fr469:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 512))
private noncomputable def fr470:FQ.R:=.le (.mul 7 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr471:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 430))
private noncomputable def fr472:FQ.R:=.le (.mul 4 (.add (.k 430) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr473:FQ.R:=.le (.v 9) (.k 4213)
private noncomputable def fr474:FQ.R:=.le (.add (.k 4213) (.k 1)) (.v 9)
private noncomputable def fr475:FQ.R:=.le (.mul 8 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr476:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 512))
private noncomputable def fr477:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 512))
private noncomputable def fr478:FQ.R:=.le (.mul 11 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr479:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 512))
private noncomputable def fr480:FQ.R:=.eq (.v 4) (.mul 3 (.k 512))
private noncomputable def fr481:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 511))
private noncomputable def fr482:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 512))
private noncomputable def fr483:FQ.R:=.le (.mul 2 (.add (.k 511) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr484:FQ.R:=.le (.v 4) (.k 1024)
private noncomputable def fr485:FQ.R:=.le (.add (.k 1024) (.k 1)) (.v 4)
private noncomputable def fr486:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr487:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr488:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr489:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr490:FQ.R:=.le (.v 3) (.k 1024)
private noncomputable def fr491:FQ.R:=.le (.add (.k 1024) (.k 1)) (.v 3)
private noncomputable def fr492:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 512))
private noncomputable def fr493:FQ.R:=.eq (.v 7) (.mul 3 (.k 512))
private noncomputable def fr494:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr495:FQ.R:=.le (.mul 2 (.add (.k 511) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr496:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr497:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def fr498:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 16 (.k 512))
private noncomputable def fr499:FQ.R:=.eq (.v 6) (.mul 3 (.k 512))
private noncomputable def fr500:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fr501:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 512))
private noncomputable def fr502:FQ.R:=.le (.mul 2 (.add (.k 512) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr503:FQ.R:=.eq (.v 5) (.mul 3 (.k 512))
private noncomputable def fr504:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr505:FQ.R:=.le (.mul 17 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr506:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1046053521 (.sub (.v 0) (.v 1))) (.mul 344636632 (.v 1))) (.mul (-428701581) (.v 2))) (.mul 204871876 (.v 3))) (.mul 499203123 (.sub (.v 4) (.v 5)))) (.mul (-704058999) (.v 6))) (.mul (-184621741) (.sub (.v 7) (.v 5)))) (.mul 46488901 (.v 8))) (.mul 15729169 (.v 9))) (.mul 28317604 (.v 10))) (.mul 54667214 (.v 11))) (.mul 9874632 (.v 12))) (.mul 8961198 (.v 13))) (.mul 27725067 (.v 14))) (.k 0)
private noncomputable def fr507:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr508:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr509:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr510:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def fr511:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr512:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr513:FQ.R:=.le (.k (-64)) (.v 12)
private noncomputable def fr514:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fr515:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def fr516:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr517:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fr518:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr519:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-64))
private noncomputable def fr520:FQ.R:=.le (.k (-64)) (.v 13)
private noncomputable def fr521:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr522:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 64))
private noncomputable def fr523:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 15))
private noncomputable def fr524:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr525:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k (-3)))
private noncomputable def fr526:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr527:FQ.R:=.le (.mul 64 (.add (.k (-3)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr528:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr529:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr530:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr531:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr532:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr533:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr534:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr535:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fr536:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1046053521 (.sub (.v 0) (.v 1))) (.mul 344636632 (.v 1))) (.mul (-428701581) (.v 2))) (.mul 204871876 (.v 3))) (.mul 499203123 (.sub (.v 4) (.v 5)))) (.mul (-704058999) (.v 6))) (.mul (-184621741) (.sub (.v 7) (.v 5)))) (.mul 46488901 (.v 8))) (.mul 531315192 (.v 6))) (.mul 15729169 (.v 9))) (.mul 28317604 (.v 10))) (.mul (-232726524) (.v 11))) (.mul 54667214 (.v 12))) (.mul 9874632 (.v 13))) (.mul 8961198 (.v 14))) (.mul 27725067 (.v 15))) (.k 0)
private noncomputable def fr537:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fr538:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr539:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr540:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr541:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr542:FQ.R:=.le (.k (-64)) (.v 14)
private noncomputable def fr543:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def fr544:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr545:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr546:FQ.R:=.le (.mul 1 (.k 64)) (.v 15)
private noncomputable def fr547:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr548:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr549:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr550:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr551:FQ.R:=.le (.mul 6 (.k 64)) (.v 15)
private noncomputable def fr552:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def fr553:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def fr554:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fr555:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def fr556:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def fr557:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr558:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr559:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def fr560:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr561:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr562:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def fr563:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 14)
private noncomputable def fr564:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr565:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr566:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr567:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr568:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def fr569:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr570:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fr571:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr572:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr573:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr574:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr575:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def fr576:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr577:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr578:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr579:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr580:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr581:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr582:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr583:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def fr584:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def fr585:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def fr586:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr587:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def fr588:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr589:FQ.R:=.eq (.v 4) (.mul 3 (.k 64))
private noncomputable def fr590:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def fr591:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr592:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def fr593:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr594:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr595:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1640108357 (.sub (.v 0) (.v 1))) (.mul 1207042374 (.v 1))) (.mul (-1740671180) (.v 2))) (.mul 389589183 (.v 3))) (.mul 983935214 (.sub (.v 4) (.v 5)))) (.mul (-1373508397) (.v 6))) (.mul (-121789568) (.sub (.v 7) (.v 5)))) (.mul 266501138 (.v 8))) (.mul 27907958 (.v 9))) (.mul 80638273 (.v 10))) (.mul 100 (.v 11))) (.mul 48419587 (.v 12))) (.mul 15050780 (.v 13))) (.mul 15223696 (.v 14))) (.k 0)
private noncomputable def fr596:FQ.R:=.le (.k 64) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr597:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-64))
private noncomputable def fr598:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def fr599:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k (-2)))
private noncomputable def fr600:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr601:FQ.R:=.le (.mul 64 (.add (.k (-2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr602:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def fr603:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def fr604:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-64))
private noncomputable def fr605:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def fr606:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 15)
private noncomputable def fr607:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1640108357 (.sub (.v 0) (.v 1))) (.mul 1207042374 (.v 1))) (.mul (-1740671180) (.v 2))) (.mul 389589183 (.v 3))) (.mul 983935214 (.sub (.v 4) (.v 5)))) (.mul (-1373508397) (.v 6))) (.mul (-121789568) (.sub (.v 7) (.v 5)))) (.mul 266501138 (.v 8))) (.mul 1379376942 (.v 6))) (.mul 27907958 (.v 9))) (.mul 80638273 (.v 10))) (.mul (-695535570) (.v 11))) (.mul 100 (.v 12))) (.mul 48419587 (.v 13))) (.mul 15050780 (.v 14))) (.mul 15223696 (.v 15))) (.k 0)
private noncomputable def fr608:FQ.R:=.le (.mul (-15) (.k 64)) (.v 15)
private noncomputable def fr609:FQ.R:=.le (.mul (-10) (.k 64)) (.v 15)
private noncomputable def fr610:FQ.R:=.le (.mul 30 (.k 64)) (.v 15)
private noncomputable def fr611:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 5 (.v 17))) (.v 15)
private noncomputable def fr612:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 5 (.v 16))) (.v 15)
private noncomputable def fr613:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr614:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr615:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr616:FQ.R:=.le (.mul (-13) (.k 64)) (.v 15)
private noncomputable def fr617:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def fr618:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def fr619:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr620:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr621:FQ.R:=.le (.mul (-12) (.k 64)) (.v 15)
private noncomputable def fr622:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr623:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr624:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr625:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr626:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr627:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr628:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 8))
private noncomputable def fr629:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 6))
private noncomputable def fr630:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 21))
private noncomputable def fr631:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr632:FQ.R:=.le (.v 6) (.k 158)
private noncomputable def fr633:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def fr634:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr635:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr636:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr637:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr638:FQ.R:=.le (.v 9) (.k 185)
private noncomputable def fr639:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr640:FQ.R:=.le (.add (.k 185) (.k 1)) (.v 9)
private noncomputable def fr641:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr642:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr643:FQ.R:=.le (.mul (-9) (.k 64)) (.v 15)
private noncomputable def fr644:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr645:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr646:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 713353792 (.sub (.v 0) (.v 1))) (.mul 3000 (.v 1))) (.mul (-556301200) (.v 2))) (.mul 107701964 (.v 3))) (.mul 328951469 (.sub (.v 4) (.v 5)))) (.mul (-436637433) (.v 6))) (.mul (-33520483) (.sub (.v 7) (.v 5)))) (.mul 70989115 (.v 8))) (.mul 10863650 (.v 9))) (.mul 27375668 (.v 10))) (.mul 64197625 (.v 11))) (.mul 18414465 (.v 12))) (.mul 8865367 (.v 13))) (.mul 4190061 (.v 14))) (.k 0)
private noncomputable def fr647:FQ.R:=.le (.v 3) (.k (-1))
private noncomputable def fr648:FQ.R:=.le (.add (.k (-1)) (.k 1)) (.v 3)
private noncomputable def fr649:FQ.R:=.le (.k (-128)) (.v 12)
private noncomputable def fr650:FQ.R:=.le (.k 128) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr651:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fr652:FQ.R:=.le (.k 128) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr653:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-128))
private noncomputable def fr654:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k (-2)))
private noncomputable def fr655:FQ.R:=.le (.mul 128 (.add (.k (-2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr656:FQ.R:=.le (.v 4) (.k 32)
private noncomputable def fr657:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 4)
private noncomputable def fr658:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-128))
private noncomputable def fr659:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 10)
private noncomputable def fr660:FQ.R:=.le (.k (-128)) (.v 13)
private noncomputable def fr661:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fr662:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fr663:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 128))) (.v 15)
private noncomputable def fr664:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def fr665:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 713353792 (.sub (.v 0) (.v 1))) (.mul 3000 (.v 1))) (.mul (-556301200) (.v 2))) (.mul 107701964 (.v 3))) (.mul 328951469 (.sub (.v 4) (.v 5)))) (.mul (-436637433) (.v 6))) (.mul (-33520483) (.sub (.v 7) (.v 5)))) (.mul 70989115 (.v 8))) (.mul 357939577 (.v 6))) (.mul 10863650 (.v 9))) (.mul 27375668 (.v 10))) (.mul (-225950254) (.v 11))) (.mul 64197625 (.v 12))) (.mul 18414465 (.v 13))) (.mul 8865367 (.v 14))) (.mul 4190061 (.v 15))) (.k 0)
private noncomputable def fr666:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fr667:FQ.R:=.le (.mul (-15) (.k 128)) (.v 15)
private noncomputable def fr668:FQ.R:=.le (.k (-128)) (.v 14)
private noncomputable def fr669:FQ.R:=.le (.mul (-10) (.k 128)) (.v 15)
private noncomputable def fr670:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fr671:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fr672:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fr673:FQ.R:=.le (.mul 2 (.k 128)) (.v 13)
private noncomputable def fr674:FQ.R:=.le (.v 17) (.mul 2 (.k 128))
private noncomputable def fr675:FQ.R:=.le (.v 16) (.mul 2 (.k 128))
private noncomputable def fr676:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fr677:FQ.R:=.le (.mul 6 (.k 128)) (.v 15)
private noncomputable def fr678:FQ.R:=.le (.v 17) (.mul 3 (.k 128))
private noncomputable def fr679:FQ.R:=.le (.v 16) (.mul 3 (.k 128))
private noncomputable def fr680:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def fr681:FQ.R:=.le (.mul 3 (.k 128)) (.v 14)
private noncomputable def fr682:FQ.R:=.le (.mul 30 (.k 128)) (.v 15)
private noncomputable def fr683:FQ.R:=.le (.mul 4 (.k 128)) (.v 13)
private noncomputable def fr684:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 5 (.v 17))) (.v 15)
private noncomputable def fr685:FQ.R:=.le (.mul 2 (.k 128)) (.v 11)
private noncomputable def fr686:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def fr687:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 128))) (.v 14)
private noncomputable def fr688:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 5 (.v 16))) (.v 15)
private noncomputable def fr689:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def fr690:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 128))) (.v 14)
private noncomputable def fr691:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 128))
private noncomputable def fr692:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fr693:FQ.R:=.le (.mul 2 (.k 128)) (.v 0)
private noncomputable def fr694:FQ.R:=.eq (.v 11) (.mul 3 (.k 128))
private noncomputable def fr695:FQ.R:=.le (.mul 4 (.v 11)) (.v 17)
private noncomputable def fr696:FQ.R:=.le (.mul 4 (.k 128)) (.v 8)
private noncomputable def fr697:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 128))
private noncomputable def fr698:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr699:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 128))
private noncomputable def fr700:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 128))
private noncomputable def fr701:FQ.R:=.le (.mul 0 (.k 128)) (.v 15)
private noncomputable def fr702:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 128))
private noncomputable def fr703:FQ.R:=.le (.mul (-13) (.k 128)) (.v 15)
private noncomputable def fr704:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 128))
private noncomputable def fr705:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 128))
private noncomputable def fr706:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def fr707:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fr708:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 0)
private noncomputable def fr709:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 44))
private noncomputable def fr710:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fr711:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr712:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 128))
private noncomputable def fr713:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def fr714:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def fr715:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fr716:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def fr717:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr718:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr719:FQ.R:=.eq (.v 11) (.mul 2 (.k 128))
private noncomputable def fr720:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def fr721:FQ.R:=.le (.mul 4 (.k 128)) (.v 11)
private noncomputable def fr722:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def fr723:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def fr724:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def fr725:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1575128074 (.sub (.v 0) (.v 1))) (.mul 1228713971 (.v 1))) (.mul (-1694103795) (.v 2))) (.mul 490793641 (.v 3))) (.mul 899601780 (.sub (.v 4) (.v 5)))) (.mul (-1390379421) (.v 6))) (.mul 393908558 (.v 7))) (.mul 28214704 (.v 8))) (.mul 42004858 (.v 9))) (.mul 197970351 (.v 10))) (.mul 55032830 (.v 11))) (.mul 37058930 (.v 12))) (.mul 32995042 (.v 13))) (.k 0)
private noncomputable def fr726:FQ.R:=.le (.k 512) (.v 10)
private noncomputable def fr727:FQ.R:=.le (.mul (-6) (.k 512)) (.v 13)
private noncomputable def fr728:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 512)
private noncomputable def fr729:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def fr730:FQ.R:=.le (.k (-512)) (.v 11)
private noncomputable def fr731:FQ.R:=.le (.mul (-2) (.k 512)) (.v 12)
private noncomputable def fr732:FQ.R:=.le (.mul (-4) (.k 512)) (.v 13)
private noncomputable def fr733:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr734:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr735:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 5))) (.mul 4 (.k 258))
private noncomputable def fr736:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def fr737:FQ.R:=.le (.mul 4 (.add (.k 258) (.k 1))) (.sub (.v 9) (.mul 2 (.v 5)))
private noncomputable def fr738:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 512)
private noncomputable def fr739:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr740:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def fr741:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr742:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr743:FQ.R:=.le (.v 15) (.add (.v 4) (.v 0))
private noncomputable def fr744:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr745:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 15)))
private noncomputable def fr746:FQ.R:=.le (.add (.sub (.v 1) (.mul 2 (.v 2))) (.k 1)) (.v 0)
private noncomputable def fr747:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul 2 (.v 2)))
private noncomputable def fr748:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 14))) (.mul 2 (.v 15))
private noncomputable def fr749:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr750:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr751:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fr752:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr753:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 15)))))
private noncomputable def fr754:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr755:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 15))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr756:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 15))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr757:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr758:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 14))))) (.mul 2 (.v 8))
private noncomputable def fr759:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.v 14) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 15)))))
private noncomputable def fr760:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 14)))))
private noncomputable def fr761:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr762:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 14))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr763:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 14))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr764:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr765:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 14))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def fr766:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 14)))))
private noncomputable def fr767:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 14))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def fr768:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def fr769:FQ.R:=.le (.mul 2 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def fr770:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k (-512))
private noncomputable def fr771:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 63))
private noncomputable def fr772:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k (-512))
private noncomputable def fr773:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def fr774:FQ.R:=.le (.v 14) (.k (-1))
private noncomputable def fr775:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def fr776:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr777:FQ.R:=.le (.v 9) (.k 10)
private noncomputable def fr778:FQ.R:=.le (.mul 4 (.add (.k 2) (.k 1))) (.sub (.v 9) (.mul 2 (.v 5)))
private noncomputable def fr779:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def fr780:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def fr781:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 512))
private noncomputable def fr782:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def fr783:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def fr784:FQ.R:=.le (.sub (.v 10) (.k 512)) (.v 7)
private noncomputable def fr785:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1575128074 (.sub (.v 0) (.v 1))) (.mul 1228713971 (.v 1))) (.mul (-1694103795) (.v 2))) (.mul 490793641 (.v 3))) (.mul 899601780 (.sub (.v 4) (.v 5)))) (.mul (-1390379421) (.v 6))) (.mul 393908558 (.v 7))) (.mul 5000 (.v 6))) (.mul 28214704 (.v 8))) (.mul 42004858 (.v 9))) (.mul (-826227739) (.v 10))) (.mul 197970351 (.v 11))) (.mul 55032830 (.v 12))) (.mul 37058930 (.v 13))) (.mul 32995042 (.v 14))) (.k 0)
private noncomputable def fr786:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def fr787:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def fr788:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 16))
private noncomputable def fr789:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def fr790:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 15))
private noncomputable def fr791:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr792:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 512)
private noncomputable def fr793:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 512))
private noncomputable def fr794:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def fr795:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def fr796:FQ.R:=.le (.mul 3 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def fr797:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr798:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def fr799:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def fr800:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def fr801:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr802:FQ.R:=.le (.mul 2 (.k 512)) (.v 12)
private noncomputable def fr803:FQ.R:=.le (.k 512) (.v 13)
private noncomputable def fr804:FQ.R:=.le (.mul 7 (.k 512)) (.v 14)
private noncomputable def fr805:FQ.R:=.eq (.v 10) (.k 512)
private noncomputable def fr806:FQ.R:=.le (.mul 15 (.k 512)) (.v 14)
private noncomputable def fr807:FQ.R:=.le (.mul 3 (.k 512)) (.v 13)
private noncomputable def fr808:FQ.R:=.le (.mul 4 (.k 512)) (.v 12)
private noncomputable def fr809:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr810:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr811:FQ.R:=.le (.mul 3 (.v 15)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr812:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr813:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr814:FQ.R:=.le (.mul 2 (.k 512)) (.v 10)
private noncomputable def fr815:FQ.R:=.le (.mul 3 (.v 16)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr816:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 12)
private noncomputable def fr817:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 512))) (.v 13)
private noncomputable def fr818:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr819:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 12)
private noncomputable def fr820:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 512))) (.v 13)
private noncomputable def fr821:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 512))
private noncomputable def fr822:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def fr823:FQ.R:=.le (.mul 2 (.k 512)) (.v 0)
private noncomputable def fr824:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def fr825:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def fr826:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def fr827:FQ.R:=.eq (.v 10) (.mul 3 (.k 512))
private noncomputable def fr828:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 7))
private noncomputable def fr829:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fr830:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 17)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr831:FQ.R:=.le (.mul 4 (.k 512)) (.v 7)
private noncomputable def fr832:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 512))
private noncomputable def fr833:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def fr834:FQ.R:=.le (.k 512) (.v 5)
private noncomputable def fr835:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 512))
private noncomputable def fr836:FQ.R:=.eq (.v 15) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def fr837:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 15)
private noncomputable def fr838:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 15)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr839:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 3 (.k 512))
private noncomputable def fr840:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 4 (.k 512))
private noncomputable def fr841:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 8))) (.mul 5 (.k 512))
private noncomputable def fr842:FQ.R:=.eq (.v 8) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr843:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 8))
private noncomputable def fr844:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 5 (.k 512))
private noncomputable def fr845:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 4))) (.mul 5 (.k 512))
private noncomputable def fr846:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 3)) (.v 5)) (.v 1))
private noncomputable def fr847:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 4))
private noncomputable def fr848:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 179))
private noncomputable def fr849:FQ.R:=.le (.mul 2 (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr850:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 512))
private noncomputable def fr851:FQ.R:=.eq (.v 16) (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.v 4))
private noncomputable def fr852:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr853:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def fr854:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def fr855:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 5))) (.mul 4 (.k 174))
private noncomputable def fr856:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 512))
private noncomputable def fr857:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr858:FQ.R:=.le (.mul 4 (.add (.k 174) (.k 1))) (.sub (.v 9) (.mul 2 (.v 5)))
private noncomputable def fr859:FQ.R:=.le (.v 15) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr860:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def fr861:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr862:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def fr863:FQ.R:=.le (.v 8) (.k 1653)
private noncomputable def fr864:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 8)
private noncomputable def fr865:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr866:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 8))
private noncomputable def fr867:FQ.R:=.le (.v 16) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr868:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr869:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr870:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def fr871:FQ.R:=.le (.mul 7 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def fr872:FQ.R:=.le (.mul 8 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def fr873:FQ.R:=.eq (.v 10) (.mul 2 (.k 512))
private noncomputable def fr874:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 16)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr875:FQ.R:=.le (.mul (-4) (.k 512)) (.v 14)
private noncomputable def fr876:FQ.R:=.le (.mul 4 (.k 512)) (.v 10)
@[reducible] private noncomputable def frc1000:List FQ.C:=[⟨[fr25,fr26],[1,1]⟩,⟨[fr345,fr346],[1,1]⟩,⟨[fr614,fr615],[1,1]⟩,⟨[fr692,fr693],[1,1]⟩,⟨[fr822,fr823],[1,1]⟩]
private theorem frk1000:FQ.allOk 1 frc1000=true:=by decide +kernel
@[reducible] private noncomputable def frc2000:List FQ.C:=[⟨[fr194,fr195,fr26],[1,1,2]⟩,⟨[fr219,fr220,fr221],[1,1,1]⟩,⟨[fr3,fr233,fr234],[2,1,1]⟩,⟨[fr252,fr253,fr221],[1,1,1]⟩,⟨[fr316,fr317,fr26],[1,1,2]⟩,⟨[fr323,fr324,fr325],[1,1,2]⟩,⟨[fr328,fr329,fr330],[2,1,1]⟩,⟨[fr331,fr332,fr325],[1,1,2]⟩,⟨[fr3,fr360,fr200],[2,1,1]⟩,⟨[fr415,fr404,fr405],[1,1,1]⟩,⟨[fr25,fr220,fr405],[1,1,1]⟩,⟨[fr448,fr449,fr405],[1,1,1]⟩,⟨[fr25,fr220,fr221],[1,1,1]⟩,⟨[fr531,fr532,fr533],[1,1,1]⟩,⟨[fr708,fr709,fr405],[1,1,1]⟩]
private theorem frk2000:FQ.allOk 2 frc2000=true:=by decide +kernel
@[reducible] private noncomputable def frc3000:List FQ.C:=[⟨[fr42,fr43],[1,1]⟩,⟨[fr159,fr269,fr200,fr270],[2,1,1,3]⟩,⟨[fr746,fr747],[1,1]⟩]
private theorem frk3000:FQ.allOk 3 frc3000=true:=by decide +kernel
@[reducible] private noncomputable def frc4000:List FQ.C:=[⟨[fr201,fr271,fr14,fr60,fr182],[2,1,2,1,3]⟩]
private theorem frk4000:FQ.allOk 4 frc4000=true:=by decide +kernel
@[reducible] private noncomputable def frc5000:List FQ.C:=[⟨[fr258,fr259,fr10,fr171,fr260,fr261],[-1,1,2,2,1,4]⟩,⟨[fr431,fr432,fr22,fr9,fr26,fr192],[1,1,1,4,3,2]⟩,⟨[fr258,fr259,fr10,fr622,fr623,fr624],[-1,1,2,2,1,4]⟩]
private theorem frk5000:FQ.allOk 5 frc5000=true:=by decide +kernel
@[reducible] private noncomputable def frc6000:List FQ.C:=[⟨[fr272,fr273,fr3,fr274,fr182,fr275],[-3,1,1,1,2,1]⟩,⟨[fr304,fr305,fr22,fr306,fr307],[4,4,4,1,4]⟩,⟨[fr304,fr305,fr22,fr522,fr523],[4,4,4,1,4]⟩,⟨[fr178,fr179,fr22,fr11,fr578,fr579,fr182],[1,3,3,3,4,6,5]⟩,⟨[fr589,fr178,fr179,fr22,fr11,fr590,fr182],[-4,1,3,3,3,6,5]⟩,⟨[fr304,fr305,fr22,fr597,fr598],[4,4,4,1,4]⟩,⟨[fr304,fr305,fr22,fr653,fr523],[4,4,4,1,4]⟩,⟨[fr770,fr304,fr305,fr22,fr771],[1,4,4,4,4]⟩]
private theorem frk6000:FQ.allOk 6 frc6000=true:=by decide +kernel
@[reducible] private noncomputable def frc7000:List FQ.C:=[⟨[fr187,fr188,fr189,fr190,fr22,fr32,fr191,fr192],[2,1,2,3,3,1,4,6]⟩,⟨[fr187,fr188,fr190,fr22,fr497,fr89],[2,1,3,3,2,1]⟩]
private theorem frk7000:FQ.allOk 7 frc7000=true:=by decide +kernel
@[reducible] private noncomputable def frc8000:List FQ.C:=[⟨[fr18,fr19,fr20,fr21,fr22,fr9,fr11,fr23,fr24],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr19,fr20,fr21,fr22,fr9,fr11,fr74,fr23,fr24],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr135,fr136,fr137,fr21,fr138,fr22,fr9,fr139,fr140],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr141,fr136,fr137,fr21,fr138,fr22,fr9,fr139,fr140],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr142,fr136,fr137,fr21,fr138,fr22,fr9,fr140,fr146],[1,-1,2,6,5,2,14,2,1]⟩,⟨[fr19,fr20,fr21,fr22,fr9,fr11,fr294,fr23,fr24],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr378,fr19,fr20,fr21,fr22,fr9,fr11,fr23,fr24],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr19,fr20,fr21,fr22,fr9,fr11,fr383,fr23,fr24],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr443,fr136,fr137,fr21,fr138,fr22,fr9,fr139,fr444],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr445,fr136,fr137,fr21,fr138,fr22,fr9,fr139,fr444],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr19,fr20,fr21,fr22,fr9,fr11,fr516,fr23,fr24],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr564,fr136,fr137,fr21,fr138,fr22,fr9,fr139,fr565],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr566,fr136,fr137,fr21,fr138,fr22,fr9,fr139,fr565],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr571,fr136,fr137,fr21,fr22,fr9,fr139,fr565,fr572],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr19,fr20,fr21,fr22,fr9,fr11,fr652,fr23,fr24],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr697,fr136,fr137,fr21,fr138,fr22,fr9,fr139,fr698],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr699,fr136,fr137,fr21,fr138,fr22,fr9,fr139,fr698],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr832,fr833,fr2,fr21,fr145,fr22,fr9,fr32,fr834],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr835,fr833,fr2,fr21,fr145,fr22,fr9,fr32,fr834],[1,-1,2,6,5,2,14,1,2]⟩]
private theorem frk8000:FQ.allOk 8 frc8000=true:=by decide +kernel
@[reducible] private noncomputable def frc11000:List FQ.C:=[⟨[fr142,fr136,fr137,fr21,fr22,fr9,fr139,fr140,fr143],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr155,fr136,fr137,fr22,fr9,fr139,fr140,fr26,fr156],[1,-6,2,2,8,6,12,6,10]⟩,⟨[fr155,fr136,fr137,fr21,fr22,fr9,fr139,fr140,fr157],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr155,fr163,fr137,fr21,fr22,fr9,fr156],[1,6,2,6,2,14,4]⟩,⟨[fr168,fr169,fr170,fr171,fr172,fr173],[1,-6,-6,12,2,10]⟩,⟨[fr178,fr179,fr22,fr11,fr180,fr181,fr182],[1,3,3,3,4,6,5]⟩,⟨[fr178,fr190,fr22,fr11,fr180,fr203,fr204],[1,3,3,3,4,2,8]⟩,⟨[fr210,fr211,fr201,fr212,fr10,fr213,fr214,fr215,fr216,fr14,fr217,fr218],[60,120,48,105,2,100,10,1,4,48,55,1]⟩,⟨[fr222,fr223,fr224,fr179,fr225,fr22,fr226,fr227],[12,8,4,8,4,12,3,12]⟩,⟨[fr178,fr179,fr22,fr180,fr237,fr191,fr182],[1,3,3,4,3,6,5]⟩,⟨[fr210,fr211,fr238,fr239,fr22,fr240,fr241,fr214,fr215,fr242,fr243,fr244],[316,584,92,292,292,16,80,139,8,32,236,8]⟩,⟨[fr222,fr223,fr224,fr225,fr22,fr250,fr226,fr243,fr251],[4,4,1,3,3,2,1,4,1]⟩,⟨[fr178,fr254,fr190,fr22,fr180,fr255,fr256],[1,3,3,3,4,2,8]⟩,⟨[fr222,fr223,fr224,fr267,fr226,fr26,fr200,fr243],[36,24,12,4,9,28,4,36]⟩,⟨[fr287,fr178,fr179,fr22,fr11,fr288,fr182],[-4,1,3,3,3,6,5]⟩,⟨[fr155,fr136,fr137,fr21,fr22,fr9,fr139,fr140,fr350],[-1,-4,8,24,8,56,4,8,20]⟩,⟨[fr178,fr179,fr190,fr22,fr11,fr180,fr204],[1,2,1,3,3,4,6]⟩,⟨[fr361,fr210,fr211,fr238,fr239,fr22,fr10,fr241,fr215,fr362,fr363,fr364],[-139,316,584,92,292,292,80,80,8,236,8,32]⟩,⟨[fr187,fr188,fr179,fr370,fr22,fr32,fr371,fr204],[-1,1,3,1,3,5,6,9]⟩,⟨[fr401,fr402,fr403,fr404,fr405,fr406],[1,1,2,2,2,1]⟩,⟨[fr412,fr170,fr413,fr172,fr403,fr414],[1,-6,6,2,12,10]⟩,⟨[fr446,fr136,fr137,fr21,fr22,fr9,fr139,fr444,fr447],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr450,fr20,fr21,fr451,fr452,fr22,fr9,fr453],[1,2,4,2,6,2,14,2]⟩,⟨[fr446,fr136,fr137,fr21,fr138,fr22,fr9,fr146,fr444],[1,-1,2,6,5,2,14,1,2]⟩]
private theorem frk11000:FQ.allOk 11 frc11000=true:=by decide +kernel
@[reducible] private noncomputable def frc11001:List FQ.C:=[⟨[fr460,fr461,fr20,fr21,fr22,fr9,fr12,fr462,fr463,fr100],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr460,fr461,fr20,fr451,fr22,fr9,fr12,fr462,fr464,fr465],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr480,fr178,fr179,fr22,fr11,fr481,fr182],[-4,1,3,3,3,6,5]⟩,⟨[fr492,fr461,fr493,fr20,fr22,fr9,fr494,fr495,fr490,fr496],[-11,28,56,16,16,40,24,72,76,28]⟩,⟨[fr498,fr136,fr499,fr137,fr22,fr9,fr500,fr26,fr490],[-1,-4,-8,8,8,32,4,24,20]⟩,⟨[fr480,fr178,fr179,fr22,fr237,fr501,fr182],[-4,1,3,3,3,6,5]⟩,⟨[fr272,fr187,fr503,fr504,fr179,fr501,fr182,fr275],[-5,-1,-2,-1,1,3,3,1]⟩,⟨[fr625,fr626,fr627,fr179,fr628,fr22,fr629,fr630,fr631,fr632],[-10,25,50,42,15,42,1,5,20,2]⟩,⟨[fr625,fr222,fr641,fr224,fr267,fr26,fr200,fr642],[-9,36,24,12,4,28,4,36]⟩,⟨[fr841,fr842,fr843,fr21,fr22,fr9,fr139,fr444,fr463,fr100],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr841,fr842,fr843,fr451,fr22,fr9,fr139,fr444,fr464,fr465],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr845,fr846,fr273,fr847,fr403,fr848,fr270],[1,-6,-6,2,12,10,10]⟩]
private theorem frk11001:FQ.allOk 11 frc11001=true:=by decide +kernel
@[reducible] private noncomputable def frc14000:List FQ.C:=[⟨[fr730,fr380,fr3,fr4,fr139,fr12,fr732,fr591,fr778,fr14,fr60,fr82,fr100,fr89,fr725],[55032830,37058930,737920330,197970351,393908558,28214704,32995042,899601780,42004858,346414103,1694103795,490793641,324798423,490777641,1]⟩]
private theorem frk14000:FQ.allOk 14 frc14000=true:=by decide +kernel
@[reducible] private noncomputable def frc15000:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[296905778,1543715436,733598770,2059278715,122269332,300,56617557,104059188,140369688,1090564153,1035975889,1241338317,277866402,82384161,944051921,3]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr9,fr10,fr11,fr12,fr13,fr16,fr17,fr14,fr15],[296905778,1543715436,733598770,2059278715,122269332,56617557,104059188,1090564153,1035975889,1241338317,277866402,82384161,300,140369688,944051921,3]⟩,⟨[fr77,fr38,fr39,fr31,fr78,fr79,fr3,fr5,fr12,fr13,fr80,fr81,fr45,fr14,fr82,fr15],[2876597103,6174861744,2918748700,226470228,416236752,7384370220,4093211304,1200,1111465608,329536644,561478752,5315718376,489077328,6710602764,3487466864,12]⟩,⟨[fr77,fr38,fr39,fr31,fr79,fr3,fr12,fr13,fr16,fr33,fr17,fr81,fr45,fr14,fr82,fr15],[2876597103,6174861744,2918748700,226470228,7384370220,4093211304,1111465608,329536644,1200,416236752,561478752,5315718376,489077328,6710602764,3487466864,12]⟩,⟨[fr38,fr83,fr39,fr31,fr79,fr3,fr5,fr12,fr13,fr33,fr81,fr45,fr84,fr14,fr82,fr15],[6174861744,561478752,2918748700,226470228,7384370220,4093211304,1200,1111465608,329536644,416236752,5315718376,489077328,2315118351,6710602764,3487466864,12]⟩,⟨[fr0,fr1,fr2,fr30,fr123,fr3,fr4,fr5,fr6,fr7,fr8,fr11,fr12,fr13,fr14,fr293],[-726126896,739916977,16000,956894516,1088456297,417837077,83256150,200,108093724,42955638,28847952,739932977,497785326,56511390,669653636,2]⟩,⟨[fr38,fr31,fr79,fr3,fr5,fr12,fr13,fr33,fr308,fr81,fr45,fr309,fr14,fr47,fr89,fr293],[2959603908,216187448,3656714548,2315444108,400,995570652,113022780,85911276,57695904,1913885032,1828357274,394915503,1339339272,1661844974,2610931672,4]⟩,⟨[fr2,fr31,fr3,fr5,fr12,fr13,fr33,fr308,fr310,fr45,fr311,fr14,fr47,fr60,fr89,fr293],[956942516,324281172,5475774638,600,1493355978,169534170,128866914,86543856,6442014338,2742535911,1018130330,1052066392,2492767461,6353290894,1913789032,6]⟩,⟨[fr65,fr66,fr31,fr3,fr4,fr5,fr139,fr12,fr13,fr312,fr33,fr308,fr313,fr14,fr68,fr293],[6787373972,5570535580,216187448,4926439780,166512300,400,6442014338,995570652,113022780,2785299790,85911276,57695904,394915503,1339339272,3656714548,4]⟩,⟨[fr38,fr31,fr3,fr5,fr12,fr13,fr33,fr308,fr310,fr45,fr311,fr14,fr47,fr314,fr315,fr293],[6787309972,432374896,16640189532,800,1991141304,226045560,171822552,115391808,4353761188,3656714548,298609291,2678678544,3323689948,6787437972,3827770064,8]⟩,⟨[fr38,fr31,fr79,fr5,fr12,fr13,fr33,fr308,fr318,fr309,fr319,fr14,fr60,fr68,fr89,fr293],[644159800,216187448,3656714548,400,995570652,113022780,85911276,57695904,166512300,394915503,1913885032,1339339272,6143214172,3323689948,4926375780,4]⟩,⟨[fr2,fr31,fr3,fr5,fr12,fr13,fr33,fr308,fr310,fr311,fr318,fr14,fr60,fr68,fr89,fr293],[478471258,162140586,2737887319,300,746677989,84767085,64433457,43271928,3221007169,509065165,124884225,526033196,3176645447,2492767461,956894516,3]⟩,⟨[fr38,fr31,fr5,fr139,fr12,fr13,fr320,fr33,fr308,fr326,fr313,fr14,fr60,fr82,fr89,fr293],[644159800,216187448,400,3656714548,995570652,113022780,2246909632,85911276,57695904,166512300,394915503,1339339272,6143214172,5570599580,4926375780,4]⟩,⟨[fr38,fr31,fr79,fr5,fr12,fr13,fr33,fr308,fr333,fr309,fr14,fr60,fr82,fr100,fr89,fr293],[644159800,216187448,3656714548,400,995570652,113022780,85911276,57695904,166512300,394915503,1339339272,6143214172,1913885032,1409804916,4926375780,4]⟩,⟨[fr31,fr3,fr5,fr12,fr13,fr33,fr308,fr310,fr311,fr333,fr14,fr60,fr82,fr100,fr89,fr293],[108093724,1506277374,200,497785326,56511390,42955638,28847952,1828357274,259631567,83256150,669669636,3393686986,956942516,704902458,956910516,2]⟩,⟨[fr0,fr1,fr2,fr30,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr12,fr13,fr14,fr70,fr375],[-389821557,311080439,8000,727678200,448954134,41094374,3345678127,19233006,36643033,46410039,432701492,88595797,27477753,554585745,311088439,1]⟩,⟨[fr0,fr1,fr2,fr30,fr3,fr4,fr6,fr7,fr9,fr12,fr13,fr376,fr377,fr14,fr70,fr375],[-389821557,311080439,8000,727678200,448954134,41094374,19233006,36643033,432701492,88595797,27477753,3345678127,46410039,554585745,311088439,1]⟩,⟨[fr386,fr38,fr2,fr380,fr387,fr79,fr3,fr5,fr12,fr13,fr388,fr81,fr45,fr14,fr82,fr375],[960025521,5399388312,160918864,76932024,146572132,2649562376,4706529336,13382712508,354383188,109911012,185640156,268163688,164377496,2057456116,2159888520,4]⟩,⟨[fr386,fr38,fr2,fr380,fr79,fr3,fr12,fr13,fr376,fr381,fr377,fr81,fr45,fr14,fr82,fr375],[960025521,5399388312,160918864,76932024,2649562376,4706529336,354383188,109911012,13382712508,146572132,185640156,268163688,164377496,2057456116,2159888520,4]⟩,⟨[fr38,fr389,fr2,fr380,fr79,fr3,fr5,fr12,fr13,fr381,fr81,fr45,fr390,fr14,fr82,fr375],[5399388312,185640156,160918864,76932024,2649562376,4706529336,13382712508,354383188,109911012,146572132,268163688,164377496,774385365,2057456116,2159888520,4]⟩,⟨[fr0,fr1,fr38,fr2,fr30,fr5,fr6,fr7,fr8,fr9,fr12,fr13,fr153,fr14,fr70,fr506],[-524869658,471872073,89697970,44872985,1033861896,164001642,29623896,26883594,83175201,1994553105,139466703,47187507,84952812,2059377682,516745058,3]⟩,⟨[fr0,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr12,fr13,fr45,fr14,fr47,fr507,fr70,fr506],[164371606,389493617,254922662,164001642,29623896,26883594,83175201,271869725,139466703,47187507,471872073,1714757050,386919261,778939234,2112176997,3]⟩,⟨[fr0,fr38,fr431,fr30,fr5,fr6,fr7,fr8,fr9,fr12,fr13,fr45,fr14,fr47,fr89,fr506],[-204871876,44856985,314581382,389493617,54667214,9874632,8961198,27725067,395142638,46488901,15729169,157290691,701416889,128973087,269708397,1]⟩,⟨[fr0,fr1,fr38,fr2,fr30,fr4,fr6,fr7,fr9,fr12,fr13,fr509,fr510,fr14,fr70,fr506],[-524869658,471872073,89697970,44872985,1033861896,84952812,29623896,26883594,1994553105,139466703,47187507,164001642,83175201,2059377682,516745058,3]⟩]
private theorem frk15000:FQ.allOk 15 frc15000=true:=by decide +kernel
@[reducible] private noncomputable def frc15001:List FQ.C:=[⟨[fr519,fr38,fr513,fr520,fr79,fr4,fr5,fr11,fr12,fr13,fr521,fr81,fr14,fr82,fr89,fr506],[499203123,1437753468,39498528,35844792,1258325528,113270416,218668856,161122512,185955604,62916676,110900268,138526428,2805667556,1419448040,1378482528,4]⟩,⟨[fr519,fr38,fr513,fr79,fr4,fr11,fr12,fr13,fr509,fr514,fr510,fr81,fr14,fr82,fr89,fr506],[499203123,1437753468,39498528,1258325528,113270416,161122512,185955604,62916676,218668856,35844792,110900268,138526428,2805667556,1419448040,1378482528,4]⟩,⟨[fr38,fr524,fr2,fr513,fr79,fr4,fr5,fr9,fr12,fr13,fr514,fr525,fr14,fr68,fr89,fr506],[4313260404,332700804,1557974468,118495584,5332951052,339811248,656006568,5400739304,557866812,188750028,107534376,1164908565,6859028200,3774976584,4135447584,12]⟩,⟨[fr524,fr513,fr79,fr3,fr5,fr12,fr13,fr514,fr526,fr318,fr527,fr14,fr60,fr68,fr71,fr506],[27725067,9874632,16000,344620632,54667214,46488901,15729169,8961198,704058999,28317604,78939036,701416889,428701581,257946174,389493617,1]⟩,⟨[fr38,fr434,fr524,fr2,fr513,fr5,fr9,fr12,fr13,fr514,fr318,fr528,fr14,fr68,fr89,fr506],[1437753468,2666475526,110900268,1408149998,39498528,218668856,5355547136,185955604,62916676,35844792,113270416,388302855,1397517558,1031784696,1378482528,4]⟩,⟨[fr524,fr513,fr79,fr3,fr4,fr5,fr12,fr13,fr514,fr526,fr527,fr14,fr60,fr68,fr71,fr506],[27725067,9874632,16000,344620632,28317604,54667214,46488901,15729169,8961198,704058999,78939036,701416889,428701581,314581382,389493617,1]⟩,⟨[fr65,fr66,fr524,fr21,fr513,fr4,fr5,fr12,fr13,fr514,fr526,fr81,fr528,fr14,fr68,fr506],[-1580570552,1557910468,110900268,179427940,39498528,113270416,218668856,185955604,62916676,35844792,1258325528,1557974468,73721473,2805667556,1258325528,4]⟩,⟨[fr38,fr434,fr524,fr2,fr513,fr4,fr5,fr9,fr12,fr13,fr514,fr528,fr14,fr192,fr68,fr506],[2816235996,3355716790,110900268,2097391262,39498528,113270416,218668856,9490994720,185955604,62916676,35844792,388302855,708276294,1378482528,1258325528,4]⟩,⟨[fr38,fr433,fr434,fr524,fr513,fr3,fr4,fr5,fr12,fr13,fr514,fr528,fr14,fr68,fr89,fr506],[1714806324,2816299996,1258325528,110900268,39498528,3093352852,113270416,218668856,185955604,62916676,35844792,388302855,2805667556,1258325528,1101429672,4]⟩,⟨[fr38,fr524,fr513,fr5,fr12,fr13,fr320,fr514,fr526,fr326,fr528,fr14,fr60,fr82,fr89,fr506],[179427940,110900268,39498528,218668856,185955604,62916676,526189772,35844792,1258325528,113270416,73721473,2805667556,1535378384,1557974468,1378482528,4]⟩,⟨[fr0,fr1,fr2,fr30,fr123,fr3,fr4,fr5,fr6,fr7,fr8,fr11,fr12,fr13,fr14,fr595],[-389573183,358964839,8000,511354751,503188807,192482816,80638273,100,48419587,15050780,15223696,358972839,266501138,27907958,433057983,1]⟩,⟨[fr38,fr2,fr513,fr79,fr5,fr12,fr13,fr514,fr308,fr45,fr599,fr14,fr47,fr60,fr89,fr595],[998892138,1022757502,290517522,6195631378,600,1599006828,167447748,90304680,91342176,2586436938,471138885,1575638396,2102607300,5354104934,7242158244,6]⟩,⟨[fr2,fr513,fr3,fr5,fr12,fr13,fr514,fr308,fr600,fr45,fr601,fr14,fr47,fr60,fr602,fr595],[2045515004,581035044,10393478480,1200,3198013656,334895496,180609360,182684352,16482100764,5172873876,2155537919,3151276792,4205214600,12705994144,4090838008,12]⟩,⟨[fr513,fr79,fr3,fr5,fr12,fr13,fr514,fr308,fr600,fr45,fr601,fr14,fr47,fr60,fr71,fr595],[193678348,64000,4828105496,400,1066004552,111631832,60203120,60894784,5494033588,1724291292,1059415807,1732263932,1401738200,6962684720,2045515004,4]⟩,⟨[fr38,fr434,fr2,fr513,fr22,fr5,fr9,fr12,fr13,fr514,fr308,fr45,fr604,fr47,fr89,fr595],[840356477,3097815689,1373524397,96839174,507392431,200,2853111705,533002276,55815916,30101560,30447392,862145646,157046295,700869100,1906660317,2]⟩,⟨[fr38,fr513,fr79,fr5,fr12,fr13,fr514,fr308,fr318,fr599,fr319,fr14,fr60,fr68,fr89,fr595],[332964046,96839174,1724291292,200,533002276,55815916,30101560,30447392,161276546,157046295,1022757502,866131966,3148378314,1401738200,2414052748,2]⟩,⟨[fr513,fr79,fr3,fr5,fr12,fr13,fr514,fr308,fr600,fr318,fr601,fr14,fr60,fr68,fr71,fr595],[193678348,64000,4828105496,400,1066004552,111631832,60203120,60894784,5494033588,322553092,1059415807,1732263932,6962684720,2803476400,2045515004,4]⟩,⟨[fr38,fr434,fr2,fr513,fr22,fr5,fr9,fr12,fr13,fr514,fr308,fr318,fr604,fr68,fr89,fr595],[840356477,3097815689,1373524397,96839174,507392431,200,2853111705,533002276,55815916,30101560,30447392,161276546,157046295,1401738200,1906660317,2]⟩,⟨[fr38,fr605,fr513,fr5,fr139,fr12,fr13,fr320,fr514,fr308,fr604,fr14,fr60,fr82,fr89,fr595],[332964046,161276546,96839174,200,1724291292,533002276,55815916,1022757502,30101560,30447392,157046295,866131966,3148378314,2747048794,2414052748,2]⟩,⟨[fr513,fr79,fr3,fr5,fr12,fr13,fr514,fr308,fr600,fr333,fr14,fr60,fr82,fr100,fr89,fr595],[48419587,548053056,147610567,100,266501138,27907958,15050780,15223696,314092590,80638273,433065983,1740671180,511378751,189490349,1059415807,1]⟩,⟨[fr65,fr66,fr513,fr3,fr4,fr5,fr139,fr12,fr13,fr312,fr514,fr308,fr604,fr14,fr68,fr595],[3481342360,2747016794,96839174,2414084748,161276546,200,3097815689,533002276,55815916,1373524397,30101560,30447392,157046295,866131966,1724291292,2]⟩,⟨[fr65,fr66,fr513,fr3,fr4,fr5,fr12,fr13,fr514,fr308,fr81,fr604,fr14,fr314,fr68,fr595],[-288463936,2747016794,96839174,1391327246,161276546,200,533002276,55815916,30101560,30447392,1022757502,157046295,866131966,1724291292,1724291292,2]⟩,⟨[fr1,fr38,fr2,fr21,fr5,fr6,fr7,fr8,fr9,fr12,fr13,fr153,fr645,fr14,fr82,fr646],[328951469,107685964,33520483,13000,64197625,18414465,8865367,4190061,343382634,70989115,10863650,228942143,201566475,679830309,40660998,1]⟩,⟨[fr0,fr1,fr38,fr2,fr5,fr6,fr7,fr8,fr10,fr11,fr12,fr13,fr318,fr14,fr70,fr646],[-13553666,136929653,94145298,47074149,64197625,18414465,8865367,4190061,13000,33179656,70989115,10863650,27375668,666276643,205562482,1]⟩]
private theorem frk15001:FQ.allOk 15 frc15001=true:=by decide +kernel
@[reducible] private noncomputable def frc15002:List FQ.C:=[⟨[fr0,fr38,fr2,fr21,fr5,fr6,fr7,fr8,fr9,fr10,fr12,fr13,fr45,fr47,fr647,fr646],[-679830309,436637433,713350792,990061151,64197625,18414465,8865367,4190061,3723800552,1008781778,70989115,10863650,147715493,120339825,1998829929,1]⟩,⟨[fr0,fr1,fr648,fr3,fr4,fr5,fr6,fr7,fr8,fr11,fr12,fr13,fr14,fr507,fr70,fr646],[33520483,278150600,141222447,3000,27375668,64197625,18414465,8865367,4190061,260870214,70989115,10863650,713350792,141206447,158486833,1]⟩,⟨[fr0,fr1,fr38,fr431,fr30,fr5,fr6,fr7,fr8,fr12,fr13,fr45,fr14,fr47,fr89,fr646],[-215403928,132636859,282438894,458225113,282444894,128395250,36828930,17730734,8380122,141978230,21727300,162794127,1426701584,108042791,175754219,2]⟩,⟨[fr38,fr2,fr21,fr649,fr79,fr5,fr9,fr12,fr13,fr651,fr308,fr45,fr654,fr14,fr47,fr646],[1746549732,188296596,52000,73657860,1370020540,256790500,274583316,283956460,43454600,35461468,16760244,590861972,144588785,2665106572,481359300,4]⟩,⟨[fr2,fr21,fr649,fr5,fr9,fr32,fr12,fr13,fr651,fr308,fr655,fr526,fr45,fr47,fr647,fr646],[2853403168,5706794336,73657860,256790500,14895202208,2288577380,283956460,43454600,35461468,16760244,864192993,4035127112,590861972,481359300,7995319716,4]⟩,⟨[fr648,fr649,fr3,fr5,fr12,fr13,fr651,fr308,fr655,fr526,fr45,fr14,fr47,fr60,fr656,fr646],[564889788,73657860,12000,256790500,283956460,43454600,35461468,16760244,150842201,1746549732,590861972,2853403168,481359300,2225204800,564825788,4]⟩,⟨[fr657,fr649,fr3,fr5,fr12,fr13,fr651,fr308,fr655,fr45,fr14,fr47,fr60,fr89,fr71,fr646],[436653433,18414465,3000,64197625,70989115,10863650,8865367,4190061,73016162,147715493,713350792,120339825,556301200,436637433,141222447,1]⟩,⟨[fr38,fr434,fr657,fr2,fr649,fr5,fr9,fr12,fr13,fr651,fr308,fr45,fr658,fr14,fr47,fr646],[1746549732,2054952810,52000,873280866,73657860,256790500,3014468396,283956460,43454600,35461468,16760244,590861972,144575785,1980122302,481359300,4]⟩,⟨[fr38,fr2,fr21,fr649,fr79,fr5,fr9,fr12,fr13,fr651,fr308,fr318,fr654,fr14,fr68,fr646],[1746549732,188296596,52000,73657860,1370020540,256790500,274583316,283956460,43454600,35461468,16760244,109502672,144588785,2665106572,962718600,4]⟩,⟨[fr38,fr2,fr21,fr649,fr5,fr12,fr13,fr651,fr308,fr655,fr526,fr318,fr14,fr60,fr68,fr646],[188264596,94148298,26000,36828930,128395250,141978230,21727300,17730734,8380122,98958175,685010270,54751336,1332553286,547718612,481359300,2]⟩,⟨[fr38,fr659,fr21,fr649,fr5,fr139,fr12,fr13,fr651,fr308,fr526,fr14,fr60,fr82,fr100,fr646],[292048648,27375668,13000,18414465,64197625,150842201,70989115,10863650,8865367,4190061,144588785,713350792,264239552,292064648,3366338,1]⟩,⟨[fr649,fr3,fr5,fr12,fr13,fr651,fr308,fr526,fr333,fr14,fr314,fr60,fr100,fr89,fr315,fr646],[18414465,3000,64197625,70989115,10863650,8865367,4190061,144588785,27375668,713350792,292064648,264236552,240679650,292048648,141222447,1]⟩,⟨[fr65,fr66,fr649,fr3,fr4,fr5,fr139,fr12,fr13,fr312,fr651,fr308,fr658,fr14,fr68,fr646],[2225204800,1746549732,73657860,12000,109502672,256790500,2055030810,283956460,43454600,873306866,35461468,16760244,144588785,2853403168,1181723944,4]⟩,⟨[fr65,fr66,fr21,fr649,fr4,fr5,fr12,fr13,fr651,fr308,fr81,fr658,fr14,fr314,fr68,fr646],[-651176508,1746549732,564877788,73657860,109502672,256790500,283956460,43454600,35461468,16760244,564889788,144588785,2853403168,1181723944,1181723944,4]⟩,⟨[fr722,fr1,fr723,fr724,fr123,fr3,fr4,fr5,fr6,fr7,fr11,fr139,fr12,fr13,fr14,fr725],[-981555282,712532513,16000,981539282,1086687047,389169613,395940702,110065660,74117860,65990084,712548513,787817116,56429408,84009716,692812206,2]⟩,⟨[fr722,fr1,fr723,fr724,fr123,fr3,fr5,fr6,fr11,fr139,fr12,fr13,fr726,fr727,fr14,fr725],[-981555282,712532513,16000,981539282,1086687047,389169613,110065660,74117860,712548513,787817116,56429408,84009716,395940702,65990084,692812206,2]⟩,⟨[fr772,fr723,fr730,fr380,fr3,fr4,fr139,fr12,fr732,fr591,fr749,fr14,fr60,fr89,fr751,fr725],[-490793641,1963174564,660393960,444707160,10818218524,2375644212,4726902696,338576448,395940504,12758395924,5397610680,2193794672,12476547284,3926157128,4893552384,12]⟩,⟨[fr772,fr65,fr66,fr730,fr380,fr3,fr4,fr8,fr139,fr12,fr13,fr773,fr732,fr14,fr68,fr725],[449800890,3388207590,2780758842,110065660,74117860,2457427942,395940702,3189598981,787817116,56429408,84009716,1390395421,65990084,692828206,1799203560,2]⟩,⟨[fr772,fr38,fr730,fr380,fr3,fr4,fr139,fr12,fr732,fr591,fr749,fr14,fr774,fr775,fr751,fr725],[712532513,6776351180,440262640,296471440,16606062948,1583762808,3151268464,225717632,263960336,4346684188,3598407120,2771312824,3926349128,6776479180,3262368256,8]⟩,⟨[fr772,fr723,fr730,fr380,fr3,fr4,fr139,fr12,fr776,fr732,fr591,fr14,fr60,fr68,fr89,fr725],[-490793641,1963174564,660393960,444707160,10818218524,2375644212,4726902696,338576448,504058296,395940504,12758395924,2193794672,12476547284,10795221360,3926157128,12]⟩,⟨[fr772,fr38,fr39,fr730,fr779,fr3,fr139,fr12,fr726,fr731,fr727,fr749,fr14,fr82,fr100,fr725],[224900445,1390379421,303724374,55032830,899601780,1228697971,393908558,28214704,197970351,37058930,32995042,42004858,346414103,490793641,21074049,1]⟩,⟨[fr38,fr780,fr39,fr730,fr779,fr3,fr4,fr139,fr12,fr731,fr749,fr781,fr14,fr82,fr100,fr725],[1390379421,32995042,303724374,55032830,899601780,1228697971,197970351,393908558,28214704,37058930,42004858,224900445,346414103,490793641,21074049,1]⟩]
private theorem frk15002:FQ.allOk 15 frc15002=true:=by decide +kernel
@[reducible] private noncomputable def frc16000:List FQ.C:=[⟨[fr27,fr28,fr1,fr21,fr29,fr30,fr31,fr5,fr10,fr32,fr12,fr33,fr34,fr35,fr14,fr36,fr15],[-467919951,34544552,308819582,846167770,136435662,843632635,37745038,200,376166140,259744255,185244268,69372792,93579792,20378222,1118433794,2260792849,2]⟩,⟨[fr27,fr1,fr21,fr29,fr30,fr31,fr5,fr10,fr32,fr12,fr33,fr34,fr35,fr37,fr14,fr36,fr15],[-1541938061,304656810,3367572558,823841610,2530897905,113235114,600,92161860,226519933,555732804,208118376,280739376,61134666,34544552,3355301382,7611447795,6]⟩,⟨[fr27,fr1,fr38,fr39,fr31,fr4,fr5,fr11,fr32,fr12,fr33,fr34,fr37,fr14,fr40,fr41,fr15],[-1529306693,1022250945,2463991461,422768448,56617557,122269332,300,621177783,2079833905,277866402,104059188,140369688,27461387,1677650691,3436558725,3848479530,3]⟩,⟨[fr27,fr44,fr30,fr31,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr46,fr14,fr47,fr48,fr15],[-469662497,409409682,2296061396,37745038,200,755387186,1909729676,1404224707,185244268,69372792,93579792,615364185,27461387,1118433794,533851297,1093433234,2]⟩,⟨[fr27,fr21,fr30,fr31,fr49,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr14,fr47,fr40,fr15],[-469662497,1093433234,3114880760,37745038,27461387,200,3486459148,132272890,3458806486,185244268,69372792,93579792,615364185,1118433794,533851297,274613870,2]⟩,⟨[fr27,fr1,fr21,fr30,fr31,fr50,fr4,fr5,fr11,fr32,fr12,fr33,fr34,fr14,fr40,fr36,fr15],[-469662497,1230728370,544205494,140922816,37745038,27461387,81512888,200,1230728370,1166349172,185244268,69372792,93579792,1118433794,823841610,777046984,2]⟩,⟨[fr27,fr1,fr21,fr44,fr30,fr31,fr51,fr5,fr32,fr12,fr33,fr34,fr45,fr14,fr47,fr36,fr15],[-469662497,269579825,1093433234,411920805,827457491,37745038,27461387,200,1440963042,185244268,69372792,93579792,345784360,1118433794,264271472,1463581659,2]⟩,⟨[fr27,fr1,fr21,fr30,fr31,fr52,fr4,fr5,fr11,fr32,fr12,fr33,fr34,fr14,fr40,fr36,fr15],[-2817974982,4089003780,6560599404,2493220116,226470228,27461387,489077328,1200,793637340,5899639552,1111465608,416236752,561478752,6710602764,1098455480,9605331564,12]⟩,⟨[fr27,fr21,fr30,fr31,fr53,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr14,fr47,fr40,fr15],[-5635949964,13121198808,26394014320,452940456,27461387,2400,26459133056,8178007560,25028845632,2222931216,832473504,1122957504,7384370220,13421205528,6406215564,1098455480,24]⟩,⟨[fr27,fr1,fr30,fr31,fr3,fr4,fr5,fr10,fr11,fr32,fr12,fr33,fr34,fr54,fr14,fr48,fr15],[-469662497,725784133,917969800,37745038,279636116,81512888,200,2152627457,220839896,751917244,185244268,69372792,93579792,27461387,1118433794,823841610,2]⟩,⟨[fr27,fr38,fr30,fr31,fr55,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr14,fr47,fr40,fr15],[-469662497,1093433234,2016425280,37745038,27461387,200,1838775928,681500630,2904556500,185244268,69372792,93579792,615364185,1118433794,533851297,274613870,2]⟩,⟨[fr27,fr38,fr30,fr31,fr51,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr54,fr14,fr47,fr15],[-939324994,1637638728,4032850560,75490076,27461387,400,3128324116,1912229000,5122578325,370488536,138745584,187159584,1230728370,27461387,2236867588,1067702594,4]⟩,⟨[fr27,fr38,fr30,fr31,fr52,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr14,fr47,fr40,fr15],[-2817974982,6560599404,12098551680,226470228,27461387,1200,11032655568,4089003780,17976566740,1111465608,416236752,561478752,3692185110,6710602764,3203107782,1098455480,12]⟩,⟨[fr27,fr38,fr44,fr30,fr31,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr56,fr14,fr47,fr15],[-469662497,1093433234,411920805,2291039150,37745038,200,2388003668,269579825,2492635695,185244268,69372792,93579792,615364185,27461387,1118433794,533851297,2]⟩,⟨[fr27,fr30,fr31,fr57,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr58,fr14,fr47,fr48,fr15],[-9393249940,37733034280,754900760,344522899,4000,2825453260,46382787160,35399830955,3704885360,1387455840,1871595840,12307283700,204704841,22368675880,10677025940,19821616270,40]⟩,⟨[fr27,fr21,fr30,fr31,fr55,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr14,fr47,fr40,fr15],[-469662497,1093433234,2016425280,37745038,27461387,200,1838775928,681500630,1811123266,185244268,69372792,93579792,615364185,1118433794,533851297,274613870,2]⟩,⟨[fr27,fr21,fr30,fr31,fr51,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr58,fr14,fr47,fr15],[-5166287467,11203923964,24377589040,415195418,219691096,2200,23796515518,7496506930,24453484781,2037686948,763100712,1029377712,6769006035,82384161,12302771734,5872364267,22]⟩,⟨[fr27,fr21,fr30,fr31,fr52,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr14,fr47,fr40,fr15],[-2817974982,6560599404,12098551680,226470228,27461387,1200,11032655568,4089003780,11415967336,1111465608,416236752,561478752,3692185110,6710602764,3203107782,1098455480,12]⟩,⟨[fr27,fr30,fr31,fr59,fr5,fr10,fr12,fr33,fr34,fr45,fr58,fr14,fr47,fr48,fr60,fr36,fr15],[-9393249940,9223661305,754900760,344522899,4000,53273245140,3704885360,1387455840,1871595840,12307283700,204704841,22368675880,10677025940,19821616270,47302834710,14728457015,40]⟩,⟨[fr27,fr21,fr30,fr31,fr61,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr58,fr14,fr47,fr15],[-5166287467,11203923964,24377589040,415195418,219691096,2200,23796515518,7496506930,24453484781,2037686948,763100712,1029377712,6769006035,82384161,12302771734,5872364267,22]⟩,⟨[fr27,fr30,fr31,fr62,fr5,fr10,fr12,fr33,fr34,fr45,fr58,fr14,fr47,fr48,fr60,fr36,fr15],[-58707812125,52910693295,4718129750,344522899,25000,331235167630,23155533500,8671599000,11697474000,76920523125,1365535981,139804224250,66731412125,123023794440,305117096660,89899588225,250]⟩,⟨[fr27,fr30,fr31,fr63,fr5,fr10,fr32,fr12,fr33,fr34,fr45,fr58,fr14,fr47,fr48,fr60,fr15],[-122112249220,311377538160,9813709880,344522899,52000,685661728840,196637784680,48163509680,18036925920,24330745920,159994688100,3005685832,290792786440,138801337220,254235782520,231996968840,520]⟩,⟨[fr27,fr64,fr65,fr66,fr31,fr3,fr4,fr5,fr12,fr67,fr33,fr34,fr37,fr58,fr14,fr68,fr15],[-6954694615,30517107720,49312617990,13422671755,566175570,17422631700,1222693320,3000,2778664020,71256724890,1040591880,1403696880,18048568,384847953,16776506910,18460925550,30]⟩,⟨[fr27,fr30,fr31,fr57,fr5,fr10,fr32,fr12,fr33,fr34,fr45,fr69,fr14,fr47,fr48,fr60,fr15],[-2348312485,8750909100,188725190,69071988,1000,12960395730,7399965115,926221340,346863960,467898960,3076820925,68234947,5592168970,2669256485,5467166170,317160890,10]⟩]
private theorem frk16000:FQ.allOk 16 frc16000=true:=by decide +kernel
@[reducible] private noncomputable def frc16001:List FQ.C:=[⟨[fr27,fr21,fr30,fr31,fr51,fr5,fr9,fr10,fr32,fr12,fr33,fr34,fr45,fr69,fr14,fr47,fr15],[-4696624970,10934332340,22910391500,377450380,192229709,2000,23880036680,6815006300,22642361515,1852442680,693727920,935797920,6153641850,82384161,11184337940,5338512970,20]⟩,⟨[fr27,fr31,fr59,fr5,fr10,fr12,fr33,fr34,fr45,fr69,fr14,fr47,fr48,fr60,fr70,fr36,fr15],[-2348312485,188725190,69071988,1000,11609451745,926221340,346863960,467898960,3076820925,68234947,5592168970,2669256485,5467166170,16437539330,2732383745,5988029580,10]⟩,⟨[fr27,fr21,fr31,fr50,fr5,fr10,fr12,fr33,fr34,fr45,fr14,fr47,fr40,fr60,fr70,fr36,fr15],[-469662497,544205494,37745038,27461387,200,1025426356,185244268,69372792,93579792,615364185,1118433794,533851297,823841610,2743302372,205302014,917969800,2]⟩,⟨[fr27,fr21,fr31,fr51,fr5,fr10,fr12,fr33,fr34,fr45,fr69,fr14,fr47,fr60,fr70,fr36,fr15],[-4696624970,10934332340,377450380,192229709,2000,6546976315,1852442680,693727920,935797920,6153641850,82384161,11184337940,5338512970,21940746320,268029985,22910391500,20]⟩,⟨[fr27,fr21,fr31,fr52,fr5,fr10,fr12,fr33,fr34,fr45,fr14,fr47,fr40,fr60,fr70,fr36,fr15],[-2817974982,6560599404,226470228,27461387,1200,3406419436,1111465608,416236752,561478752,3692185110,6710602764,3203107782,1098455480,13164447792,682584344,12098551680,12]⟩,⟨[fr27,fr21,fr31,fr61,fr5,fr10,fr12,fr33,fr34,fr45,fr69,fr14,fr47,fr60,fr70,fr36,fr15],[-4696624970,10934332340,377450380,192229709,2000,6546976315,1852442680,693727920,935797920,6153641850,82384161,11184337940,5338512970,21940746320,268029985,22910391500,20]⟩,⟨[fr27,fr31,fr62,fr5,fr10,fr12,fr33,fr34,fr45,fr69,fr14,fr47,fr48,fr60,fr70,fr36,fr15],[-44617937215,3585778610,207215964,19000,222997102735,17598205460,6590415240,8890080240,58459597575,1365535981,106251210430,50715873215,103876157230,312313247270,49497771575,109628242740,190]⟩,⟨[fr27,fr30,fr31,fr63,fr5,fr10,fr32,fr12,fr33,fr34,fr45,fr69,fr14,fr47,fr48,fr60,fr15],[-23483124850,59880295800,1887251900,51803991,10000,143418354900,32901818290,9262213400,3468639600,4678989600,30768209250,751421458,55921689700,26692564850,54671661700,44614801700,100]⟩,⟨[fr27,fr64,fr65,fr66,fr31,fr3,fr4,fr5,fr12,fr67,fr33,fr34,fr69,fr14,fr68,fr71,fr15],[-469662497,1922297090,3287507866,891836689,37745038,1197605916,81512888,200,185244268,4894836870,69372792,93579792,27461387,1118433794,1230728370,368742060,2]⟩,⟨[fr27,fr28,fr1,fr21,fr30,fr31,fr10,fr12,fr16,fr33,fr17,fr72,fr73,fr14,fr70,fr36,fr15],[-955438969,134200989,1907227221,5309941502,369063827,113235114,228270416,555732804,600,208118376,280739376,134200989,10189111,3355301382,676938835,5985885343,6]⟩,⟨[fr28,fr1,fr21,fr30,fr31,fr5,fr10,fr32,fr12,fr33,fr75,fr76,fr35,fr72,fr14,fr36,fr15],[34544552,513473075,846167770,707196973,37745038,200,444383971,327962086,185244268,69372792,93579792,467919951,20378222,136435662,1118433794,2124357187,2]⟩,⟨[fr1,fr38,fr21,fr30,fr31,fr4,fr5,fr12,fr33,fr75,fr76,fr37,fr72,fr14,fr70,fr36,fr15],[1846092555,559058134,5192766398,209256978,113235114,244538664,600,555732804,208118376,280739376,1134373621,54922774,823841610,3355301382,198409335,5840018862,6]⟩,⟨[fr85,fr2,fr86,fr39,fr78,fr3,fr4,fr6,fr13,fr16,fr80,fr87,fr88,fr14,fr82,fr89,fr90],[46789896,156341932,667594994,350791211,18872519,494124124,40756444,100,27461387,1175751726,34686396,771706117,92622134,402874965,264572974,1182161806,1]⟩,⟨[fr95,fr2,fr21,fr39,fr78,fr3,fr4,fr6,fr13,fr80,fr96,fr97,fr88,fr14,fr98,fr89,fr90],[2953419602,1467197540,301548328,3692185110,113235114,4420105758,244538664,600,164768322,208118376,280739376,148452889,555732804,1888103842,2205963048,133981270,6]⟩,⟨[fr99,fr2,fr86,fr39,fr6,fr7,fr13,fr16,fr80,fr96,fr45,fr87,fr88,fr14,fr100,fr89,fr90],[148452889,1467197540,1040825220,2952908218,600,113235114,164768322,8112802252,208118376,280739376,244538664,5159382650,555732804,1888103842,250199564,4128226092,6]⟩,⟨[fr122,fr2,fr123,fr3,fr4,fr6,fr12,fr13,fr124,fr125,fr45,fr126,fr108,fr127,fr119,fr14,fr90],[2761695852,1170291762,3087400872,659135721,17261604,600,555732804,164768322,1996866719,75115059,227277060,208118376,296905778,113235114,280739376,2185009620,6]⟩,⟨[fr99,fr122,fr144,fr2,fr145,fr22,fr4,fr6,fr7,fr9,fr12,fr13,fr80,fr96,fr68,fr89,fr90],[1149563101,2761695852,7161603074,3469417964,6006661272,114116582,244538664,600,113235114,4015148258,555732804,164768322,208118376,280739376,3692185110,3087400872,6]⟩,⟨[fr158,fr122,fr159,fr160,fr21,fr78,fr4,fr6,fr8,fr12,fr13,fr161,fr14,fr68,fr89,fr162,fr90],[-195048627,920565284,5638492036,2697925910,3287507866,37745038,81512888,200,69372792,185244268,54922774,93579792,1118433794,1230728370,1029133624,1467197540,2]⟩,⟨[fr158,fr122,fr164,fr2,fr78,fr3,fr6,fr8,fr12,fr13,fr153,fr161,fr14,fr60,fr68,fr89,fr90],[148452889,2761695852,5159382650,1467197540,113235114,4118557430,600,208118376,555732804,164768322,244538664,280739376,1888103842,3993733438,3692185110,3087400872,6]⟩,⟨[fr1,fr29,fr30,fr31,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr35,fr297,fr14,fr298,fr293],[701151344,565113900,10351533220,216187448,400,15883109056,695107604,6047262884,995570652,1388114459,85911276,57695904,113022780,285578820,1339339272,1656281388,4]⟩,⟨[fr28,fr1,fr299,fr30,fr123,fr31,fr5,fr300,fr9,fr10,fr12,fr33,fr296,fr125,fr35,fr14,fr293],[214184115,2765491352,4834637664,10970280312,2137229836,648562344,1200,838605240,7109421412,1686457069,2986711956,257733828,173087712,1026544427,124884225,4018017816,12]⟩,⟨[fr28,fr1,fr38,fr30,fr31,fr5,fr300,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr301,fr14,fr293],[56511390,830922487,923712396,1635079196,108093724,200,56511390,2462028776,771389227,660957679,497785326,34930936,42955638,28847952,83256150,669669636,2]⟩,⟨[fr1,fr38,fr30,fr31,fr5,fr9,fr10,fr12,fr295,fr33,fr296,fr35,fr37,fr72,fr14,fr36,fr293],[1620216899,1128112107,2495075024,216187448,400,2571321981,906269849,995570652,498079412,85911276,57695904,41628075,23798235,565113900,1339339272,2214160808,4]⟩,⟨[fr1,fr38,fr31,fr4,fr5,fr9,fr11,fr12,fr295,fr33,fr296,fr37,fr14,fr40,fr41,fr89,fr293],[1263243374,1093246566,108093724,83256150,200,226046328,698129474,497785326,632072035,42955638,28847952,18837130,669669636,1804613366,2087170316,334592200,2]⟩]
private theorem frk16001:FQ.allOk 16 frc16001=true:=by decide +kernel
@[reducible] private noncomputable def frc16002:List FQ.C:=[⟨[fr38,fr44,fr30,fr31,fr5,fr9,fr10,fr12,fr295,fr33,fr296,fr45,fr46,fr14,fr47,fr48,fr293],[474561630,253870617,10101395630,432374896,800,4842149346,5814585347,1991141304,817860424,171822552,115391808,3656714548,113022780,2678678544,3323689948,1637969034,8]⟩,⟨[fr38,fr30,fr31,fr49,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr293],[528132666,2652284216,108093724,28255695,200,1873900212,698129474,1807933842,497785326,204465106,42955638,28847952,914178637,669669636,830922487,282556950,2]⟩,⟨[fr1,fr30,fr31,fr55,fr50,fr4,fr5,fr9,fr10,fr11,fr12,fr295,fr33,fr296,fr14,fr40,fr293],[14718058560,4657910840,1080937240,18490617,264066333,832561500,2000,4815068940,3195701840,11152544380,4977853260,2044651060,429556380,288479520,6696696360,8106896160,20]⟩,⟨[fr21,fr44,fr30,fr31,fr51,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr293],[528132666,423835425,1804613366,108093724,28255695,200,743672412,839407949,432130326,497785326,204465106,42955638,28847952,914178637,669669636,830922487,2]⟩,⟨[fr1,fr21,fr30,fr31,fr52,fr4,fr5,fr9,fr11,fr32,fr12,fr295,fr33,fr296,fr14,fr40,fr293],[2526486748,1056265332,3044112832,216187448,9418565,166512300,400,5410090520,1396258948,1883777000,995570652,408930212,85911276,57695904,1339339272,376742600,4]⟩,⟨[fr1,fr21,fr30,fr31,fr53,fr4,fr5,fr9,fr11,fr32,fr12,fr295,fr33,fr296,fr14,fr40,fr293],[5052973496,2112530664,6841710864,432374896,9418565,333024600,800,12327151440,2792517896,4521039200,1991141304,817860424,171822552,115391808,2678678544,376742600,8]⟩,⟨[fr30,fr31,fr57,fr5,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr54,fr14,fr47,fr48,fr36,fr293],[19180065140,1080937240,221163021,2000,17543948060,2692507935,4977853260,2044651060,429556380,288479520,9141786370,61393929,6696696360,8309224870,4053448080,2431262700,20]⟩,⟨[fr21,fr30,fr31,fr49,fr5,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr36,fr293],[528132666,1715334110,108093724,28255695,200,698129474,342851070,497785326,204465106,42955638,28847952,914178637,669669636,830922487,282556950,936950106,2]⟩,⟨[fr1,fr30,fr31,fr55,fr50,fr4,fr5,fr10,fr11,fr12,fr295,fr33,fr296,fr14,fr40,fr198,fr293],[12310524090,4657910840,1080937240,18490617,264066333,832561500,2000,5603236310,6337475440,4977853260,2044651060,429556380,288479520,6696696360,8106896160,2407534470,20]⟩,⟨[fr1,fr21,fr30,fr31,fr51,fr5,fr10,fr12,fr295,fr33,fr296,fr45,fr54,fr14,fr47,fr198,fr293],[103998438,491151432,3044112832,216187448,28255695,400,2987602210,995570652,408930212,85911276,57695904,1724358836,28255695,1339339272,1557846536,868361085,4]⟩,⟨[fr21,fr30,fr31,fr52,fr5,fr9,fr10,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr198,fr293],[1056265332,3044112832,216187448,9418565,400,357117024,2526486748,995570652,408930212,85911276,57695904,1828357274,1339339272,1661844974,376742600,642709748,4]⟩,⟨[fr21,fr30,fr31,fr53,fr5,fr9,fr10,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr198,fr293],[2112530664,6841710864,432374896,9418565,800,2221204448,5052973496,1991141304,817860424,171822552,115391808,3656714548,2678678544,3323689948,376742600,531934296,8]⟩,⟨[fr1,fr30,fr31,fr59,fr5,fr10,fr12,fr295,fr33,fr296,fr45,fr54,fr14,fr47,fr48,fr198,fr293],[4203627930,12764807000,1080937240,221163021,2000,17763580550,4977853260,2044651060,429556380,288479520,4938158440,61393929,6696696360,4105596940,4053448080,3942382695,20]⟩,⟨[fr21,fr30,fr31,fr55,fr50,fr5,fr10,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr198,fr293],[12310524090,36265825280,2702343100,661752747,44639628,5000,32473876910,12444633150,5111627650,1073890950,721198800,22854465925,16741740900,20773062175,7956716310,12174098220,50]⟩,⟨[fr1,fr21,fr30,fr31,fr61,fr5,fr10,fr12,fr295,fr33,fr296,fr45,fr54,fr14,fr47,fr198,fr293],[103998438,491151432,3044112832,216187448,28255695,400,2987602210,995570652,408930212,85911276,57695904,1724358836,28255695,1339339272,1557846536,868361085,4]⟩,⟨[fr1,fr30,fr31,fr62,fr5,fr10,fr12,fr295,fr33,fr296,fr45,fr54,fr14,fr47,fr48,fr198,fr293],[31746841965,78547985080,7026092060,221163021,13000,108828382945,32356046190,13290231890,2792116470,1875116880,27674769440,509642049,43528526340,22263119690,24135782310,23966764860,130]⟩,⟨[fr21,fr30,fr31,fr49,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr293],[528132666,2652284216,108093724,28255695,200,1873900212,698129474,1279801176,497785326,204465106,42955638,28847952,914178637,669669636,830922487,282556950,2]⟩,⟨[fr1,fr30,fr31,fr63,fr5,fr10,fr12,fr295,fr33,fr296,fr45,fr54,fr14,fr47,fr48,fr198,fr293],[58850791020,178707298000,15133121360,221163021,28000,239843606860,69689945640,28625114840,6013789320,4038713280,69134218160,1301841048,93753749040,57478357160,47901752280,57404987940,280]⟩,⟨[fr1,fr30,fr123,fr31,fr3,fr4,fr5,fr11,fr12,fr295,fr33,fr296,fr54,fr14,fr302,fr89,fr293],[1305014877,391828616,523342397,108093724,361309687,83256150,200,1305014877,497785326,204465106,42955638,28847952,28255695,669669636,847670850,423803425,2]⟩,⟨[fr38,fr44,fr30,fr31,fr5,fr9,fr10,fr12,fr295,fr33,fr296,fr45,fr56,fr14,fr47,fr70,fr293],[528132666,423835425,1804613366,108093724,200,743672412,528164666,497785326,204465106,42955638,28847952,914178637,28255695,669669636,830922487,311243283,2]⟩,⟨[fr30,fr31,fr57,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr58,fr14,fr47,fr48,fr293],[45678412840,2161874480,503719971,4000,13408686540,35087896120,15466025235,9955706520,4089302120,859112760,576959040,18283572740,61393929,13393392720,16618449740,9948714030,40]⟩,⟨[fr38,fr30,fr31,fr55,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr293],[528132666,1522056416,108093724,28255695,200,178558512,1263243374,112592142,497785326,204465106,42955638,28847952,914178637,669669636,830922487,282556950,2]⟩,⟨[fr1,fr38,fr30,fr31,fr51,fr4,fr5,fr11,fr32,fr12,fr295,fr33,fr296,fr58,fr14,fr36,fr293],[13895677114,4961788476,2288707071,1189030964,226045560,915817650,2200,7679424214,2234340396,5475638586,2249116166,472512018,317327472,84767085,7366365996,16714369105,22]⟩,⟨[fr1,fr38,fr30,fr31,fr52,fr4,fr5,fr9,fr11,fr32,fr12,fr295,fr33,fr296,fr14,fr40,fr293],[2526486748,1056265332,3044112832,216187448,9418565,166512300,400,5410090520,1396258948,2940042332,995570652,408930212,85911276,57695904,1339339272,376742600,4]⟩]
private theorem frk16002:FQ.allOk 16 frc16002=true:=by decide +kernel
@[reducible] private noncomputable def frc16003:List FQ.C:=[⟨[fr1,fr38,fr30,fr31,fr53,fr4,fr5,fr11,fr32,fr12,fr295,fr33,fr296,fr14,fr40,fr36,fr293],[5052973496,2112530664,678135144,432374896,9418565,333024600,800,2792517896,469994144,1991141304,817860424,171822552,115391808,2678678544,376742600,6163575720,8]⟩,⟨[fr1,fr30,fr31,fr59,fr303,fr5,fr9,fr10,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr48,fr293],[6611162400,12764807000,1080937240,221163021,61393929,2000,4815068940,15356046080,4977853260,2044651060,429556380,288479520,2530623970,6696696360,1698062470,4053448080,20]⟩,⟨[fr38,fr30,fr31,fr55,fr50,fr5,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr293],[12310524090,36265825280,2702343100,661752747,44639628,5000,32473876910,136425870,12444633150,5111627650,1073890950,721198800,22854465925,16741740900,20773062175,7956716310,50]⟩,⟨[fr38,fr30,fr31,fr51,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr58,fr14,fr47,fr293],[4961788476,19003076176,1189030964,226045560,2200,5637383982,13895677114,5053032387,5475638586,2249116166,472512018,317327472,10055965007,84767085,7366365996,9140147357,22]⟩,⟨[fr38,fr30,fr31,fr52,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr293],[1056265332,3044112832,216187448,9418565,400,357117024,2526486748,413555584,995570652,408930212,85911276,57695904,1828357274,1339339272,1661844974,376742600,4]⟩,⟨[fr38,fr30,fr31,fr53,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr293],[2112530664,6841710864,432374896,9418565,800,2221204448,5052973496,1580596368,1991141304,817860424,171822552,115391808,3656714548,2678678544,3323689948,376742600,8]⟩,⟨[fr21,fr30,fr31,fr61,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr58,fr14,fr47,fr293],[4961788476,19003076176,1189030964,226045560,2200,5637383982,13895677114,91243911,5475638586,2249116166,472512018,317327472,10055965007,84767085,7366365996,9140147357,22]⟩,⟨[fr1,fr30,fr31,fr62,fr5,fr9,fr10,fr12,fr295,fr33,fr296,fr45,fr58,fr14,fr47,fr48,fr293],[95380581225,149485688080,13511715500,503719971,25000,65521665360,184365166045,62223165750,25558138250,5369454750,3605994000,18891748400,509642049,83708704500,8484729650,60920162760,250]⟩,⟨[fr1,fr38,fr30,fr31,fr49,fr5,fr9,fr32,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr293],[698129474,528132666,2652284216,108093724,28255695,200,3270159160,2506063316,497785326,204465106,42955638,28847952,216049163,669669636,132793013,282556950,2]⟩,⟨[fr21,fr30,fr31,fr51,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr58,fr14,fr47,fr293],[4961788476,19003076176,1189030964,226045560,2200,5637383982,13895677114,91243911,5475638586,2249116166,472512018,317327472,10055965007,84767085,7366365996,9140147357,22]⟩,⟨[fr38,fr21,fr30,fr31,fr52,fr5,fr9,fr10,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr293],[642709748,413555584,3044112832,216187448,9418565,400,357117024,2526486748,995570652,408930212,85911276,57695904,1828357274,1339339272,1661844974,376742600,4]⟩,⟨[fr38,fr21,fr30,fr31,fr53,fr5,fr9,fr10,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr293],[531934296,1580596368,6841710864,432374896,9418565,800,2221204448,5052973496,1991141304,817860424,171822552,115391808,3656714548,2678678544,3323689948,376742600,8]⟩,⟨[fr1,fr30,fr31,fr63,fr5,fr10,fr12,fr295,fr33,fr296,fr45,fr58,fr14,fr47,fr48,fr70,fr293],[109294326180,331884982000,28104368240,503719971,52000,392747992840,129424184760,53160927560,11168465880,7500467520,128392119440,1301841048,174114105360,106745520440,124296082680,74993123580,520]⟩,⟨[fr1,fr38,fr30,fr31,fr49,fr5,fr32,fr12,fr295,fr33,fr296,fr45,fr14,fr47,fr40,fr36,fr293],[698129474,528132666,1017204636,108093724,28255695,200,870983736,497785326,204465106,42955638,28847952,216049163,669669636,132793013,282556950,1635079580,2]⟩,⟨[fr30,fr31,fr57,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr69,fr14,fr47,fr48,fr293],[11214956780,540468620,120813832,1000,3045201990,9181266890,3431632645,2488926630,1022325530,214778190,144239760,4570893185,20464643,3348348180,4154612435,2640663330,10]⟩,⟨[fr38,fr30,fr31,fr51,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr69,fr14,fr47,fr293],[1056265332,3609226732,216187448,39557973,400,1487344824,2526486748,1157622219,995570652,408930212,85911276,57695904,1828357274,16953417,1339339272,1661844974,4]⟩,⟨[fr1,fr30,fr31,fr59,fr5,fr9,fr10,fr12,fr295,fr33,fr296,fr45,fr69,fr14,fr47,fr48,fr293],[3817197275,6382403500,540468620,120813832,1000,3430766620,7780346255,2488926630,1022325530,214778190,144239760,753695910,20464643,3348348180,337415160,2640663330,10]⟩,⟨[fr21,fr30,fr31,fr61,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr69,fr14,fr47,fr293],[1056265332,3609226732,216187448,39557973,400,1487344824,2526486748,101356887,995570652,408930212,85911276,57695904,1828357274,16953417,1339339272,1661844974,4]⟩,⟨[fr1,fr30,fr31,fr62,fr5,fr9,fr10,fr12,fr295,fr33,fr296,fr45,fr69,fr14,fr47,fr48,fr293],[75547094025,114016836580,10268903780,362441496,19000,56727597540,144806233045,47289605970,19424185070,4080785610,2740555440,11299876490,509642049,63618615420,3390542240,50172603270,190]⟩,⟨[fr21,fr30,fr31,fr51,fr5,fr9,fr10,fr32,fr12,fr295,fr33,fr296,fr45,fr69,fr14,fr47,fr293],[1056265332,3609226732,216187448,39557973,400,1487344824,2526486748,101356887,995570652,408930212,85911276,57695904,1828357274,16953417,1339339272,1661844974,4]⟩,⟨[fr1,fr30,fr31,fr63,fr5,fr10,fr12,fr295,fr33,fr296,fr45,fr69,fr14,fr47,fr48,fr70,fr293],[10509069825,31912017500,2702343100,45305187,5000,39203765855,12444633150,5111627650,1073890950,721198800,12345396100,162730131,16741740900,10263992350,13203316650,8274881970,50]⟩,⟨[fr31,fr3,fr5,fr139,fr12,fr320,fr321,fr33,fr308,fr313,fr35,fr14,fr322,fr60,fr82,fr89,fr293],[216187448,260022440,400,1396258948,995570652,7565024032,565113900,85911276,57695904,394915503,113022780,1339339272,285578820,6787373972,10091510780,5005421680,4]⟩,⟨[fr31,fr79,fr3,fr5,fr12,fr321,fr33,fr308,fr309,fr35,fr327,fr14,fr60,fr100,fr89,fr315,fr293],[216187448,10091510780,260022440,400,995570652,565113900,85911276,57695904,394915503,113022780,285578820,1339339272,6787373972,3097644388,5005421680,8695251832,4]⟩,⟨[fr31,fr79,fr3,fr5,fr12,fr321,fr33,fr308,fr310,fr311,fr35,fr327,fr14,fr60,fr100,fr315,fr293],[216187448,5086089100,5265444120,400,995570652,565113900,85911276,57695904,5005421680,856439917,113022780,285578820,1339339272,6787373972,3097644388,8695251832,4]⟩]
private theorem frk16003:FQ.allOk 16 frc16003=true:=by decide +kernel
@[reducible] private noncomputable def frc16004:List FQ.C:=[⟨[fr2,fr86,fr39,fr78,fr3,fr6,fr13,fr16,fr80,fr45,fr313,fr337,fr335,fr88,fr14,fr47,fr336],[956942516,5114370510,1238920384,324281172,4148130810,600,169534170,10097379502,128866914,2123075719,2202876839,6442014338,86543856,1493355978,1052066392,1873307269,6]⟩,⟨[fr2,fr86,fr78,fr6,fr32,fr13,fr153,fr16,fr80,fr313,fr337,fr335,fr88,fr14,fr60,fr100,fr336],[956942516,966239700,324281172,600,4148130810,169534170,249768450,10097379502,128866914,2202876839,6442014338,86543856,1493355978,1052066392,5387051194,5485071822,6]⟩,⟨[fr95,fr2,fr86,fr78,fr338,fr3,fr6,fr13,fr16,fr339,fr80,fr45,fr88,fr14,fr98,fr100,fr336],[619460192,478471258,3176645447,162140586,33073957,5914532766,300,84767085,1208222390,43271928,64433457,124884225,746677989,526033196,2601546977,2492767461,3]⟩,⟨[fr122,fr111,fr2,fr86,fr3,fr4,fr6,fr11,fr12,fr13,fr124,fr125,fr126,fr341,fr127,fr14,fr336],[2140002576,-132295828,478471258,2557185255,2383795501,124884225,300,3080018235,746677989,84767085,309730096,2911277073,64433457,43271928,162140586,526033196,3]⟩,⟨[fr158,fr122,fr2,fr86,fr78,fr3,fr6,fr8,fr32,fr12,fr13,fr150,fr353,fr318,fr14,fr68,fr336],[-33073957,2140002576,478471258,3176645447,162140586,5914532766,300,64433457,2601546977,746677989,84767085,43271928,3221007169,124884225,526033196,2492767461,3]⟩,⟨[fr379,fr28,fr1,fr21,fr29,fr30,fr380,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr35,fr14,fr375],[-938414573,68816638,627417124,1656463386,274288508,6202270896,76932024,13382712508,9010736790,764072356,1704588216,354383188,146572132,185640156,41094374,2218374980,4]⟩,⟨[fr379,fr1,fr21,fr29,fr30,fr380,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr35,fr37,fr14,fr375],[-3090510271,643551888,6620989470,1648665180,20258412000,230796072,40148137524,30335408994,227717928,5664297752,1063149564,439716396,556920468,123283122,68816638,6655124940,12]⟩,⟨[fr379,fr1,fr38,fr380,fr3,fr4,fr5,fr11,fr12,fr381,fr382,fr37,fr14,fr40,fr41,fr89,fr375],[-2033464857,1389533392,3800324360,76932024,540202344,164377496,13382712508,290423272,354383188,146572132,185640156,36637004,2218374980,4559473980,5109029040,26345540,4]⟩,⟨[fr379,fr38,fr44,fr30,fr380,fr5,fr9,fr10,fr12,fr381,fr382,fr45,fr46,fr14,fr47,fr48,fr375],[-1878785234,527928458,1347492607,9721293106,153864048,26765425016,4613512142,6821544605,708766376,293144264,371280312,2488643512,109911012,4436749960,2159888520,3794095334,8]⟩,⟨[fr379,fr38,fr30,fr380,fr49,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr45,fr14,fr47,fr40,fr375],[-939392617,2161011896,6208139160,76932024,54955506,13382712508,6898788952,290423272,5717538044,354383188,146572132,185640156,1244321756,2218374980,1079944260,549555060,4]⟩,⟨[fr379,fr1,fr38,fr30,fr380,fr55,fr4,fr5,fr11,fr32,fr12,fr381,fr382,fr14,fr40,fr36,fr375],[-939392617,1389533392,2161011896,819656232,76932024,54955506,164377496,13382712508,290423272,619478388,354383188,146572132,185640156,2218374980,549555060,3190262688,4]⟩,⟨[fr379,fr38,fr44,fr30,fr380,fr51,fr5,fr10,fr32,fr12,fr381,fr382,fr45,fr14,fr47,fr36,fr375],[-939392617,2161011896,824332590,2209189624,76932024,54955506,13382712508,565200802,1718588508,354383188,146572132,185640156,1244321756,2218374980,1079944260,2350284356,4]⟩,⟨[fr379,fr1,fr38,fr30,fr380,fr52,fr4,fr5,fr11,fr32,fr12,fr381,fr382,fr14,fr40,fr36,fr375],[-939392617,1389533392,2161011896,819656232,76932024,9159251,164377496,13382712508,290423272,802663408,354383188,146572132,185640156,2218374980,366370040,3190262688,4]⟩,⟨[fr379,fr1,fr38,fr30,fr380,fr53,fr4,fr5,fr11,fr32,fr12,fr381,fr382,fr14,fr40,fr36,fr375],[-1878785234,2779066784,4322023792,1639312464,153864048,9159251,328754992,26765425016,580846544,1605326816,708766376,293144264,371280312,4436749960,366370040,7113265456,8]⟩,⟨[fr379,fr1,fr380,fr3,fr4,fr5,fr9,fr10,fr11,fr12,fr381,fr382,fr54,fr14,fr48,fr36,fr375],[-939392617,5124610782,76932024,586763404,164377496,13382712508,3669830420,661363090,7760578052,354383188,146572132,185640156,54955506,2218374980,1648665180,1811698680,4]⟩,⟨[fr379,fr1,fr21,fr30,fr380,fr50,fr4,fr5,fr9,fr11,fr32,fr12,fr381,fr382,fr14,fr40,fr375],[-939392617,2488643512,1061901776,1811698680,76932024,54955506,164377496,13382712508,3083195016,2488643512,549619060,354383188,146572132,185640156,2218374980,1648665180,4]⟩,⟨[fr379,fr1,fr21,fr30,fr380,fr51,fr4,fr5,fr9,fr11,fr32,fr12,fr381,fr382,fr54,fr14,fr375],[-939392617,1939088452,1611456836,4009918920,76932024,27477753,164377496,13382712508,6930080436,1389533392,2060895475,354383188,146572132,185640156,27477753,2218374980,4]⟩,⟨[fr379,fr1,fr21,fr30,fr380,fr52,fr4,fr5,fr9,fr11,fr32,fr12,fr381,fr382,fr14,fr40,fr375],[-939392617,1389533392,2161011896,4009918920,76932024,9159251,164377496,13382712508,6380525376,290423272,1831914200,354383188,146572132,185640156,2218374980,366370040,4]⟩,⟨[fr379,fr38,fr30,fr380,fr53,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr45,fr14,fr47,fr40,fr375],[-1878785234,4322023792,8752577920,153864048,9159251,26765425016,8668397344,2779066784,5939525488,708766376,293144264,371280312,2488643512,4436749960,2159888520,366370040,8]⟩,⟨[fr379,fr1,fr38,fr44,fr30,fr380,fr5,fr9,fr12,fr381,fr382,fr45,fr56,fr14,fr47,fr36,fr375],[-939392617,565200802,2161011896,824332590,2398398084,76932024,13382712508,1508818524,354383188,146572132,185640156,679120954,54955506,2218374980,514743458,2161075896,4]⟩,⟨[fr379,fr30,fr380,fr57,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr45,fr58,fr14,fr47,fr48,fr375],[-18787852340,75819078120,1538640480,696245911,267654250160,6125415140,92248941280,4657928475,7087663760,2931442640,3712803120,24886435120,402864209,44367499600,21598885200,39191595830,80]⟩,⟨[fr379,fr21,fr30,fr380,fr49,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr45,fr14,fr47,fr40,fr375],[-939392617,2161011896,6208139160,76932024,54955506,13382712508,6898788952,290423272,3556526148,354383188,146572132,185640156,1244321756,2218374980,1079944260,549555060,4]⟩,⟨[fr379,fr21,fr30,fr380,fr55,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr45,fr14,fr47,fr40,fr375],[-939392617,2161011896,4009918920,76932024,54955506,13382712508,3601458592,1389533392,259195788,354383188,146572132,185640156,1244321756,2218374980,1079944260,549555060,4]⟩,⟨[fr379,fr21,fr30,fr380,fr51,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr45,fr58,fr14,fr47,fr375],[-10333318787,22122465676,48505548600,846252264,439644048,147209837588,46760260292,15284867312,11918812158,3898215068,1612293452,2042041716,13687539316,164866518,24402124780,11879386860,44]⟩]
private theorem frk16004:FQ.allOk 16 frc16004=true:=by decide +kernel
@[reducible] private noncomputable def frc16005:List FQ.C:=[⟨[fr379,fr21,fr30,fr380,fr52,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr45,fr14,fr47,fr40,fr375],[-939392617,2161011896,4009918920,76932024,9159251,13382712508,3601458592,1389533392,442380808,354383188,146572132,185640156,1244321756,2218374980,1079944260,366370040,4]⟩,⟨[fr379,fr21,fr30,fr380,fr53,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr45,fr14,fr47,fr40,fr375],[-1878785234,4322023792,8752577920,153864048,9159251,26765425016,8668397344,2779066784,1617501696,708766376,293144264,371280312,2488643512,4436749960,2159888520,366370040,8]⟩,⟨[fr379,fr30,fr380,fr59,fr5,fr10,fr12,fr381,fr382,fr45,fr58,fr14,fr47,fr48,fr60,fr70,fr375],[-18787852340,47969241680,1538640480,696245911,267654250160,69057033315,7087663760,2931442640,3712803120,24886435120,402864209,44367499600,21598885200,39191595830,35649339520,37116826185,80]⟩,⟨[fr379,fr21,fr30,fr380,fr61,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr45,fr58,fr14,fr47,fr375],[-10333318787,22122465676,48505548600,846252264,439644048,147209837588,46760260292,15284867312,11918812158,3898215068,1612293452,2042041716,13687539316,164866518,24402124780,11879386860,44]⟩,⟨[fr379,fr30,fr380,fr62,fr5,fr10,fr12,fr381,fr382,fr45,fr58,fr14,fr47,fr48,fr60,fr70,fr375],[-117424077125,285882842280,9616503000,696245911,1672839063500,423773691720,44297898500,18321516500,23205019500,155540219500,2691962784,277296872500,134993032500,243206859160,250658208440,236331700600,500]⟩,⟨[fr379,fr30,fr380,fr63,fr5,fr10,fr12,fr381,fr382,fr45,fr58,fr14,fr47,fr48,fr60,fr70,fr375],[-244242080420,623600141840,20002326240,696245911,3479505252080,894260203540,92139628880,38108754320,48266440560,323523656560,5933480628,576777494800,280785507600,502528286680,463441413760,472075051740,1040]⟩,⟨[fr379,fr64,fr65,fr66,fr380,fr3,fr4,fr5,fr12,fr67,fr381,fr382,fr37,fr58,fr14,fr68,fr375],[-4632542825,20242855380,32896955720,25655264040,384660120,11605788860,821887480,66913562540,1771915940,47433377720,732860660,928200780,12884052,255451452,11091874900,12443217560,20]⟩,⟨[fr379,fr1,fr30,fr380,fr57,fr5,fr9,fr10,fr12,fr381,fr382,fr45,fr69,fr14,fr47,fr48,fr375],[-14090889255,5067418085,52835666500,1153980360,421468381,200740687620,8685934390,72176572055,5315747820,2198581980,2784602340,13597408255,402864209,33275624700,11131745815,32415178440,60]⟩,⟨[fr379,fr38,fr30,fr380,fr55,fr50,fr5,fr10,fr32,fr12,fr381,fr382,fr45,fr14,fr47,fr40,fr375],[-23484815425,36018004440,64233387080,1923300600,473523002,900364648,334567812700,52745627760,6483313220,8859579700,3664303300,4641003900,31108043900,55459374500,26998606500,31746169460,100]⟩,⟨[fr379,fr38,fr30,fr380,fr51,fr5,fr9,fr10,fr32,fr12,fr381,fr382,fr45,fr69,fr14,fr47,fr375],[-4696963085,10805059480,22797369900,384660120,192344271,66913562540,23502843560,6947666960,16634867665,1771915940,732860660,928200780,6221608780,82433259,11091874900,5399721300,20]⟩,⟨[fr379,fr1,fr380,fr59,fr4,fr5,fr9,fr10,fr11,fr12,fr381,fr382,fr69,fr14,fr48,fr36,fr375],[-14090889255,66332452205,1153980360,421468381,2465662440,200740687620,33974037250,19340905555,95335251730,5315747820,2198581980,2784602340,402864209,33275624700,32415178440,35976931260,60]⟩,⟨[fr379,fr1,fr21,fr30,fr380,fr55,fr4,fr5,fr9,fr11,fr32,fr12,fr381,fr382,fr14,fr40,fr375],[-939392617,1389533392,2161011896,4009918920,76932024,54955506,164377496,13382712508,6380525376,290423272,1648729180,354383188,146572132,185640156,2218374980,549555060,4]⟩,⟨[fr379,fr1,fr21,fr30,fr380,fr51,fr4,fr5,fr9,fr11,fr32,fr12,fr381,fr382,fr69,fr14,fr375],[-4696963085,6947666960,10805059480,22797369900,384660120,192344271,821887480,66913562540,37398177480,1452116360,12777475145,1771915940,732860660,928200780,82433259,11091874900,20]⟩,⟨[fr379,fr1,fr21,fr30,fr380,fr61,fr4,fr5,fr9,fr11,fr32,fr12,fr381,fr382,fr69,fr14,fr375],[-4696963085,6947666960,10805059480,22797369900,384660120,192344271,821887480,66913562540,37398177480,1452116360,12777475145,1771915940,732860660,928200780,82433259,11091874900,20]⟩,⟨[fr379,fr1,fr380,fr62,fr4,fr5,fr9,fr10,fr11,fr12,fr381,fr382,fr69,fr14,fr48,fr36,fr375],[-89242298615,415188399520,7308542280,421468381,15615862120,1271357688260,205334640360,127409532960,593955665400,33666402860,13924352540,17635814820,2691962784,210745623100,205296130120,219424530360,380]⟩,⟨[fr379,fr1,fr30,fr380,fr63,fr4,fr5,fr9,fr10,fr11,fr12,fr381,fr382,fr69,fr14,fr48,fr375],[-187878523400,401930490060,479692416800,15386404800,421468381,32875499200,2676542501600,447367584920,740380946740,306132277720,70876637600,29314426400,37128031200,5933480628,443674996000,432202379200,800]⟩,⟨[fr379,fr28,fr1,fr38,fr21,fr29,fr30,fr380,fr12,fr376,fr381,fr377,fr73,fr14,fr70,fr36,fr375],[-3822334982,536182950,6908222355,19535045510,1581404534,536182950,2003634580,461592144,2126299128,80296275048,879432792,1113840936,41094374,13310249880,3413244477,24361076060,24]⟩,⟨[fr28,fr1,fr21,fr29,fr30,fr380,fr5,fr9,fr10,fr32,fr12,fr381,fr384,fr385,fr35,fr14,fr375],[68816638,627417124,1656463386,274288508,6202270896,76932024,13382712508,9010736790,764072356,1704588216,354383188,146572132,185640156,938414573,41094374,2218374980,4]⟩,⟨[fr1,fr38,fr29,fr30,fr380,fr4,fr5,fr9,fr12,fr381,fr384,fr385,fr45,fr37,fr14,fr36,fr375],[290423272,3809677076,549555060,1116102944,76932024,34811602,13382712508,592893424,354383188,146572132,185640156,756207597,129565894,36637004,2218374980,3992926096,4]⟩,⟨[fr391,fr2,fr21,fr39,fr387,fr3,fr4,fr6,fr13,fr376,fr388,fr319,fr87,fr392,fr14,fr89,fr393],[46410039,152224487,413788960,622160878,19233006,240574216,41094374,3345678127,27477753,1172051171,36643033,271028739,774385365,88595797,402369258,1349842078,1]⟩,⟨[fr394,fr2,fr39,fr387,fr3,fr4,fr6,fr11,fr13,fr388,fr395,fr396,fr392,fr14,fr98,fr89,fr393],[1952034876,970269600,2698312744,76932024,2766054136,164377496,13382712508,209669232,109911012,146572132,185640156,95297243,354383188,1248105380,1506878236,3447333436,4]⟩,⟨[fr397,fr2,fr21,fr39,fr6,fr7,fr13,fr376,fr388,fr395,fr45,fr87,fr392,fr14,fr100,fr89,fr393],[95297243,970269600,692858976,2005453768,13382712508,76932024,109911012,5410947988,146572132,185640156,164377496,3458913112,354383188,1248105380,154434752,5399368312,4]⟩,⟨[fr397,fr398,fr394,fr2,fr4,fr6,fr7,fr9,fr12,fr13,fr388,fr395,fr14,fr399,fr68,fr101,fr393],[-389816557,1861261424,4284512048,681012272,164377496,13382712508,76932024,604083000,354383188,109911012,146572132,185640156,422506444,3591653072,2488643512,1114856264,4]⟩,⟨[fr397,fr398,fr400,fr394,fr3,fr4,fr6,fr7,fr12,fr13,fr388,fr395,fr14,fr60,fr68,fr89,fr393],[337864643,1861261424,2910808800,2488643512,4706593336,164377496,13382712508,76932024,354383188,109911012,146572132,185640156,2218374980,6579391144,2488643512,2910724800,4]⟩]
private theorem frk16005:FQ.allOk 16 frc16005=true:=by decide +kernel
@[reducible] private noncomputable def frc16006:List FQ.C:=[⟨[fr397,fr398,fr3,fr6,fr7,fr12,fr13,fr153,fr388,fr395,fr407,fr14,fr60,fr100,fr89,fr101,fr393],[-25986457,1861261424,2523486736,13382712508,76932024,354383188,109911012,164377496,146572132,185640156,3216345712,1490672780,3668582344,2488643512,1455320400,727702200,4]⟩,⟨[fr397,fr398,fr65,fr2,fr3,fr4,fr6,fr7,fr12,fr13,fr388,fr395,fr407,fr14,fr68,fr89,fr393],[95297243,1861261424,2698312744,970269600,2766054136,164377496,13382712508,76932024,354383188,109911012,146572132,185640156,3458913112,1248105380,2488643512,1940455200,4]⟩,⟨[fr398,fr111,fr123,fr3,fr4,fr6,fr12,fr13,fr429,fr430,fr426,fr14,fr60,fr82,fr70,fr71,fr393],[465315356,-389816557,622139878,554487456,41094374,3345678127,88595797,27477753,36643033,19233006,46410039,554593745,1644847786,21000,727702200,727681200,1]⟩,⟨[fr398,fr111,fr433,fr434,fr3,fr4,fr6,fr12,fr13,fr429,fr430,fr426,fr14,fr60,fr68,fr89,fr393],[465315356,960025521,1349863078,622160878,1176648334,41094374,3345678127,88595797,27477753,36643033,19233006,46410039,554593745,1644847786,622160878,1349842078,1]⟩,⟨[fr398,fr111,fr159,fr2,fr4,fr6,fr12,fr13,fr429,fr430,fr426,fr14,fr60,fr68,fr89,fr70,fr393],[465315356,95297243,691513534,242567400,41094374,3345678127,88595797,27477753,36643033,19233006,46410039,312026345,674578186,622160878,485113800,864728278,1]⟩,⟨[fr398,fr65,fr2,fr3,fr4,fr6,fr12,fr13,fr435,fr429,fr108,fr430,fr426,fr14,fr68,fr89,fr393],[930630712,1349156372,389837557,1287729825,82188748,6691356254,177191594,54955506,1729456556,73286066,95297243,38466012,92820078,719349933,1244321756,970227600,2]⟩,⟨[fr456,fr398,fr2,fr39,fr417,fr3,fr4,fr6,fr7,fr11,fr12,fr13,fr457,fr459,fr14,fr89,fr393],[95297243,1861261424,970269600,2698312744,146572132,2766054136,164377496,13382712508,76932024,209669232,354383188,109911012,185640156,3458913112,1248105380,1940455200,4]⟩,⟨[fr466,fr398,fr467,fr2,fr387,fr3,fr4,fr6,fr8,fr12,fr13,fr468,fr14,fr60,fr68,fr89,fr393],[95297243,1861261424,3458913112,970269600,76932024,2766054136,164377496,13382712508,146572132,354383188,109911012,185640156,1248105380,2698312744,2488643512,5399368312,4]⟩,⟨[fr482,fr409,fr417,fr3,fr6,fr7,fr9,fr13,fr457,fr483,fr285,fr318,fr14,fr484,fr68,fr177,fr393],[-1169512671,4875017896,439716396,5387353608,40148137524,230796072,15191532168,329733036,556920468,16198104936,354383188,493132488,6655124940,17464600800,6479665560,8732426400,12]⟩,⟨[fr482,fr409,fr417,fr3,fr4,fr6,fr7,fr9,fr13,fr457,fr483,fr285,fr14,fr484,fr68,fr177,fr393],[-1169512671,4875017896,439716396,5387353608,493132488,40148137524,230796072,15191532168,329733036,556920468,16198104936,354383188,6655124940,17464600800,7465930536,8732426400,12]⟩,⟨[fr482,fr409,fr491,fr417,fr3,fr4,fr6,fr7,fr13,fr457,fr483,fr285,fr14,fr60,fr68,fr89,fr393],[1013593929,4875017896,8732426400,439716396,14119780008,493132488,40148137524,230796072,329733036,556920468,7465930536,354383188,6655124940,19738173432,7465930536,8732174400,12]⟩,⟨[fr482,fr409,fr159,fr2,fr417,fr4,fr6,fr7,fr13,fr457,fr483,fr285,fr14,fr60,fr68,fr89,fr393],[285891729,4875017896,8298162408,2910808800,439716396,493132488,40148137524,230796072,329733036,556920468,10376739336,354383188,3744316140,8094938232,7465930536,5821365600,12]⟩,⟨[fr482,fr409,fr2,fr417,fr3,fr6,fr7,fr13,fr153,fr457,fr502,fr285,fr14,fr60,fr100,fr89,fr393],[285891729,4875017896,2910808800,439716396,8298162408,40148137524,230796072,329733036,493132488,556920468,10376739336,354383188,3744316140,8094938232,7465930536,5821365600,12]⟩,⟨[fr0,fr38,fr508,fr44,fr30,fr5,fr6,fr7,fr8,fr9,fr12,fr13,fr45,fr14,fr47,fr89,fr506],[424290888,44856985,629162764,314581382,389493617,54667214,9874632,8961198,27725067,395142638,46488901,15729169,157290691,701416889,128973087,269708397,1]⟩,⟨[fr0,fr38,fr508,fr44,fr30,fr3,fr5,fr6,fr7,fr8,fr9,fr12,fr13,fr45,fr14,fr47,fr506],[424290888,314565382,629162764,314581382,389493617,269708397,54667214,9874632,8961198,27725067,664851035,46488901,15729169,157290691,701416889,128973087,1]⟩,⟨[fr0,fr38,fr508,fr44,fr30,fr5,fr6,fr7,fr8,fr9,fr12,fr13,fr45,fr58,fr14,fr47,fr506],[12304435752,6874826103,21841832116,7324804098,13093370873,1585349206,286364328,259874742,804026943,20629222000,1348178129,276340303,4561430039,89902799,20341089781,3740219523,29]⟩,⟨[fr0,fr38,fr2,fr508,fr44,fr30,fr5,fr6,fr7,fr8,fr9,fr12,fr45,fr69,fr14,fr47,fr506],[7339577500,3745252263,1143604289,9208010970,2401921825,1572636349,437337712,78997056,71689584,221800536,8035329469,371911208,1258325528,62916676,4467730823,1031784696,8]⟩,⟨[fr511,fr512,fr21,fr30,fr513,fr5,fr9,fr32,fr12,fr13,fr514,fr515,fr45,fr72,fr14,fr47,fr506],[-365799351,157290691,6808356698,1962400527,9874632,54667214,10304456171,1415632219,46488901,15729169,8961198,27725067,157290691,157290691,701416889,128973087,1]⟩,⟨[fr511,fr38,fr21,fr513,fr5,fr9,fr10,fr12,fr514,fr515,fr45,fr37,fr14,fr47,fr40,fr41,fr506],[-3356013379,8134124608,1086660500,118495584,656006568,4076366136,1887476304,557866812,107534376,332700804,1887488292,62916676,8417002668,1547677044,7505173824,8448923964,12]⟩,⟨[fr511,fr21,fr30,fr513,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr46,fr14,fr47,fr48,fr506],[-259727628,1064922448,1722737374,19749264,109334428,3338410654,314579384,393265221,92977802,17922396,55450134,314581382,15729169,1402833778,257946174,157291690,2]⟩,⟨[fr511,fr28,fr38,fr30,fr513,fr49,fr5,fr9,fr32,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr506],[-129863481,111,611107735,861366689,9874632,7864529,54667214,1747848952,1161641986,46488901,8961198,27725067,157290691,701416889,128973087,78645179,1]⟩,⟨[fr511,fr21,fr30,fr513,fr50,fr5,fr9,fr10,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr70,fr506],[-259727628,907630758,464403854,19749264,15729169,109334428,979035304,157323690,92977802,17922396,55450134,314581382,1402833778,257946174,471875070,471839074,2]⟩,⟨[fr511,fr21,fr44,fr30,fr513,fr51,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr14,fr47,fr506],[-259727628,1222214138,235937535,1250862304,19749264,15729169,109334428,2866535584,78641849,629202756,92977802,17922396,55450134,314581382,1402833778,257946174,2]⟩,⟨[fr511,fr21,fr30,fr513,fr52,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr506],[-1558365768,7333284828,6561423684,118495584,15729169,656006568,15311713224,1887476304,1258549496,557866812,107534376,332700804,1887488292,8417002668,1547677044,629166760,12]⟩]
private theorem frk16006:FQ.allOk 16 frc16006=true:=by decide +kernel
@[reducible] private noncomputable def frc16007:List FQ.C:=[⟨[fr511,fr21,fr30,fr513,fr53,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr506],[-3116731536,14666569656,14381180888,236991168,15729169,1312013136,33140093488,3774952608,3775432512,1115733624,215068752,665401608,3774976584,16834005336,3095354088,629166760,24]⟩,⟨[fr511,fr38,fr30,fr513,fr5,fr9,fr10,fr12,fr514,fr515,fr45,fr54,fr14,fr47,fr48,fr70,fr506],[-259727628,435755688,464403854,19749264,109334428,507160234,1143600293,92977802,17922396,55450134,314581382,15729169,1402833778,257946174,471875070,429312611,2]⟩,⟨[fr511,fr21,fr30,fr513,fr49,fr5,fr9,fr32,fr12,fr514,fr515,fr45,fr54,fr14,fr47,fr40,fr506],[-2597276280,12222121400,17227293820,197492640,157290691,1093344280,34956863600,11010653385,929778020,179223960,554501340,3145813820,999,14028337780,2579461740,1572936880,20]⟩,⟨[fr511,fr38,fr30,fr513,fr50,fr5,fr9,fr10,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr36,fr506],[-259727628,907630758,28612170,19749264,15729169,109334428,107451936,629162764,92977802,17922396,55450134,314581382,1402833778,257946174,471875070,435791684,2]⟩,⟨[fr511,fr38,fr21,fr513,fr51,fr5,fr9,fr10,fr12,fr514,fr515,fr45,fr54,fr14,fr47,fr36,fr506],[-519455256,1951131701,178713195,39498528,15729169,218668856,415038572,943742148,185955604,35844792,110900268,629162764,15729169,2805667556,515892348,2187141228,4]⟩,⟨[fr511,fr38,fr513,fr52,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr36,fr506],[-1558365768,7333284828,118495584,15729169,656006568,2188865856,1887476304,2030410640,557866812,107534376,332700804,1887488292,8417002668,1547677044,629166760,6561423684,12]⟩,⟨[fr511,fr38,fr21,fr44,fr30,fr513,fr5,fr9,fr10,fr12,fr514,fr515,fr45,fr56,fr14,fr47,fr506],[-259727628,78609849,1143604289,235937535,1250862304,19749264,109334428,2866535584,78641849,92977802,17922396,55450134,314581382,15729169,1402833778,257946174,2]⟩,⟨[fr511,fr1,fr30,fr513,fr57,fr4,fr5,fr10,fr11,fr12,fr514,fr515,fr58,fr14,fr48,fr70,fr506],[-1298638140,1637621315,626768510,98746320,12088192,283176040,546672140,6745497785,129428810,464889010,89611980,277250670,66557653,7014168890,5445494160,3839002300,10]⟩,⟨[fr511,fr21,fr30,fr513,fr49,fr5,fr9,fr32,fr12,fr514,fr515,fr45,fr58,fr14,fr47,fr40,fr506],[-1298638140,6111060700,8613566990,98746320,78644846,546672140,17478281950,5505224295,464889010,89611980,277250670,1572906910,999,7014168890,1289730870,786528380,10]⟩,⟨[fr511,fr38,fr30,fr513,fr55,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr506],[-259727628,1222214138,1093570614,19749264,15729169,109334428,2551952204,314579384,1379541824,92977802,17922396,55450134,314581382,1402833778,257946174,157291690,2]⟩,⟨[fr511,fr21,fr30,fr513,fr51,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr58,fr14,fr47,fr506],[-2857003908,12972480448,13287610274,217241904,125833352,1202678708,30116266214,3460373224,4325917431,1022755822,197146356,609951474,3460395202,47187507,15431171558,2837407914,22]⟩,⟨[fr511,fr1,fr30,fr513,fr303,fr4,fr5,fr10,fr11,fr12,fr514,fr515,fr58,fr14,fr48,fr70,fr506],[-1298638140,2000267075,143240830,98746320,24176384,283176040,546672140,6322411065,854720330,464889010,89611980,277250670,54469461,7014168890,5082848400,3899443260,10]⟩,⟨[fr511,fr38,fr30,fr513,fr49,fr303,fr5,fr9,fr32,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr506],[-2597276280,12222121400,17227293820,197492640,157290691,999,1093344280,34956863600,23232799760,929778020,179223960,554501340,3145813820,14028337780,2579461740,1572936880,20]⟩,⟨[fr511,fr38,fr21,fr30,fr513,fr50,fr5,fr9,fr10,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr506],[-259727628,471839074,435791684,464403854,19749264,15729169,109334428,979035304,629162764,92977802,17922396,55450134,314581382,1402833778,257946174,471875070,2]⟩,⟨[fr511,fr21,fr30,fr513,fr52,fr5,fr9,fr10,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr36,fr506],[-1558365768,7333284828,5302874188,118495584,15729169,656006568,12794614232,1887476304,557866812,107534376,332700804,1887488292,8417002668,1547677044,629166760,1258549496,12]⟩,⟨[fr511,fr21,fr30,fr513,fr61,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr58,fr14,fr47,fr506],[-2857003908,12972480448,13287610274,217241904,125833352,1202678708,30116266214,3460373224,4325917431,1022755822,197146356,609951474,3460395202,47187507,15431171558,2837407914,22]⟩,⟨[fr511,fr1,fr30,fr513,fr62,fr4,fr5,fr10,fr11,fr12,fr514,fr515,fr58,fr14,fr48,fr70,fr506],[-32465953500,50973732235,2613965390,2468658000,48352768,7079401000,13666803500,156005283985,23302118970,11622225250,2240299500,6931266750,1676029517,175354222250,136016472080,104376350940,250]⟩,⟨[fr511,fr21,fr30,fr513,fr49,fr62,fr5,fr9,fr32,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr506],[-2597276280,12222141380,17227293820,197492640,157289692,333,1093344280,34956903560,11010665040,929778020,179223960,554501340,3145813820,14028337780,2579461740,1572910240,20]⟩,⟨[fr511,fr21,fr30,fr513,fr55,fr5,fr9,fr10,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr36,fr506],[-259727628,1222214138,936242928,19749264,15729169,109334428,2237296832,314579384,92977802,17922396,55450134,314581382,1402833778,257946174,157291690,157327686,2]⟩,⟨[fr511,fr1,fr30,fr513,fr63,fr4,fr5,fr10,fr11,fr12,fr514,fr515,fr58,fr14,fr48,fr70,fr506],[-16882295820,26003471975,1862130790,1283702160,12088192,3681288520,7106737820,81345170405,11111364290,6043557130,1164955740,3604258710,877337681,91184195570,70670542160,54440101900,130]⟩,⟨[fr511,fr21,fr30,fr513,fr49,fr63,fr5,fr9,fr32,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr506],[-5194552560,24444282760,34454614280,394985280,314579384,333,2186688560,69913860400,22021356720,1859556040,358447920,1109002680,6291627640,28056675560,5158923480,3145807160,40]⟩,⟨[fr511,fr21,fr30,fr513,fr55,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr506],[-259727628,1222214138,1093570614,19749264,15729169,109334428,2551952204,314579384,157327686,92977802,17922396,55450134,314581382,1402833778,257946174,157291690,2]⟩,⟨[fr511,fr1,fr513,fr57,fr3,fr4,fr5,fr9,fr10,fr11,fr12,fr514,fr515,fr14,fr40,fr315,fr506],[-259727628,621659548,19749264,15729169,500523236,56635208,109334428,71332554,1101073830,614156332,92977802,17922396,55450134,1402833778,157291690,1722737374,2]⟩,⟨[fr511,fr1,fr38,fr513,fr59,fr4,fr5,fr10,fr11,fr12,fr514,fr515,fr14,fr40,fr70,fr315,fr506],[-259727628,364379819,128643524,19749264,15729169,56635208,109334428,600550594,99596874,92977802,17922396,55450134,1402833778,157291690,443219585,1093570614,2]⟩]
private theorem frk16007:FQ.allOk 16 frc16007=true:=by decide +kernel
@[reducible] private noncomputable def frc16008:List FQ.C:=[⟨[fr511,fr1,fr123,fr513,fr61,fr4,fr5,fr300,fr10,fr11,fr12,fr514,fr515,fr14,fr70,fr315,fr506],[-259727628,428701581,28648166,19749264,15729169,56635208,109334428,471875070,471907070,256888564,92977802,17922396,55450134,1402833778,164309801,1722737374,2]⟩,⟨[fr511,fr1,fr38,fr513,fr62,fr4,fr5,fr10,fr11,fr12,fr514,fr515,fr14,fr40,fr70,fr315,fr506],[-1558365768,2186278914,771861144,118495584,15729169,339811248,656006568,3917886944,597581244,557866812,107534376,332700804,8417002668,629166760,2344734130,6561423684,12]⟩,⟨[fr511,fr1,fr38,fr513,fr63,fr4,fr5,fr10,fr11,fr12,fr514,fr515,fr14,fr40,fr70,fr315,fr506],[-3116731536,5001724588,285388768,236991168,15729169,679622496,1312013136,7835773888,2453496008,1115733624,215068752,665401608,16834005336,629166760,5318635020,14381180888,24]⟩,⟨[fr511,fr1,fr44,fr30,fr513,fr4,fr5,fr9,fr10,fr11,fr12,fr514,fr515,fr69,fr14,fr48,fr506],[-259727628,1300823987,60586154,28648166,19749264,56635208,109334428,1801541144,1397597519,1972485210,92977802,17922396,55450134,15729169,1402833778,1222214138,2]⟩,⟨[fr511,fr21,fr30,fr513,fr49,fr5,fr9,fr32,fr12,fr514,fr515,fr45,fr69,fr14,fr47,fr40,fr506],[-1298638140,6111070690,8613586970,98746320,78644846,546672140,17478331900,5505244275,464889010,89611980,277250670,1572906910,999,7014168890,1289730870,786518390,10]⟩,⟨[fr511,fr38,fr30,fr513,fr50,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr506],[-259727628,907630758,464403854,19749264,15729169,109334428,979035304,629162764,435791684,92977802,17922396,55450134,314581382,1402833778,257946174,471875070,2]⟩,⟨[fr511,fr21,fr30,fr513,fr51,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr69,fr14,fr47,fr506],[-2597276280,12222141380,12508623040,197492640,110104183,1093344280,28665355840,3145793840,4168589745,929778020,179223960,554501340,3145813820,47187507,14028337780,2579461740,20]⟩,⟨[fr511,fr1,fr38,fr30,fr513,fr4,fr5,fr9,fr10,fr11,fr12,fr514,fr515,fr69,fr14,fr48,fr506],[-259727628,1058479371,121172308,149820474,19749264,56635208,109334428,1680368836,1458183673,1487795978,92977802,17922396,55450134,15729169,1402833778,1101041830,2]⟩,⟨[fr511,fr21,fr30,fr513,fr61,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr45,fr69,fr14,fr47,fr506],[-2597276280,12222141380,12508623040,197492640,110104183,1093344280,28665355840,3145793840,4168589745,929778020,179223960,554501340,3145813820,47187507,14028337780,2579461740,20]⟩,⟨[fr511,fr1,fr38,fr30,fr513,fr5,fr10,fr12,fr514,fr515,fr45,fr69,fr14,fr47,fr48,fr70,fr506],[-259727628,218294953,121172308,149820474,19749264,109334428,1458183673,92977802,17922396,55450134,96286429,15729169,1402833778,39651221,1101041830,840184418,2]⟩,⟨[fr511,fr38,fr21,fr513,fr52,fr5,fr9,fr10,fr12,fr514,fr515,fr45,fr14,fr47,fr40,fr36,fr506],[-1558365768,5302874188,2030410640,118495584,15729169,656006568,2188865856,1887476304,557866812,107534376,332700804,1887488292,8417002668,1547677044,629166760,6561423684,12]⟩,⟨[fr511,fr28,fr1,fr21,fr29,fr30,fr513,fr5,fr9,fr10,fr32,fr12,fr514,fr515,fr35,fr14,fr506],[-278623030,17299536,111647053,1003499642,88093546,1836109786,19749264,109334428,4129703704,165141527,627732387,92977802,17922396,55450134,14158802,1402833778,2]⟩,⟨[fr511,fr28,fr1,fr38,fr29,fr30,fr513,fr9,fr10,fr32,fr12,fr509,fr514,fr510,fr73,fr14,fr506],[-1048750892,146273622,1753030671,9872191996,146273622,7278734988,118495584,22937577964,587323305,10601523289,557866812,656006568,107534376,332700804,14158802,8417002668,12]⟩,⟨[fr38,fr21,fr513,fr5,fr9,fr10,fr12,fr514,fr517,fr518,fr45,fr37,fr14,fr47,fr40,fr41,fr506],[8134124608,1086660500,118495584,656006568,4076366136,1887476304,557866812,107534376,332700804,3356013379,1887488292,62916676,8417002668,1547677044,7505173824,8448923964,12]⟩,⟨[fr21,fr30,fr513,fr5,fr9,fr32,fr12,fr514,fr517,fr518,fr45,fr37,fr46,fr14,fr47,fr40,fr506],[3055545335,4306833445,49373160,273336070,8739255860,983152230,232444505,44805990,138625335,649317405,786453455,333,39322423,3507084445,644865435,393219235,5]⟩,⟨[fr38,fr30,fr513,fr5,fr9,fr10,fr12,fr514,fr517,fr518,fr45,fr54,fr14,fr47,fr40,fr36,fr506],[907630758,421841395,19749264,109334428,893910386,629162764,92977802,17922396,55450134,259727628,314581382,15729169,1402833778,257946174,471875070,42562459,2]⟩,⟨[fr38,fr21,fr44,fr30,fr513,fr5,fr9,fr10,fr12,fr514,fr517,fr518,fr45,fr56,fr14,fr47,fr506],[78609849,1143604289,235937535,1250862304,19749264,109334428,2866535584,78641849,92977802,17922396,55450134,259727628,314581382,15729169,1402833778,257946174,2]⟩,⟨[fr1,fr38,fr513,fr5,fr9,fr10,fr12,fr514,fr517,fr518,fr45,fr37,fr58,fr14,fr47,fr40,fr506],[32680032245,167152697970,2962389600,16400164200,103902288160,14506875355,13946670300,2688359400,8317520100,38135329670,14507175055,164762906,2112230991,210425066700,6011893855,166507035690,300]⟩,⟨[fr38,fr21,fr30,fr513,fr5,fr9,fr10,fr12,fr514,fr517,fr518,fr45,fr69,fr14,fr47,fr40,fr506],[1179651679,42562459,149820474,19749264,109334428,664451924,314579384,92977802,17922396,55450134,259727628,314581382,15729169,1402833778,257946174,1101041830,2]⟩,⟨[fr28,fr1,fr21,fr29,fr30,fr513,fr5,fr9,fr10,fr32,fr12,fr514,fr517,fr518,fr35,fr14,fr506],[17299536,111647053,1003499642,88093546,1836109786,19749264,109334428,4129703704,165141527,627732387,92977802,17922396,55450134,278623030,14158802,1402833778,2]⟩,⟨[fr28,fr38,fr524,fr2,fr508,fr44,fr513,fr4,fr5,fr9,fr12,fr514,fr528,fr14,fr68,fr89,fr506],[188750028,6215727092,332700804,2250057904,11106318836,5647534432,118495584,339811248,656006568,10071539736,557866812,107534376,2576792173,6166944764,3774976584,2044230868,12]⟩,⟨[fr38,fr524,fr2,fr508,fr44,fr513,fr4,fr5,fr9,fr12,fr514,fr528,fr54,fr14,fr68,fr89,fr506],[3573226700,332700804,1872557848,14126319284,5647534432,118495584,339811248,656006568,5919039120,557866812,107534376,2576792173,94375014,6544444820,3774976584,4403606218,12]⟩,⟨[fr38,fr524,fr2,fr508,fr44,fr513,fr4,fr5,fr9,fr12,fr514,fr528,fr58,fr14,fr68,fr89,fr506],[700398910,55450134,364523538,2616539364,679102922,19749264,56635208,109334428,1301089900,92977802,17922396,521218848,15729169,1038310240,629162764,629073243,2]⟩,⟨[fr38,fr524,fr2,fr508,fr44,fr513,fr4,fr5,fr9,fr12,fr514,fr528,fr69,fr14,fr68,fr89,fr506],[4831560220,332700804,2501724608,15384652804,4389200912,118495584,339811248,656006568,9694039680,557866812,107534376,3205958933,94375014,5915278060,3774976584,3145272698,12]⟩]
private theorem frk16008:FQ.allOk 16 frc16008=true:=by decide +kernel
@[reducible] private noncomputable def frc16009:List FQ.C:=[⟨[fr38,fr524,fr513,fr5,fr12,fr13,fr320,fr321,fr514,fr528,fr35,fr14,fr322,fr60,fr82,fr89,fr506],[4672116284,554501340,197492640,1093344280,929778020,1998,23518941440,1572906910,179223960,1941514275,314581382,14028337780,691973448,3901915336,26664755260,7836156786,20]⟩,⟨[fr534,fr2,fr21,fr520,fr6,fr9,fr13,fr509,fr521,fr45,fr87,fr535,fr14,fr82,fr100,fr89,fr536],[27725067,73721473,359438367,9874632,54667214,225622678,15729169,590368087,8961198,28317604,388302855,46488901,627695416,168329198,89616976,172743807,1]⟩,⟨[fr2,fr21,fr520,fr6,fr9,fr13,fr509,fr521,fr537,fr45,fr538,fr87,fr535,fr14,fr100,fr89,fr536],[778987234,2156630202,59247792,328003284,2700369652,94375014,4215525314,53767188,166350402,169905624,82185803,2666475526,278933406,3429514100,1547677044,1036462842,6]⟩,⟨[fr539,fr2,fr21,fr6,fr7,fr9,fr13,fr509,fr521,fr537,fr45,fr87,fr535,fr14,fr100,fr89,fr536],[82185803,778987234,2156630202,328003284,59247792,2700369652,94375014,4215525314,53767188,166350402,169905624,2666475526,278933406,3429514100,1547677044,1036462842,6]⟩,⟨[fr554,fr2,fr86,fr4,fr6,fr9,fr10,fr12,fr13,fr125,fr555,fr108,fr556,fr551,fr14,fr70,fr536],[698179572,307307814,299135214,84952812,164001642,571004939,43999055,139466703,47187507,471872073,26883594,82185803,29623896,83175201,1796942853,817366635,3]⟩,⟨[fr512,fr21,fr30,fr513,fr5,fr9,fr32,fr12,fr13,fr596,fr514,fr296,fr45,fr72,fr14,fr47,fr595],[1724291292,71361871064,19288427924,193678348,400,102976042192,15518685628,1066004552,111631832,3290118711,60203120,60894784,1724291292,1724291292,1732263932,1401738200,4]⟩,⟨[fr1,fr38,fr513,fr4,fr5,fr9,fr11,fr12,fr596,fr514,fr296,fr37,fr14,fr40,fr41,fr89,fr595],[3498396396,3528614670,290517522,483829638,600,81380382,1823918916,1599006828,1924770217,90304680,91342176,55815916,2598395898,5579988726,6417227466,934959736,6]⟩,⟨[fr21,fr30,fr513,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr46,fr14,fr47,fr48,fr595],[677932300,5394469964,193678348,400,3387869188,2332264264,179515956,1066004552,399695287,60203120,60894784,1724291292,55815916,1732263932,1401738200,558159160,4]⟩,⟨[fr38,fr30,fr513,fr49,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr595],[1236091460,5394469964,193678348,55815916,400,3946028348,1215945944,3927323636,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,4]⟩,⟨[fr1,fr21,fr30,fr513,fr50,fr4,fr5,fr9,fr10,fr11,fr12,fr596,fr514,fr296,fr14,fr40,fr595],[2890359424,119773140,929196684,193678348,55815916,322553092,400,796200636,558223160,2332136264,1066004552,399695287,60203120,60894784,1732263932,1674477480,4]⟩,⟨[fr21,fr44,fr30,fr513,fr51,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr595],[1236091460,837238740,3719992484,193678348,55815916,400,1713391708,1495025524,1016754696,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,4]⟩,⟨[fr1,fr21,fr30,fr513,fr52,fr4,fr5,fr9,fr11,fr32,fr12,fr596,fr514,fr296,fr14,fr40,fr595],[6996792792,3708274380,9485499972,581035044,27907958,967659276,1200,15784805748,3647837832,5581783600,3198013656,1199085861,180609360,182684352,5196791796,1116318320,12]⟩,⟨[fr1,fr21,fr30,fr513,fr53,fr4,fr5,fr9,fr11,fr32,fr12,fr596,fr514,fr296,fr14,fr40,fr595],[6996792792,3708274380,10601818292,581035044,13953979,967659276,1200,18017442388,3647837832,6698101920,3198013656,1199085861,180609360,182684352,5196791796,558159160,12]⟩,⟨[fr30,fr513,fr57,fr5,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr54,fr14,fr47,fr48,fr36,fr595],[7740036890,387356696,77735217,800,7376257728,808213639,2132009104,799390574,120406240,121789568,3448582584,33896615,3464527864,2803476400,1794250620,337173838,8]⟩,⟨[fr1,fr30,fr513,fr59,fr5,fr10,fr12,fr596,fr514,fr296,fr45,fr54,fr14,fr47,fr48,fr198,fr595],[1994882672,4967802048,387356696,77735217,800,6936079396,2132009104,799390574,120406240,121789568,1453699912,33896615,3464527864,808593728,1794250620,1523842871,8]⟩,⟨[fr1,fr30,fr513,fr61,fr5,fr10,fr12,fr596,fr514,fr296,fr45,fr54,fr14,fr47,fr48,fr198,fr595],[3989765344,9935604096,774713392,77735217,1600,12317454452,4264018208,1598781148,240812480,243579136,2907399824,145528447,6929055728,1617187456,2033796900,3436361827,16]⟩,⟨[fr1,fr30,fr513,fr62,fr5,fr10,fr12,fr596,fr514,fr296,fr45,fr54,fr14,fr47,fr48,fr198,fr595],[14521441708,30736008972,2517818524,77735217,5200,42752459564,13858059176,5196038731,782640560,791632192,7894345088,259195606,22519431116,3701154892,10885276860,9321964534,52]⟩,⟨[fr1,fr30,fr513,fr63,fr5,fr10,fr12,fr596,fr514,fr296,fr45,fr54,fr14,fr47,fr48,fr198,fr595],[3989765344,9935604096,774713392,11105031,1600,13427957552,4264018208,1598781148,240812480,243579136,2907399824,90003292,6929055728,1617187456,3144300000,3158736052,16]⟩,⟨[fr21,fr30,fr513,fr49,fr5,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr36,fr595],[1236091460,3421455790,193678348,55815916,400,1215945944,718218002,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,1973014174,4]⟩,⟨[fr21,fr30,fr513,fr55,fr50,fr5,fr10,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr198,fr595],[27916919560,73075099220,4841958700,1246129553,149268347,10000,61291973540,26650113800,9992382175,1505078000,1522369600,43107282300,43306598300,35043455000,16939345940,22413803480,100]⟩,⟨[fr21,fr30,fr513,fr51,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr54,fr14,fr47,fr198,fr595],[677932300,3161833324,193678348,27907958,400,38914228,2890423424,1066004552,399695287,60203120,60894784,1724291292,27907958,1732263932,1401738200,797262574,4]⟩,⟨[fr21,fr30,fr513,fr52,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr198,fr595],[3708274380,9485499972,581035044,27907958,1200,1791220164,6996792792,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,1116318320,1415009192,12]⟩,⟨[fr21,fr30,fr513,fr53,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr198,fr595],[3708274380,10601818292,581035044,13953979,1200,4023856804,6996792792,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,558159160,298690872,12]⟩,⟨[fr1,fr30,fr513,fr3,fr4,fr5,fr9,fr11,fr12,fr596,fr514,fr296,fr54,fr14,fr302,fr89,fr595],[3448582584,929196684,193678348,1554704340,322553092,400,1792873816,3448582584,1066004552,399695287,60203120,60894784,55815916,1732263932,1674477480,837174740,4]⟩]
private theorem frk16009:FQ.allOk 16 frc16009=true:=by decide +kernel
@[reducible] private noncomputable def frc16010:List FQ.C:=[⟨[fr38,fr44,fr30,fr513,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr56,fr14,fr47,fr70,fr595],[1236091460,837238740,3719992484,193678348,400,1713391708,1236155460,1066004552,399695287,60203120,60894784,1724291292,55815916,1732263932,1401738200,258870064,4]⟩,⟨[fr30,fr513,fr57,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr58,fr14,fr47,fr48,fr595],[17510286056,774713392,189367049,1600,3382492252,14752515456,5171987229,4264018208,1598781148,240812480,243579136,6897165168,33896615,6929055728,5606952800,4605399690,16]⟩,⟨[fr21,fr30,fr513,fr49,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr595],[1236091460,5394469964,193678348,55815916,400,3946028348,1215945944,2691232176,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,4]⟩,⟨[fr21,fr30,fr513,fr55,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr70,fr595],[1236091460,3161833324,193678348,55815916,400,597073388,1674541480,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,657722784,4]⟩,⟨[fr21,fr30,fr513,fr51,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr58,fr14,fr47,fr595],[11922528580,39245439844,2130461828,446527328,4400,13823876348,25654906904,1974675516,11726050072,4396648157,662234320,669842624,18967204212,167447748,19054903252,15419120200,44]⟩,⟨[fr38,fr30,fr513,fr52,fr5,fr9,fr32,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr70,fr595],[3708274380,9485499972,581035044,27907958,1200,1791220164,9290057980,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,1116318320,6996792792,12]⟩,⟨[fr38,fr30,fr513,fr53,fr5,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr60,fr70,fr36,fr595],[3708274380,195441992,581035044,13953979,1200,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,558159160,16788895796,6996792792,10406376300,12]⟩,⟨[fr30,fr513,fr59,fr303,fr5,fr10,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr48,fr60,fr70,fr595],[4967802048,387356696,77735217,33896615,800,6259651900,2132009104,799390574,120406240,121789568,3448582584,3464527864,2803476400,1794250620,3989765344,2671310168,8]⟩,⟨[fr38,fr30,fr513,fr55,fr50,fr5,fr10,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr60,fr595],[15649528520,41643813100,2905175220,692646571,144592169,6000,37875807340,15990068280,5995429305,903046800,913421760,25864369380,25983958980,21026073000,11264230780,5503116080,60]⟩,⟨[fr21,fr30,fr513,fr51,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr58,fr14,fr47,fr36,fr595],[11922528580,37270764328,2130461828,446527328,4400,9874525316,25654906904,11726050072,4396648157,662234320,669842624,18967204212,167447748,19054903252,15419120200,1974675516,44]⟩,⟨[fr38,fr30,fr513,fr52,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr595],[3708274380,9485499972,581035044,27907958,1200,1791220164,6996792792,2293265188,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,1116318320,12]⟩,⟨[fr38,fr21,fr30,fr513,fr53,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr595],[298690872,3409583508,10601818292,581035044,13953979,1200,4023856804,6996792792,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,558159160,12]⟩,⟨[fr21,fr30,fr513,fr61,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr58,fr14,fr47,fr595],[11922528580,39245439844,2130461828,446527328,4400,13823876348,25654906904,1974675516,11726050072,4396648157,662234320,669842624,18967204212,167447748,19054903252,15419120200,44]⟩,⟨[fr30,fr513,fr62,fr5,fr10,fr12,fr596,fr514,fr296,fr45,fr58,fr14,fr47,fr48,fr60,fr70,fr595],[58310184620,4841958700,189367049,10000,75056000230,26650113800,9992382175,1505078000,1522369600,43107282300,259195606,43306598300,35043455000,28310330440,57446748760,39871267250,100]⟩,⟨[fr38,fr30,fr513,fr49,fr5,fr9,fr32,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr70,fr595],[1236091460,5394469964,193678348,55815916,400,3946028348,5143269580,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,1215945944,4]⟩,⟨[fr38,fr21,fr30,fr513,fr52,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr595],[1415009192,2293265188,9485499972,581035044,27907958,1200,1791220164,6996792792,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,1116318320,12]⟩,⟨[fr30,fr513,fr63,fr5,fr10,fr12,fr596,fr514,fr296,fr45,fr58,fr14,fr47,fr48,fr60,fr70,fr595],[129162853248,10071274096,189367049,20800,159600834180,55432236704,20784154924,3130562240,3166528768,89663147184,630023044,90077724464,72890386400,57976525480,103733898944,77629958508,208]⟩,⟨[fr38,fr30,fr513,fr49,fr5,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr60,fr70,fr36,fr595],[1236091460,251200384,193678348,55815916,400,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,6340510812,1215945944,5143269580,4]⟩,⟨[fr64,fr65,fr66,fr513,fr3,fr4,fr5,fr139,fr12,fr67,fr596,fr514,fr296,fr58,fr14,fr68,fr595],[4465273280,6962684720,5214954008,193678348,2483901024,322553092,400,1303439956,1066004552,9959370868,399695287,60203120,60894784,55815916,1732263932,3448582584,4]⟩,⟨[fr1,fr513,fr57,fr3,fr4,fr5,fr10,fr11,fr32,fr12,fr596,fr514,fr296,fr14,fr40,fr315,fr595],[4039501520,193678348,55815916,4158378504,322553092,400,2570914388,4630420456,1336263732,1066004552,399695287,60203120,60894784,1732263932,558159160,5394469964,4]⟩,⟨[fr1,fr123,fr513,fr59,fr4,fr5,fr10,fr11,fr32,fr12,fr596,fr514,fr296,fr14,fr40,fr315,fr595],[3481342360,1925741864,193678348,55815916,322553092,400,87013364,5439844000,1587528116,1066004552,399695287,60203120,60894784,1732263932,558159160,3161833324,4]⟩,⟨[fr1,fr513,fr61,fr3,fr4,fr5,fr300,fr10,fr11,fr32,fr12,fr596,fr514,fr296,fr14,fr315,fr595],[3481342360,193678348,55815916,2483901024,322553092,400,1674477480,896436908,3514102136,778104572,1066004552,399695287,60203120,60894784,1732263932,5394469964,4]⟩,⟨[fr1,fr123,fr513,fr62,fr4,fr5,fr10,fr11,fr32,fr12,fr596,fr514,fr296,fr14,fr40,fr315,fr595],[10444027080,5777225592,581035044,27907958,967659276,1200,261040092,16319532000,5320743508,3198013656,1199085861,180609360,182684352,5196791796,1116318320,9485499972,12]⟩,⟨[fr1,fr123,fr513,fr63,fr4,fr5,fr10,fr11,fr32,fr12,fr596,fr514,fr296,fr14,fr40,fr315,fr595],[10444027080,6893543912,581035044,13953979,967659276,1200,261040092,17435850320,6437061828,3198013656,1199085861,180609360,182684352,5196791796,558159160,10601818292,12]⟩]
private theorem frk16010:FQ.allOk 16 frc16010=true:=by decide +kernel
@[reducible] private noncomputable def frc16011:List FQ.C:=[⟨[fr30,fr513,fr57,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr69,fr14,fr47,fr48,fr595],[12793748392,581035044,133551133,1200,2028419964,11742318892,3158687353,3198013656,1199085861,180609360,182684352,5172873876,33896615,5196791796,4205214600,3708274380,12]⟩,⟨[fr1,fr38,fr30,fr513,fr50,fr4,fr5,fr9,fr10,fr11,fr12,fr596,fr514,fr296,fr14,fr40,fr595],[2770586284,119773140,929196684,193678348,55815916,322553092,400,556654356,677996300,2092589984,1066004552,399695287,60203120,60894784,1732263932,1674477480,4]⟩,⟨[fr38,fr30,fr513,fr51,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr69,fr14,fr47,fr595],[6180457300,18599962420,968391740,195355706,2000,8566958540,11661321320,7496656450,5330022760,1998476435,301015600,304473920,8621456460,83723874,8661319660,7008691000,20]⟩,⟨[fr21,fr30,fr513,fr52,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr70,fr595],[3708274380,9485499972,581035044,27907958,1200,1791220164,5581783600,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,1116318320,1415009192,12]⟩,⟨[fr1,fr38,fr30,fr513,fr53,fr4,fr5,fr11,fr32,fr12,fr596,fr514,fr296,fr14,fr40,fr36,fr595],[6996792792,3708274380,1593097098,581035044,13953979,967659276,1200,3647837832,1397655106,3198013656,1199085861,180609360,182684352,5196791796,558159160,9008721194,12]⟩,⟨[fr1,fr30,fr513,fr59,fr4,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr69,fr14,fr48,fr595],[4854380627,7451703072,581035044,133551133,649166027,1200,3724113238,9558960925,3198013656,1199085861,180609360,182684352,318493249,33896615,5196791796,3708274380,12]⟩,⟨[fr38,fr21,fr30,fr513,fr55,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr595],[657722784,578368676,3161833324,193678348,55815916,400,597073388,2332264264,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,4]⟩,⟨[fr21,fr30,fr513,fr51,fr5,fr9,fr10,fr12,fr596,fr514,fr296,fr45,fr69,fr14,fr47,fr36,fr595],[6180457300,17283763270,968391740,195355706,2000,5934560240,11661321320,5330022760,1998476435,301015600,304473920,8621456460,83723874,8661319660,7008691000,1316199150,20]⟩,⟨[fr38,fr30,fr513,fr61,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr69,fr14,fr47,fr595],[6180457300,18599962420,968391740,195355706,2000,8566958540,11661321320,7496656450,5330022760,1998476435,301015600,304473920,8621456460,83723874,8661319660,7008691000,20]⟩,⟨[fr1,fr30,fr513,fr62,fr5,fr10,fr12,fr596,fr514,fr296,fr45,fr69,fr14,fr47,fr48,fr70,fr595],[1138021476,2343320884,193678348,7029007,400,3127745250,1066004552,399695287,60203120,60894784,586269816,13641874,1732263932,263716724,1236091460,538680458,4]⟩,⟨[fr21,fr30,fr513,fr51,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr45,fr69,fr14,fr47,fr595],[6180457300,18599962420,968391740,195355706,2000,8566958540,11661321320,1316199150,5330022760,1998476435,301015600,304473920,8621456460,83723874,8661319660,7008691000,20]⟩,⟨[fr1,fr30,fr513,fr63,fr5,fr10,fr12,fr596,fr514,fr296,fr45,fr69,fr14,fr47,fr48,fr70,fr595],[39897653440,99356040960,7747133920,133551133,16000,128343153220,42640182080,15987811480,2408124800,2435791360,29073998240,630023044,69290557280,16171874560,49443658400,23937080700,160]⟩,⟨[fr1,fr38,fr30,fr513,fr49,fr5,fr32,fr12,fr596,fr514,fr296,fr45,fr14,fr47,fr40,fr36,fr595],[1215945944,1236091460,2205509846,193678348,55815916,400,1954309462,1066004552,399695287,60203120,60894784,508345348,1732263932,185792256,558159160,3188960118,4]⟩,⟨[fr28,fr1,fr29,fr30,fr513,fr5,fr9,fr10,fr32,fr12,fr596,fr514,fr296,fr125,fr35,fr14,fr595],[30993559,187550362,434184924,7255734092,193678348,400,8358069112,1042020347,2383435790,1066004552,709905975,60203120,60894784,482272179,80638273,1732263932,4]⟩,⟨[fr2,fr508,fr44,fr513,fr3,fr5,fr12,fr13,fr514,fr308,fr45,fr604,fr14,fr47,fr60,fr89,fr595],[2045515004,24782525512,12391262756,581035044,10393478480,1200,3198013656,334895496,180609360,182684352,5172873876,4040093459,3151276792,4205214600,12705994144,16482100764,12]⟩,⟨[fr2,fr508,fr44,fr513,fr3,fr5,fr12,fr514,fr308,fr45,fr604,fr54,fr14,fr47,fr60,fr89,fr595],[867891388,10307425424,4316473972,193678348,748118248,400,1066004552,60203120,60894784,1724291292,1393211083,55815916,864372544,1401738200,3491119168,5214954008,4]⟩,⟨[fr2,fr508,fr44,fr513,fr3,fr5,fr12,fr514,fr308,fr45,fr604,fr58,fr14,fr47,fr60,fr89,fr595],[3161833324,33713072072,10158626116,581035044,1128036424,1200,3198013656,180609360,182684352,5172873876,5156411779,167447748,2034958472,4205214600,8240720864,15644862024,12]⟩,⟨[fr2,fr508,fr44,fr513,fr3,fr5,fr12,fr514,fr308,fr45,fr604,fr69,fr14,fr47,fr60,fr89,fr595],[3719992484,33154912912,10716785276,581035044,11718104,1200,3198013656,180609360,182684352,5172873876,5295951569,167447748,1476799312,4205214600,6008084224,15644862024,12]⟩,⟨[fr513,fr3,fr5,fr139,fr12,fr320,fr321,fr514,fr308,fr604,fr35,fr14,fr322,fr60,fr82,fr89,fr595],[96839174,113563282,200,607972972,533002276,3813553302,279079580,30101560,30447392,157046295,55815916,866131966,61987118,3481342360,4979685434,2467937214,2]⟩,⟨[fr513,fr79,fr3,fr5,fr12,fr321,fr514,fr308,fr599,fr35,fr327,fr14,fr60,fr100,fr89,fr315,fr595],[96839174,4979685434,113563282,200,533002276,279079580,30101560,30447392,157046295,55815916,61987118,866131966,3481342360,1290106368,2467937214,4371712462,2]⟩,⟨[fr513,fr79,fr3,fr5,fr12,fr321,fr514,fr308,fr600,fr601,fr35,fr327,fr14,fr60,fr100,fr315,fr595],[193678348,5023496440,5163000992,400,1066004552,558159160,60203120,60894784,4935874428,919876017,111631832,123974236,1732263932,6962684720,2580212736,8743424924,4]⟩,⟨[fr2,fr21,fr86,fr39,fr520,fr4,fr6,fr11,fr13,fr509,fr521,fr604,fr337,fr606,fr535,fr14,fr607],[2045515004,1927361736,70422540,10708209868,581035044,967659276,1200,362462116,334895496,19634112328,180609360,4040093459,12391262756,182684352,3198013656,3151276792,12]⟩,⟨[fr540,fr2,fr86,fr39,fr520,fr338,fr3,fr6,fr13,fr509,fr608,fr521,fr45,fr535,fr14,fr98,fr607],[4225142404,2045515004,4295564944,8410429200,581035044,146010047,14689043424,1200,334895496,3017707168,182684352,180609360,967659276,3198013656,3151276792,8166120352,12]⟩,⟨[fr554,fr111,fr2,fr3,fr6,fr10,fr32,fr12,fr13,fr124,fr125,fr45,fr555,fr610,fr556,fr14,fr607],[2086606710,-146010047,511378751,1547065970,300,458262771,17605635,799503414,83723874,1588249268,1051303650,241914819,45152340,45671088,145258761,787819198,3]⟩]
private theorem frk16011:FQ.allOk 16 frc16011=true:=by decide +kernel
@[reducible] private noncomputable def frc16012:List FQ.C:=[⟨[fr567,fr554,fr618,fr2,fr520,fr3,fr4,fr6,fr32,fr12,fr13,fr616,fr521,fr14,fr60,fr68,fr607],[-146010047,8346426840,12391262756,2045515004,581035044,10393478480,967659276,1200,70422540,3198013656,334895496,182684352,180609360,3151276792,12705994144,10345747752,12]⟩,⟨[fr0,fr38,fr508,fr44,fr30,fr3,fr5,fr6,fr7,fr8,fr12,fr13,fr45,fr14,fr47,fr89,fr646],[483160008,273856306,590861972,295430986,141222447,132636859,64197625,18414465,8865367,4190061,70989115,10863650,147715493,713350792,120339825,21558680,1]⟩,⟨[fr0,fr38,fr508,fr44,fr30,fr5,fr6,fr7,fr8,fr9,fr12,fr13,fr45,fr58,fr14,fr47,fr646],[14011640232,7282071769,19190937708,7539528334,5123421223,1861731125,534019485,257095643,121511769,1396179415,2058684335,212248824,4283749297,51398513,20687172968,3489854925,29]⟩,⟨[fr0,fr38,fr2,fr508,fr44,fr5,fr6,fr7,fr8,fr9,fr12,fr13,fr45,fr69,fr14,fr47,fr646],[55262356518,27542247336,6578889333,63020294840,19522922695,4301240875,1233769155,593979589,280734087,16585624268,4756270705,42880280,9896938031,342492135,41215613731,8062768275,67]⟩,⟨[fr38,fr649,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr73,fr14,fr47,fr40,fr41,fr646],[11037372364,220973580,770371500,4361757964,937895832,5797723168,851869380,1380611645,106384404,50280732,2033313516,43454600,8560209504,2747715900,4301945364,4301945364,12]⟩,⟨[fr1,fr38,fr44,fr649,fr4,fr5,fr9,fr10,fr11,fr12,fr650,fr651,fr296,fr46,fr14,fr48,fr646],[797235316,21721300,467131947,36828930,54751336,128395250,286316532,977749497,1003608660,141978230,87066384,17730734,8380122,10863650,1426701584,1042900394,2]⟩,⟨[fr38,fr30,fr649,fr49,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr646],[532310847,467131947,18414465,5431825,64197625,801637041,78157986,834396611,70989115,43533192,8865367,4190061,147715493,713350792,120339825,54318250,1]⟩,⟨[fr1,fr38,fr30,fr649,fr50,fr5,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr646],[67454959,847348694,65171894,36828930,10863650,128395250,523407013,432610181,141978230,87066384,17730734,8380122,227976027,1426701584,173224691,325909500,2]⟩,⟨[fr38,fr44,fr30,fr649,fr51,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr646],[532310847,81477375,304177197,18414465,5431825,64197625,584364041,105317111,671441861,70989115,43533192,8865367,4190061,147715493,713350792,120339825,1]⟩,⟨[fr1,fr38,fr649,fr52,fr5,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr36,fr646],[71971059,3193865082,110486790,5431825,385185750,1048795857,1732376543,425934690,261199152,53192202,25140366,814321899,4280104752,650067891,217273000,1499153682,6]⟩,⟨[fr38,fr30,fr649,fr53,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr646],[6387730164,3432853364,220973580,5431825,770371500,6577822492,2241533832,6753664332,851869380,522398304,106384404,50280732,1772585916,8560209504,1444077900,217273000,12]⟩,⟨[fr1,fr38,fr30,fr649,fr5,fr9,fr10,fr12,fr650,fr651,fr296,fr45,fr54,fr14,fr47,fr48,fr646],[116172764,260719597,32585947,18414465,64197625,1935819,505167722,70989115,43533192,8865367,4190061,31542729,5431825,713350792,4167061,162954750,1]⟩,⟨[fr21,fr30,fr649,fr49,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr646],[532310847,467131947,18414465,5431825,64197625,801637041,78157986,302085764,70989115,43533192,8865367,4190061,147715493,713350792,120339825,54318250,1]⟩,⟨[fr38,fr30,fr649,fr55,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr646],[532310847,249858947,18414465,5431825,64197625,475727541,186794486,508487111,70989115,43533192,8865367,4190061,147715493,713350792,120339825,54318250,1]⟩,⟨[fr38,fr30,fr649,fr51,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr54,fr14,fr47,fr646],[955985194,499717894,36828930,5431825,128395250,842818582,482225472,881178597,141978230,87066384,17730734,8380122,295430986,5431825,1426701584,240679650,2]⟩,⟨[fr38,fr30,fr649,fr52,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr646],[3193865082,1499153682,110486790,5431825,385185750,2854365246,1120766916,3159559166,425934690,261199152,53192202,25140366,886292958,4280104752,722038950,217273000,6]⟩,⟨[fr38,fr21,fr44,fr30,fr649,fr5,fr9,fr10,fr12,fr650,fr651,fr296,fr45,fr56,fr14,fr47,fr646],[105301111,427009736,81477375,304177197,18414465,64197625,584364041,105317111,70989115,43533192,8865367,4190061,147715493,5431825,713350792,120339825,1]⟩,⟨[fr1,fr21,fr649,fr57,fr4,fr5,fr9,fr10,fr11,fr12,fr650,fr651,fr296,fr58,fr14,fr48,fr646],[13608826525,6662851960,736578600,61562351,1095026720,2567905000,10397209990,18776656755,15400413610,2839564600,1741327680,354614680,167602440,155710649,28534031680,13072475430,40]⟩,⟨[fr1,fr38,fr649,fr49,fr5,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr36,fr646],[132626853,1064621694,36828930,10863650,128395250,23689119,867156181,141978230,87066384,17730734,8380122,162804133,1426701584,108052797,108636500,934263894,2]⟩,⟨[fr1,fr21,fr30,fr649,fr51,fr4,fr5,fr9,fr11,fr12,fr650,fr651,fr296,fr58,fr14,fr36,fr646],[2054739346,5692464567,494065042,202559115,43454600,301132348,706173875,4670760143,859737846,780880265,478865112,97519037,46090671,16295475,7846858712,2688929375,11]⟩,⟨[fr1,fr38,fr21,fr649,fr52,fr4,fr5,fr9,fr11,fr12,fr650,fr651,fr296,fr14,fr40,fr36,fr646],[1120766916,412692682,2781172400,110486790,5431825,164254008,385185750,2097591714,468947916,425934690,261199152,53192202,25140366,4280104752,217273000,1499153682,6]⟩,⟨[fr21,fr30,fr649,fr53,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr646],[6387730164,3432853364,220973580,5431825,770371500,6577822492,2241533832,365934168,851869380,522398304,106384404,50280732,1772585916,8560209504,1444077900,217273000,12]⟩,⟨[fr1,fr38,fr21,fr649,fr59,fr4,fr5,fr10,fr11,fr12,fr650,fr651,fr296,fr58,fr14,fr48,fr646],[13126702000,15014386315,3236305685,1473157200,184687053,2190053440,5135810000,45488029460,2618925120,5679129200,3482655360,709229360,335204880,249858947,57068063360,21835586290,80]⟩,⟨[fr38,fr21,fr30,fr649,fr55,fr5,fr9,fr10,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr646],[23823736,508487111,249858947,18414465,5431825,64197625,475727541,186794486,70989115,43533192,8865367,4190061,147715493,713350792,120339825,54318250,1]⟩]
private theorem frk16012:FQ.allOk 16 frc16012=true:=by decide +kernel
@[reducible] private noncomputable def frc16013:List FQ.C:=[⟨[fr21,fr30,fr649,fr51,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr58,fr14,fr47,fr646],[5692464567,3182994417,202559115,43454600,706173875,5939140201,2054739346,634190029,780880265,478865112,97519037,46090671,1624870423,16295475,7846858712,1323738075,11]⟩,⟨[fr38,fr21,fr30,fr649,fr52,fr5,fr9,fr10,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr646],[34305916,3159559166,1499153682,110486790,5431825,385185750,2854365246,1120766916,425934690,261199152,53192202,25140366,886292958,4280104752,722038950,217273000,6]⟩,⟨[fr21,fr30,fr649,fr61,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr58,fr14,fr47,fr646],[5692464567,3182994417,202559115,43454600,706173875,5939140201,2054739346,634190029,780880265,478865112,97519037,46090671,1624870423,16295475,7846858712,1323738075,11]⟩,⟨[fr1,fr38,fr21,fr649,fr62,fr4,fr5,fr10,fr11,fr12,fr650,fr651,fr296,fr58,fr14,fr48,fr646],[25637780490,29413149120,8319481900,2946314400,61562351,4380106880,10271620000,89129188390,4006603220,11358258400,6965310720,1418458720,670409760,499717894,114136126720,42439925560,160]⟩,⟨[fr1,fr38,fr21,fr649,fr49,fr5,fr9,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr36,fr646],[78157986,86888197,445422650,18414465,5431825,64197625,23689119,70989115,43533192,8865367,4190061,69557507,713350792,42181839,54318250,467131947,1]⟩,⟨[fr1,fr38,fr21,fr649,fr63,fr4,fr5,fr10,fr11,fr12,fr650,fr651,fr296,fr58,fr14,fr48,fr646],[170647126000,192416716300,44842279700,19151043600,184687053,28470694720,66765530000,587650641920,34046026560,73828679600,45274519680,9219981680,4357663440,3432853364,741884823680,282015751240,1040]⟩,⟨[fr1,fr21,fr649,fr57,fr4,fr5,fr9,fr10,fr11,fr12,fr650,fr651,fr296,fr69,fr14,fr48,fr646],[37525555915,19771342880,1841446500,76050553,2737566800,6419762500,37671323650,46552365265,45508013230,7098911500,4353319200,886536700,419006100,467131947,71335079200,33459741820,100]⟩,⟨[fr21,fr30,fr649,fr51,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr69,fr14,fr47,fr646],[1064621694,608354394,36828930,7604555,128395250,1168728082,373588972,131602753,141978230,87066384,17730734,8380122,295430986,3259095,1426701584,240679650,2]⟩,⟨[fr1,fr21,fr30,fr649,fr52,fr4,fr5,fr9,fr11,fr12,fr650,fr651,fr296,fr14,fr40,fr36,fr646],[1120766916,3193865082,412692682,110486790,5431825,164254008,385185750,2922977078,468947916,425934690,261199152,53192202,25140366,4280104752,217273000,1086461000,6]⟩,⟨[fr1,fr21,fr30,fr649,fr53,fr4,fr5,fr9,fr11,fr12,fr650,fr651,fr296,fr14,fr40,fr36,fr646],[2241533832,6387730164,825385364,220973580,5431825,328508016,770371500,5845954156,937895832,851869380,522398304,106384404,50280732,8560209504,217273000,2607468000,12]⟩,⟨[fr1,fr38,fr21,fr649,fr59,fr4,fr5,fr10,fr11,fr12,fr650,fr651,fr296,fr69,fr14,fr48,fr646],[9845026500,12822408155,865610845,1104867900,76050553,1642540080,3851857500,37863906300,1964193840,4259346900,2611991520,531922020,251403660,249858947,42801047520,18250631820,60]⟩,⟨[fr21,fr30,fr649,fr61,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr69,fr14,fr47,fr646],[1064621694,608354394,36828930,7604555,128395250,1168728082,373588972,131602753,141978230,87066384,17730734,8380122,295430986,3259095,1426701584,240679650,2]⟩,⟨[fr1,fr38,fr21,fr649,fr62,fr4,fr5,fr10,fr11,fr12,fr650,fr651,fr296,fr69,fr14,fr48,fr646],[58309653470,76173943400,7475181660,6629207400,76050553,9855240480,23111145000,224901921210,10264151980,25556081400,15671949120,3191532120,1508421960,1499153682,256806285120,107982779860,360]⟩,⟨[fr1,fr21,fr30,fr649,fr49,fr5,fr9,fr12,fr650,fr651,fr296,fr45,fr14,fr47,fr40,fr36,fr646],[78157986,532310847,86888197,18414465,5431825,64197625,197465513,70989115,43533192,8865367,4190061,69557507,713350792,42181839,54318250,380243750,1]⟩,⟨[fr1,fr38,fr21,fr649,fr63,fr4,fr5,fr10,fr11,fr12,fr650,fr651,fr296,fr69,fr14,fr48,fr646],[131267020000,170458438380,12048481620,14731572000,76050553,21900534400,51358100000,504852084000,26189251200,56791292000,34826553600,7092293600,3352048800,3432853364,570680633600,243341757600,800]⟩,⟨[fr38,fr30,fr649,fr51,fr5,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr45,fr69,fr14,fr47,fr646],[1064621694,608354394,36828930,7604555,128395250,1168728082,373588972,1196224447,141978230,87066384,17730734,8380122,295430986,3259095,1426701584,240679650,2]⟩,⟨[fr28,fr1,fr21,fr30,fr649,fr5,fr300,fr9,fr10,fr32,fr12,fr650,fr651,fr296,fr35,fr14,fr646],[4019733,113495908,396194970,600094263,18414465,64197625,38239318,1267074112,28977806,315192056,70989115,65693578,8865367,4190061,6843917,713350792,1]⟩,⟨[fr657,fr649,fr3,fr5,fr12,fr13,fr651,fr308,fr655,fr45,fr14,fr47,fr48,fr60,fr41,fr89,fr646],[2311503520,73657860,12000,256790500,283956460,43454600,35461468,16760244,433287095,590861972,2853403168,481359300,564889788,2225204800,564889788,1746549732,4]⟩,⟨[fr28,fr38,fr2,fr508,fr44,fr649,fr5,fr9,fr12,fr13,fr651,fr308,fr45,fr658,fr14,fr47,fr646],[4109905620,201982962756,37288652268,332914627220,168512266420,8691627480,30301279000,88563405428,33506862280,1017737180,4184453224,1977708792,69721712696,59189543235,299412921556,56800397400,472]⟩,⟨[fr38,fr2,fr508,fr44,fr649,fr5,fr9,fr12,fr651,fr308,fr45,fr658,fr54,fr14,fr47,fr89,fr646],[2150964688,391081394,5305063120,2163667310,110486790,385185750,377483064,425934690,53192202,25140366,886292958,757800005,32590950,3889023358,722038950,305905160,6]⟩,⟨[fr38,fr2,fr508,fr44,fr649,fr5,fr9,fr12,fr651,fr308,fr45,fr658,fr58,fr14,fr47,fr89,fr646],[1184118844,249858947,2924122810,810242405,55243395,192592875,514651032,212967345,26596101,12570183,443146479,473956940,16295475,1890193429,361019475,44316080,3]⟩,⟨[fr38,fr2,fr508,fr21,fr44,fr649,fr5,fr9,fr12,fr651,fr308,fr45,fr658,fr69,fr14,fr47,fr646],[818956616,202784798,1913203040,42880280,576373770,36828930,128395250,560373688,141978230,17730734,8380122,295430986,325024335,10863650,1223916786,240679650,2]⟩,⟨[fr38,fr649,fr3,fr5,fr12,fr320,fr321,fr651,fr308,fr526,fr658,fr35,fr14,fr322,fr60,fr82,fr646],[1216644788,73657860,130311800,256790500,283956460,2424987844,217273000,35461468,16760244,312631944,66430799,43454600,2853403168,64315728,1008560012,3172165788,4]⟩,⟨[fr38,fr605,fr649,fr5,fr139,fr12,fr13,fr321,fr651,fr308,fr526,fr35,fr14,fr60,fr82,fr100,fr646],[876080944,82075004,55243395,192592875,452266603,212967345,32577950,65000,26596101,12570183,433766355,13000,2140052376,792822656,876713944,9449014,3]⟩]
private theorem frk16013:FQ.allOk 16 frc16013=true:=by decide +kernel
@[reducible] private noncomputable def frc16014:List FQ.C:=[⟨[fr649,fr3,fr5,fr9,fr12,fr321,fr651,fr308,fr526,fr35,fr327,fr14,fr314,fr100,fr89,fr315,fr646],[18414465,521458200,64197625,170309448,70989115,54318250,8865367,4190061,144588785,10863650,16078932,713350792,726610648,218952350,237730398,793041447,1]⟩,⟨[fr2,fr86,fr660,fr6,fr9,fr13,fr661,fr662,fr45,fr658,fr337,fr663,fr664,fr14,fr47,fr89,fr665],[47074149,436650433,18414465,64197625,68645829,10863650,530049131,8865367,147715493,121773480,342505135,4190061,70989115,666276643,120339825,515348289,1]⟩,⟨[fr666,fr2,fr21,fr86,fr39,fr660,fr338,fr3,fr6,fr13,fr667,fr662,fr45,fr664,fr14,fr98,fr665],[375087992,94148298,36957628,217692280,481359300,36828930,6776833,66359312,128395250,21727300,8380122,17730734,54751336,141978230,1332553286,309922278,2]⟩,⟨[fr680,fr111,fr2,fr86,fr6,fr10,fr12,fr13,fr45,fr681,fr682,fr683,fr14,fr47,fr60,fr70,fr665],[225950254,-13553666,47074149,94145298,64197625,169661981,70989115,10863650,147715493,8865367,4190061,18414465,666276643,120339825,273859306,172843154,1]⟩,⟨[fr680,fr65,fr111,fr2,fr21,fr4,fr6,fr12,fr13,fr67,fr681,fr682,fr683,fr14,fr68,fr89,fr665],[225950254,273859306,-13553666,47074149,94145298,27375668,64197625,70989115,10863650,342505135,8865367,4190061,18414465,666276643,295430986,78697856,1]⟩,⟨[fr705,fr680,fr710,fr2,fr86,fr660,fr6,fr8,fr12,fr13,fr153,fr706,fr711,fr14,fr60,fr68,fr665],[-6776833,451900508,339323962,94148298,188290596,36828930,128395250,17730734,141978230,21727300,54751336,8380122,345686308,1332553286,547718612,590861972,2]⟩,⟨[fr705,fr680,fr710,fr2,fr86,fr660,fr4,fr6,fr8,fr12,fr13,fr706,fr711,fr14,fr60,fr68,fr665],[-6776833,451900508,339323962,94148298,188290596,36828930,54751336,128395250,17730734,141978230,21727300,8380122,345686308,1332553286,547718612,590861972,2]⟩,⟨[fr728,fr729,fr1,fr724,fr730,fr4,fr9,fr10,fr139,fr731,fr732,fr733,fr734,fr735,fr14,fr736,fr725],[-37421831607,1597375528,48665460200,112637973636,6824070920,24548323524,112537997092,40677931784,48844661192,4595307320,4091385208,1901247768,11103614368,2396388680,42955348772,59256581528,124]⟩,⟨[fr728,fr729,fr1,fr38,fr724,fr730,fr4,fr9,fr10,fr139,fr731,fr732,fr737,fr734,fr14,fr736,fr725],[-716511273,112858816,1631184128,1901247768,1916226972,220131320,791881404,2219654788,1741505360,1575634232,148235720,131980168,168019432,112858816,1385656412,1175535752,4]⟩,⟨[fr738,fr1,fr38,fr739,fr740,fr730,fr4,fr8,fr9,fr139,fr731,fr732,fr741,fr742,fr14,fr743,fr725],[-1147022081,1341230800,1165928834,165298980,2726243830,220131320,791881404,398995100,2689761894,1575634232,148235720,131980168,42004858,23617986,1385656412,3174301374,4]⟩,⟨[fr738,fr1,fr38,fr730,fr4,fr9,fr11,fr139,fr13,fr731,fr732,fr742,fr14,fr744,fr745,fr89,fr725],[-2883116123,3704728440,3359736324,330196980,1187822106,604570434,2011846200,2363451348,252029148,222353580,197970252,56429408,2078484618,5484085206,6330526326,995664722,6]⟩,⟨[fr728,fr38,fr748,fr724,fr730,fr4,fr9,fr10,fr139,fr731,fr732,fr749,fr750,fr14,fr48,fr751,fr725],[-1055087721,238686788,154127594,5040683856,220131320,791881404,2415051160,2932201742,1575634232,148235720,131980168,1799203560,56429408,1385656412,872549268,1631184128,4]⟩,⟨[fr738,fr21,fr740,fr730,fr752,fr4,fr9,fr10,fr32,fr139,fr731,fr732,fr749,fr14,fr744,fr751,fr725],[-1055087721,1111236056,5348939044,220131320,56429408,791881404,3904110804,1341230800,2608891760,1575634232,148235720,131980168,1799203560,1385656412,564294080,1631184128,4]⟩,⟨[fr738,fr1,fr21,fr740,fr730,fr753,fr4,fr9,fr11,fr32,fr139,fr13,fr731,fr732,fr14,fr744,fr725],[-1055087721,2469818960,1111236056,3091762724,220131320,56429408,791881404,5457984244,1341230800,1692946240,1575634232,168019432,148235720,131980168,1385656412,564294080,4]⟩,⟨[fr728,fr21,fr748,fr724,fr730,fr754,fr4,fr9,fr10,fr32,fr139,fr731,fr732,fr749,fr14,fr751,fr725],[-1055087721,1111236056,846441120,3656056804,220131320,56429408,791881404,1646934484,1623377840,916009520,1575634232,148235720,131980168,1799203560,1385656412,1631184128,4]⟩,⟨[fr738,fr1,fr21,fr740,fr730,fr755,fr4,fr9,fr11,fr32,fr139,fr13,fr731,fr732,fr14,fr744,fr725],[-3165263163,7409456880,3333708168,9275288172,660393960,28214704,2375644212,16373952732,4023692400,5643132800,4726902696,504058296,444707160,395940504,4156969236,1128588160,12]⟩,⟨[fr738,fr1,fr21,fr740,fr730,fr756,fr4,fr9,fr11,fr32,fr139,fr13,fr731,fr732,fr14,fr744,fr725],[-3165263163,7409456880,3333708168,10403876332,660393960,14107352,2375644212,18631129052,4023692400,6771720960,4726902696,504058296,444707160,395940504,4156969236,564294080,12]⟩,⟨[fr728,fr724,fr730,fr757,fr4,fr10,fr32,fr139,fr731,fr732,fr749,fr758,fr14,fr736,fr48,fr751,fr725],[-5275438605,19078830880,1100656600,213779293,3959407020,17818514560,2302045845,7878171160,741178600,659900840,8996017800,68367747,6928282060,2196444580,4188825340,8155920640,20]⟩,⟨[fr738,fr21,fr740,fr730,fr752,fr4,fr10,fr32,fr139,fr731,fr732,fr749,fr14,fr744,fr743,fr751,fr725],[-1055087721,1111236056,3396883642,220131320,56429408,791881404,1341230800,656836358,1575634232,148235720,131980168,1799203560,1385656412,564294080,1952055402,1631184128,4]⟩,⟨[fr738,fr1,fr740,fr730,fr753,fr759,fr4,fr10,fr11,fr139,fr13,fr731,fr732,fr14,fr744,fr198,fr725],[-5275438605,12594584890,4346453060,1100656600,4338026,277809014,3959407020,5310690190,7197134180,7878171160,840097160,741178600,659900840,6928282060,8377650680,2402139270,20]⟩,⟨[fr728,fr1,fr21,fr724,fr730,fr754,fr4,fr10,fr139,fr731,fr732,fr749,fr758,fr14,fr198,fr751,fr725],[-1055087721,22973878,546941976,3091762724,220131320,28214704,791881404,3011139162,1575634232,148235720,131980168,1776229682,28214704,1385656412,894972362,1608210250,4]⟩,⟨[fr738,fr21,fr740,fr730,fr755,fr4,fr9,fr10,fr139,fr731,fr732,fr749,fr14,fr744,fr198,fr751,fr725],[-3165263163,3333708168,9275288172,660393960,28214704,2375644212,1555038972,7409456880,4726902696,444707160,395940504,5397610680,4156969236,1128588160,1766324080,4893552384,12]⟩,⟨[fr738,fr21,fr740,fr730,fr756,fr4,fr9,fr10,fr139,fr731,fr732,fr749,fr14,fr744,fr198,fr751,fr725],[-3165263163,3333708168,10403876332,660393960,14107352,2375644212,3812215292,7409456880,4726902696,444707160,395940504,5397610680,4156969236,564294080,637735920,4893552384,12]⟩,⟨[fr728,fr1,fr724,fr730,fr760,fr4,fr10,fr139,fr731,fr732,fr749,fr758,fr14,fr48,fr198,fr751,fr725],[-5275438605,4216934210,12724103740,1100656600,213779293,3959407020,17877166210,7878171160,741178600,659900840,4779083590,68367747,6928282060,4188825340,4111332945,3938986430,20]⟩]
private theorem frk16014:FQ.allOk 16 frc16014=true:=by decide +kernel
@[reducible] private noncomputable def frc16015:List FQ.C:=[⟨[fr738,fr21,fr740,fr730,fr753,fr759,fr4,fr10,fr139,fr731,fr732,fr749,fr14,fr744,fr198,fr751,fr725],[-26377193025,25189169780,72110604860,5503283000,1281148619,129586581,19797035100,64337205620,39390855800,3705893000,3299504200,44980089000,34641410300,16699083620,24605281240,40779603200,100]⟩,⟨[fr738,fr21,fr740,fr730,fr756,fr4,fr10,fr139,fr731,fr732,fr749,fr14,fr744,fr743,fr198,fr751,fr725],[-3165263163,3333708168,8497768686,660393960,14107352,2375644212,7409456880,4726902696,444707160,395940504,5397610680,4156969236,564294080,1906107646,2543843566,4893552384,12]⟩,⟨[fr728,fr1,fr21,fr724,fr730,fr761,fr4,fr10,fr139,fr731,fr732,fr749,fr758,fr14,fr198,fr751,fr725],[-1055087721,22973878,546941976,3091762724,220131320,28214704,791881404,3011139162,1575634232,148235720,131980168,1776229682,28214704,1385656412,894972362,1608210250,4]⟩,⟨[fr728,fr1,fr724,fr730,fr762,fr4,fr10,fr139,fr731,fr732,fr749,fr758,fr14,fr48,fr198,fr751,fr725],[-5275438605,4874716650,12066321300,1100656600,32889122,3959407020,16890492550,7878171160,741178600,659900840,4121301150,84812308,6928282060,3859934120,3864664530,3281203990,20]⟩,⟨[fr738,fr21,fr740,fr730,fr753,fr4,fr9,fr10,fr139,fr731,fr732,fr749,fr14,fr744,fr198,fr751,fr725],[-1055087721,1111236056,3091762724,220131320,56429408,791881404,518346324,2469818960,1575634232,148235720,131980168,1799203560,1385656412,564294080,776872720,1631184128,4]⟩,⟨[fr728,fr1,fr724,fr730,fr763,fr4,fr10,fr139,fr731,fr732,fr749,fr758,fr14,fr48,fr198,fr751,fr725],[-10550877210,8433868420,25448207480,2201313200,30539899,7918814040,34532736460,15756342320,1482357200,1319801680,9558167180,197815292,13856564120,7156054720,8528064880,7877972860,40]⟩,⟨[fr738,fr21,fr740,fr730,fr753,fr4,fr10,fr139,fr731,fr732,fr749,fr14,fr744,fr743,fr198,fr751,fr725],[-1055087721,1111236056,2832589562,220131320,56429408,791881404,2469818960,1575634232,148235720,131980168,1799203560,1385656412,564294080,259173162,1036045882,1631184128,4]⟩,⟨[fr728,fr1,fr724,fr730,fr3,fr4,fr9,fr11,fr139,fr13,fr731,fr732,fr758,fr14,fr302,fr89,fr725],[-1055087721,3598407120,834586404,220131320,1710234344,791881404,2089571868,3598407120,1575634232,168019432,148235720,131980168,56429408,1385656412,1692882240,846377120,4]⟩,⟨[fr728,fr1,fr38,fr748,fr724,fr730,fr4,fr9,fr139,fr731,fr732,fr749,fr764,fr14,fr736,fr751,fr725],[-1055087721,1623377840,1111236056,846441120,2544756748,220131320,791881404,2671090052,1575634232,148235720,131980168,175825720,56429408,1385656412,1111300056,7806288,4]⟩,⟨[fr728,fr724,fr730,fr757,fr4,fr9,fr10,fr32,fr139,fr731,fr732,fr749,fr765,fr14,fr48,fr751,fr725],[-10550877210,45285260800,2201313200,495926333,7918814040,12887843140,35637029120,14808239345,15756342320,1482357200,1319801680,17992035600,68367747,13856564120,10428683090,16311841280,40]⟩,⟨[fr738,fr1,fr740,fr730,fr753,fr759,fr4,fr9,fr10,fr11,fr139,fr13,fr731,fr732,fr14,fr744,fr725],[-5275438605,14996724160,4346453060,1100656600,4338026,277809014,3959407020,4804278540,2908550920,12001412720,7878171160,840097160,741178600,659900840,6928282060,8377650680,20]⟩,⟨[fr728,fr38,fr724,fr730,fr754,fr4,fr9,fr10,fr32,fr139,fr731,fr732,fr749,fr765,fr14,fr751,fr725],[-11605964931,10530714376,38523742604,2421444520,451435264,8710695444,13037632604,27168008560,11295966776,17331976552,1630592920,1451781848,19791239160,169288224,15242220532,17943025408,44]⟩,⟨[fr738,fr38,fr740,fr730,fr755,fr4,fr9,fr10,fr32,fr139,fr731,fr732,fr749,fr14,fr744,fr751,fr725],[-3165263163,3333708168,9275288172,660393960,28214704,2375644212,1555038972,7409456880,1567384088,4726902696,444707160,395940504,5397610680,4156969236,1128588160,4893552384,12]⟩,⟨[fr738,fr38,fr740,fr730,fr756,fr4,fr9,fr10,fr32,fr139,fr731,fr732,fr749,fr14,fr744,fr751,fr725],[-3165263163,3333708168,10403876332,660393960,14107352,2375644212,3812215292,7409456880,2695972248,4726902696,444707160,395940504,5397610680,4156969236,564294080,4893552384,12]⟩,⟨[fr728,fr1,fr724,fr730,fr760,fr766,fr4,fr9,fr10,fr139,fr731,fr732,fr749,fr14,fr48,fr751,fr725],[-5275438605,6619073480,12724103740,1100656600,213779293,68367747,3959407020,4804278540,15475026940,7878171160,741178600,659900840,2376944320,6928282060,4188825340,1536847160,20]⟩,⟨[fr738,fr38,fr740,fr730,fr753,fr759,fr4,fr10,fr32,fr139,fr731,fr732,fr749,fr14,fr744,fr751,fr725],[-26377193025,25189169780,72110604860,5503283000,1281148619,129586581,19797035100,64337205620,583888540,39390855800,3705893000,3299504200,44980089000,34641410300,16699083620,40779603200,100]⟩,⟨[fr728,fr38,fr724,fr730,fr754,fr4,fr10,fr32,fr139,fr731,fr732,fr749,fr765,fr14,fr736,fr751,fr725],[-11605964931,10530714376,32004926302,2421444520,451435264,8710695444,27168008560,4777150474,17331976552,1630592920,1451781848,19791239160,169288224,15242220532,6518816302,17943025408,44]⟩,⟨[fr728,fr21,fr724,fr730,fr761,fr4,fr9,fr10,fr139,fr731,fr732,fr749,fr765,fr14,fr736,fr751,fr725],[-11605964931,10530714376,37758490204,2421444520,451435264,8710695444,11507127804,27168008560,17331976552,1630592920,1451781848,19791239160,169288224,15242220532,765252400,17943025408,44]⟩,⟨[fr728,fr1,fr724,fr730,fr762,fr4,fr10,fr139,fr731,fr732,fr749,fr765,fr14,fr48,fr70,fr751,fr725],[-131885965125,125260408570,298265540180,27516415000,991852666,98985175500,371444346820,196954279000,18529465000,16497521000,99640036430,1102560004,173207051500,127878906960,67780428530,78637607430,500]⟩,⟨[fr738,fr38,fr740,fr730,fr752,fr4,fr9,fr10,fr32,fr139,fr731,fr732,fr749,fr14,fr744,fr751,fr725],[-1055087721,1111236056,5348939044,220131320,56429408,791881404,3904110804,1341230800,3720127816,1575634232,148235720,131980168,1799203560,1385656412,564294080,1631184128,4]⟩,⟨[fr728,fr21,fr724,fr730,fr754,fr4,fr9,fr10,fr32,fr139,fr731,fr732,fr749,fr765,fr14,fr751,fr725],[-11605964931,10530714376,38523742604,2421444520,451435264,8710695444,13037632604,27168008560,765252400,17331976552,1630592920,1451781848,19791239160,169288224,15242220532,17943025408,44]⟩,⟨[fr738,fr38,fr21,fr740,fr730,fr755,fr4,fr9,fr10,fr139,fr731,fr732,fr749,fr14,fr744,fr751,fr725],[-3165263163,1766324080,1567384088,9275288172,660393960,28214704,2375644212,1555038972,7409456880,4726902696,444707160,395940504,5397610680,4156969236,1128588160,4893552384,12]⟩,⟨[fr738,fr38,fr21,fr740,fr730,fr756,fr4,fr9,fr10,fr139,fr731,fr732,fr749,fr14,fr744,fr751,fr725],[-3165263163,637735920,2695972248,10403876332,660393960,14107352,2375644212,3812215292,7409456880,4726902696,444707160,395940504,5397610680,4156969236,564294080,4893552384,12]⟩,⟨[fr728,fr1,fr724,fr730,fr763,fr4,fr10,fr139,fr731,fr732,fr749,fr765,fr14,fr48,fr70,fr751,fr725],[-137161403730,109640289460,330826697240,28617071600,495926333,102944582520,395427165220,204832450160,19270643600,17157421840,124256173340,1384707044,180135333560,130613616840,77236243800,102413647180,520]⟩]
private theorem frk16015:FQ.allOk 16 frc16015=true:=by decide +kernel
@[reducible] private noncomputable def frc16016:List FQ.C:=[⟨[fr728,fr724,fr730,fr757,fr4,fr9,fr10,fr32,fr139,fr731,fr732,fr749,fr767,fr14,fr48,fr751,fr725],[-5275438605,22186845420,1100656600,236568542,3959407020,5760244100,18730084520,6435576590,7878171160,741178600,659900840,8996017800,45578498,6928282060,5556180280,8155920640,20]⟩,⟨[fr728,fr38,fr724,fr730,fr754,fr4,fr9,fr10,fr32,fr139,fr731,fr732,fr749,fr767,fr14,fr751,fr725],[-5275438605,5556180280,18280284020,1100656600,197502928,3959407020,8234672420,12349094800,6327242840,7878171160,741178600,659900840,8996017800,84644112,6928282060,8155920640,20]⟩,⟨[fr728,fr1,fr724,fr730,fr760,fr4,fr9,fr10,fr139,fr731,fr732,fr749,fr767,fr14,fr48,fr751,fr725],[-5275438605,7758535930,12724103740,1100656600,236568542,3959407020,7083203440,15702919430,7878171160,741178600,659900840,1237481870,45578498,6928282060,5556180280,397384710,20]⟩,⟨[fr728,fr38,fr724,fr730,fr754,fr4,fr10,fr32,fr139,fr731,fr732,fr749,fr767,fr14,fr736,fr751,fr725],[-5275438605,5556180280,14162947810,1100656600,197502928,3959407020,12349094800,2209906630,7878171160,741178600,659900840,8996017800,84644112,6928282060,4117336210,8155920640,20]⟩,⟨[fr728,fr21,fr724,fr730,fr761,fr4,fr9,fr10,fr139,fr731,fr732,fr749,fr767,fr14,fr736,fr751,fr725],[-5275438605,5556180280,17509221460,1100656600,197502928,3959407020,6692547300,12349094800,7878171160,741178600,659900840,8996017800,84644112,6928282060,771062560,8155920640,20]⟩,⟨[fr728,fr1,fr724,fr730,fr762,fr4,fr10,fr139,fr731,fr732,fr749,fr767,fr14,fr48,fr70,fr751,fr725],[-100233333495,94315862510,227563858540,20912475400,709705626,75228733380,292441255620,149685252040,14082393400,12538115960,76608475690,1102560004,131637359140,105567425320,59010533710,60646629650,380]⟩,⟨[fr728,fr21,fr724,fr730,fr754,fr4,fr9,fr10,fr139,fr731,fr732,fr749,fr767,fr14,fr736,fr751,fr725],[-5275438605,5556180280,17509221460,1100656600,197502928,3959407020,6692547300,12349094800,7878171160,741178600,659900840,8996017800,84644112,6928282060,771062560,8155920640,20]⟩,⟨[fr728,fr1,fr724,fr730,fr763,fr4,fr10,fr139,fr731,fr732,fr749,fr767,fr14,fr48,fr70,fr751,fr725],[-105508772100,84338684200,254482074800,22013132000,354852813,79188140400,316424074020,157563423200,14823572000,13198016800,95581671800,1384707044,138565641200,111123605600,68466348980,78779728600,400]⟩,⟨[fr728,fr21,fr724,fr730,fr754,fr4,fr9,fr10,fr32,fr139,fr731,fr732,fr749,fr767,fr14,fr751,fr725],[-5275438605,5556180280,18280284020,1100656600,197502928,3959407020,8234672420,12349094800,771062560,7878171160,741178600,659900840,8996017800,84644112,6928282060,8155920640,20]⟩,⟨[fr728,fr729,fr1,fr38,fr724,fr730,fr10,fr139,fr726,fr731,fr727,fr734,fr768,fr14,fr736,fr70,fr725],[-2233543535,275569161,5523625254,7509952198,886021417,660393960,970927022,4726902696,2375644212,444707160,395940504,275569161,21002429,4156969236,9019339625,2489385022,12]⟩,⟨[fr729,fr1,fr38,fr29,fr724,fr730,fr4,fr10,fr139,fr731,fr727,fr769,fr768,fr14,fr736,fr70,fr725],[551138322,10220543025,15019904396,551138322,2323181156,1320787920,4751288424,1390715722,9453805392,889414320,791881008,4467087070,42004858,8313938472,18589817572,5254339205,24]⟩,⟨[fr772,fr730,fr380,fr3,fr4,fr139,fr320,fr321,fr732,fr591,fr733,fr14,fr60,fr82,fr89,fr777,fr725],[141073520,55032830,37058930,399343882,197970351,393908558,1566221141,141073520,32995042,335307700,28214704,346414103,1694103795,2183675881,913998201,70853958,1]⟩,⟨[fr782,fr21,fr39,fr380,fr3,fr5,fr12,fr13,fr726,fr381,fr783,fr784,fr14,fr82,fr89,fr785],[32995042,1285295656,408808139,55032830,1123614206,197970351,28214704,42004858,1366884379,37058930,899601780,393908558,346414103,490793641,1390374421,1]⟩,⟨[fr790,fr21,fr39,fr380,fr791,fr5,fr12,fr13,fr726,fr381,fr384,fr749,fr783,fr784,fr14,fr89,fr785],[1963174564,1940177400,10536369884,660393960,490793641,2375644212,338576448,374632558,20328961676,444707160,395940504,129425738,12758395924,4726902696,2193794672,16684493052,12]⟩,⟨[fr793,fr394,fr790,fr21,fr39,fr3,fr5,fr6,fr12,fr13,fr381,fr384,fr784,fr14,fr794,fr89,fr785],[-490793641,7570565752,1963174564,1681325924,10795221360,12499544448,2375644212,660393960,338576448,504058296,444707160,395940504,4726902696,2193794672,5187830172,9113927300,12]⟩,⟨[fr805,fr800,fr123,fr3,fr5,fr139,fr12,fr13,fr806,fr125,fr807,fr808,fr14,fr809,fr60,fr70,fr785],[826227739,-490793641,899559780,329133191,197970351,393908558,28214704,42004858,32995042,21000,37058930,55032830,346414103,490793641,1694103795,490814641,1]⟩,⟨[fr805,fr800,fr810,fr790,fr5,fr9,fr139,fr12,fr13,fr806,fr807,fr811,fr808,fr68,fr89,fr70,fr785],[2478683217,606103695,3253003299,1039242309,593911053,1218200911,1181725674,84644112,126014574,98985126,111176790,535885765,165098490,2698805340,3150193148,1020930115,3]⟩,⟨[fr805,fr65,fr800,fr790,fr3,fr5,fr139,fr12,fr13,fr806,fr435,fr807,fr808,fr14,fr68,fr89,fr785],[2478683217,3119136821,-490793641,490793641,2704554631,593911053,1181725674,84644112,126014574,98985126,3189598981,111176790,165098490,548448668,2698805340,981524282,3]⟩]
private theorem frk16016:FQ.allOk 16 frc16016=true:=by decide +kernel
@[reducible] private noncomputable def frc17000:List FQ.C:=[⟨[fr85,fr91,fr2,fr92,fr78,fr3,fr4,fr6,fr93,fr9,fr13,fr16,fr80,fr94,fr88,fr14,fr89,fr90],[46789896,515938265,416512345,205121395,18872519,342467395,40756444,100,310816870,227416842,27461387,664216022,34686396,63941963,92622134,142704552,514566812,1]⟩,⟨[fr99,fr95,fr91,fr92,fr3,fr4,fr6,fr7,fr93,fr13,fr16,fr80,fr96,fr88,fr14,fr60,fr101,fr90],[132567717,1012937306,1246924688,820485580,1565978514,163025776,400,75490076,426439108,109845548,1023207344,138745584,187159584,370488536,1191537646,1573210384,1045329942,4]⟩,⟨[fr99,fr102,fr65,fr91,fr2,fr3,fr4,fr6,fr7,fr13,fr16,fr80,fr96,fr88,fr14,fr68,fr89,fr90],[110731859,-515938265,-22295447,515938265,416512345,342467395,40756444,100,18872519,27461387,664216022,34686396,46789896,92622134,142704552,615364185,514566812,1]⟩,⟨[fr103,fr95,fr21,fr92,fr39,fr78,fr3,fr4,fr6,fr80,fr96,fr104,fr88,fr14,fr98,fr89,fr105,fr90],[54922774,275716258,2166625044,54922774,1065960048,37745038,2815003220,81512888,200,69372792,93579792,304894175,185244268,1118433794,735321016,698494592,2126270828,2]⟩,⟨[fr111,fr2,fr21,fr39,fr106,fr6,fr7,fr12,fr13,fr16,fr107,fr45,fr112,fr14,fr113,fr100,fr89,fr90],[593811556,1467197540,1040825220,2952908218,208118376,600,113235114,555732804,164768322,7557069448,280739376,244538664,2579691325,1888103842,2579691325,250199564,3087400872,6]⟩,⟨[fr111,fr2,fr21,fr39,fr6,fr8,fr12,fr13,fr16,fr114,fr115,fr45,fr112,fr14,fr117,fr100,fr89,fr90],[593811556,1467197540,1040825220,2952908218,600,208118376,555732804,164768322,7557069448,280739376,113235114,244538664,2579691325,1888103842,2579691325,250199564,3087400872,6]⟩,⟨[fr111,fr2,fr21,fr39,fr6,fr12,fr13,fr16,fr118,fr115,fr45,fr119,fr112,fr14,fr121,fr100,fr89,fr90],[593811556,1467197540,1040825220,2952908218,600,555732804,164768322,7557069448,208118376,113235114,244538664,280739376,2579691325,1888103842,2579691325,250199564,3087400872,6]⟩,⟨[fr132,fr2,fr39,fr123,fr3,fr6,fr13,fr129,fr124,fr45,fr108,fr112,fr88,fr133,fr134,fr14,fr89,fr90],[140369688,585145881,602085445,999468446,28525138,300,82384161,662682960,697390637,122269332,148452889,441416121,277866402,56617557,104059188,1092504810,544231990,3]⟩,⟨[fr147,fr148,fr2,fr92,fr149,fr78,fr3,fr22,fr6,fr9,fr12,fr13,fr16,fr80,fr150,fr45,fr89,fr90],[332195577,-1547814795,235573537,533851297,1013963498,56617557,441552343,585849842,300,600737638,277866402,82384161,1714781664,104059188,140369688,122269332,529736938,3]⟩,⟨[fr151,fr148,fr149,fr106,fr3,fr22,fr4,fr6,fr7,fr93,fr9,fr12,fr13,fr16,fr152,fr68,fr89,fr90],[110731859,-515938265,416512345,34686396,68659602,273807793,40756444,100,18872519,99425920,22295447,92622134,27461387,571593888,46789896,615364185,98054467,1]⟩,⟨[fr151,fr148,fr2,fr106,fr3,fr6,fr7,fr9,fr12,fr13,fr153,fr16,fr154,fr152,fr14,fr100,fr89,fr90],[110731859,-515938265,416512345,34686396,342467395,100,18872519,22295447,92622134,27461387,40756444,571593888,515938265,46789896,142704552,615364185,514566812,1]⟩,⟨[fr158,fr122,fr148,fr164,fr78,fr3,fr4,fr6,fr8,fr12,fr13,fr161,fr14,fr165,fr60,fr68,fr89,fr90],[-195048627,3854960364,1467197540,4165123450,37745038,2350984170,81512888,200,69372792,185244268,54922774,93579792,1118433794,1467197540,3287507866,1230728370,1029133624,2]⟩,⟨[fr158,fr148,fr2,fr78,fr3,fr4,fr6,fr8,fr9,fr12,fr13,fr166,fr16,fr161,fr14,fr68,fr89,fr90],[110731859,-515938265,416512345,18872519,342467395,40756444,100,34686396,22295447,92622134,27461387,515938265,571593888,46789896,142704552,615364185,514566812,1]⟩,⟨[fr158,fr148,fr103,fr2,fr21,fr78,fr22,fr4,fr6,fr8,fr9,fr12,fr16,fr161,fr167,fr68,fr89,fr90],[925831337,-2689536873,27461387,2156556849,152268042,18872519,1597339952,40756444,100,34686396,4417743245,92622134,4918791104,46789896,2716998260,615364185,5921101945,1]⟩,⟨[fr158,fr122,fr102,fr65,fr148,fr174,fr78,fr3,fr4,fr6,fr8,fr12,fr13,fr161,fr14,fr68,fr89,fr90],[-195048627,3854960364,1467197540,3287507866,1467197540,4165123450,37745038,2350984170,81512888,200,69372792,185244268,54922774,93579792,1118433794,1230728370,1029133624,2]⟩,⟨[fr158,fr148,fr2,fr78,fr3,fr6,fr8,fr9,fr12,fr13,fr153,fr16,fr154,fr161,fr14,fr100,fr89,fr90],[110731859,-515938265,416512345,18872519,342467395,100,34686396,22295447,92622134,27461387,40756444,571593888,515938265,46789896,142704552,615364185,514566812,1]⟩,⟨[fr175,fr122,fr148,fr176,fr103,fr21,fr92,fr4,fr6,fr7,fr93,fr12,fr80,fr161,fr14,fr89,fr177,fr90],[-2134259225,11648380240,13096188222,5246988298,384459418,12990025236,2871699530,570590216,1400,264215266,157536560,1296709876,485609544,655058544,7829036558,1572487652,1787707574,14]⟩,⟨[fr148,fr78,fr3,fr6,fr93,fr12,fr16,fr80,fr96,fr183,fr184,fr185,fr14,fr60,fr68,fr89,fr186,fr90],[-4894836870,37745038,4987277322,200,5169450740,185244268,8869108456,69372792,93579792,744276367,54922774,138178208,1118433794,3287507866,957857046,754519754,9657400850,2]⟩,⟨[fr122,fr148,fr176,fr103,fr86,fr78,fr6,fr32,fr12,fr80,fr96,fr193,fr183,fr184,fr14,fr60,fr68,fr90],[9516289468,9313276452,2967989822,103633656,2129196324,113235114,600,1034270750,555732804,208118376,280739376,2873571138,1403759853,61134666,3355301382,7733327274,3080838450,6]⟩,⟨[fr122,fr148,fr176,fr103,fr196,fr86,fr78,fr6,fr12,fr80,fr96,fr197,fr183,fr14,fr60,fr68,fr198,fr90],[9475694248,9741460950,3192230876,164768322,3362648466,7631558100,113235114,600,555732804,208118376,280739376,244538664,914682525,3355301382,2230965498,3203107782,7361959774,6]⟩,⟨[fr122,fr148,fr176,fr103,fr199,fr196,fr78,fr6,fr12,fr80,fr96,fr183,fr184,fr185,fr200,fr60,fr68,fr90],[544295067640,589933089570,188581008284,2808781128,80012835506,110383830294,4869109902,25800,23896510572,8949090168,12071793168,73541402319,4276256718,6589864320,144277959426,424088514714,129181121190,258]⟩,⟨[fr122,fr148,fr176,fr201,fr199,fr78,fr6,fr12,fr80,fr96,fr202,fr183,fr184,fr185,fr14,fr60,fr68,fr90],[4461759764,4762563980,1495983370,499327212,1422964246,37745038,200,185244268,69372792,93579792,681500630,744276367,54922774,138178208,1617761006,3287507866,957857046,2]⟩,⟨[fr122,fr148,fr103,fr205,fr78,fr3,fr6,fr12,fr80,fr96,fr206,fr183,fr14,fr207,fr60,fr68,fr89,fr90],[5173106940,2126270828,54922774,5263578930,37745038,648378176,200,185244268,69372792,93579792,81512888,304894175,1118433794,2071348054,3287507866,1067702594,974210850,2]⟩,⟨[fr122,fr148,fr176,fr103,fr208,fr86,fr78,fr6,fr12,fr80,fr96,fr206,fr183,fr14,fr60,fr68,fr198,fr90],[1664054320,2126270828,877263155,54922774,560441411,1983411289,37745038,200,185244268,69372792,93579792,81512888,304894175,1118433794,1304096577,1067702594,2080358984,2]⟩]
private theorem frk17000:FQ.allOk 17 frc17000=true:=by decide +kernel
@[reducible] private noncomputable def frc17001:List FQ.C:=[⟨[fr122,fr148,fr176,fr103,fr208,fr78,fr6,fr12,fr80,fr96,fr206,fr183,fr26,fr200,fr60,fr68,fr89,fr90],[1664054320,2126270828,877263155,54922774,560441411,37745038,200,185244268,69372792,93579792,81512888,304894175,864977495,1118433794,3287507866,1067702594,96947695,2]⟩,⟨[fr122,fr148,fr176,fr159,fr199,fr78,fr6,fr12,fr80,fr96,fr202,fr183,fr184,fr209,fr200,fr60,fr68,fr90],[4461759764,4762563980,1495983370,1617761006,1422964246,37745038,200,185244268,69372792,93579792,681500630,744276367,54922774,138178208,1118433794,3287507866,957857046,2]⟩,⟨[fr228,fr122,fr148,fr201,fr229,fr78,fr6,fr12,fr80,fr96,fr184,fr209,fr14,fr60,fr68,fr89,fr230,fr90],[2533095587,8605174616,2461456740,33033921384,32944814300,150980152,800,740977072,277491168,374319168,492291348,1643113840,37507656560,13150031464,3286227680,1655077756,272600252,8]⟩,⟨[fr228,fr122,fr201,fr208,fr229,fr78,fr6,fr12,fr80,fr96,fr202,fr184,fr209,fr14,fr60,fr68,fr89,fr90],[223182314,460282642,2493638661,137306935,2381281990,18872519,100,92622134,34686396,46789896,66136445,27461387,69089104,3052855558,1643753933,478928523,311123432,1]⟩,⟨[fr228,fr122,fr148,fr103,fr208,fr229,fr78,fr6,fr12,fr80,fr96,fr231,fr200,fr60,fr68,fr89,fr230,fr90],[47312219655,17050464760,-48549815228,13877671856,62427487084,397014372460,4680384712,24800,22970289232,8602226208,11603894208,10107598112,138685790456,407650975384,132395121656,113734897520,7067247880,248]⟩,⟨[fr228,fr122,fr148,fr201,fr229,fr78,fr6,fr12,fr80,fr96,fr184,fr232,fr14,fr60,fr68,fr89,fr230,fr90],[2533095587,8605174616,2461456740,33033921384,32944814300,150980152,800,740977072,277491168,374319168,492291348,1643113840,37507656560,13150031464,3286227680,1655077756,272600252,8]⟩,⟨[fr228,fr122,fr103,fr201,fr208,fr229,fr235,fr86,fr78,fr6,fr12,fr80,fr96,fr202,fr14,fr60,fr68,fr90],[113336766,460282642,27461387,342602300,27461387,1063135414,40756444,18413212,18872519,100,92622134,34686396,46789896,505518637,901819197,1625340721,615364185,1]⟩,⟨[fr122,fr148,fr176,fr103,fr208,fr236,fr78,fr6,fr12,fr80,fr96,fr231,fr183,fr200,fr60,fr68,fr89,fr90],[176999401520,230392122024,99253593115,4160568717,71529226038,2594932485,4642639674,24600,22785044964,8532853416,11510314416,10026085224,32312118555,137567356662,404363467518,131327419062,23169273920,246]⟩,⟨[fr228,fr122,fr201,fr208,fr229,fr236,fr78,fr6,fr12,fr80,fr96,fr202,fr184,fr14,fr60,fr68,fr89,fr90],[136820934,460282642,1664569413,50945555,1344945430,17272276,18872519,100,92622134,34686396,46789896,411581965,10189111,2223786310,1643753933,513473075,52039292,1]⟩,⟨[fr228,fr122,fr148,fr245,fr78,fr3,fr6,fr12,fr80,fr96,fr246,fr184,fr247,fr14,fr60,fr100,fr248,fr90],[24422729655,148941626600,34905903640,415947873140,1887251900,411268939544,10000,9262213400,3468639600,4678989600,8275388780,6981180728,23849078512,55921689700,164375393300,39422768244,4235042028,100]⟩,⟨[fr122,fr148,fr86,fr78,fr6,fr9,fr12,fr80,fr96,fr193,fr246,fr183,fr184,fr247,fr14,fr249,fr100,fr90],[45193237680,1098455480,29193472692,150980152,800,16043441228,740977072,277491168,374319168,12554518916,9828516396,10774800853,219691096,552712832,4473735176,31190781540,3831428184,8]⟩,⟨[fr228,fr122,fr148,fr245,fr78,fr3,fr6,fr12,fr80,fr96,fr193,fr184,fr247,fr14,fr60,fr100,fr89,fr90],[755422321,2939586048,549227740,8975900220,75490076,9974554644,400,370488536,138745584,187159584,1363001260,109845548,276356416,2236867588,6575015732,1915714092,146038248,4]⟩,⟨[fr228,fr122,fr148,fr103,fr245,fr78,fr3,fr6,fr12,fr154,fr80,fr96,fr193,fr184,fr14,fr60,fr100,fr90],[141111195,564138762,51928060,17272276,1500284682,18872519,1129128857,100,92622134,16289771,34686396,46789896,446348981,10189111,559216897,1643753933,513473075,1]⟩,⟨[fr122,fr148,fr103,fr257,fr21,fr86,fr78,fr6,fr12,fr80,fr96,fr246,fr183,fr184,fr14,fr60,fr100,fr90],[17839142328,682178310,172722760,7757275052,2076170706,1472489834,188725190,1000,926221340,346863960,467898960,2967989822,2339599755,101891110,5592168970,12888878790,5134730750,10]⟩,⟨[fr122,fr148,fr21,fr78,fr262,fr6,fr9,fr12,fr80,fr96,fr45,fr183,fr263,fr14,fr47,fr89,fr264,fr90],[22031034224,10555234470,14149363806,37745038,6626580190,200,10861855940,185244268,69372792,93579792,615364185,4123702907,392865428,1118433794,533851297,7655713814,730808082,2]⟩,⟨[fr122,fr148,fr176,fr205,fr78,fr3,fr6,fr12,fr80,fr96,fr45,fr183,fr265,fr263,fr200,fr47,fr60,fr90],[6259758822,4733125179,1261905526,1761182121,75490076,50001120,400,370488536,138745584,187159584,1230728370,939324994,398180861,54922774,2236867588,1067702594,6176834871,4]⟩,⟨[fr122,fr148,fr201,fr205,fr266,fr78,fr262,fr6,fr12,fr80,fr96,fr45,fr183,fr14,fr47,fr60,fr89,fr90],[2387762824,733598770,2350984170,1964327140,54922774,37745038,733598770,200,185244268,69372792,93579792,615364185,195048627,3469417964,533851297,3287507866,1762732394,2]⟩,⟨[fr122,fr102,fr65,fr148,fr21,fr78,fr4,fr6,fr12,fr80,fr96,fr183,fr263,fr14,fr68,fr89,fr177,fr90],[2542818704,536512840,-4287517768,811126710,556920394,37745038,81512888,200,185244268,69372792,93579792,469662497,27461387,1118433794,1230728370,1029133624,1754526310,2]⟩,⟨[fr228,fr122,fr148,fr245,fr78,fr3,fr6,fr93,fr12,fr80,fr96,fr45,fr268,fr200,fr47,fr60,fr89,fr90],[1576981087,956258616,-1363001260,13822524300,150980152,13657980760,800,264545780,740977072,277491168,374319168,2461456740,109845548,4473735176,2135405188,15346942424,8510356416,8]⟩,⟨[fr122,fr148,fr176,fr21,fr86,fr78,fr6,fr9,fr12,fr80,fr96,fr45,fr183,fr276,fr277,fr14,fr47,fr90],[12022278032,16332193830,5850951370,2561251094,11398785268,113235114,600,4097512764,555732804,208118376,280739376,1846092555,2232829101,2044501890,164768322,3355301382,1601553891,6]⟩,⟨[fr122,fr148,fr176,fr86,fr78,fr6,fr9,fr12,fr80,fr96,fr45,fr183,fr276,fr277,fr14,fr47,fr89,fr90],[12022278032,16332193830,5850951370,13960036362,113235114,600,4097512764,555732804,208118376,280739376,1846092555,2232829101,2044501890,164768322,3355301382,1601553891,2561251094,6]⟩,⟨[fr122,fr148,fr176,fr103,fr21,fr92,fr78,fr4,fr6,fr93,fr12,fr80,fr96,fr278,fr14,fr89,fr177,fr90],[11648380240,13096188222,5246988298,384459418,12990025236,2871699530,264215266,570590216,1400,157536560,1296709876,485609544,655058544,2134259225,7829036558,1572487652,1787707574,14]⟩,⟨[fr279,fr148,fr280,fr2,fr92,fr149,fr78,fr3,fr22,fr6,fr9,fr13,fr80,fr152,fr45,fr281,fr89,fr90],[-1992648066,-1547814795,-277866402,235573537,533851297,1013963498,56617557,441552343,585849842,300,600737638,82384161,104059188,140369688,122269332,332195577,529736938,3]⟩,⟨[fr282,fr279,fr148,fr280,fr2,fr92,fr149,fr3,fr22,fr6,fr7,fr9,fr13,fr80,fr152,fr45,fr89,fr90],[332195577,-1992648066,-1547814795,-277866402,235573537,533851297,1013963498,441552343,585849842,300,56617557,600737638,82384161,104059188,140369688,122269332,529736938,3]⟩]
private theorem frk17001:FQ.allOk 17 frc17001=true:=by decide +kernel
@[reducible] private noncomputable def frc17002:List FQ.C:=[⟨[fr279,fr148,fr280,fr176,fr103,fr21,fr92,fr78,fr4,fr6,fr93,fr80,fr152,fr283,fr14,fr89,fr177,fr90],[10351670364,13096188222,-1296709876,5246988298,384459418,12990025236,2871699530,264215266,570590216,1400,157536560,485609544,655058544,2134259225,7829036558,1572487652,1787707574,14]⟩,⟨[fr284,fr148,fr2,fr92,fr149,fr78,fr3,fr22,fr6,fr9,fr13,fr80,fr152,fr285,fr45,fr286,fr89,fr90],[-1900025932,-1547814795,235573537,533851297,1013963498,56617557,441552343,585849842,300,600737638,82384161,104059188,140369688,92622134,122269332,332195577,529736938,3]⟩,⟨[fr284,fr148,fr2,fr106,fr3,fr4,fr6,fr7,fr93,fr13,fr152,fr289,fr285,fr14,fr60,fr68,fr177,fr90],[900817436,-147393111,585145881,104059188,1763432715,122269332,300,56617557,147393111,82384161,140369688,1543700436,92622134,1092504810,219671163,1846092555,592751778,3]⟩,⟨[fr290,fr284,fr148,fr2,fr106,fr3,fr6,fr7,fr9,fr13,fr153,fr154,fr152,fr285,fr14,fr100,fr89,fr90],[332195577,-1900025932,-1547814795,1249537035,104059188,1027402185,300,56617557,66886341,82384161,122269332,1547814795,140369688,92622134,428113656,1846092555,1543700436,3]⟩,⟨[fr290,fr284,fr102,fr65,fr148,fr106,fr3,fr4,fr6,fr7,fr13,fr152,fr285,fr14,fr68,fr89,fr177,fr90],[-585145881,2864145656,236469170,-6797970202,236469170,208118376,2887829060,244538664,600,113235114,164768322,280739376,185244268,3355301382,3692185110,3087400872,4165123450,6]⟩,⟨[fr284,fr148,fr176,fr103,fr21,fr92,fr78,fr4,fr6,fr93,fr80,fr152,fr291,fr285,fr14,fr89,fr177,fr90],[32351720968,39288564666,15740964894,1153378254,38970075708,8615098590,792645798,1711770648,4200,472609680,1456828632,1965175632,6402777675,1296709876,23487109674,4717462956,5363122722,42]⟩,⟨[fr148,fr176,fr2,fr92,fr149,fr78,fr3,fr6,fr13,fr80,fr152,fr45,fr292,fr88,fr14,fr89,fr177,fr90],[-275392310,1186223691,641925329,2135405188,1698658195,226470228,3809239921,1200,329536644,416236752,561478752,489077328,883753288,227712320,2671361045,3289919858,2056826978,12]⟩,⟨[fr2,fr86,fr334,fr78,fr3,fr6,fr93,fr32,fr13,fr16,fr80,fr45,fr335,fr87,fr88,fr14,fr47,fr336],[590482260,1031757946,814504264,108093724,1524182310,200,814504264,673032224,56511390,2279787482,42955638,914178637,28847952,789831006,497785326,79187376,830922487,2]⟩,⟨[fr2,fr86,fr334,fr78,fr3,fr22,fr6,fr93,fr32,fr13,fr16,fr80,fr45,fr313,fr335,fr88,fr47,fr336],[7484484612,3998931412,12884028676,1080937240,12874372836,787788252,2000,12884028676,13048970288,565113900,16479226772,429556380,9141786370,1974577515,288479520,4977853260,8309224870,20]⟩,⟨[fr2,fr334,fr92,fr78,fr3,fr6,fr93,fr32,fr13,fr153,fr16,fr80,fr335,fr87,fr88,fr14,fr60,fr336],[885723390,1221756396,914178637,162140586,738636546,300,307577759,2557185255,84767085,124884225,3419681223,64433457,43271928,1184746509,746677989,118781064,633458282,3]⟩,⟨[fr2,fr334,fr92,fr78,fr3,fr22,fr6,fr93,fr9,fr32,fr13,fr153,fr16,fr80,fr313,fr335,fr88,fr336],[22453453836,38652086028,18283572740,3242811720,26626324272,2363364756,6000,20368513288,6286778504,51143705100,1695341700,2497684500,49437680316,1288669140,5923732545,865438560,14933559780,60]⟩,⟨[fr111,fr2,fr86,fr39,fr106,fr3,fr6,fr7,fr12,fr13,fr16,fr340,fr45,fr112,fr14,fr113,fr100,fr336],[-264591656,956942516,5114370510,1238920384,128866914,4148130810,600,324281172,1493355978,169534170,8604023524,86543856,249768450,3221007169,1052066392,3221007169,3746614538,6]⟩,⟨[fr111,fr2,fr86,fr39,fr3,fr6,fr8,fr12,fr13,fr16,fr152,fr115,fr45,fr112,fr14,fr117,fr100,fr336],[-264591656,956942516,5114370510,1238920384,4148130810,600,128866914,1493355978,169534170,8604023524,86543856,324281172,249768450,3221007169,1052066392,3221007169,3746614538,6]⟩,⟨[fr111,fr2,fr86,fr39,fr3,fr6,fr12,fr13,fr16,fr118,fr115,fr45,fr119,fr112,fr14,fr121,fr100,fr336],[-264591656,956942516,5114370510,1238920384,4148130810,600,1493355978,169534170,8604023524,128866914,324281172,249768450,86543856,3221007169,1052066392,3221007169,3746614538,6]⟩,⟨[fr111,fr343,fr2,fr86,fr39,fr3,fr6,fr13,fr129,fr45,fr112,fr88,fr133,fr134,fr14,fr344,fr100,fr336],[-264591656,86543856,956942516,5114370510,1238920384,4148130810,600,169534170,756820290,249768450,3221007169,1493355978,324281172,128866914,1052066392,2335139803,3746614538,6]⟩,⟨[fr111,fr280,fr343,fr2,fr86,fr3,fr4,fr6,fr11,fr13,fr129,fr124,fr125,fr347,fr348,fr134,fr14,fr336],[-132295828,-746677989,43271928,478471258,2557185255,2383795501,124884225,300,3080018235,84767085,378410145,309730096,2911277073,162140586,280793097,64433457,526033196,3]⟩,⟨[fr284,fr111,fr343,fr2,fr86,fr3,fr4,fr6,fr11,fr13,fr285,fr124,fr125,fr347,fr348,fr134,fr14,fr336],[-129517482,-132295828,43271928,478471258,2557185255,2383795501,124884225,300,3080018235,84767085,248892663,309730096,2911277073,162140586,280793097,64433457,526033196,3]⟩,⟨[fr111,fr343,fr2,fr86,fr123,fr3,fr4,fr6,fr32,fr13,fr45,fr292,fr347,fr112,fr88,fr134,fr14,fr336],[-132295828,43271928,478471258,3176645447,2659420975,2693525597,83326757,300,2039960783,84767085,41557468,378410145,162140586,280793097,368267844,64433457,526033196,3]⟩,⟨[fr99,fr148,fr2,fr86,fr92,fr145,fr22,fr4,fr6,fr7,fr93,fr9,fr12,fr13,fr16,fr80,fr161,fr336],[1874220676,-5161375759,4837679696,5114370510,1828357274,6480835781,2828670788,249768450,600,324281172,3333018485,16112385610,1493355978,169534170,6042746366,128866914,86543856,6]⟩,⟨[fr147,fr148,fr2,fr92,fr78,fr3,fr22,fr4,fr6,fr93,fr9,fr32,fr12,fr13,fr16,fr349,fr80,fr336],[2890267599,-19326043014,11226726918,9141786370,1621405860,13313162136,1181682378,1248842250,3000,10184256644,3143389252,25571852550,7466779890,847670850,17252060268,432719280,644334570,30]⟩,⟨[fr151,fr148,fr2,fr92,fr106,fr3,fr22,fr4,fr6,fr7,fr93,fr9,fr32,fr12,fr13,fr16,fr152,fr336],[2890267599,-19326043014,11226726918,9141786370,644334570,13313162136,1181682378,1248842250,3000,1621405860,10184256644,3143389252,25571852550,7466779890,847670850,17252060268,432719280,30]⟩,⟨[fr158,fr148,fr351,fr92,fr149,fr78,fr22,fr4,fr6,fr8,fr93,fr9,fr12,fr13,fr16,fr150,fr352,fr336],[2996036013,-15298776621,6942428850,3656714548,4699334289,648562344,5380650762,499536900,1200,257733828,6942727784,2091929788,2986711956,339068340,22037542938,173087712,14928075309,12]⟩,⟨[fr158,fr122,fr148,fr86,fr78,fr3,fr4,fr6,fr8,fr32,fr12,fr13,fr150,fr353,fr14,fr165,fr68,fr336],[-90769862,1670276708,478471258,1696843493,54046862,2928453438,41628075,100,21477819,1026672745,248892663,28255695,14423976,1871121153,334834818,478471258,914178637,1]⟩,⟨[fr158,fr148,fr2,fr86,fr78,fr3,fr22,fr4,fr6,fr8,fr32,fr12,fr13,fr166,fr16,fr150,fr68,fr336],[963422533,-6442014338,3742242306,1999465706,540468620,6437186418,393894126,416280750,1000,214778190,6524485144,2488926630,282556950,6442014338,5750686756,144239760,9141786370,10]⟩]
private theorem frk17002:FQ.allOk 17 frc17002=true:=by decide +kernel
@[reducible] private noncomputable def frc17003:List FQ.C:=[⟨[fr158,fr148,fr103,fr2,fr21,fr78,fr22,fr4,fr6,fr8,fr9,fr12,fr16,fr150,fr167,fr68,fr89,fr336],[2210055893,-6668059898,56511390,5009236794,197531370,108093724,4339567158,83256150,200,42955638,10116220272,497785326,11909451412,28847952,6724571288,1828357274,11687841016,2]⟩,⟨[fr158,fr148,fr2,fr39,fr78,fr3,fr22,fr6,fr8,fr32,fr12,fr13,fr153,fr16,fr154,fr150,fr100,fr336],[963422533,-6442014338,3742242306,1999465706,540468620,4437720712,393894126,1000,214778190,8523950850,2488926630,282556950,416280750,5750686756,6442014338,144239760,7142320664,10]⟩,⟨[fr175,fr122,fr148,fr176,fr103,fr205,fr92,fr6,fr7,fr12,fr354,fr80,fr184,fr355,fr356,fr14,fr177,fr336],[-98438657796,465246346604,454388090598,168127527556,2674906107,416246034253,84645258117,32100,17349042702,79894544823,4630096296,6894379899,6395171988,12218075877,476397115888,107481976578,115010375784,321]⟩,⟨[fr175,fr148,fr103,fr92,fr3,fr6,fr7,fr9,fr11,fr12,fr16,fr354,fr80,fr357,fr356,fr14,fr186,fr336],[-147281252,-2499346235,28255695,2527601930,355683400,100,54046862,830758437,6751883303,248892663,4285358278,14423976,21477819,41628075,880650780,334834818,3316885833,1]⟩,⟨[fr175,fr122,fr148,fr176,fr196,fr86,fr6,fr7,fr12,fr354,fr80,fr184,fr358,fr356,fr14,fr60,fr68,fr336],[-373326812,3494176356,3888706296,1249142607,1714893338,1159544516,100,54046862,248892663,14423976,21477819,28255695,71394705,1083271651,334834818,537298977,774411097,1]⟩,⟨[fr175,fr122,fr148,fr176,fr103,fr196,fr86,fr6,fr7,fr12,fr354,fr80,fr359,fr356,fr14,fr60,fr68,fr336],[-147281252,1923159714,1758226893,576657066,28255695,940687295,1374287798,100,54046862,248892663,14423976,21477819,41628075,83020048,334834818,322555695,830922487,1]⟩,⟨[fr175,fr122,fr148,fr103,fr365,fr86,fr6,fr7,fr12,fr354,fr80,fr246,fr184,fr14,fr366,fr68,fr367,fr336],[33052496407,336312341120,74838559096,25122490236,781749581116,237558089020,14000,7566560680,34844972820,2019356640,3006894660,21692109012,9943213772,46876874520,33944924588,28552871460,31109906708,140]⟩,⟨[fr175,fr122,fr148,fr103,fr86,fr6,fr7,fr9,fr12,fr354,fr80,fr193,fr246,fr184,fr14,fr368,fr68,fr336],[-54890211705,211269036752,2236280640,571157640,192271414460,3200,1729499584,137972422684,7964565216,461567232,687290208,70773600436,45992445332,333024600,10714714176,190052059364,25923470384,32]⟩,⟨[fr175,fr122,fr148,fr103,fr365,fr21,fr86,fr6,fr7,fr12,fr354,fr80,fr193,fr184,fr14,fr68,fr367,fr336],[74801523371,515128263048,80657251908,54847845408,1124551514956,46071058324,795563314204,49600,26807243552,123450760848,7154292096,10652998224,292118100136,5161881300,166078069728,401813790952,45994901988,496]⟩,⟨[fr175,fr122,fr148,fr369,fr86,fr6,fr7,fr9,fr12,fr354,fr80,fr193,fr246,fr184,fr14,fr368,fr68,fr336],[-66741732735,246680810432,1665123000,571157640,220258138820,3200,1729499584,165959147044,7964565216,461567232,687290208,81054437956,55130967572,333024600,10714714176,242027404604,25923470384,32]⟩,⟨[fr175,fr122,fr148,fr103,fr365,fr86,fr3,fr6,fr7,fr12,fr354,fr80,fr193,fr184,fr14,fr68,fr177,fr336],[974975819,10237220784,838605240,214184115,14965698572,20359665260,34493105671,1200,648562344,2986711956,173087712,257733828,9292319000,124884225,4018017816,9721301394,614164,12]⟩,⟨[fr175,fr122,fr148,fr103,fr86,fr6,fr7,fr9,fr12,fr354,fr80,fr193,fr246,fr184,fr14,fr368,fr100,fr336],[-54890211705,211269036752,2236280640,571157640,192271414460,3200,1729499584,137972422684,7964565216,461567232,687290208,70773600436,45992445332,333024600,10714714176,190052059364,25923470384,32]⟩,⟨[fr175,fr122,fr148,fr103,fr365,fr39,fr3,fr6,fr7,fr32,fr12,fr320,fr154,fr354,fr80,fr184,fr14,fr336],[1424497337,629525080,-2538574228,142789410,13075186212,13574747944,9422703050,800,432374896,7378230840,1991141304,7093880348,3097644388,115391808,171822552,83256150,2678678544,8]⟩,⟨[fr175,fr122,fr148,fr205,fr21,fr6,fr7,fr12,fr354,fr80,fr45,fr265,fr263,fr356,fr14,fr47,fr177,fr336],[-3248676718,22648274276,6330797794,29908436966,3696928662,1400,756656068,3484497282,201935664,300689466,6399250459,4352899144,197789865,20639329478,4687687452,5816457409,3926495274,14]⟩,⟨[fr175,fr122,fr148,fr86,fr262,fr3,fr6,fr7,fr12,fr354,fr80,fr193,fr45,fr265,fr263,fr14,fr47,fr336],[-928193348,7592791300,2369727266,6574547251,1591786645,8701855209,400,216187448,995570652,57695904,85911276,4331100114,1828357274,212826721,56511390,1339339272,1661844974,4]⟩,⟨[fr175,fr122,fr148,fr176,fr3,fr6,fr7,fr93,fr12,fr372,fr354,fr80,fr45,fr268,fr14,fr47,fr60,fr336],[-1392290022,7058086836,7956852648,3283905903,706803133,600,324281172,1047194211,1493355978,1669197671,86543856,128866914,2742535911,84767085,2009008908,2492767461,13545600329,6]⟩,⟨[fr175,fr122,fr148,fr176,fr86,fr6,fr7,fr9,fr32,fr12,fr354,fr80,fr45,fr276,fr277,fr14,fr47,fr336],[-746653624,3859666012,5610869290,2197185238,5315075014,200,108093724,1921388028,2110599368,497785326,28847952,42955638,914178637,1263243374,56511390,669669636,830922487,2]⟩,⟨[fr122,fr148,fr176,fr103,fr86,fr92,fr78,fr4,fr6,fr9,fr32,fr12,fr80,fr373,fr183,fr14,fr177,fr336],[2172770058,1707974327,845795293,84767085,2214980146,914178637,162140586,124884225,300,1017206172,1272767487,746677989,64433457,43271928,441843756,1004504454,744644467,3]⟩,⟨[fr122,fr148,fr176,fr103,fr86,fr92,fr78,fr4,fr6,fr9,fr32,fr12,fr339,fr80,fr278,fr14,fr177,fr336],[2172770058,1707974327,845795293,84767085,2214980146,914178637,162140586,124884225,300,1017206172,1272767487,746677989,43271928,64433457,441843756,1004504454,744644467,3]⟩,⟨[fr279,fr148,fr280,fr176,fr2,fr92,fr78,fr3,fr4,fr6,fr11,fr32,fr13,fr80,fr96,fr14,fr177,fr336],[-6512855741,-3926058693,-5226745923,2103502616,3812334204,10236566541,1134984102,9391680090,874189575,2100,11511948246,20003799401,593369595,451034199,302903496,3219196974,2536952499,21]⟩,⟨[fr284,fr148,fr176,fr2,fr92,fr78,fr3,fr4,fr6,fr11,fr32,fr13,fr80,fr96,fr285,fr14,fr177,fr336],[-4770607100,-3926058693,2103502616,3812334204,10236566541,1134984102,9391680090,874189575,2100,11511948246,20003799401,593369595,451034199,302903496,1742248641,3219196974,2536952499,21]⟩,⟨[fr148,fr2,fr92,fr78,fr3,fr4,fr6,fr93,fr9,fr32,fr13,fr80,fr96,fr374,fr292,fr14,fr177,fr336],[-1161866275,544619172,914178637,162140586,1642168958,124884225,300,247687638,1855814978,2557185255,84767085,64433457,43271928,183729974,746677989,459885282,963422533,3]⟩,⟨[fr391,fr91,fr2,fr92,fr387,fr3,fr4,fr6,fr93,fr9,fr13,fr376,fr388,fr94,fr392,fr14,fr89,fr393],[2784602340,31130218008,24930783336,12443217560,1153980360,20737333368,2465662440,200740687620,18687000448,13475483744,1648665180,39657262476,2198581980,3833225973,5315747820,8344841364,80990524680,60]⟩,⟨[fr397,fr408,fr280,fr91,fr2,fr92,fr3,fr4,fr6,fr7,fr93,fr9,fr13,fr388,fr395,fr14,fr89,fr393],[6617828313,-39657262476,-5315747820,31130218008,24930783336,12443217560,20737333368,2465662440,200740687620,1153980360,18687000448,13475483744,1648665180,2198581980,2784602340,8344841364,80990524680,60]⟩]
private theorem frk17003:FQ.allOk 17 frc17003=true:=by decide +kernel
@[reducible] private noncomputable def frc17004:List FQ.C:=[⟨[fr397,fr409,fr91,fr2,fr92,fr3,fr4,fr6,fr7,fr93,fr9,fr13,fr388,fr395,fr285,fr14,fr89,fr393],[6617828313,-37885346536,31130218008,24930783336,12443217560,20737333368,2465662440,200740687620,1153980360,18687000448,13475483744,1648665180,2198581980,2784602340,1771915940,8344841364,80990524680,60]⟩,⟨[fr397,fr91,fr2,fr92,fr3,fr4,fr6,fr7,fr93,fr9,fr13,fr388,fr395,fr410,fr411,fr14,fr89,fr393],[6617828313,31130218008,24930783336,12443217560,20737333368,2465662440,200740687620,1153980360,18687000448,13475483744,1648665180,2198581980,2784602340,34341514656,5315747820,8344841364,80990524680,60]⟩,⟨[fr397,fr408,fr102,fr65,fr280,fr91,fr2,fr3,fr4,fr6,fr7,fr13,fr388,fr395,fr14,fr68,fr89,fr393],[2205942771,-13219087492,-10376739336,-344088728,-1771915940,10376739336,8310261112,6912444456,821887480,66913562540,384660120,549555060,732860660,928200780,2781613788,12443217560,26996841560,20]⟩,⟨[fr397,fr409,fr102,fr65,fr91,fr2,fr3,fr4,fr6,fr7,fr13,fr388,fr395,fr285,fr14,fr68,fr89,fr393],[6617828313,-37885346536,-31130218008,-1032266184,31130218008,24930783336,20737333368,2465662440,200740687620,1153980360,1648665180,2198581980,2784602340,1771915940,8344841364,37329652680,80990524680,60]⟩,⟨[fr397,fr102,fr65,fr91,fr2,fr3,fr4,fr6,fr7,fr13,fr388,fr395,fr410,fr411,fr14,fr68,fr89,fr393],[2205942771,-10376739336,-344088728,10376739336,8310261112,6912444456,821887480,66913562540,384660120,549555060,732860660,928200780,11447171552,1771915940,2781613788,12443217560,26996841560,20]⟩,⟨[fr103,fr394,fr21,fr92,fr39,fr387,fr3,fr4,fr6,fr388,fr395,fr416,fr392,fr14,fr98,fr89,fr105,fr393],[109911012,542121228,4310569656,109911012,2158910476,76932024,5609921620,164377496,13382712508,146572132,185640156,609659581,354383188,2218374980,1506878236,4747336072,4229740944,4]⟩,⟨[fr111,fr2,fr21,fr39,fr417,fr6,fr7,fr12,fr13,fr376,fr418,fr45,fr112,fr14,fr420,fr100,fr89,fr393],[95297243,242567400,173214744,501363442,36643033,3345678127,19233006,88595797,27477753,1264141200,46410039,41094374,432364139,312026345,432364139,38608688,1349842078,1]⟩,⟨[fr111,fr2,fr21,fr39,fr6,fr8,fr12,fr13,fr376,fr421,fr422,fr45,fr112,fr14,fr424,fr100,fr89,fr393],[95297243,242567400,173214744,501363442,3345678127,36643033,88595797,27477753,1264141200,46410039,19233006,41094374,432364139,312026345,432364139,38608688,1349842078,1]⟩,⟨[fr111,fr2,fr21,fr39,fr6,fr12,fr13,fr376,fr425,fr422,fr45,fr426,fr112,fr14,fr428,fr100,fr89,fr393],[95297243,242567400,173214744,501363442,3345678127,88595797,27477753,1264141200,36643033,19233006,41094374,46410039,432364139,312026345,432364139,38608688,1349842078,1]⟩,⟨[fr398,fr111,fr21,fr6,fr12,fr13,fr320,fr154,fr125,fr429,fr430,fr426,fr184,fr14,fr60,fr82,fr89,fr393],[930630712,1086673026,182051992,6691356254,177191594,34408319,3316141766,102735935,833378016,73286066,38466012,92820078,20547187,1109187490,3107643580,2688235620,2596948221,2]⟩,⟨[fr440,fr2,fr39,fr123,fr3,fr6,fr13,fr437,fr124,fr45,fr108,fr112,fr392,fr441,fr442,fr14,fr89,fr393],[92820078,389837557,413233572,666710688,26234669,6691356254,54955506,436129818,467961400,82188748,95297243,297392234,177191594,38466012,73286066,719349933,2032973468,2]⟩,⟨[fr454,fr148,fr2,fr92,fr149,fr387,fr3,fr22,fr6,fr9,fr12,fr13,fr376,fr388,fr455,fr45,fr89,fr393],[2205942771,-10376739336,1533335976,3599814200,6776925136,384660120,2917133108,3995311348,66913562540,3943902928,1771915940,549555060,11447171552,732860660,928200780,821887480,20219916424,20]⟩,⟨[fr456,fr148,fr2,fr417,fr22,fr4,fr6,fr7,fr93,fr9,fr12,fr13,fr376,fr457,fr458,fr68,fr89,fr393],[764323829,-4014159516,2308322772,146572132,89947792,164377496,13382712508,76932024,4014159516,2653899944,354383188,109911012,6167057608,185640156,3231352748,2488643512,8630721060,4]⟩,⟨[fr456,fr148,fr2,fr417,fr3,fr6,fr7,fr9,fr12,fr13,fr153,fr154,fr376,fr457,fr14,fr100,fr89,fr393],[2205942771,-10376739336,8310261112,732860660,6912444456,66913562540,384660120,344088728,1771915940,549555060,821887480,10376739336,11447171552,928200780,2781613788,12443217560,26996841560,20]⟩,⟨[fr466,fr102,fr65,fr148,fr2,fr387,fr3,fr4,fr6,fr8,fr12,fr13,fr376,fr468,fr14,fr68,fr89,fr393],[2205942771,-10376739336,-344088728,-10376739336,8310261112,384660120,6912444456,821887480,66913562540,732860660,1771915940,549555060,11447171552,928200780,2781613788,12443217560,26996841560,20]⟩,⟨[fr466,fr148,fr2,fr387,fr3,fr6,fr8,fr9,fr12,fr13,fr153,fr154,fr376,fr468,fr14,fr100,fr89,fr393],[2205942771,-10376739336,8310261112,384660120,6912444456,66913562540,732860660,344088728,1771915940,549555060,821887480,10376739336,11447171552,928200780,2781613788,12443217560,26996841560,20]⟩,⟨[fr469,fr398,fr148,fr176,fr103,fr21,fr92,fr4,fr6,fr7,fr9,fr12,fr388,fr468,fr14,fr89,fr177,fr393],[-1828978743,9945267232,10860045392,4339651956,329733036,10950077416,2488643512,493132488,40148137524,230796072,1017257256,1063149564,439716396,556920468,6655124940,11528719944,1829177440,12]⟩,⟨[fr398,fr148,fr176,fr103,fr92,fr387,fr6,fr93,fr12,fr388,fr395,fr470,fr184,fr471,fr14,fr60,fr89,fr393],[894091177184,1064383664976,363110934844,994922268,76325874856,9001046808,1565777363436,8941517648,41462832996,17148939444,21719898252,166247500065,11864666136,28226497512,259549872660,693462888992,208296904712,468]⟩,⟨[fr398,fr148,fr176,fr103,fr21,fr92,fr387,fr6,fr9,fr12,fr388,fr395,fr472,fr470,fr14,fr89,fr177,fr393],[9945267232,10202535408,4010896964,329733036,10621322424,2159888520,230796072,40148137524,2989787208,1063149564,439716396,556920468,493132488,1828978743,6655124940,11857474936,2486687424,12]⟩,⟨[fr398,fr148,fr21,fr387,fr262,fr6,fr9,fr12,fr388,fr395,fr45,fr470,fr265,fr263,fr14,fr47,fr473,fr393],[663188240160,317634659400,613220301352,1153980360,105878639800,200740687620,607964016432,5315747820,2198581980,2784602340,18664826340,124169000715,93434582240,11832143736,33275624700,16199163900,22015622292,60]⟩,⟨[fr398,fr148,fr474,fr92,fr387,fr4,fr6,fr93,fr11,fr12,fr388,fr395,fr470,fr265,fr14,fr89,fr177,fr393],[6428114848,422165288,329733036,3925685672,230796072,493132488,40148137524,1461667936,4311126480,1063149564,439716396,556920468,1169512671,5809518896,6655124940,4579067144,2500742216,12]⟩,⟨[fr398,fr148,fr176,fr387,fr6,fr93,fr12,fr372,fr388,fr395,fr45,fr470,fr268,fr14,fr47,fr60,fr89,fr393],[15220995808,18624417480,6902905856,230796072,40148137524,435634908,1063149564,3459335298,439716396,556920468,3732965268,2818177851,164866518,6655124940,3239832780,26494839090,26267865694,12]⟩,⟨[fr398,fr148,fr176,fr21,fr86,fr387,fr6,fr9,fr12,fr388,fr395,fr45,fr470,fr276,fr277,fr14,fr47,fr393],[24013876768,32685008736,11734981244,15114759556,12894797924,230796072,40148137524,8271384048,1063149564,439716396,556920468,3732965268,4466843031,4168600176,329733036,6655124940,3239832780,12]⟩,⟨[fr398,fr148,fr176,fr86,fr387,fr6,fr9,fr12,fr388,fr395,fr45,fr470,fr276,fr277,fr14,fr47,fr89,fr393],[24013876768,32685008736,11734981244,28009557480,230796072,40148137524,8271384048,1063149564,439716396,556920468,3732965268,4466843031,4168600176,329733036,6655124940,3239832780,15114759556,12]⟩]
private theorem frk17004:FQ.allOk 17 frc17004=true:=by decide +kernel
@[reducible] private noncomputable def frc17005:List FQ.C:=[⟨[fr398,fr148,fr176,fr103,fr21,fr92,fr387,fr4,fr6,fr9,fr12,fr388,fr395,fr475,fr14,fr89,fr177,fr393],[9945267232,10860045392,4339651956,329733036,10950077416,2488643512,230796072,493132488,40148137524,1017257256,1063149564,439716396,556920468,1828978743,6655124940,11528719944,1829177440,12]⟩,⟨[fr408,fr148,fr280,fr2,fr92,fr149,fr387,fr3,fr22,fr6,fr9,fr13,fr388,fr457,fr45,fr476,fr89,fr393],[-13219087492,-10376739336,-1771915940,1533335976,3599814200,6776925136,384660120,2917133108,3995311348,66913562540,3943902928,549555060,732860660,928200780,821887480,2205942771,20219916424,20]⟩,⟨[fr477,fr408,fr148,fr280,fr2,fr92,fr149,fr3,fr22,fr6,fr7,fr9,fr13,fr388,fr457,fr45,fr89,fr393],[2205942771,-13219087492,-10376739336,-1771915940,1533335976,3599814200,6776925136,2917133108,3995311348,66913562540,384660120,3943902928,549555060,732860660,928200780,821887480,20219916424,20]⟩,⟨[fr408,fr148,fr280,fr176,fr103,fr21,fr92,fr387,fr4,fr6,fr9,fr388,fr457,fr478,fr14,fr89,fr177,fr393],[8882117668,10860045392,-1063149564,4339651956,329733036,10950077416,2488643512,230796072,493132488,40148137524,1017257256,439716396,556920468,1828978743,6655124940,11528719944,1829177440,12]⟩,⟨[fr409,fr148,fr2,fr92,fr149,fr387,fr3,fr22,fr6,fr9,fr13,fr388,fr457,fr285,fr45,fr479,fr89,fr393],[-37885346536,-31130218008,4600007928,10799442600,20330775408,1153980360,8751399324,11985934044,200740687620,11831708784,1648665180,2198581980,2784602340,1771915940,2465662440,6617828313,60659749272,60]⟩,⟨[fr482,fr409,fr148,fr485,fr417,fr3,fr6,fr7,fr13,fr457,fr285,fr318,fr14,fr165,fr60,fr68,fr89,fr393],[-1169512671,22339870696,8732426400,24930783336,439716396,14119780008,40148137524,230796072,329733036,556920468,354383188,493132488,6655124940,8732426400,19738173432,6479665560,16198104936,12]⟩,⟨[fr482,fr409,fr148,fr485,fr417,fr3,fr4,fr6,fr7,fr13,fr457,fr285,fr14,fr165,fr60,fr68,fr89,fr393],[-1169512671,22339870696,8732426400,24930783336,439716396,14119780008,493132488,40148137524,230796072,329733036,556920468,354383188,6655124940,8732426400,19738173432,7465930536,16198104936,12]⟩,⟨[fr482,fr409,fr148,fr21,fr86,fr417,fr4,fr6,fr7,fr13,fr166,fr457,fr285,fr265,fr14,fr60,fr68,fr393],[-1169512671,5719348472,422165288,2078324928,422417288,439716396,493132488,40148137524,230796072,329733036,7888095824,556920468,354383188,8310261112,6655124940,8927170104,7465930536,12]⟩,⟨[fr482,fr409,fr148,fr491,fr417,fr3,fr4,fr6,fr7,fr13,fr166,fr457,fr285,fr14,fr60,fr68,fr89,fr393],[973417623,-1295456320,-1866482634,6232695834,219858198,7059890004,246566244,20074068762,115398036,164866518,1866482634,278460234,177191594,3327562470,9869086716,3732965268,8099052468,6]⟩,⟨[fr482,fr409,fr102,fr65,fr148,fr103,fr86,fr417,fr3,fr4,fr6,fr7,fr457,fr502,fr285,fr14,fr68,fr393],[-1828978743,30253463560,12359489796,4081101276,12689222832,329733036,15657072156,439716396,19555128048,493132488,40148137524,230796072,556920468,31525444056,354383188,6655124940,7465930536,12]⟩,⟨[fr409,fr148,fr176,fr103,fr21,fr92,fr387,fr4,fr6,fr9,fr388,fr457,fr505,fr285,fr14,fr89,fr177,fr393],[9236500856,10860045392,4339651956,329733036,10950077416,2488643512,230796072,493132488,40148137524,1017257256,439716396,556920468,1828978743,354383188,6655124940,11528719944,1829177440,12]⟩,⟨[fr148,fr176,fr2,fr92,fr149,fr387,fr3,fr6,fr13,fr388,fr457,fr45,fr411,fr392,fr14,fr89,fr177,fr393],[-56699252,196361638,104034811,359981420,285802746,38466012,641945659,6691356254,54955506,73286066,92820078,82188748,145405938,31785656,433547187,2217519772,342590981,2]⟩,⟨[fr38,fr434,fr524,fr2,fr21,fr513,fr4,fr5,fr9,fr12,fr13,fr514,fr528,fr529,fr530,fr41,fr68,fr506],[2816235996,9654063316,110900268,2805667556,1416552588,39498528,113270416,218668856,13740652484,185955604,62916676,35844792,388302855,2795035116,2795035116,2795035116,1258325528,4]⟩,⟨[fr534,fr91,fr2,fr21,fr92,fr520,fr4,fr6,fr93,fr9,fr13,fr509,fr521,fr94,fr535,fr14,fr89,fr536],[415876005,3999713289,3280705848,1391862216,1572906910,148119480,424764060,820008210,2426806379,9657068803,235937535,5205862233,134417970,456207384,697333515,7240547487,2591157105,15]⟩,⟨[fr91,fr2,fr21,fr92,fr520,fr4,fr6,fr93,fr9,fr13,fr509,fr521,fr537,fr538,fr535,fr14,fr89,fr536],[3999713289,3280705848,1391862216,1572906910,148119480,424764060,820008210,2426806379,9657068803,235937535,5205862233,134417970,415876005,872083389,697333515,7240547487,2591157105,15]⟩,⟨[fr539,fr540,fr91,fr86,fr92,fr4,fr6,fr7,fr9,fr32,fr13,fr509,fr521,fr537,fr535,fr14,fr101,fr536],[253830977,5482775522,2516651056,627094230,2516651056,679622496,1312013136,236991168,4719405206,3675954390,377500056,563599160,215068752,665401608,1115733624,13867880870,2966124466,24]⟩,⟨[fr103,fr540,fr21,fr92,fr39,fr520,fr3,fr4,fr6,fr521,fr537,fr541,fr535,fr14,fr98,fr89,fr105,fr536],[15729169,65427083,145578537,15729169,267393875,9874632,2610930,28317604,54667214,8961198,27725067,82676307,46488901,701416889,186237623,91587555,578243645,1]⟩,⟨[fr111,fr2,fr21,fr542,fr6,fr7,fr9,fr12,fr13,fr509,fr543,fr45,fr112,fr14,fr545,fr100,fr89,fr536],[328743212,778987234,2156630202,53767188,328003284,59247792,2700369652,278933406,94375014,3936591908,166350402,169905624,1333237763,3429514100,1333237763,1547677044,1036462842,6]⟩,⟨[fr111,fr2,fr21,fr6,fr8,fr9,fr12,fr13,fr509,fr546,fr547,fr45,fr112,fr14,fr549,fr100,fr89,fr536],[328743212,778987234,2156630202,328003284,53767188,2700369652,278933406,94375014,3936591908,166350402,59247792,169905624,1333237763,3429514100,1333237763,1547677044,1036462842,6]⟩,⟨[fr111,fr2,fr21,fr6,fr9,fr12,fr13,fr509,fr550,fr547,fr45,fr551,fr112,fr14,fr553,fr100,fr89,fr536],[328743212,778987234,2156630202,328003284,2700369652,278933406,94375014,3936591908,53767188,59247792,169905624,166350402,1333237763,3429514100,1333237763,1547677044,1036462842,6]⟩,⟨[fr111,fr561,fr2,fr21,fr86,fr123,fr6,fr13,fr558,fr45,fr112,fr535,fr562,fr563,fr14,fr82,fr70,fr536],[740910335,166350402,366820111,778515049,326413993,311175675,328003284,94375014,665437398,169905624,445715784,278933406,59247792,53767188,3841681223,1236501369,1051701160,6]⟩,⟨[fr539,fr148,fr2,fr21,fr86,fr92,fr145,fr149,fr6,fr7,fr9,fr12,fr13,fr509,fr521,fr537,fr45,fr536],[476454349,-1101980329,416182357,1160720394,325802734,257946174,1510188356,844034155,164001642,29623896,5499230607,139466703,47187507,1505781086,26883594,83175201,84952812,3]⟩,⟨[fr567,fr148,fr2,fr21,fr86,fr92,fr149,fr520,fr6,fr9,fr12,fr13,fr509,fr521,fr568,fr45,fr14,fr536],[290694463,-1333237763,190241143,424345634,39608438,429910290,903327473,49373160,273336070,3124630921,232444505,78645845,1502842906,44805990,138625335,141588020,1510188356,5]⟩,⟨[fr569,fr148,fr2,fr21,fr86,fr92,fr149,fr542,fr6,fr7,fr9,fr12,fr13,fr509,fr570,fr45,fr14,fr536],[290694463,-1333237763,190241143,424345634,39608438,429910290,903327473,44805990,273336070,49373160,3124630921,232444505,78645845,1502842906,138625335,141588020,1510188356,5]⟩]
private theorem frk17005:FQ.allOk 17 frc17005=true:=by decide +kernel
@[reducible] private noncomputable def frc17006:List FQ.C:=[⟨[fr573,fr148,fr574,fr2,fr149,fr520,fr4,fr6,fr8,fr9,fr12,fr13,fr509,fr575,fr14,fr68,fr89,fr536],[34941189,-127461331,231977036,44856985,127461331,9874632,28317604,54667214,8961198,260571683,46488901,15729169,22196138,27725067,401637242,314581382,45282476,1]⟩,⟨[fr573,fr148,fr2,fr21,fr520,fr6,fr8,fr9,fr12,fr13,fr153,fr154,fr509,fr575,fr14,fr100,fr89,fr536],[290694463,-1333237763,1093568616,463954072,49373160,273336070,44805990,2694720631,232444505,78645845,141588020,1333237763,1502842906,138625335,2413515829,1572906910,863719035,5]⟩,⟨[fr576,fr554,fr148,fr176,fr103,fr21,fr86,fr92,fr4,fr6,fr7,fr9,fr12,fr521,fr575,fr14,fr177,fr536],[-248028921,1351337450,1514524567,593972814,47187507,2308098731,122928900,314581382,84952812,164001642,29623896,2340329742,139466703,26883594,83175201,2104250667,220206368,3]⟩,⟨[fr554,fr148,fr176,fr103,fr21,fr86,fr92,fr520,fr6,fr9,fr12,fr521,fr537,fr577,fr184,fr14,fr177,fr536],[2257500778,2562275915,891307656,25949304,1111679962,505216554,243787372,29623896,164001642,1342134201,139466703,26883594,83175201,417934545,21238203,2104250667,191888764,3]⟩,⟨[fr554,fr148,fr86,fr520,fr262,fr6,fr12,fr521,fr537,fr580,fr45,fr577,fr265,fr263,fr14,fr47,fr177,fr536],[21460614916,8170315694,4130947262,217241904,4656704128,1202678708,1022755822,197146356,609951474,9021209192,3460395202,2857003908,1783402976,173020859,15431171558,2837407914,879271136,22]⟩,⟨[fr554,fr148,fr176,fr520,fr6,fr12,fr372,fr521,fr537,fr45,fr246,fr577,fr268,fr14,fr47,fr60,fr89,fr536],[4212675124,5168152182,1880009084,59247792,328003284,278933406,1833321207,53767188,166350402,943744146,11988,779182884,47187507,4208501334,773838522,5349280833,6543893683,6]⟩,⟨[fr554,fr148,fr176,fr21,fr86,fr520,fr6,fr9,fr12,fr521,fr537,fr45,fr577,fr276,fr277,fr14,fr47,fr536],[3364671082,4471600347,1569177296,1254244408,3410315231,29623896,164001642,3378454896,139466703,26883594,83175201,471872073,625528977,471869076,47187507,2104250667,386919261,3]⟩,⟨[fr554,fr148,fr176,fr103,fr581,fr21,fr86,fr92,fr520,fr6,fr9,fr12,fr521,fr537,fr582,fr14,fr177,fr536],[13974363706,15726223799,5940425010,382211157,42476406,20418918529,1870935408,2689644418,266615064,1476014778,21105444084,1255200327,241952346,748576809,2572071537,18938256003,1925222104,27]⟩,⟨[fr554,fr148,fr21,fr520,fr262,fr6,fr93,fr12,fr521,fr537,fr45,fr582,fr265,fr263,fr14,fr47,fr89,fr536],[4212675124,1408157990,1686158158,59247792,1930252664,328003284,1880021072,278933406,53767188,166350402,943744146,779182884,886051328,47187507,4208501334,773838522,1194612850,6]⟩,⟨[fr554,fr148,fr176,fr21,fr520,fr6,fr12,fr372,fr521,fr537,fr45,fr246,fr582,fr268,fr14,fr47,fr89,fr536],[4212675124,5168152182,1880009084,3566187222,59247792,328003284,278933406,50227596,53767188,166350402,943744146,11988,779182884,47187507,4208501334,773838522,1194612850,6]⟩,⟨[fr554,fr148,fr176,fr21,fr86,fr520,fr6,fr9,fr12,fr521,fr537,fr45,fr582,fr276,fr277,fr14,fr47,fr536],[3364671082,4471600347,1569177296,1254244408,3410315231,29623896,164001642,3378454896,139466703,26883594,83175201,471872073,625528977,471869076,47187507,2104250667,386919261,3]⟩,⟨[fr583,fr148,fr280,fr2,fr21,fr86,fr92,fr149,fr520,fr6,fr9,fr13,fr521,fr570,fr45,fr584,fr14,fr536],[-1735287411,-1333237763,-232444505,190241143,424345634,39608438,429910290,903327473,49373160,273336070,3124630921,78645845,44805990,138625335,141588020,290694463,1510188356,5]⟩,⟨[fr585,fr583,fr148,fr280,fr2,fr21,fr86,fr92,fr149,fr6,fr7,fr9,fr13,fr521,fr570,fr45,fr14,fr536],[290694463,-1735287411,-1333237763,-232444505,190241143,424345634,39608438,429910290,903327473,273336070,49373160,3124630921,78645845,44805990,138625335,141588020,1510188356,5]⟩,⟨[fr583,fr148,fr280,fr176,fr21,fr92,fr520,fr4,fr6,fr93,fr13,fr521,fr570,fr586,fr14,fr89,fr177,fr536],[4959761373,7449205291,-976266921,3462409823,3880020863,2202069674,207367272,594669684,1148011494,735954504,330312549,188185158,582226407,1075577349,14729754669,165210124,730160666,21]⟩,⟨[fr587,fr148,fr2,fr21,fr86,fr92,fr149,fr520,fr6,fr9,fr13,fr521,fr570,fr285,fr45,fr588,fr14,fr536],[-4973417728,-3999713289,570723429,1273036902,118825314,1289730870,2709982419,148119480,820008210,9373892763,235937535,134417970,415876005,232444505,424764060,872083389,4530565068,15]⟩,⟨[fr587,fr148,fr176,fr2,fr86,fr542,fr4,fr6,fr7,fr93,fr32,fr13,fr570,fr591,fr285,fr14,fr68,fr536],[463426248,246557409,158722585,307307814,56873487,26883594,84952812,164001642,29623896,229610346,375448945,47187507,83175201,791831268,46488901,1796942853,943744146,3]⟩,⟨[fr592,fr587,fr148,fr2,fr21,fr542,fr6,fr7,fr9,fr13,fr153,fr154,fr570,fr285,fr14,fr100,fr89,fr536],[872083389,-4973417728,-3999713289,3280705848,1391862216,134417970,820008210,148119480,8084161893,235937535,424764060,3999713289,415876005,232444505,7240547487,4718720730,2591157105,15]⟩,⟨[fr587,fr148,fr176,fr103,fr21,fr86,fr92,fr520,fr4,fr6,fr9,fr521,fr570,fr593,fr285,fr14,fr177,fr536],[1258359648,1514524567,593972814,47187507,2308098731,122928900,314581382,29623896,84952812,164001642,2340329742,26883594,83175201,248028921,46488901,2104250667,220206368,3]⟩,⟨[fr148,fr176,fr21,fr86,fr92,fr149,fr520,fr6,fr9,fr13,fr521,fr570,fr45,fr594,fr535,fr14,fr177,fr536],[126013425,230422471,373018265,19498864,257946174,307307814,29623896,164001642,1075765752,47187507,26883594,83175201,84952812,110950165,28516538,1489635039,120543984,3]⟩,⟨[fr603,fr513,fr3,fr5,fr12,fr13,fr514,fr308,fr45,fr601,fr529,fr14,fr47,fr530,fr60,fr41,fr89,fr595],[3769806296,96839174,2414084748,200,533002276,55815916,30101560,30447392,862145646,785405279,1022757502,866131966,700869100,1022757502,3481342360,1022757502,2747016794,2]⟩,⟨[fr2,fr86,fr334,fr92,fr39,fr520,fr3,fr4,fr6,fr11,fr13,fr509,fr521,fr606,fr87,fr535,fr14,fr607],[1570810558,29342725,2155537919,2155537919,235233024,242097935,1352470529,403191365,500,2391118551,139539790,5306829578,75253900,76118480,1570462950,1332505690,594519357,5]⟩,⟨[fr2,fr334,fr92,fr520,fr3,fr6,fr93,fr32,fr13,fr509,fr521,fr45,fr604,fr606,fr535,fr14,fr47,fr607],[3769806296,6195631378,2327486616,484195870,4530811148,1000,3868144762,58685450,279079580,8100918436,150507800,819498306,785231475,152236960,2665011380,560853534,13115576,10]⟩,⟨[fr2,fr334,fr92,fr520,fr3,fr6,fr93,fr32,fr13,fr153,fr509,fr521,fr606,fr87,fr535,fr14,fr60,fr607],[1570810558,2155537919,1436909410,242097935,1323127804,500,718628509,29342725,139539790,403191365,5306829578,75253900,76118480,1570462950,1332505690,594519357,983204258,5]⟩,⟨[fr2,fr86,fr92,fr520,fr6,fr9,fr13,fr153,fr509,fr521,fr604,fr184,fr337,fr606,fr535,fr14,fr100,fr607],[65138929772,10552301700,9636808680,7553455572,15600,9200125388,2426279712,4870123644,255243460264,2347921680,52521214967,1927361736,161086415828,2374896576,41574177528,2419363576,86310677376,156]⟩]
private theorem frk17006:FQ.allOk 17 frc17006=true:=by decide +kernel
@[reducible] private noncomputable def frc17007:List FQ.C:=[⟨[fr2,fr334,fr92,fr520,fr3,fr6,fr93,fr9,fr32,fr13,fr153,fr509,fr521,fr604,fr606,fr535,fr14,fr607],[3769806296,6195631378,2873818820,484195870,4530811148,1000,3321812558,546332204,58685450,279079580,806382730,8100918436,150507800,785231475,152236960,2665011380,560853534,10]⟩,⟨[fr111,fr2,fr21,fr86,fr39,fr542,fr4,fr6,fr7,fr11,fr12,fr13,fr509,fr609,fr112,fr14,fr545,fr607],[-292020094,1022757502,963680868,35211270,5354104934,90304680,483829638,600,290517522,181231058,1599006828,167447748,8218049336,91342176,3097815689,1575638396,3097815689,6]⟩,⟨[fr111,fr2,fr21,fr86,fr39,fr4,fr6,fr8,fr11,fr12,fr13,fr509,fr570,fr547,fr112,fr14,fr549,fr607],[-292020094,1022757502,963680868,35211270,5354104934,483829638,600,90304680,181231058,1599006828,167447748,8218049336,91342176,290517522,3097815689,1575638396,3097815689,6]⟩,⟨[fr111,fr2,fr21,fr86,fr39,fr4,fr6,fr11,fr12,fr13,fr509,fr550,fr547,fr551,fr112,fr14,fr553,fr607],[-292020094,1022757502,963680868,35211270,5354104934,483829638,600,181231058,1599006828,167447748,8218049336,90304680,290517522,91342176,3097815689,1575638396,3097815689,6]⟩,⟨[fr111,fr612,fr2,fr21,fr86,fr39,fr4,fr6,fr11,fr13,fr558,fr112,fr535,fr562,fr563,fr14,fr613,fr607],[-292020094,91342176,1022757502,963680868,35211270,5354104934,483829638,600,181231058,167447748,775925736,3097815689,1599006828,290517522,90304680,1575638396,2260282607,6]⟩,⟨[fr111,fr280,fr612,fr2,fr3,fr6,fr10,fr32,fr13,fr558,fr124,fr125,fr45,fr347,fr348,fr563,fr14,fr607],[-146010047,-799503414,45671088,511378751,1547065970,300,458262771,17605635,83723874,387962868,1588249268,1051303650,241914819,145258761,273507780,45152340,787819198,3]⟩,⟨[fr587,fr111,fr612,fr2,fr3,fr6,fr10,fr32,fr13,fr285,fr124,fr125,fr45,fr347,fr348,fr563,fr14,fr607],[-121461730,-146010047,45671088,511378751,1547065970,300,458262771,17605635,83723874,266501138,1588249268,1051303650,241914819,145258761,273507780,45152340,787819198,3]⟩,⟨[fr111,fr612,fr2,fr3,fr6,fr32,fr13,fr124,fr125,fr45,fr594,fr347,fr348,fr112,fr535,fr563,fr14,fr607],[-292020094,91342176,1022757502,2177606398,600,35211270,167447748,3176498536,2102607300,483829638,775925736,290517522,88752789,458262771,823081092,90304680,1575638396,6]⟩,⟨[fr539,fr148,fr2,fr86,fr92,fr145,fr22,fr4,fr6,fr7,fr93,fr9,fr12,fr13,fr509,fr521,fr575,fr607],[2123186255,-8464827680,6583907608,70422540,3448582584,5150350132,1387115812,967659276,1200,581035044,5016245096,8966581396,3198013656,334895496,8583228520,180609360,182684352,12]⟩,⟨[fr567,fr148,fr2,fr86,fr92,fr520,fr22,fr4,fr6,fr93,fr9,fr12,fr13,fr509,fr616,fr521,fr617,fr607],[2123186255,-13615177812,6583907608,70422540,3448582584,581035044,1387115812,967659276,1200,10166595228,8966581396,3198013656,334895496,18883928784,182684352,180609360,10300700264,12]⟩,⟨[fr567,fr148,fr2,fr520,fr3,fr6,fr32,fr12,fr13,fr153,fr154,fr509,fr616,fr521,fr14,fr60,fr100,fr607],[1821860381,-12391262756,7539612592,968391740,9061622296,2000,117370900,5330022760,558159160,1612765460,12391262756,10871814112,304473920,301015600,1121707068,4654973232,17242912920,20]⟩,⟨[fr567,fr102,fr65,fr148,fr2,fr86,fr520,fr3,fr4,fr6,fr12,fr13,fr509,fr616,fr521,fr14,fr68,fr607],[1821860381,-12391262756,4537602332,-12391262756,7539612592,117370900,968391740,9178993196,1612765460,2000,5330022760,558159160,10871814112,304473920,301015600,1121707068,17242912920,20]⟩,⟨[fr569,fr148,fr2,fr92,fr542,fr3,fr4,fr6,fr7,fr93,fr9,fr32,fr12,fr13,fr509,fr570,fr14,fr607],[1821860381,-12391262756,7539612592,5747637640,301015600,9061622296,1612765460,2000,968391740,6643625116,1092664408,117370900,5330022760,558159160,10871814112,304473920,1121707068,20]⟩,⟨[fr573,fr148,fr574,fr92,fr149,fr520,fr22,fr6,fr8,fr93,fr9,fr12,fr13,fr509,fr568,fr45,fr619,fr607],[2582789973,-17248860402,6015920064,5606952800,9840650142,1162070088,9287716692,2400,361218720,1801257460,3193445048,6396027312,669790992,17804867124,365368704,1935318552,9981495222,24]⟩,⟨[fr573,fr554,fr148,fr2,fr86,fr92,fr520,fr3,fr6,fr8,fr32,fr12,fr13,fr568,fr620,fr45,fr14,fr607],[963708059,8218422120,-8410429200,8940021412,18493647632,8410429200,1743105132,44067130272,3600,541828080,4874026256,9594040968,1004686488,548053056,23156406268,2902977828,6650353976,36]⟩,⟨[fr576,fr554,fr148,fr176,fr103,fr86,fr92,fr39,fr3,fr6,fr7,fr12,fr621,fr521,fr184,fr14,fr177,fr607],[-33964893837,174907883232,173469900568,61787439866,836826093,74144235674,23615411978,493160124,75273165477,10800,5229315396,28782122904,1644159168,1625484240,2177233371,46771126164,22434919916,108]⟩,⟨[fr576,fr554,fr148,fr633,fr634,fr6,fr7,fr12,fr621,fr521,fr45,fr265,fr635,fr14,fr47,fr60,fr636,fr607],[-542626403,3805155888,1207042374,55815916,5357155504,200,96839174,533002276,30447392,30101560,862145646,1207042374,2425821838,866131966,700869100,2274299986,1391327246,2]⟩,⟨[fr576,fr554,fr637,fr6,fr7,fr93,fr12,fr621,fr521,fr45,fr263,fr635,fr14,fr47,fr60,fr89,fr638,fr607],[213131744,4868748990,11626600417,700,338937109,2011737290,1865507966,106565872,105355460,3017509761,201173729,2011929638,3031461881,2453041850,12184698260,1970849823,206991752,7]⟩,⟨[fr576,fr554,fr148,fr262,fr3,fr6,fr7,fr32,fr12,fr621,fr521,fr639,fr45,fr263,fr14,fr47,fr60,fr607],[-947748343,7618453084,2418155402,1859996242,2483901024,400,193678348,2355738444,1066004552,60894784,60203120,4192260506,1724291292,55815916,1732263932,1401738200,6962684720,4]⟩,⟨[fr576,fr554,fr148,fr640,fr634,fr6,fr7,fr12,fr621,fr521,fr45,fr265,fr263,fr635,fr14,fr47,fr60,fr607],[-13969241524,121681012262,35801225611,618045730,135117517435,7200,3486210264,19188081936,1096106112,1083656160,31037243256,28844589381,695663623,58111714002,31180750776,25231287600,96483735579,72]⟩,⟨[fr576,fr554,fr148,fr640,fr262,fr3,fr6,fr7,fr32,fr12,fr621,fr521,fr639,fr45,fr14,fr47,fr60,fr607],[-389589183,4827657284,1022757502,111631832,1022757502,4828169496,400,193678348,3472056764,1066004552,60894784,60203120,4471340086,1724291292,1732263932,1401738200,6962684720,4]⟩,⟨[fr576,fr554,fr102,fr65,fr148,fr21,fr86,fr4,fr6,fr7,fr12,fr621,fr521,fr263,fr14,fr68,fr177,fr607],[-2843245029,14470838240,1387728220,-20521488928,3062205700,2250123620,70422540,967659276,1200,581035044,3198013656,182684352,180609360,167447748,5196791796,10345747752,9772249232,12]⟩,⟨[fr576,fr554,fr148,fr637,fr3,fr6,fr7,fr93,fr12,fr621,fr521,fr45,fr268,fr200,fr47,fr60,fr89,fr607],[692402181,449878016,-1166132132,6560602096,6448801596,400,193678348,607972972,1066004552,60894784,60203120,1724291292,55815916,1732263932,1401738200,8079003040,2209162460,4]⟩,⟨[fr576,fr554,fr148,fr176,fr86,fr6,fr7,fr9,fr32,fr12,fr621,fr521,fr45,fr276,fr277,fr14,fr47,fr607],[-1505907503,7800461600,11075689188,4283264764,10365893268,400,193678348,3403208548,738383220,1066004552,60894784,60203120,1724291292,2332264264,111631832,1732263932,1401738200,4]⟩]
private theorem frk17007:FQ.allOk 17 frc17007=true:=by decide +kernel
@[reducible] private noncomputable def frc17008:List FQ.C:=[⟨[fr554,fr148,fr176,fr103,fr21,fr86,fr92,fr520,fr4,fr6,fr9,fr12,fr521,fr643,fr577,fr14,fr177,fr607],[9112510304,7376499372,3496728820,334895496,5264183084,3902046856,3448582584,581035044,967659276,1200,2841924732,3198013656,180609360,182684352,1838558541,5196791796,2778791592,12]⟩,⟨[fr554,fr148,fr176,fr103,fr21,fr86,fr92,fr520,fr4,fr6,fr9,fr12,fr608,fr521,fr582,fr14,fr177,fr607],[9112510304,7376499372,3496728820,334895496,5264183084,3902046856,3448582584,581035044,967659276,1200,2841924732,3198013656,182684352,180609360,1838558541,5196791796,2778791592,12]⟩,⟨[fr583,fr148,fr280,fr2,fr92,fr520,fr3,fr4,fr6,fr93,fr9,fr32,fr13,fr521,fr537,fr14,fr177,fr607],[-1945574452,-2259890522,-1599006828,1168767549,1724291292,290517522,3082858765,483829638,600,535599230,3242775932,35211270,167447748,90304680,91342176,1429628349,1821860381,6]⟩,⟨[fr587,fr148,fr2,fr92,fr520,fr3,fr4,fr6,fr93,fr9,fr32,fr13,fr521,fr537,fr285,fr14,fr177,fr607],[-1412572176,-2259890522,1168767549,1724291292,290517522,3082858765,483829638,600,535599230,3242775932,35211270,167447748,90304680,91342176,533002276,1429628349,1821860381,6]⟩,⟨[fr148,fr176,fr2,fr92,fr520,fr3,fr4,fr6,fr93,fr32,fr13,fr521,fr537,fr644,fr594,fr14,fr177,fr607],[-2898393078,810693983,2337535098,3448582584,581035044,5355023547,967659276,1200,1881892443,881116523,334895496,180609360,182684352,693135248,3198013656,2859256698,2022332796,12]⟩,⟨[fr2,fr86,fr334,fr660,fr6,fr93,fr9,fr13,fr661,fr662,fr45,fr663,fr87,fr664,fr14,fr47,fr89,fr665],[86657419,317900623,118749810,18414465,64197625,118749810,108229099,10863650,371716051,8865367,147715493,4190061,144588785,70989115,626693373,120339825,396598479,1]⟩,⟨[fr2,fr21,fr334,fr660,fr6,fr93,fr9,fr13,fr661,fr662,fr45,fr658,fr663,fr664,fr14,fr47,fr89,fr665],[462300704,924589408,822012324,73657860,256790500,822012324,548587424,43454600,1024180092,35461468,590861972,144588785,16760244,283956460,2391102464,481359300,314791424,4]⟩,⟨[fr2,fr21,fr334,fr92,fr660,fr6,fr93,fr9,fr13,fr661,fr153,fr662,fr663,fr87,fr664,fr14,fr89,fr665],[259972257,953701869,356249430,295430986,55243395,192592875,60818444,620118283,32590950,1115148153,82127004,26596101,12570183,433766355,212967345,1880080119,236093568,3]⟩,⟨[fr2,fr21,fr92,fr660,fr6,fr9,fr13,fr661,fr662,fr658,fr184,fr337,fr663,fr664,fr14,fr100,fr89,fr665],[183952489,381899097,34219585,18414465,64197625,595627438,4019733,530049131,8865367,121773480,6843917,342505135,4190061,70989115,529398303,124333061,44478271,1]⟩,⟨[fr2,fr21,fr334,fr92,fr660,fr6,fr93,fr9,fr13,fr661,fr153,fr662,fr658,fr663,fr664,fr14,fr89,fr665],[1386902112,2773768224,2466036972,1181723944,220973580,770371500,1284313028,2827486216,130363800,3072540276,328508016,106384404,433766355,50280732,851869380,7173307392,944374272,12]⟩,⟨[fr111,fr2,fr21,fr668,fr6,fr7,fr9,fr12,fr13,fr661,fr669,fr45,fr112,fr14,fr671,fr100,fr89,fr665],[-27107332,94148298,873300866,17730734,128395250,36828930,137291658,141978230,21727300,918120032,8380122,54751336,342505135,1332553286,342505135,481359300,157395712,2]⟩,⟨[fr111,fr2,fr21,fr6,fr8,fr9,fr12,fr13,fr661,fr672,fr673,fr45,fr112,fr14,fr675,fr100,fr89,fr665],[-27107332,94148298,873300866,128395250,17730734,137291658,141978230,21727300,918120032,8380122,36828930,54751336,342505135,1332553286,342505135,481359300,157395712,2]⟩,⟨[fr111,fr2,fr21,fr6,fr9,fr12,fr13,fr661,fr676,fr673,fr45,fr677,fr112,fr14,fr679,fr100,fr89,fr665],[-27107332,94148298,873300866,128395250,137291658,141978230,21727300,918120032,17730734,36828930,54751336,8380122,342505135,1332553286,342505135,481359300,157395712,2]⟩,⟨[fr680,fr111,fr86,fr92,fr6,fr12,fr13,fr153,fr125,fr681,fr682,fr683,fr184,fr14,fr60,fr82,fr70,fr665],[13105114732,3518085134,10262582449,393474280,3723462250,4117368670,551396844,1273009320,1127516251,514191286,243023538,1068038970,78694856,41374345936,21609412871,12912593286,14433583817,58]⟩,⟨[fr111,fr688,fr2,fr21,fr6,fr9,fr13,fr685,fr45,fr112,fr664,fr689,fr690,fr14,fr691,fr100,fr89,fr665],[-27107332,8380122,94148298,873300866,128395250,137291658,21727300,75918818,54751336,342505135,141978230,36828930,17730734,1332553286,246044861,481359300,157395712,2]⟩,⟨[fr111,fr280,fr688,fr2,fr21,fr86,fr123,fr6,fr13,fr685,fr124,fr45,fr347,fr348,fr690,fr14,fr70,fr665],[-13553666,-70989115,4190061,47074149,87607497,247217451,240679650,64197625,10863650,37959409,16589828,27375668,18414465,29815672,8865367,666276643,85235657,1]⟩,⟨[fr694,fr111,fr688,fr2,fr86,fr6,fr10,fr13,fr285,fr45,fr347,fr348,fr690,fr14,fr47,fr60,fr70,fr665],[-42889112,-40660998,12570183,141222447,282435894,192592875,508985943,32590950,70989115,443146479,55243395,89447016,26596101,1998829929,361019475,821577918,518529462,3]⟩,⟨[fr694,fr65,fr111,fr688,fr2,fr21,fr4,fr6,fr13,fr67,fr285,fr347,fr348,fr690,fr14,fr68,fr89,fr665],[-42889112,821577918,-40660998,12570183,141222447,282435894,82127004,192592875,32590950,1027515405,70989115,55243395,89447016,26596101,1998829929,886292958,236093568,3]⟩,⟨[fr111,fr688,fr2,fr21,fr86,fr123,fr6,fr13,fr124,fr45,fr696,fr347,fr348,fr664,fr690,fr14,fr70,fr665],[-13553666,4190061,47074149,87607497,247217451,240679650,64197625,10863650,16589828,27375668,37959409,18414465,29815672,33029706,8865367,666276643,85235657,1]⟩,⟨[fr700,fr148,fr2,fr21,fr86,fr92,fr145,fr149,fr6,fr7,fr9,fr12,fr13,fr661,fr662,fr701,fr45,fr665],[188361792,-363002776,147798340,657067762,204078370,80226550,787498475,282776226,64197625,18414465,2107369746,70989115,10863650,500055298,8865367,4190061,27375668,1]⟩,⟨[fr702,fr148,fr21,fr86,fr92,fr149,fr660,fr4,fr6,fr9,fr12,fr13,fr661,fr703,fr662,fr45,fr14,fr665],[61724194,-411006162,388540064,73754640,179855810,231150352,36828930,29104065,128395250,454149522,141978230,21727300,370111816,8380122,17730734,25647271,964400880,2]⟩,⟨[fr704,fr148,fr21,fr86,fr92,fr149,fr668,fr4,fr6,fr7,fr9,fr12,fr13,fr661,fr672,fr45,fr14,fr665],[61724194,-411006162,388540064,73754640,179855810,231150352,17730734,29104065,128395250,36828930,454149522,141978230,21727300,370111816,8380122,25647271,964400880,2]⟩,⟨[fr705,fr148,fr21,fr86,fr92,fr149,fr660,fr4,fr6,fr8,fr93,fr9,fr12,fr13,fr661,fr706,fr707,fr665],[454236621,-2786411223,1306110756,833932620,295430986,1070026188,55243395,82127004,192592875,26596101,1420954049,5046675514,212967345,32590950,4894971684,12570183,3616503300,3]⟩,⟨[fr705,fr148,fr2,fr21,fr660,fr4,fr6,fr8,fr9,fr12,fr13,fr661,fr166,fr706,fr14,fr68,fr89,fr665],[30862097,-205503081,115575176,231147352,18414465,27375668,64197625,8865367,137146856,70989115,10863650,185055908,205503081,4190061,597775616,295430986,78697856,1]⟩]
private theorem frk17008:FQ.allOk 17 frc17008=true:=by decide +kernel
@[reducible] private noncomputable def frc17009:List FQ.C:=[⟨[fr705,fr148,fr103,fr2,fr660,fr3,fr22,fr4,fr6,fr8,fr9,fr12,fr661,fr706,fr167,fr68,fr89,fr665],[710824387,-2141940010,21727300,1616259938,36828930,231716090,189558354,54751336,128395250,17730734,3188770042,141978230,3831979512,8380122,2163667310,590861972,4463003032,2]⟩,⟨[fr705,fr148,fr2,fr21,fr660,fr6,fr8,fr9,fr12,fr13,fr661,fr153,fr154,fr706,fr14,fr100,fr89,fr665],[30862097,-205503081,115575176,231147352,18414465,64197625,8865367,137146856,70989115,10863650,185055908,27375668,205503081,4190061,597775616,295430986,78697856,1]⟩,⟨[fr705,fr102,fr65,fr148,fr2,fr21,fr660,fr4,fr6,fr8,fr12,fr13,fr661,fr706,fr14,fr68,fr89,fr665],[30862097,-205503081,-137146856,-205503081,115575176,231147352,18414465,27375668,64197625,8865367,70989115,10863650,185055908,4190061,597775616,295430986,78697856,1]⟩,⟨[fr712,fr680,fr148,fr176,fr103,fr21,fr86,fr92,fr6,fr7,fr9,fr12,fr713,fr662,fr184,fr14,fr177,fr665],[-310212381,1593091860,1597409371,569894411,12059199,852339975,448518797,226991816,192592875,55243395,670440660,212967345,12570183,26596101,20531751,2140052376,202873418,3]⟩,⟨[fr712,fr680,fr148,fr21,fr262,fr6,fr7,fr9,fr12,fr713,fr662,fr45,fr263,fr14,fr47,fr89,fr714,fr665],[-7590099100,40275947960,19008222710,30747515598,11687378520,641976250,184144650,25184503598,709891150,41900610,88653670,1477154930,732084419,7133507920,1203398250,12474357080,1355532338,10]⟩,⟨[fr712,fr680,fr176,fr715,fr21,fr6,fr7,fr93,fr9,fr12,fr713,fr662,fr45,fr14,fr47,fr89,fr177,fr665],[-161552946,738867368,154208539,65181900,1309942299,385185750,110486790,462625617,1361473827,425934690,25140366,53192202,886292958,4280104752,722038950,317978597,847334682,6]⟩,⟨[fr712,fr680,fr148,fr176,fr86,fr6,fr7,fr12,fr372,fr713,fr662,fr45,fr268,fr14,fr47,fr89,fr177,fr665],[-243731223,1238525684,1166921883,443292211,1236922359,192592875,55243395,212967345,180005091,12570183,26596101,443146479,16295475,2140052376,361019475,2221557989,234473958,3]⟩,⟨[fr712,fr680,fr148,fr176,fr21,fr86,fr6,fr7,fr9,fr12,fr713,fr662,fr45,fr276,fr277,fr14,fr47,fr665],[-135561991,702539228,979835933,370770723,427032466,913413353,64197625,18414465,784144619,70989115,4190061,8865367,147715493,186794486,10863650,713350792,120339825,1]⟩,⟨[fr680,fr148,fr176,fr103,fr21,fr86,fr92,fr660,fr4,fr6,fr9,fr12,fr662,fr716,fr717,fr14,fr177,fr665],[717070484,584509655,282449897,32590950,2008961948,78947279,295430986,55243395,82127004,192592875,1635432957,212967345,26596101,12570183,145958373,2140052376,230249086,3]⟩,⟨[fr680,fr148,fr176,fr103,fr21,fr86,fr92,fr660,fr4,fr6,fr9,fr12,fr667,fr662,fr718,fr14,fr177,fr665],[717070484,584509655,282449897,32590950,2008961948,78947279,295430986,55243395,82127004,192592875,1635432957,212967345,12570183,26596101,145958373,2140052376,230249086,3]⟩,⟨[fr719,fr148,fr280,fr176,fr21,fr86,fr92,fr149,fr660,fr4,fr6,fr93,fr9,fr13,fr662,fr720,fr14,fr665],[-274341517,-60991497,-212967345,154310485,706258484,79769863,295430986,161552946,55243395,82127004,192592875,66939020,58767517,32590950,26596101,12570183,1816946484,3]⟩,⟨[fr694,fr148,fr176,fr21,fr86,fr92,fr149,fr660,fr4,fr6,fr93,fr9,fr13,fr662,fr720,fr285,fr14,fr665],[-203352402,-60991497,154310485,706258484,79769863,295430986,161552946,55243395,82127004,192592875,66939020,58767517,32590950,26596101,12570183,70989115,1816946484,3]⟩,⟨[fr148,fr176,fr21,fr92,fr149,fr660,fr6,fr9,fr13,fr662,fr720,fr45,fr721,fr696,fr14,fr89,fr177,fr665],[-304372209,32620129,664337991,240679650,161552946,55243395,192592875,855848673,32590950,26596101,12570183,82127004,61374172,212967345,1816946484,41920493,243380712,3]⟩,⟨[fr786,fr787,fr788,fr29,fr380,fr3,fr22,fr5,fr300,fr9,fr12,fr13,fr726,fr381,fr789,fr784,fr89,fr785],[659900840,12758395924,7524756248,5997345200,1100656600,8928292736,596474188,3959407020,6761050724,2214294292,564294080,840097160,16870408228,741178600,1308409919,7878171160,27807488420,20]⟩,⟨[fr787,fr788,fr29,fr380,fr3,fr22,fr5,fr300,fr9,fr12,fr13,fr726,fr381,fr384,fr792,fr784,fr89,fr785],[12758395924,7524756248,5997345200,1100656600,8928292736,596474188,3959407020,6761050724,2214294292,564294080,840097160,16870408228,741178600,659900840,1308409919,7878171160,27807488420,20]⟩,⟨[fr795,fr394,fr21,fr92,fr39,fr380,fr3,fr5,fr13,fr381,fr384,fr796,fr784,fr14,fr794,fr797,fr89,fr785],[112858816,1417695132,3403725692,112858816,3259830672,220131320,4819958280,791881404,168019432,148235720,131980168,716511273,1575634232,1385656412,1729276724,3317480356,4030943736,4]⟩,⟨[fr800,fr790,fr86,fr39,fr387,fr3,fr5,fr6,fr139,fr12,fr726,fr388,fr749,fr801,fr14,fr420,fr89,fr785],[-981587282,981587282,1344721258,4893552384,222353580,374632558,1187822106,330196980,2363451348,169288224,7801029490,197970252,252029148,3189598981,1096897336,3189598981,9686967784,6]⟩,⟨[fr800,fr790,fr86,fr39,fr3,fr5,fr7,fr139,fr12,fr726,fr377,fr802,fr749,fr801,fr14,fr424,fr89,fr785],[-981587282,981587282,1344721258,4893552384,374632558,1187822106,222353580,2363451348,169288224,7801029490,197970252,330196980,252029148,3189598981,1096897336,3189598981,9686967784,6]⟩,⟨[fr800,fr790,fr86,fr39,fr3,fr5,fr139,fr12,fr726,fr803,fr802,fr749,fr804,fr801,fr14,fr428,fr89,fr785],[-981587282,981587282,1344721258,4893552384,374632558,1187822106,2363451348,169288224,7801029490,222353580,330196980,252029148,197970252,3189598981,1096897336,3189598981,9686967784,6]⟩,⟨[fr805,fr800,fr21,fr5,fr139,fr12,fr320,fr154,fr806,fr125,fr807,fr808,fr812,fr14,fr60,fr82,fr89,fr785],[1652455478,420048580,155343468,395940702,787817116,35426979,3410863712,105012145,65990084,1379154980,74117860,110065660,21002429,692828206,3232864122,2241733022,2675736697,2]⟩,⟨[fr800,fr818,fr790,fr86,fr39,fr3,fr5,fr12,fr814,fr749,fr801,fr784,fr819,fr820,fr14,fr821,fr89,fr785],[-981587282,197970252,981587282,1344721258,4893552384,374632558,1187822106,169288224,1200049170,252029148,3189598981,2363451348,330196980,222353580,1096897336,2241107917,9686967784,6]⟩,⟨[fr800,fr824,fr818,fr790,fr39,fr123,fr3,fr5,fr12,fr814,fr124,fr749,fr825,fr826,fr820,fr14,fr89,fr785],[-490793641,-1181725674,98985126,490793641,544497081,1902279111,802275520,593911053,84644112,600024585,1287319870,126014574,165098490,309147042,111176790,548448668,2268844152,3]⟩,⟨[fr827,fr800,fr818,fr123,fr3,fr5,fr12,fr13,fr828,fr125,fr825,fr826,fr820,fr14,fr809,fr60,fr70,fr785],[-206116027,-1472380923,98985126,2698679340,987399573,593911053,84644112,126014574,393908558,63000,165098490,309147042,111176790,1039242309,1472380923,5082311385,1472443923,3]⟩,⟨[fr827,fr800,fr810,fr818,fr790,fr5,fr9,fr12,fr13,fr828,fr811,fr825,fr826,fr820,fr68,fr89,fr70,fr785],[-206116027,606103695,3253003299,98985126,1039242309,593911053,1218200911,84644112,126014574,393908558,535885765,165098490,309147042,111176790,2698805340,3150193148,1020930115,3]⟩]
private theorem frk17009:FQ.allOk 17 frc17009=true:=by decide +kernel
@[reducible] private noncomputable def frc17010:List FQ.C:=[⟨[fr827,fr65,fr800,fr818,fr790,fr3,fr5,fr12,fr13,fr435,fr828,fr825,fr826,fr820,fr14,fr68,fr89,fr785],[-206116027,3119136821,-490793641,98985126,490793641,2704554631,593911053,84644112,126014574,3189598981,393908558,165098490,309147042,111176790,548448668,2698805340,981524282,3]⟩,⟨[fr800,fr818,fr790,fr39,fr123,fr3,fr5,fr12,fr124,fr749,fr831,fr825,fr826,fr784,fr820,fr14,fr89,fr785],[-490793641,98985126,490793641,544497081,1902279111,802275520,593911053,84644112,1287319870,126014574,600024585,165098490,309147042,581701089,111176790,548448668,2268844152,3]⟩,⟨[fr793,fr836,fr790,fr92,fr837,fr838,fr22,fr5,fr6,fr9,fr139,fr12,fr726,fr381,fr384,fr749,fr89,fr785],[6459628003,-54549569224,1819597496,22836577792,4821531716,31712991432,36146795708,16629509484,4622757720,14662214724,33088318872,2370035136,39696008372,3112950120,2771583528,3528408072,85078459932,84]⟩,⟨[fr839,fr836,fr790,fr92,fr838,fr380,fr3,fr22,fr5,fr9,fr139,fr12,fr726,fr381,fr377,fr749,fr89,fr785],[3925229757,-38275187772,610922252,16311841280,21963346492,3301969800,4821531716,23752769056,11878221060,4962688556,23634513480,1692882240,26976711204,2223535800,1979702520,2520291480,61459118768,60]⟩,⟨[fr840,fr836,fr790,fr92,fr838,fr387,fr3,fr22,fr5,fr6,fr9,fr139,fr12,fr726,fr749,fr429,fr89,fr785],[3925229757,-38275187772,610922252,16311841280,21963346492,2223535800,4821531716,23752769056,11878221060,3301969800,4962688556,23634513480,1692882240,26976711204,2520291480,1979702520,61459118768,60]⟩,⟨[fr844,fr805,fr836,fr467,fr790,fr838,fr380,fr3,fr5,fr7,fr139,fr12,fr13,fr388,fr60,fr68,fr89,fr785],[-72189769,2208013620,-548448668,3338717528,288759076,548448668,220131320,3240440396,791881404,148235720,1575634232,112858816,168019432,131980168,3427584204,3598407120,5013049016,4]⟩,⟨[fr844,fr805,fr836,fr102,fr65,fr795,fr86,fr380,fr3,fr5,fr7,fr139,fr13,fr388,fr849,fr14,fr68,fr785],[-716511273,9939871668,3317480356,3204621540,2443121480,112858816,4333293700,220131320,5749526288,791881404,148235720,1575634232,168019432,131980168,9781932568,1385656412,3598407120,4]⟩,⟨[fr844,fr836,fr790,fr39,fr380,fr3,fr22,fr5,fr7,fr139,fr12,fr776,fr154,fr726,fr388,fr100,fr89,fr785],[1308409919,-12758395924,7524756248,3783050908,1100656600,8928292736,596474188,3959407020,741178600,7878171160,564294080,840097160,12758395924,8992237068,659900840,14208984692,27807488420,20]⟩,⟨[fr850,fr805,fr851,fr852,fr853,fr29,fr5,fr6,fr300,fr139,fr381,fr384,fr854,fr855,fr14,fr60,fr89,fr785],[-167225427645,844740157940,888506853876,329737032916,2780280384,120282894592,92650124268,25755364440,35322636104,184349205144,17343579240,15441679656,10424201088,22038530808,162121800204,672557681468,266056910288,468]⟩,⟨[fr856,fr805,fr836,fr857,fr795,fr21,fr92,fr5,fr6,fr9,fr139,fr381,fr384,fr858,fr14,fr859,fr89,fr785],[-2149533819,10255749868,6359109116,3094300308,338576448,8627535112,3262368256,2375644212,660393960,5933985636,4726902696,444707160,395940504,504058296,4156969236,3593331952,13251616296,12]⟩,⟨[fr856,fr805,fr836,fr21,fr860,fr5,fr6,fr9,fr139,fr381,fr384,fr749,fr861,fr862,fr14,fr863,fr751,fr785],[-48253912225,255340147700,119407796460,235395712704,39802738820,3959407020,1100656600,235318750424,7878171160,741178600,659900840,8996017800,33805113620,4579994402,6928282060,8595694724,8155920640,20]⟩,⟨[fr850,fr805,fr851,fr864,fr29,fr5,fr6,fr11,fr139,fr13,fr381,fr384,fr865,fr866,fr14,fr867,fr89,fr785],[-9510649897,43875693284,-6153896484,1685168272,41775044840,13461983868,3742232440,64152213480,26785781944,2856330344,2520007240,2243662856,34453990356,116715800,23556159004,9742505716,25637479916,68]⟩,⟨[fr850,fr805,fr851,fr852,fr5,fr6,fr300,fr139,fr372,fr381,fr384,fr749,fr868,fr14,fr60,fr89,fr751,fr785],[-3165263163,15672973036,16046817132,6583848524,2375644212,660393960,2011846200,4726902696,2672777184,444707160,395940504,5397610680,169288224,4156969236,26387787204,24890505040,4893552384,12]⟩,⟨[fr850,fr805,fr851,fr852,fr86,fr5,fr6,fr9,fr139,fr381,fr384,fr749,fr869,fr870,fr14,fr89,fr751,fr785],[-1619381801,8233892772,11204522484,4370015788,10565226616,791881404,220131320,3788811436,1575634232,148235720,131980168,1799203560,2469818960,112858816,1385656412,4772536912,1631184128,4]⟩,⟨[fr805,fr851,fr852,fr853,fr86,fr29,fr380,fr5,fr300,fr139,fr13,fr381,fr384,fr871,fr14,fr867,fr89,fr785],[71790249076,57053812812,27930126656,2370035136,66662770284,25188849840,4622757720,16629509484,3917752452,33088318872,3528408072,3112950120,2771583528,15046736733,29098784652,12613274664,153154059856,84]⟩,⟨[fr805,fr851,fr852,fr853,fr86,fr29,fr380,fr5,fr300,fr139,fr13,fr381,fr384,fr872,fr14,fr867,fr89,fr785],[71790249076,57053812812,27930126656,2370035136,66662770284,25188849840,4622757720,16629509484,3917752452,33088318872,3528408072,3112950120,2771583528,15046736733,29098784652,12613274664,153154059856,84]⟩,⟨[fr873,fr851,fr824,fr852,fr29,fr874,fr380,fr3,fr22,fr5,fr12,fr13,fr381,fr875,fr749,fr867,fr89,fr785],[-20773666186,-14931634860,-16544159436,2266950517,11425819950,10306666461,2311378860,13502893314,6063940596,8314754742,1185017568,11296581,1556475060,1385791764,1752907455,4624968399,45822108704,42]⟩,⟨[fr827,fr851,fr852,fr29,fr874,fr380,fr3,fr22,fr5,fr12,fr13,fr381,fr875,fr828,fr749,fr867,fr89,fr785],[-15258946374,-14931634860,2266950517,11425819950,10306666461,2311378860,13502893314,6063940596,8314754742,1185017568,11296581,1556475060,1385791764,5514719812,1752907455,4624968399,45822108704,42]⟩,⟨[fr851,fr852,fr29,fr874,fr380,fr3,fr22,fr5,fr12,fr13,fr381,fr875,fr749,fr876,fr831,fr867,fr89,fr785],[-14931634860,2266950517,11425819950,10306666461,2311378860,13502893314,6063940596,8314754742,1185017568,11296581,1556475060,1385791764,1752907455,4229506750,16544159436,4624968399,45822108704,42]⟩]
private theorem frk17010:FQ.allOk 17 frc17010=true:=by decide +kernel
@[reducible] private noncomputable def frc18000:List FQ.C:=[⟨[fr2,fr92,fr106,fr3,fr4,fr6,fr7,fr93,fr9,fr12,fr13,fr16,fr107,fr108,fr109,fr14,fr110,fr89,fr90],[780194508,820485580,138745584,484014708,163025776,400,75490076,1243267480,909667368,370488536,109845548,2286375552,187159584,885854872,515938265,1456673080,515938265,2058267248,4]⟩,⟨[fr2,fr92,fr3,fr4,fr6,fr8,fr93,fr9,fr12,fr13,fr16,fr114,fr115,fr108,fr109,fr14,fr116,fr89,fr90],[780194508,820485580,484014708,163025776,400,138745584,1243267480,909667368,370488536,109845548,2286375552,187159584,75490076,885854872,515938265,1456673080,515938265,2058267248,4]⟩,⟨[fr2,fr92,fr3,fr4,fr6,fr93,fr9,fr12,fr13,fr16,fr118,fr115,fr108,fr109,fr119,fr14,fr120,fr89,fr90],[780194508,820485580,484014708,163025776,400,1243267480,909667368,370488536,109845548,2286375552,138745584,75490076,885854872,515938265,187159584,1456673080,515938265,2058267248,4]⟩,⟨[fr111,fr128,fr2,fr92,fr106,fr3,fr4,fr6,fr93,fr9,fr13,fr129,fr109,fr88,fr130,fr131,fr14,fr89,fr90],[1771709744,187159584,1666049380,820485580,72616563,1369869580,163025776,400,1243267480,909667368,109845548,2656864088,515938265,370488536,75490076,66129021,570818208,2058267248,4]⟩,⟨[fr111,fr2,fr92,fr106,fr3,fr22,fr4,fr6,fr7,fr93,fr9,fr32,fr12,fr13,fr16,fr340,fr109,fr110,fr336],[23122140792,22453453836,18283572740,1288669140,26626324272,2363364756,2497684500,6000,3242811720,20368513288,6286778504,51143705100,14933559780,1695341700,34504120536,865438560,9663021507,9663021507,60]⟩,⟨[fr111,fr2,fr92,fr3,fr22,fr4,fr6,fr8,fr93,fr9,fr32,fr12,fr13,fr16,fr152,fr115,fr109,fr116,fr336],[23122140792,22453453836,18283572740,26626324272,2363364756,2497684500,6000,1288669140,20368513288,6286778504,51143705100,14933559780,1695341700,34504120536,865438560,3242811720,9663021507,9663021507,60]⟩,⟨[fr111,fr2,fr92,fr3,fr22,fr4,fr6,fr93,fr9,fr32,fr12,fr13,fr16,fr118,fr115,fr109,fr119,fr120,fr336],[23122140792,22453453836,18283572740,26626324272,2363364756,2497684500,6000,20368513288,6286778504,51143705100,14933559780,1695341700,34504120536,1288669140,3242811720,9663021507,865438560,9663021507,60]⟩,⟨[fr342,fr2,fr86,fr92,fr3,fr4,fr6,fr93,fr32,fr13,fr129,fr125,fr108,fr109,fr88,fr130,fr131,fr14,fr336],[43271928,544619172,78897800,735434671,843082352,124884225,300,1036300061,2478287455,84767085,2150144877,268115949,524430330,442933683,746677989,162140586,64433457,459885282,3]⟩,⟨[fr2,fr92,fr417,fr3,fr4,fr6,fr7,fr93,fr9,fr12,fr13,fr376,fr418,fr108,fr109,fr14,fr419,fr89,fr393],[5847563355,6221608780,1099290990,3750838371,1232831220,100370343810,576990180,9343500224,6737741872,2657873910,824332590,17170757328,1392301170,6617828313,3891277251,10790248995,3891277251,40495262340,30]⟩,⟨[fr2,fr92,fr3,fr4,fr6,fr8,fr93,fr9,fr12,fr13,fr376,fr421,fr422,fr108,fr109,fr14,fr423,fr89,fr393],[5847563355,6221608780,3750838371,1232831220,100370343810,1099290990,9343500224,6737741872,2657873910,824332590,17170757328,1392301170,576990180,6617828313,3891277251,10790248995,3891277251,40495262340,30]⟩,⟨[fr2,fr92,fr3,fr4,fr6,fr93,fr9,fr12,fr13,fr376,fr425,fr422,fr108,fr109,fr426,fr14,fr427,fr89,fr393],[5847563355,6221608780,3750838371,1232831220,100370343810,9343500224,6737741872,2657873910,824332590,17170757328,1099290990,576990180,6617828313,3891277251,1392301170,10790248995,3891277251,40495262340,30]⟩,⟨[fr436,fr2,fr92,fr3,fr4,fr6,fr7,fr93,fr9,fr13,fr437,fr108,fr109,fr392,fr438,fr439,fr14,fr89,fr393],[1392301170,5847563355,6221608780,3750838371,1232831220,100370343810,569606259,9343500224,6737741872,824332590,19828631238,6617828313,3891277251,2657873910,7383921,1099290990,10790248995,40495262340,30]⟩,⟨[fr482,fr409,fr148,fr485,fr417,fr3,fr6,fr7,fr13,fr457,fr285,fr318,fr486,fr14,fr487,fr60,fr68,fr89,fr393],[-1169512671,22339870696,8732426400,24930783336,439716396,14119780008,40148137524,230796072,329733036,556920468,354383188,493132488,8732426400,6655124940,8732426400,19738173432,6479665560,16198104936,12]⟩,⟨[fr482,fr409,fr148,fr176,fr2,fr417,fr6,fr7,fr9,fr13,fr457,fr488,fr285,fr318,fr489,fr490,fr68,fr89,fr393],[1825124193,-17412701656,-12501995220,539686752,13310249880,879432792,80296275048,461592144,13764652656,659466072,1113840936,14121055476,708766376,986264976,14121055476,9963901620,12959331120,31856523120,24]⟩,⟨[fr482,fr409,fr148,fr491,fr417,fr3,fr6,fr7,fr13,fr457,fr488,fr285,fr318,fr489,fr14,fr60,fr68,fr89,fr393],[973417623,-1295456320,-1866482634,6232695834,219858198,7059890004,20074068762,115398036,164866518,278460234,1866482634,177191594,246566244,1866482634,3327562470,9869086716,3239832780,8099052468,6]⟩,⟨[fr111,fr2,fr21,fr92,fr542,fr4,fr6,fr7,fr93,fr9,fr12,fr13,fr509,fr543,fr109,fr14,fr544,fr89,fr536],[13953334224,13122823392,5567448864,6291627640,537671880,1699056240,3280032840,592477920,9707225516,38628275212,2789334060,943750140,18034114872,1663504020,3999713289,28962189948,3999713289,10364628420,60]⟩,⟨[fr111,fr2,fr21,fr92,fr4,fr6,fr8,fr93,fr9,fr12,fr13,fr509,fr546,fr547,fr109,fr14,fr548,fr89,fr536],[13953334224,13122823392,5567448864,6291627640,1699056240,3280032840,537671880,9707225516,38628275212,2789334060,943750140,18034114872,1663504020,592477920,3999713289,28962189948,3999713289,10364628420,60]⟩,⟨[fr111,fr2,fr21,fr92,fr4,fr6,fr93,fr9,fr12,fr13,fr509,fr550,fr547,fr109,fr551,fr14,fr552,fr89,fr536],[13953334224,13122823392,5567448864,6291627640,1699056240,3280032840,9707225516,38628275212,2789334060,943750140,18034114872,537671880,592477920,3999713289,1663504020,28962189948,3999713289,10364628420,60]⟩,⟨[fr111,fr557,fr2,fr86,fr92,fr542,fr4,fr6,fr93,fr9,fr13,fr558,fr109,fr535,fr559,fr560,fr14,fr89,fr536],[13953334224,1663504020,13122823392,5567448864,6291627640,457444551,1699056240,3280032840,9707225516,38628275212,943750140,20823448932,3999713289,2789334060,592477920,80227329,28962189948,15932077284,60]⟩,⟨[fr111,fr2,fr92,fr542,fr3,fr4,fr6,fr7,fr93,fr9,fr32,fr12,fr13,fr509,fr609,fr109,fr14,fr544,fr607],[7287441524,7539612592,5747637640,301015600,9061622296,1612765460,2000,968391740,6643625116,1092664408,117370900,5330022760,558159160,10871814112,304473920,3097815689,1121707068,3097815689,20]⟩,⟨[fr111,fr2,fr92,fr3,fr4,fr6,fr8,fr93,fr9,fr32,fr12,fr13,fr509,fr570,fr547,fr109,fr14,fr548,fr607],[7287441524,7539612592,5747637640,9061622296,1612765460,2000,301015600,6643625116,1092664408,117370900,5330022760,558159160,10871814112,304473920,968391740,3097815689,1121707068,3097815689,20]⟩,⟨[fr111,fr2,fr92,fr3,fr4,fr6,fr93,fr9,fr32,fr12,fr13,fr509,fr550,fr547,fr109,fr551,fr14,fr552,fr607],[7287441524,7539612592,5747637640,9061622296,1612765460,2000,6643625116,1092664408,117370900,5330022760,558159160,10871814112,301015600,968391740,3097815689,304473920,1121707068,3097815689,20]⟩,⟨[fr111,fr611,fr2,fr92,fr3,fr4,fr6,fr93,fr10,fr11,fr32,fr13,fr558,fr109,fr535,fr559,fr560,fr14,fr607],[970700729,45671088,1069734139,943076984,1481658844,241914819,300,731989180,306038749,242794014,17605635,83723874,2063029032,418766541,799503414,145258761,45152340,229463810,3]⟩,⟨[fr111,fr2,fr21,fr92,fr668,fr4,fr6,fr7,fr93,fr9,fr12,fr13,fr661,fr669,fr109,fr14,fr670,fr89,fr665],[1481380656,1386902112,2773768224,1181723944,106384404,328508016,770371500,220973580,1284313028,2827486216,851869380,130363800,2220670896,50280732,616509243,7173307392,616509243,944374272,12]⟩]
private theorem frk18000:FQ.allOk 18 frc18000=true:=by decide +kernel
@[reducible] private noncomputable def frc18001:List FQ.C:=[⟨[fr111,fr2,fr21,fr92,fr4,fr6,fr8,fr93,fr9,fr12,fr13,fr661,fr672,fr673,fr109,fr14,fr674,fr89,fr665],[1481380656,1386902112,2773768224,1181723944,328508016,770371500,106384404,1284313028,2827486216,851869380,130363800,2220670896,50280732,220973580,616509243,7173307392,616509243,944374272,12]⟩,⟨[fr111,fr2,fr21,fr92,fr4,fr6,fr93,fr9,fr12,fr13,fr661,fr676,fr673,fr109,fr677,fr14,fr678,fr89,fr665],[1481380656,1386902112,2773768224,1181723944,328508016,770371500,1284313028,2827486216,851869380,130363800,2220670896,106384404,220973580,616509243,50280732,7173307392,616509243,944374272,12]⟩,⟨[fr111,fr684,fr2,fr86,fr92,fr4,fr6,fr93,fr9,fr13,fr685,fr109,fr664,fr686,fr687,fr14,fr89,fr70,fr665],[345180098,12570183,334142995,668276990,295430986,82127004,192592875,283330658,631376356,32590950,692639871,144690411,212967345,55243395,26596101,1805909381,841457893,62912665,3]⟩,⟨[fr694,fr111,fr684,fr86,fr92,fr6,fr13,fr153,fr285,fr125,fr347,fr695,fr184,fr687,fr14,fr60,fr82,fr70,fr665],[-2487568496,10554255402,729070614,30787747347,1180422840,11170386750,1654190532,3819027960,4117368670,3382548753,3204116910,5187926928,236084568,1542573858,124123037808,64828238613,38737779858,43300751451,174]⟩,⟨[fr798,fr788,fr29,fr387,fr3,fr22,fr5,fr6,fr300,fr9,fr139,fr12,fr13,fr726,fr388,fr799,fr419,fr89,fr785],[5233639676,7524756248,5997345200,741178600,8928292736,596474188,3959407020,1100656600,6761050724,2214294292,7878171160,564294080,840097160,8992237068,659900840,3189598981,3189598981,27807488420,20]⟩,⟨[fr798,fr788,fr29,fr3,fr22,fr5,fr7,fr300,fr9,fr139,fr12,fr13,fr726,fr377,fr802,fr799,fr423,fr89,fr785],[5233639676,7524756248,5997345200,8928292736,596474188,3959407020,741178600,6761050724,2214294292,7878171160,564294080,840097160,8992237068,659900840,1100656600,3189598981,3189598981,27807488420,20]⟩,⟨[fr798,fr788,fr29,fr3,fr22,fr5,fr300,fr9,fr139,fr12,fr13,fr726,fr803,fr802,fr799,fr804,fr427,fr89,fr785],[5233639676,7524756248,5997345200,8928292736,596474188,3959407020,6761050724,2214294292,7878171160,564294080,840097160,8992237068,741178600,1100656600,3189598981,659900840,3189598981,27807488420,20]⟩,⟨[fr798,fr813,fr788,fr29,fr123,fr3,fr5,fr300,fr9,fr12,fr13,fr814,fr815,fr799,fr784,fr816,fr817,fr89,fr785],[1818311085,296955378,3117726927,2670843239,83886303,3984177210,1781733159,3020103145,901361288,253932336,378043722,7491020139,251636124,1422736596,3545177022,495295470,333530370,12429483486,9]⟩,⟨[fr827,fr800,fr818,fr21,fr5,fr12,fr320,fr829,fr828,fr125,fr825,fr826,fr830,fr820,fr14,fr60,fr82,fr89,fr785],[-412232054,1260145740,197970252,466030404,1187822106,106280937,10232591136,315036435,787817116,4137464940,330196980,618294084,63007287,222353580,2078484618,9698592366,6725199066,8027210091,6]⟩]
private theorem frk18001:FQ.allOk 18 frc18001=true:=by decide +kernel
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
theorem cashP256x68p6ef663506e:Rules53 .p 256 ⟨1734708982,1175492085,-1643753933,390097254,958865701,-514571812,-343501516,0,92622134,5000,27461387,40756444,-460282642,100,18872519,34686396,46789896⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 0 z0x0 ezr h.so h.q.hi h.pay.pole.1 h.cz z0x1 z0x2 z0x3 h.q.hv.1 h.q.hr un h.q.hc h.pay.pos h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 1 z0x0 ezr h.so h.q.hi h.pay.pole.1 z0x1 z0x2 h.q.hv.1 h.q.hr un h.q.hc h.pay.pos z0x3 z0x4 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 0 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 0 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d1x1 h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 1 z0x0 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 d0x0 h.bi hz.hw ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 ezr ez uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX z0x1 d0x0 h.bi h.limit d1x1 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 3 z0x0 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 5 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 ezr h.q.hv.2 d1x2 erz h.q.hL d2x0 h.cz h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 9 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX z0x1 d1x3 h.bi d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 10 z0x0 ez erz h.q.hL d2x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 13 z0x0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 18 z0x0 erz h.q.hL d3x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 20 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 21 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 22 z0x0 d2x1 d2x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc vr h.q.hX z0x1 d0x0 d1x3 h.bi d2x5 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 1 z0x0 h.q.hL d3x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 3 z0x0 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 4 z0x0 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 5 z0x0 h.q.hv.2 h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 re hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 z0x0 h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 3 z0x0 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 4 z0x0 h.q.hv.2 h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit d2x0 re hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 7 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 d2x1 d2x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc vr h.q.hX z0x1 d1x3 h.bi d2x5 vw ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.q.hr h.q.hc z0x1 h.q.hX z0x2 az rb h.bi re hz.hw ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 1 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 z0x0 d1x1 az h.bi hz.hw ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 ezr ez h.q.hv.2 erz h.q.hL h.pay.pole.1 h.cz h.q.hc h.q.hX z0x1 z0x0 d0x0 az h.bi re hz.hw ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 2 z0x0 ez uv h.q.hL z0x1 kwz h.q.hi h.cz h.q.hc h.pay.pos z0x2 kz ut h.bi uk ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 3 z0x0 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos z0x1 h.q.hX z0x2 kz ut h.bi uk ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 4 ez z0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut z0x0 h.bi uk ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 12 z0x1 h.so ie uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX d0x0 cm h.bi uk h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 0 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX z0x0 cm h.bi h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 13 her h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX z0x2 z0x1 cm h.bi gr h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 14 z0x0 h.so ie uv h.cz z0x1 h.pay.pos hg h.q.hX z0x2 ut d0x0 cm h.bi um h.q.he.2 ζ
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 1 z0x0 her d0x0 av h.q.hi h.pay.pole.1 h.cz z0x1 h.q.ha h.pay.pos hg h.q.hX z0x2 cm h.bi d1x0 ef ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 2 z0x0 d1x1 d1x0 d0x0 h.so h.q.hi h.pay.pole.1 h.cz z0x1 h.pay.pos hg h.q.hX z0x2 cm h.bi d1x5 h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 3 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hX z0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 0 h.so av hX h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 hs d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 4 hk h.so h.q.hv.2 uv hX h.cz hL h.q.hc h.pay.pos hg wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 1 h.so av h.q.hi h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 hs d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 5 hk h.so h.q.hv.2 uv h.cz wax2 h.q.hc h.pay.pos hg wax3 wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 2 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 hs d0x0 wax3 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 6 hk h.so h.q.hv.2 uv h.cz h.q.hc h.pay.pos hg wax2 wax1 ut wax3 d0x0 h.bi wax0 um h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 15 g0x0 h.so ue h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos rv ur ut wax1 hs wax0 wax2 h.bi ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 3 hk y h.so av hX h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 d0x0 cm lmu xmu h.bi h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 7 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ut hs d0x0 cm lmu xmu h.bi h.q.he.2 ζ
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
   ·exact False.elim (FQ.f8 frk8000 2 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 3 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (255) with d1x0|d1x0
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 wax0 g0x0 d1x0 h.so hw h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos h.q.hX wax2 d0x0 h.q.he.2 ζ
    ·exact False.elim (FQ.f8 frk8000 4 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 hg d0x2)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 ut h.q.he.2 ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 9 wax0 high.eq la wax2 h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 10 wax0 high.eq h.so wax2 h.q.hi h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos d0x1 hg d0x2 wax3 h.bi um h.q.he.2 ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (179) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 1 wax0 high.eq h.so h.b0 h.q.hv.1 h.q.ha hg d2x0 d1x0)
      ·rcases step53 r (178) with d3x0|d3x0
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 2 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d3x0)
       ·rcases step53 w (333) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 wax0 g0x0 d2x0 d3x0 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi d0x0 h.q.he.2 d4x0 ζ
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 3 wax0 d4x0 h.so h.q.hv.2 h.b0 h.q.hv.1 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 18 wax0 g0x0 d1x0 h.so h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos d3x0 wax2 h.bi d2x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 11 wax0 g0x0 high.eq d1x0 h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi d3x0 d2x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 wax0 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos d3x1 hg wax2 h.bi d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 13 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc hg wax2 d3x2 d0x0 h.q.he.2 ζ
      ·rcases step53 r (180) with d3x0|d3x0
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 4 wax0 high.eq d2x1 hg d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 14 wax0 g0x0 d2x1 d2x0 high.eq d3x0 h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 15 wax0 high.eq h.so h.q.hL h.q.hi h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos d0x1 hg d0x2 wax2 h.bi um h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 16 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.pay.pole.1 h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 h.bi h.q.he.2 high.w2 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 5 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d3x0 h.q.he.2)
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases splitGap53 h.modT (by decide) (215) with d5x0|d5x0
          ·rcases step53 w (341) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 17 high.eq h.q.hL h.q.hi h.cz h.q.ha h.q.hc hg h.q.hX wax1 wax0 d1x1 d5x0 h.bi d2x0 d4x0 h.q.he.2 d6x0 ζ
           ·rcases step53 e (0) with d7x0|d7x0
            ·rcases step53 T (853) with d8x0|d8x0
             ·rcases splitGap53 h.q.hp (by decide) (85) with d9x0|d9x0
              ·exact False.elim (FQ.f7 frk7000 0 high.eq lm d6x0 ie h.q.hv.1 h.q.ha d9x0 d7x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 18 g0x0 high.eq lm h.pay.floor ie h.q.hL h.cz h.q.he.1 h.q.hc h.q.hX wax1 d9x0 wax0 d1x1 h.bi d2x0 d4x0 ζ
             ·rcases splitGap53 h.modT (by decide) (213) with d9x0|d9x0
              ·exact False.elim (FQ.f2 frk2000 0 d8x0 d9x0 d4x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 19 g0x0 high.eq lm h.pay.floor d6x0 ie h.q.hL h.cz h.q.hc h.q.hX wax1 d9x0 wax0 h.bi d2x0 d4x0 d7x0 ζ
            ·rcases step53 b (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 20 g0x0 high.eq lm h.pay.floor d7x0 d6x0 h.q.hL h.cz h.q.hc h.q.hX wax1 wax0 d1x1 d5x0 d8x0 d2x0 d4x0 ζ
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 21 g0x0 high.eq lm d8x0 d7x0 h.q.hL h.cz h.q.hc h.q.hX wax1 d3x0 wax0 d1x1 d5x0 h.bi d2x0 d4x0 ζ
          ·rcases step53 a (0) with d6x0|d6x0
           ·rcases step53 r (170) with d7x0|d7x0
            ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 6 lm ie h.q.hv.1 h.q.ha hg d3x0 d7x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 22 g0x0 high.eq h.pay.floor d7x0 h.q.hL h.q.hi h.cz h.q.hc h.q.hX wax1 d5x0 wax0 h.bi d6x0 d2x0 d4x0 h.q.he.2 ζ
           ·rcases splitGap53 h.modT (by decide) (216) with d7x0|d7x0
            ·rcases step53 e (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 23 g0x0 high.eq lm h.pay.floor d6x0 ie h.q.hL h.cz h.q.hc h.q.hX wax1 d5x0 wax0 h.bi d2x0 d4x0 d8x0 ζ
             ·rcases step53 b (0) with d9x0|d9x0
              ·rcases step53 i (0) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 0 g0x0 high.eq lm h.pay.floor d6x0 h.q.hL h.cz h.q.hc h.q.hX wax1 d5x0 wax0 d10x0 d9x0 d2x0 d4x0 h.q.he.2 ζ
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 1 g0x0 high.eq lm d10x0 d8x0 h.q.hL h.cz h.q.hc h.q.hX wax1 d3x0 wax0 d1x1 d7x0 d9x0 d2x0 d4x0 ζ
              ·rcases step53 p (795) with d10x0|d10x0
               ·rcases step53 a (1) with d11x0|d11x0
                ·exact False.elim (FQ.f11 frk11000 7 high.eq g0x0 d9x0 d8x0 un d3x0 wax0 d1x1 d7x0 h.bi d11x0 d10x0)
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d12x0|d12x0
                 ·exact False.elim (FQ.f2 frk2000 1 d11x0 d12x0 ay)
                 ·rcases step53 k (276) with d13x0|d13x0
                  ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 8 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d13x0)
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 2 eq7 g0x0 high.eq d9x0 d13x0 h.q.hL h.cz h.q.hc h.q.hX wax1 d1x1 d7x0 h.bi d2x0 d4x0 h.q.he.2 d10x0 ζ
               ·rcases step53 k (276) with d11x0|d11x0
                ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 8 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d11x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 3 eq7 g0x0 d9x0 d6x0 d11x0 h.q.hL h.cz h.q.hc h.q.hX wax1 d3x0 d1x1 d7x0 h.bi d2x0 d4x0 h.q.he.2 ζ
            ·rcases step53 k (276) with d8x0|d8x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 8 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d8x0)
             ·rcases step53 p (795) with d9x0|d9x0
              ·rcases step53 b (0) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 4 eq7 g0x0 high.eq h.pay.floor d6x0 d8x0 h.q.hL h.cz h.q.hc h.q.hX wax1 d7x0 d10x0 d2x0 d4x0 h.q.he.2 d9x0 ζ
               ·rcases step53 T (871) with d11x0|d11x0
                ·rcases splitGap53 h.modT (by decide) (217) with d12x0|d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 5 eq7 g0x0 high.eq d10x0 d8x0 h.q.hL h.cz h.q.hc h.q.hX wax1 d1x1 d12x0 h.bi d2x0 d4x0 h.q.he.2 d9x0 ζ
                 ·exact False.elim (FQ.f2 frk2000 2 un d12x0 d11x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 6 eq7 g0x0 h.pay.floor d10x0 d6x0 d8x0 d11x0 ie h.q.hL h.cz h.q.hc h.q.hX wax1 d3x0 h.bi d2x0 d4x0 ζ
              ·rcases step53 b (0) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 7 g0x0 high.eq lm h.pay.floor d6x0 d9x0 h.q.hL h.cz h.q.hc h.q.hX wax1 d7x0 wax0 d10x0 d2x0 d4x0 h.q.he.2 ζ
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 8 eq7 g0x0 d10x0 d6x0 d8x0 d9x0 h.q.hL h.cz h.q.hc h.q.hX wax1 d3x0 d1x1 h.bi d2x0 d4x0 h.q.he.2 ζ
         ·rcases splitGap53 h.q.hp (by decide) (85) with d5x0|d5x0
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 9 lm h.q.hv.2 h.q.hv.1 hg d4x2 d5x0 h.q.he.2)
          ·rcases splitGap53 h.modT (by decide) (213) with d6x0|d6x0
           ·rcases step53 p (817) with d7x0|d7x0
            ·rcases step53 k (277) with d8x0|d8x0
             ·exact False.elim (FQ.f11 frk11000 10 high.eq g0x0 lm ie h.q.hv.1 d4x0 high.w5 wax0 d1x1 d6x0 d8x0 d7x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 eq7 g0x0 high.eq d8x0 h.q.hL h.q.hi h.cz h.q.hc h.q.hX wax1 high.w5 d1x1 d6x0 h.bi d2x0 um d7x0 ζ
            ·rcases step53 k (277) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 g0x0 high.eq ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 d5x0 high.w5 wax0 d1x1 d6x0 h.bi d8x0 um ζ
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 eq7 g0x0 high.eq d8x0 h.q.hL h.q.hi h.cz h.q.hc h.q.hX wax1 d5x0 d1x1 d6x0 h.bi d2x0 um h.q.he.2 ζ
           ·rcases step53 a (3) with d7x0|d7x0
            ·rcases step53 k (277) with d8x0|d8x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 11 high.eq g0x0 lm ie h.q.hv.1 d5x0 wax0 d8x0 d7x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 12 eq7 g0x0 high.eq h.pay.floor d8x0 h.q.hL h.q.hi h.cz h.q.hc d4x2 h.q.hX wax1 d5x0 d1x1 h.bi d2x0 um ζ
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
             ·exact False.elim (FQ.f2 frk2000 3 d7x0 d8x0 ay)
             ·rcases step53 r (172) with d9x0|d9x0
              ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 12 lm d7x0 ie h.q.hv.1 hg d5x0 d9x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 13 g0x0 high.eq h.pay.floor d9x0 h.q.hv.2 ie h.q.hL h.cz h.q.hc h.q.hX wax1 high.w5 wax0 d1x1 h.bi d2x0 um ζ
       ·exact False.elim (FQ.f1 frk1000 0 d0x0 d2x4)
     ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 5 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d1x0 h.q.he.2)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 r (170) with d3x0|d3x0
        ·exact False.elim (FQ.f5 frk5000 0 high.eq d0x1 h.q.ha hg d1x0 d3x0)
        ·rcases step53 p (2078) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 g0x0 high.eq h.q.hv.2 h.q.hL d0x1 h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 d0x3 h.bi d0x0 h.q.he.2 d4x0 ζ
         ·rcases step53 b (0) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 15 g0x0 high.eq lm d3x0 h.q.hL h.q.hi h.cz h.q.hc h.q.hX wax1 ut wax0 d0x2 d0x3 d5x0 d0x0 d2x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 16 g0x0 high.eq d5x0 d3x0 d4x0 h.q.hL d0x1 h.cz h.q.hc h.q.hX wax1 ut wax0 h.bi d0x0 d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 17 g0x0 d2x1 d2x0 high.eq h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.q.hX wax1 wax0 d0x3 h.bi d2x5 h.q.he.2 high.w2 ζ
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 b (0) with d2x0|d2x0
       ·rcases step53 i (0) with d3x0|d3x0
        ·rcases step53 k (277) with d4x0|d4x0
         ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 13 high.eq g0x0 lm d0x1 wax0 d3x0 d1x0 d4x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 18 eq7 g0x0 high.eq d4x0 h.q.hL h.q.hi h.cz h.q.ha h.q.hc h.q.hX wax1 ut d0x3 d2x0 d0x0 d1x0 h.q.he.2 ζ
        ·exact False.elim (FQ.f3 frk3000 1 d3x0 d0x1 d1x0 h.q.he.2)
       ·exact False.elim (FQ.f4 frk4000 0 d2x0 d0x1 h.bi d1x0 h.q.he.2)
      ·exact False.elim (FQ.f6 frk6000 0 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 19 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 20 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 21 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hc h.q.hX wax1 ge8 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 22 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 23 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz d0x1 h.q.hv.1 h.pay.pos h.q.hX y ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 0 g0x0 high.eq g0x1 lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hX y d0x0 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 1 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y g0x1 ut d0x0 h.q.he.2 ζ
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 14 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d3x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 2 g0x0 high.eq h.so d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 h.q.ha h.pay.pos y d3x0 g0x1 h.bi d1x0 d2x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 3 d0x0 g0x0 high.eq h.so d0x2 h.q.hi h.cz d0x1 h.q.hv.1 h.pay.pos d2x1 d2x2 y g0x1 h.bi um h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 4 d0x0 g0x0 d1x1 d1x0 high.eq d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 h.pay.pos y g0x1 h.bi d1x5 h.q.he.2 high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 5 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hX y d0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 6 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos h.q.hX y ut g0x1 cm h.bi h.q.he.2 high.w2 ζ
theorem cashF256x68p3adbdd4aa1:Rules53 .f 256 ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 5 t0 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz l0 x0 y0 un h.q.hc h.pay.pos h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 5 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases splitGap53 h.modT (by decide) (130) with d2x0|d2x0
     ·rcases step53 k (63) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 19 ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 d1x1 d2x0 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 h.pay.floor ezr d3x0 erz ue h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc h.q.hX y0 ur d1x1 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 21 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 d2x0 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 d2x1 d0x0 az h.bi hz.hw ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 23 ezr ez h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 2 ezr erz h.q.hL d2x1 d2x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 3 h.q.hv.2 d1x2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 4 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 5 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 6 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d4x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 8 ezr erz h.q.hL d4x1 d4x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 9 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 10 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 11 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 12 ezr erz h.q.hL d3x1 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 13 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 9 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 10 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 11 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 14 ezr h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 15 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 16 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 13 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 9 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 10 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 11 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 17 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d4x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 16 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 13 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 9 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 10 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 11 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 18 ezr erz ue h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc t0 h.q.hX y0 d1x3 h.bi d2x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 19 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 re ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 20 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 ez erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 22 ezr ez erz h.q.hL d3x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 d1x3 h.bi hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 23 ezr ez erz h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 ezr ez erz h.q.hL d3x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 1 ezr erz h.q.hL d2x1 d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 3 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 ezr erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 8 ezr ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 12 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 ezr ez erz h.q.hL d3x0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 14 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 2 ezr erz h.q.hL d3x1 d3x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 ezr ez erz h.q.hL d3x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 16 ezr erz h.q.hL d2x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 17 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 ezr erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 19 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 d3x0 re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 ezr ez erz h.q.hL d3x0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 19 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d1x0 h.limit ζ
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
    ·exact False.elim (FQ.f6 frk6000 1 ez kwz h.q.hv.1 tf d1x0)
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 6 ez h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 kz ut d2x0 h.bi d0x0 h.q.he.2 ζ
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 7 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d1x0 ut d2x0 h.bi d0x0 d4x0 h.q.he.2 ζ
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 8 d4x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz d3x0 h.q.hc h.pay.pos d4x3 h.q.hX y0 tf h.bi d4x5 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 9 ez h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d1x0 ut d2x0 h.bi d0x0 d3x1 d3x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 1 ez kwz h.q.hv.1 tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 4 d0x0 d4x0 d2x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 10 ez h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 d4x0 d5x0 h.q.hK h.bi d0x1 d2x0 h.q.he.2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 11 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 d5x0 d4x0 h.bi d0x1 d2x0 h.q.he.2 ζ
     ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 1 ez kwz h.q.hv.1 tf d3x0)
      ·rcases step53 T (15) with d4x0|d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 21 h.q.hL h.q.hi h.cz d5x0 h.q.hc d2x0 d2x2 h.q.hX y0 tf d1x1 h.bi d6x0 d0x1 uk h.q.he.2 ζ
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exact False.elim (FQ.f2 frk2000 5 d6x0 d7x0 um)
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 12 ez h.q.hL h.cz d5x0 h.q.hc h.pay.pos d2x0 h.q.hX y0 d7x0 tf h.bi d0x1 uk h.q.he.2 ζ
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 22 h.q.hL kwz h.q.hi h.cz h.q.hc d2x2 h.q.hX y0 d7x0 d1x1 d6x0 h.bi d0x1 um h.q.he.2 d5x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 h.q.hL kwz h.q.hi h.cz h.q.hc d2x2 h.q.hX y0 d3x0 d7x0 d1x1 d6x0 h.bi d0x1 um d5x0 ζ
         ·exact False.elim (FQ.f2 frk2000 6 d2x0 d6x0 d4x0)
       ·rcases splitGap53 h.modT (by decide) (3) with d5x0|d5x0
        ·exact False.elim (FQ.f2 frk2000 7 d4x0 d5x0 um)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 13 ez h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 d5x0 d6x0 h.bi d0x1 uk um h.q.he.2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 14 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 d6x0 d5x0 h.bi d0x1 uk um h.q.he.2 ζ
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 7 h.so ie d2x0 h.q.hL h.q.hi h.cz h.q.ha h.q.he.1 h.pay.pos hg h.q.hX ut z0x1 d1x0 cm h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 0 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos hg h.q.hX ut z0x0 d2x0 z0x1 cm h.bi d0x0 ζ
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 8 h.so ie d2x0 h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.he.1 h.pay.pos hg h.q.hX ut z0x0 z0x1 cm d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 0 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos hg h.q.hX ut z0x0 d2x0 z0x1 cm h.bi d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 9 h.so d3x0 av h.q.hL h.q.hi h.cz h.q.ha h.q.he.1 h.pay.pos d0x0 hg h.q.hX z0x1 d2x0 cm h.bi d0x1 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 1 h.so ie h.q.hL h.cz h.q.he.1 h.pay.pos d0x0 hg h.q.hX z0x0 d3x0 z0x1 cm h.bi d0x1 um ζ
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 10 h.so d3x0 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos d0x0 hg h.q.hX z0x0 z0x1 cm ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 1 h.so ie h.q.hL h.cz h.q.he.1 h.pay.pos d0x0 hg h.q.hX z0x0 d3x0 z0x1 cm h.bi d0x1 um ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 2 her h.so ie h.q.hL z0x0 h.q.hi h.cz h.pay.pos hg z0x1 h.q.hX ut cm h.bi gr um ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 4 hk h.so av hX h.q.hi h.b0 h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax1 d0x0 wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 11 hk h.so ie uv hX h.q.hi h.cz hL h.q.hc h.pay.pos hg wax1 ut d0x0 h.bi wax0 um ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 5 hk h.so av h.q.hi h.b0 h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax3 wax1 d0x0 wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 12 hk h.so ie uv h.q.hi h.cz wax2 h.q.hc h.pay.pos hg wax3 wax1 ut d0x0 h.bi wax0 um ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 6 hk h.so av h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax2 wax1 d0x0 wax3 wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 13 hk h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos hg wax2 wax1 ut wax3 d0x0 h.bi wax0 um ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 g0x0 hk h.so ie h.q.hi h.pay.pole.1 h.cz un h.q.hc h.pay.pos rv ur wax1 wax2 wax0 h.bi ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 7 y h.so ie av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 ur hs d0x0 cm lmu xmu h.bi ζ
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 14 hk y h.so ie uv h.q.hi h.cz h.pay.pos g0x0 ut d0x0 cm lmu xmu h.bi d1x0 um ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 g0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 15 hk d2x1 y h.so ie h.q.hi h.pay.pole.1 h.cz un h.pay.pos g0x0 rv ur d1x0 d1x1 xmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 16 d2x0 hk y h.so ie h.q.hi h.pay.pole.1 h.cz un h.pay.pos d2x1 rv ur d1x0 d1x1 xmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 17 hk y h.so ie ue h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos ut d2x1 d1x0 d0x0 cm xmu h.bi ζ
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
   ·exact False.elim (FQ.f8 frk8000 2 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 3 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 18 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 19 wax0 high.eq h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax1 h.q.hX ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 20 wax0 high.eq h.so av wax2 h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax3 ζ
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 k (165) with d1x0|d1x0
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 15 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 21 wax0 high.eq d1x0 av la h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 d0x0 ζ
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact False.elim (FQ.f2 frk2000 4 d2x0 d3x0 d1x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 4 wax0 g0x0 h.so ie h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 d0x0 d3x0 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 22 wax0 g0x0 high.eq ie h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 d0x0 h.bi d2x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 23 wax0 high.eq h.so ie h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos d2x1 hg wax2 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 0 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc hg wax2 d2x2 d1x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 1 wax0 high.eq h.so uv h.q.hL h.q.hi h.b0 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos d1x1 hg d1x2 wax2 um ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (87) with d3x0|d3x0
       ·rcases step53 r (170) with d4x0|d4x0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 16 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 2 wax0 g0x0 high.eq lm h.pay.floor d4x0 av h.cz wax1 h.q.hc wax2 h.q.hX d1x1 d3x0 d2x0 h.bi high.w2 ζ
       ·rcases step53 w (341) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 3 wax0 high.eq h.pay.floor av h.q.hi h.cz wax1 h.q.hv.1 un h.q.hc hg wax2 h.q.hX d3x0 d2x0 h.bi d4x0 ζ
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 4 wax0 g0x0 high.eq lm d4x0 ie h.cz wax1 h.q.hc wax2 h.q.hX d1x1 d7x0 d2x0 h.bi d5x0 d6x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 5 wax0 g0x0 high.eq lm h.pay.floor d4x0 ie h.cz wax1 h.q.hc wax2 h.q.hX d7x0 d2x0 h.bi d5x0 d6x0 ζ
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 9 lm h.q.hv.2 h.q.hv.1 hg d6x2 d2x0 h.q.he.2)
         ·exact False.elim (FQ.f2 frk2000 8 un d3x0 d5x4)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 p (304) with d4x0|d4x0
        ·rcases step53 T (340) with d5x0|d5x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact False.elim (FQ.f11 frk11000 17 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 d1x1 d6x0 d4x0 d5x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 6 wax0 g0x0 high.eq h.pay.floor d6x0 ie h.cz wax1 h.q.hc wax2 h.q.hX high.w5 d1x1 h.bi d5x0 d3x0 d4x0 ζ
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 7 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX d2x0 high.w5 d1x1 h.bi d6x0 d3x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 8 wax0 g0x0 high.eq h.pay.floor d6x0 h.q.hv.2 ie h.cz wax1 h.q.hc wax2 h.q.hX d2x0 d1x1 h.bi d3x0 d4x0 ζ
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 9 wax0 g0x0 high.eq d4x0 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX d2x0 high.w5 d1x1 h.bi d5x0 d3x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 10 wax0 g0x0 high.eq h.pay.floor d5x0 ie h.q.hi h.cz wax1 h.q.hc wax2 h.q.hX d2x0 d1x1 h.bi d3x0 high.w2 ζ
       ·rcases step53 k (213) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 11 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX d2x0 high.w5 d1x1 h.bi d4x0 um ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 12 wax0 g0x0 high.eq h.pay.floor d4x0 uv h.q.hi h.cz wax1 h.q.he.1 h.q.hc d3x0 d3x2 wax2 h.q.hX d1x1 h.bi ζ
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 18 high.eq lm h.q.hv.2 d0x1 h.q.hv.1 h.q.ha hg d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 13 wax0 g0x0 high.eq d2x0 h.q.hv.2 h.cz wax1 h.q.hc wax2 h.q.hX ut d0x2 d0x3 d1x0 h.bi d0x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 14 wax0 g0x0 high.eq ie d0x1 h.q.hi h.cz wax1 h.q.hc wax2 h.q.hX d1x0 ut d0x2 d0x3 h.bi d0x0 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 15 wax0 g0x0 high.eq lm h.q.hi h.cz wax1 h.q.ha h.q.hc d0x1 wax2 h.q.hX ut d0x3 h.bi d0x0 d1x0 ζ
     ·exact False.elim (FQ.f6 frk6000 0 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 16 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 16 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 17 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX y7 wax0 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 18 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 h.q.hX ge8 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 19 g0x0 high.eq g0x1 lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos h.q.hX y h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 20 g0x0 high.eq lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos h.q.hX y g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 21 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y g0x0 g0x1 h.bi high.w2 ζ
theorem cashP512x68p46387853e5:Rules53 .p 512 ⟨1731242079,1176648334,-1644847786,389837557,960025521,-1349847078,-337864643,0,88595797,5000,27477753,41094374,-465315356,3345678127,19233006,36643033,46410039⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 15 z0x0 ezr h.so erz h.q.hi h.pay.pole.1 h.cz z0x1 z0x2 z0x3 h.q.hv.1 h.q.hc h.pay.pos h.bi re ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 16 z0x0 ezr h.so erz h.q.hi h.pay.pole.1 z0x1 z0x2 h.q.hv.1 h.q.hc h.pay.pos z0x3 z0x4 h.bi re ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 6 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 6 z0x0 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d2x1 d0x0 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 7 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 8 z0x0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 z0x0 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 z0x0 ezr ez erz h.q.hL d2x1 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 11 z0x0 ez d1x2 erz h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 ezr ez erz h.q.hL d2x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 13 z0x0 ezr ez erz h.q.hL d2x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit hz.hw ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 ezr h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d1x3 h.bi d2x0 hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 z0x0 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 15 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 16 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 d1x3 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 17 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 18 z0x0 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 19 z0x0 ezr ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 20 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 22 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 2 z0x0 erz h.q.hL d3x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 22 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 3 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 4 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 22 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 5 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d4x0 d2x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 22 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 6 z0x0 d2x1 d2x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc vr h.q.hX z0x1 d0x0 d1x3 h.bi d2x5 ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 7 z0x0 ezr erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 8 z0x0 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 9 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 10 z0x0 ezr h.q.hL d2x1 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d1x3 h.bi d3x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 11 z0x0 ezr h.q.hv.2 erz h.q.hL d3x1 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 12 z0x0 ezr h.q.hv.2 erz h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 d1x3 h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 17 z0x0 ezr h.q.hv.2 erz h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 13 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 d1x3 h.bi ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 14 z0x0 ezr h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d1x3 h.bi d3x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 11 z0x0 ezr h.q.hv.2 erz h.q.hL d3x1 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 12 z0x0 ezr h.q.hv.2 erz h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 d1x3 h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 17 z0x0 ezr h.q.hv.2 erz h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX z0x1 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 15 z0x0 ezr erz h.q.hL d2x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d1x3 h.bi d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 22 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 9 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 h.limit ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 z0x0 h.pay.floor ezr ez h.q.hv.2 av erz h.q.hL h.q.hc z0x1 h.q.hX z0x2 rb h.bi re hz.hw ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 7 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 17 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 z0x0 d1x1 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 18 ezr ez av erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX z0x1 z0x0 ut d0x0 h.bi hz.hw ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 17 z0x0 ez h.so h.q.hL z0x1 kwz h.q.hi h.cz h.q.hc h.pay.pos z0x2 kz ut h.bi uk ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 18 z0x0 ez h.so h.q.hL kwz h.q.hi h.q.hc h.pay.pos z0x1 h.q.hX z0x2 kz ut h.bi uk ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 19 ez z0x1 h.so h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut z0x0 h.bi uk ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 z0x1 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX h.q.hK d0x0 cm h.bi h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 22 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX z0x0 cm h.bi h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 her h.so uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.pay.pos h.q.hX z0x2 z0x1 cm h.bi gr h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 21 z0x0 h.so h.q.hv.2 uv h.cz z0x1 h.pay.pos hg h.q.hX z0x2 ut d0x0 cm h.bi um h.q.he.2 ζ
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (256) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 22 z0x0 d2x0 her h.so h.pay.pole.1 h.cz z0x1 h.q.hv.1 h.q.hc h.pay.pos h.q.hX z0x2 h.bi d4x0 d3x0 ef ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 23 z0x0 d2x0 d4x0 her h.q.hi h.pay.pole.1 h.cz z0x1 h.q.hc h.pay.pos h.q.hX z0x2 h.bi d1x0 d3x0 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (256) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 19 d0x0 d3x2 hg d4x0 h.q.he.2 hw)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 0 z0x0 d2x0 h.q.hi h.cz z0x1 h.q.hc h.pay.pos d3x1 h.q.hX z0x2 d4x0 h.bi d1x0 um h.q.he.2 ef ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 23 z0x0 d2x0 d2x1 d0x0 h.so av h.q.hi h.pay.pole.1 h.cz z0x1 h.q.ha h.q.hv.1 h.pay.pos h.q.hX z0x2 h.bi h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 0 z0x0 d2x0 d0x0 h.so av h.q.hi h.pay.pole.1 h.cz z0x1 h.q.ha h.q.hv.1 h.pay.pos h.q.hX z0x2 d2x1 h.bi h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 1 z0x0 d0x0 h.so av h.q.hi h.pay.pole.1 h.cz z0x1 h.q.ha h.q.hv.1 h.pay.pos h.q.hX z0x2 d2x0 d2x1 h.bi h.q.he.2 ζ
    ·rcases step53 r (513) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 20 z0x0 d1x1 d0x0 d1x3 hg d2x0)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (256) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 9 d2x0 d4x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 1 z0x0 d3x0 d1x0 h.so h.q.hi h.pay.pole.1 h.cz z0x1 h.q.hc h.pay.pos h.q.hX z0x2 d4x0 h.bi d1x5 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 2 z0x0 d3x0 d1x1 d1x0 d3x1 d0x0 h.so h.q.hi h.pay.pole.1 h.cz z0x1 h.pay.pos h.q.hX z0x2 h.bi d1x5 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 3 z0x0 d3x0 d1x1 d1x0 d0x0 h.so h.q.hi h.pay.pole.1 h.cz z0x1 h.pay.pos h.q.hX z0x2 d3x1 h.bi d1x5 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 4 z0x0 d1x1 d1x0 d0x0 h.so h.q.hi h.pay.pole.1 h.cz z0x1 h.pay.pos h.q.hX z0x2 d3x0 d3x1 h.bi d1x5 h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 5 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hX z0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 8 h.so av hX h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 hs d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 6 hk h.so h.q.hv.2 uv hX h.cz hL h.q.hc h.pay.pos hg wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 9 h.so av h.q.hi h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 hs d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 7 hk h.so h.q.hv.2 uv h.cz wax2 h.q.hc h.pay.pos hg wax3 wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 10 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 hs d0x0 wax3 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 8 hk h.so h.q.hv.2 uv h.cz h.q.hc h.pay.pos hg wax2 wax1 ut wax3 d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 2 g0x0 hk ue h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax1 wax0 wax2 h.bi d0x0 uk re d1x0 ζ
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·exact False.elim (FQ.f5 frk5000 1 d1x0 h.so h.b0 h.q.hv.1 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 3 g0x0 hk d4x0 d1x0 h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax1 wax0 wax2 h.bi d0x0 d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 4 g0x0 hk d3x0 h.so h.pay.pole.1 h.cz h.q.hc h.pay.pos wax1 wax0 wax2 h.bi d0x0 d2x0 h.q.he.2 re ζ
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact False.elim (FQ.f1 frk1000 0 d2x1 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 9 g0x0 hk h.q.hv.2 h.cz h.q.hc h.pay.pos d2x0 d2x2 ur wax1 wax0 wax2 d3x1 h.bi d0x0 uk h.q.he.2 ζ
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 frk2000 10 vr d1x0 h.q.he.2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 5 g0x0 d0x0 h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d1x0 wax1 hs wax0 wax2 h.bi d0x5 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 11 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 cm lmu xmu h.bi h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 10 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ut hs d0x0 cm lmu xmu h.bi h.q.he.2 ζ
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
   ·exact False.elim (FQ.f8 frk8000 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 9 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (511) with d1x0|d1x0
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 21 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (255) with d2x0|d2x0
      ·exact False.elim (FQ.f2 frk2000 11 d1x0 d2x0 h.q.he.2)
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 22 wax0 h.so h.q.hv.2 ie hw h.b0 h.q.hv.1 d2x0)
    ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 23 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 d0x2 hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 11 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 ut h.q.he.2 ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (204) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 12 wax0 high.eq h.so wax2 h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 d1x0 d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 6 wax0 g0x0 h.so uv wax2 h.q.hi h.pay.pole.1 h.cz wax1 un h.q.hc h.pay.pos wax3 d1x0 h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 13 wax0 high.eq h.so wax2 h.q.hi h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos d0x1 d0x2 hg wax3 h.bi um h.q.he.2 ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 1 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d2x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 7 wax0 g0x0 d1x0 h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi d2x0 d0x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 14 wax0 d2x1 d2x0 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 h.bi d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 15 wax0 high.eq h.so h.q.hL h.q.hi h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos d0x1 d0x2 hg wax2 h.bi um h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 16 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 h.bi h.q.he.2 high.w2 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases splitGap53 h.modT (by decide) (430) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 17 g0x0 high.eq lm h.pay.floor av h.q.hL h.cz h.q.ha h.q.hc h.q.hX wax1 wax0 d1x1 d3x0 h.bi d2x0 h.q.he.2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 18 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 d3x0 wax0 h.bi h.q.he.2 high.w2 ζ
       ·exact False.elim (FQ.f1 frk1000 0 d0x0 d2x4)
     ·rcases step53 p (4213) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 19 g0x0 high.eq h.q.hv.2 h.q.hL d0x1 h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 d0x2 d0x3 h.bi d0x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 20 g0x0 high.eq d1x0 av h.q.hL h.pay.pole.1 h.cz h.q.ha un h.q.hc h.q.hX wax1 wax0 d0x2 h.bi h.q.he.2 high.w2 ζ
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 21 g0x0 high.eq lm h.q.hL h.cz h.q.ha h.q.hc d0x1 h.q.hX wax1 ut wax0 d0x3 h.bi d0x0 d1x0 h.q.he.2 ζ
      ·exact False.elim (FQ.f6 frk6000 0 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 22 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 23 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ge8 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 1 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 2 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz d0x1 h.q.hv.1 h.pay.pos h.q.hX y ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 3 g0x0 high.eq g0x1 lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hX y d0x0 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 4 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y g0x1 ut d0x0 h.q.he.2 ζ
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (511) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 2 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d3x0 h.q.he.2)
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 frk2000 4 d4x0 d5x0 d2x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (1024) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 8 d0x0 g0x0 d0x2 h.q.hi h.cz d0x1 h.q.hv.1 h.pay.pos y d3x0 g0x1 d5x0 h.bi d7x0 d2x0 high.w2 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 12 d0x0 g0x0 high.eq d7x0 d0x2 h.q.hi h.cz d0x1 h.pay.pos y g0x1 d5x0 d6x0 h.bi ay d1x0 d2x0 h.q.he.2 ζ
         ·rcases step53 k (1024) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 13 d0x0 g0x0 high.eq lm h.so d0x2 h.cz d0x1 h.q.hv.1 h.pay.pos y d6x0 g0x1 d5x0 ya d7x0 d2x0 h.q.he.2 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 14 d0x0 g0x0 high.eq d7x0 d0x2 h.q.hi h.cz d0x1 h.pay.pos y d6x0 g0x1 d5x0 ya h.bi d1x0 d2x0 h.q.he.2 ζ
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
         ·exact False.elim (FQ.f2 frk2000 4 d5x0 d6x0 d2x0)
         ·rcases step53 r (1024) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 8 d0x0 g0x0 d0x2 h.q.hi h.cz d0x1 h.q.hv.1 h.pay.pos y d3x0 g0x1 d6x0 h.bi d7x0 d2x0 high.w2 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 5 d0x0 g0x0 high.eq d7x0 d0x2 h.q.hi h.cz d0x1 h.pay.pos y g0x1 d6x0 h.bi d4x0 d1x0 d2x0 h.q.he.2 ζ
        ·rcases step53 r (1024) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 9 d0x0 g0x0 d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 h.q.hv.1 h.pay.pos y d3x0 g0x1 h.bi d6x0 d2x0 high.w2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 6 d0x0 g0x0 high.eq d6x0 d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 h.pay.pos y g0x1 h.bi d4x0 d1x0 d2x0 h.q.he.2 ζ
        ·rcases step53 k (1024) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 3 d0x0 high.eq g0x0 h.so h.b0 h.q.hv.1 d5x1 d3x0 d6x0 d4x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 10 d0x0 g0x0 d6x0 d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 h.pay.pos y d3x0 g0x1 h.bi d1x0 d2x0 h.q.he.2 ζ
        ·exact False.elim (FQ.f7 frk7000 1 high.eq lm ie h.q.hv.1 d5x1 d4x0)
        ·exact False.elim (FQ.f7 frk7000 1 high.eq lm ie h.q.hv.1 d5x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 7 d0x0 g0x0 high.eq h.q.hv.2 ie d0x2 h.pay.pole.1 h.cz d0x1 h.pay.pos d4x1 y g0x1 d4x2 h.bi d1x0 d2x0 ζ
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 frk2000 12 d4x1 d5x0 ay)
        ·rcases step53 k (1024) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 4 d0x0 high.eq g0x0 h.so h.b0 h.q.hv.1 d4x1 d7x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 11 d0x0 g0x0 d7x0 h.so d0x2 h.pay.pole.1 h.cz d0x1 h.pay.pos y d3x0 g0x1 h.bi d1x0 d2x0 h.q.he.2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 8 d0x0 g0x0 high.eq d6x0 d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 h.pay.pos d4x1 y g0x1 h.bi d1x0 d2x0 h.q.he.2 ζ
     ·rcases splitGap53 h.q.hp (by decide) (512) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 5 g0x0 lm h.q.hv.2 h.q.hv.1 d2x2 d3x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 d0x0 g0x0 h.so d0x2 h.q.hi h.cz d0x1 h.pay.pos d2x1 y d3x0 g0x1 h.bi d1x0 um h.q.he.2 ζ
    ·rcases splitGap53 h.q.hp (by decide) (512) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 6 d1x0 high.eq g0x0 d1x1 h.q.hv.2 d2x0 h.q.he.2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 9 d0x0 g0x0 d1x1 d1x0 high.eq h.pay.floor ie d0x2 h.q.hi h.pay.pole.1 h.cz d0x1 y d2x0 g0x1 h.bi d1x5 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 10 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hX y d0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 11 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos h.q.hX y ut g0x1 cm h.bi h.q.he.2 high.w2 ζ
theorem cashP64x68paa323b16d4:Rules53 .p 64 ⟨1046053521,344636632,-428701581,204871876,499203123,-704058999,-184621741,0,46488901,531315192,15729169,28317604,-232726524,54667214,9874632,8961198,27725067⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 20 z0x0 ezr ez h.so erz h.cz z0x1 z0x2 z0x3 h.q.hv.1 h.q.hc h.pay.pos d0x0 h.bi re ζ
   ·rcases step53 r (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 21 z0x0 h.so h.q.hi h.cz z0x1 z0x2 z0x3 h.q.hv.1 h.q.hc h.pay.pos ut h.bi d0x0 d1x0 re ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 22 z0x0 ez d1x0 erz h.cz z0x1 z0x2 z0x3 h.q.hv.1 h.q.hc h.pay.pos ut h.bi d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 13 z0x0 ez d0x1 d0x2 erz h.cz z0x1 z0x2 z0x3 h.q.hv.1 h.q.hc h.pay.pos ut h.bi d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 14 z0x0 ez d0x1 d0x2 erz h.q.hi h.cz z0x1 z0x2 z0x3 h.q.hv.1 h.q.hc h.pay.pos ut h.bi d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 14 z0x0 ez d0x1 d0x2 erz h.q.hi h.cz z0x1 z0x2 z0x3 h.q.hv.1 h.q.hc h.pay.pos ut h.bi d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 ez d0x1 d0x2 erz h.cz z0x1 z0x2 z0x3 h.q.hv.1 h.q.hc h.pay.pos ut d0x3 h.bi d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 ez h.so d0x1 d0x2 erz h.cz z0x1 z0x2 z0x3 h.q.hv.1 h.q.hc ut d0x3 h.bi d0x0 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15000 23 z0x0 ezr ez h.so erz h.pay.pole.1 z0x1 z0x2 h.q.hv.1 h.q.hc h.pay.pos z0x3 z0x4 h.bi re ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 d1x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX z0x1 ut az h.bi d0x0 ζ
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x0 h.bi d0x0 h.limit d2x1 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 20 z0x0 h.pay.floor ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 22 z0x0 h.q.hv.2 d2x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 1 z0x0 ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d3x0 re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 3 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 4 z0x0 ez h.q.hv.2 h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 5 z0x0 ez h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 6 z0x0 ez h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 ezr erz h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX z0x1 d2x3 h.bi d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 8 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 9 z0x0 ez erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 10 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 11 z0x0 ezr erz h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX z0x1 d2x3 h.bi d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 12 z0x0 ez erz h.q.hL d5x0 d4x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 13 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 10 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 14 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 z0x0 ezr erz h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX z0x1 d2x3 h.bi d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 17 z0x0 h.q.hv.2 erz h.q.hL d5x0 d4x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 10 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 14 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 19 z0x0 ezr erz h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX z0x1 d2x3 h.bi d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 20 z0x0 h.q.hv.2 erz h.q.hL d5x0 d4x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 21 z0x0 h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 10 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 22 z0x0 ezr h.q.hL d4x0 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 h.bi h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 23 z0x0 ezr ez h.q.hL d4x1 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX z0x1 h.bi h.limit re d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 0 z0x0 ezr ue h.q.hL d4x0 h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.hc h.q.hX z0x1 h.bi re d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 1 z0x0 ezr ez h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX z0x1 h.bi h.limit re d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 2 z0x0 ezr ez h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX z0x1 h.bi h.limit re d3x0 ζ
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 3 z0x0 ezr d2x2 erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d2x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 4 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 5 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 7 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX z0x1 d2x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 12 z0x0 ez erz h.q.hL d4x0 d3x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 13 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 14 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 8 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 9 z0x0 ezr ez erz h.q.hL h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 17 z0x0 h.q.hv.2 erz h.q.hL d4x0 d3x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 18 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 10 z0x0 ez h.q.hv.2 h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 9 z0x0 ezr ez erz h.q.hL h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 d3x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 21 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 6 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d0x0 h.limit ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 11 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 d1x1 h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 12 z0x0 h.pay.floor ezr ez av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 h.q.hX z0x2 rb h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (FQ.f8 frk8000 10 d1x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 13 ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 z0x0 ut d1x0 h.bi d0x0 h.limit d2x1 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 14 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX z0x1 z0x0 ut d1x0 d2x3 h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 15 ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 z0x0 ut d2x3 h.bi d0x0 h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 16 ez h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 z0x0 ut d2x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 17 ezr ez h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 z0x0 ut d1x0 d2x3 h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 18 ez h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 z0x0 ut d2x3 h.bi d0x0 h.limit ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 19 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 z0x0 d1x1 h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 0 z0x0 ez h.q.hL z0x1 kwz h.pay.pole.1 h.cz un h.q.hc h.pay.pos z0x2 kz h.bi uk h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 1 z0x0 ez h.q.hL kwz h.pay.pole.1 un h.q.hc h.pay.pos z0x1 h.q.hX z0x2 kz h.bi uk h.q.he.2 ζ
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact False.elim (FQ.f6 frk6000 2 ez kwz h.q.hv.1 z0x0 d0x0)
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 2 ez z0x1 h.so h.q.hL kwz h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX d2x0 h.bi d1x0 h.q.he.2 ζ
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 4 d3x0 d4x0 d1x0)
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 3 z0x1 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX d0x0 d4x0 d2x0 h.bi d6x0 d1x0 d5x0 ζ
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exact False.elim (FQ.f1 frk1000 0 d3x0 d6x4)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 4 ez d5x0 z0x1 h.so h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX d4x0 z0x0 h.bi d1x0 h.q.he.2 ζ
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 5 z0x1 h.q.hL kwz h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX d0x0 d2x0 h.bi d5x0 d1x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 12 ez d6x0 z0x1 h.so h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX z0x0 d4x0 ay d3x1 d1x0 ζ
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 6 d5x0 ve z0x1 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX d0x0 kz z0x0 h.bi d1x0 ζ
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 5 z0x1 h.q.hL kwz h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX d0x0 d2x0 h.bi d6x0 d1x0 d5x0 ζ
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exact False.elim (FQ.f2 frk2000 13 d6x1 d4x0 ya)
        ·rcases step53 k (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 7 ez d5x0 z0x1 h.so h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX z0x0 h.bi d6x0 d1x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 8 ez d6x0 d5x0 z0x1 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX z0x0 h.bi d1x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 20 h.pay.floor ez z0x1 h.so d3x1 d3x2 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX z0x0 h.bi d1x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 21 ez z0x1 h.so d3x1 d3x2 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX z0x0 d3x3 h.bi d1x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 20 h.pay.floor ez z0x1 h.so d3x1 d3x2 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX z0x0 h.bi d1x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 22 ez z0x1 h.so d3x1 d3x2 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX z0x0 d3x3 h.bi d1x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 23 ez z0x1 h.so d3x1 d3x2 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX z0x0 d3x3 h.bi d1x0 h.q.he.2 ζ
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x1 d2x0)
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d1x1 d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 0 ez z0x1 h.q.hL h.cz h.q.hc h.pay.pos d1x0 d1x2 h.q.hX z0x0 d3x1 h.bi d4x0 d2x1 uk h.q.he.2 ζ
       ·rcases splitGap53 h.modT (by decide) (2) with d5x0|d5x0
        ·exact False.elim (FQ.f2 frk2000 5 d4x0 d5x0 um)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 9 ez z0x1 h.q.hL h.cz h.q.hc h.pay.pos d1x0 h.q.hX d0x0 d5x0 z0x0 h.bi d2x1 uk h.q.he.2 ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 1 z0x1 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX ut d0x0 cm h.bi uk um h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 13 z0x1 d0x0 h.so h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX z0x0 cm h.bi h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 2 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX z0x2 ut z0x1 d0x0 cm h.bi um h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 14 d0x0 h.so h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX z0x2 z0x1 cm h.bi h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 3 z0x0 h.so h.q.hv.2 h.cz z0x1 h.q.hv.1 h.pay.pos hg h.q.hX z0x2 ut d0x0 cm h.bi um h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 15 z0x0 her d0x0 ie av h.pay.pole.1 h.cz z0x1 h.q.hv.1 h.q.he.1 h.pay.pos hg h.q.hX z0x2 cm h.bi ef ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 16 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hX z0x1 z0x0 cm h.bi gr h.q.he.2 hw ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 15 hk h.so h.q.hv.2 av hX h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 17 hk h.so h.q.hv.2 hX h.cz hL h.q.hv.1 h.q.hc h.pay.pos hg wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 16 hk h.so h.q.hv.2 av h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 18 hk h.so h.q.hv.2 h.cz wax2 h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 17 hk h.so h.q.hv.2 av h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 d0x0 wax3 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 19 hk h.so h.q.hv.2 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 ut wax3 d0x0 h.bi wax0 um h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 4 g0x0 h.so ie h.pay.pole.1 h.cz h.q.hv.1 h.q.hr h.q.hc h.pay.pos ur wax1 hs wax0 wax2 h.bi re ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 18 hk y h.so ie av hX h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 d0x0 cm lmu xmu h.bi h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 20 hk y h.so h.q.hv.2 ie ue h.cz h.pay.pos g0x0 ut d0x0 cm lmu xmu h.bi uk re ζ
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
   ·exact False.elim (FQ.f8 frk8000 11 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 12 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 21 wax0 high.eq h.so h.q.hv.2 ie av hw la h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 22 wax0 high.eq h.so h.q.hv.2 ie av la h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 ut h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 23 wax0 high.eq h.so h.q.hv.2 ie av la wax2 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.bi ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact False.elim (FQ.f8 frk8000 13 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 0 wax0 high.eq d1x0 h.so la h.q.hL h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax2 h.bi d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 1 wax0 high.eq h.so h.q.hv.2 h.q.hL h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos d0x1 d0x2 hg wax2 h.bi um h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 2 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 h.bi high.w2 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 wax0 d1x1 h.bi high.w2 ζ
     ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
      ·exact False.elim (FQ.f6 frk6000 3 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d1x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 4 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hc h.q.hX wax1 d1x0 ut wax0 d0x2 d0x3 h.bi d0x0 high.w2 ζ
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 5 g0x0 high.eq lm h.q.hL h.cz h.q.hc d0x1 h.q.hX wax1 ut high.w5 wax0 d0x3 h.bi d0x0 d1x0 h.q.he.2 ζ
      ·exact False.elim (FQ.f6 frk6000 0 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 6 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 6 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 g0x0 high.eq lm h.pay.floor d0x1 h.q.hv.2 ie av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ge8 h.bi high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 8 g0x0 high.eq h.q.hv.2 h.q.hL d0x1 h.cz h.q.ha h.q.hc h.q.hX wax1 ut ge8 d0x2 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 g0x0 high.eq lm h.q.hv.2 h.q.hL h.cz h.q.hc d0x1 h.q.hX wax1 ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 10 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 10 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 11 g0x0 high.eq g0x1 h.so h.q.hv.2 ie av la h.q.hL h.cz h.q.hv.1 h.pay.pos h.q.hX y ut d0x0 h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 12 d0x0 g0x0 high.eq g0x1 h.so h.q.hv.2 ie av la h.cz d0x1 h.q.hv.1 h.pay.pos h.q.hX y ut h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 13 g0x0 high.eq g0x1 lm h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.pay.pos h.q.hX y d0x0 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 14 g0x0 high.eq h.so h.q.hv.2 ie av la h.q.hL h.cz h.q.hv.1 h.pay.pos h.q.hX y g0x1 ut d0x0 h.bi ζ
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact False.elim (FQ.f6 frk6000 4 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d2x0 h.q.he.2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 15 g0x0 high.eq lm h.so ie d0x2 h.pay.pole.1 h.cz d0x1 h.q.ha h.q.he.1 h.pay.pos y d2x0 g0x1 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 d0x0 g0x0 high.eq h.so h.q.hv.2 d0x2 h.cz d0x1 h.q.hv.1 h.pay.pos d1x1 d1x2 y g0x1 h.bi um h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hX y d0x0 g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 18 high.eq lm h.q.hv.2 ie av la h.q.hL h.cz h.q.hv.1 h.pay.pos h.q.hX y ut g0x1 cm h.bi high.w2 ζ
theorem cashF64x68p25939a5650:Rules53 .f 64 ⟨1640108357,1207042374,-1740671180,389589183,983935214,-1373508397,-121789568,0,266501138,1379376942,27907958,80638273,-695535570,100,48419587,15050780,15223696⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 10 t0 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz l0 x0 y0 un h.q.hc h.pay.pos h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 5 d1x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos t0 h.q.hX y0 ut az h.bi d0x0 ζ
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 6 ezr ez h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 d1x0 h.bi h.limit d2x1 h.q.he.2 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 7 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 8 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 9 ezr h.q.hv.2 erz h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 10 h.q.hv.2 d2x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 11 ezr h.q.hv.2 erz h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 12 ezr h.q.hv.2 erz h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 13 erz h.q.hL d5x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d4x0 hz.hw ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 14 ezr erz h.q.hL d5x1 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 15 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 16 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 17 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 18 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 19 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 20 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 21 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 22 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 23 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 d2x3 h.bi d3x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 0 ez d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 re ζ
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d0x0)
        ·exact False.elim (FQ.f3 frk3000 0 d2x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 1 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 2 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 3 h.q.hv.2 erz h.q.hL d6x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 4 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 5 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 6 ez erz h.q.hL d6x0 h.cz h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit d4x0 re hz.hw ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 7 erz h.q.hL d5x1 d5x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 d6x0 d4x0 re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 2 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 8 ez erz h.q.hL d6x1 d6x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 9 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 10 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 11 ez h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 12 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 13 erz h.q.hL d5x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d6x0 d4x0 re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 14 ez erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 8 ez erz h.q.hL d6x1 d6x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 4 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 15 ez h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 11 ez h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d0x0)
         ·exact False.elim (FQ.f3 frk3000 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 16 erz h.q.hL d5x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d6x0 d4x0 re ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 17 ez erz h.q.hL d6x0 h.cz h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit d4x0 re hz.hw ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 8 ez erz h.q.hL d6x1 d6x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 4 h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 15 ez h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 11 ez h.q.hv.2 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 18 d4x1 d4x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz d3x0 h.q.hc vr t0 h.q.hX y0 d2x3 h.bi d4x5 ζ
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 19 ezr h.q.hL d4x0 h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 20 ezr ue h.q.hL d4x1 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 21 ezr h.q.hL d4x0 h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 22 ezr ue h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 23 ezr ue h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit d3x0 ζ
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 8 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 1 ezr ez erz h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 2 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 3 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 4 ezr ez erz h.q.hL d4x0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 5 ezr erz h.q.hL d3x1 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 8 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 6 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 7 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 15 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 11 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 8 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 9 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 8 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 6 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 10 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 15 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 11 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 11 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 12 ezr ez erz h.q.hL d4x0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 6 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 10 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d2x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 15 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16010 11 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 13 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ur d1x1 h.bi ζ
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact False.elim (FQ.f6 frk6000 5 ez kwz h.q.hv.1 tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 11 ez h.so h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 ut d3x0 h.bi d1x0 d0x0 h.q.he.2 ζ
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (16) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 12 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d2x0 ut d3x0 h.bi d1x0 d0x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 19 d6x0 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 ut d3x0 d5x0 h.bi d1x0 ay d0x0 d4x1 h.q.he.2 ζ
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 13 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d2x0 ut d3x0 h.bi d1x0 d0x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 14 ez d6x0 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut tf d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 14 h.so d4x1 d4x2 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 ut tf h.bi d1x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 15 h.so d4x1 d4x2 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf d4x3 h.bi d1x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 14 h.so d4x1 d4x2 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 ut tf h.bi d1x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 16 h.so d4x1 d4x2 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf d4x3 h.bi d1x0 d0x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 17 h.so d4x1 d4x2 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf d4x3 h.bi d1x0 d0x0 h.q.he.2 ζ
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 5 ez kwz h.q.hv.1 tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 4 d1x0 d4x0 d2x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 15 ez h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 d4x0 d5x0 h.q.hK h.bi d0x0 d2x0 h.q.he.2 ζ
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 16 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 d4x0 d5x0 h.bi d0x0 d2x0 d6x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 17 ez d6x0 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 d4x0 tf d2x0 h.q.he.2 ζ
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d3x0)
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exact False.elim (FQ.f6 frk6000 5 ez kwz h.q.hv.1 tf d4x0)
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases step53 T (10) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 18 h.q.hL h.q.hi h.cz d6x0 h.q.hc d2x0 d2x2 h.q.hX y0 tf d3x1 h.bi d7x0 d0x0 uk h.q.he.2 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 18 ez d7x0 h.q.hL h.cz d6x0 h.q.hc h.pay.pos d2x0 h.q.hX y0 tf h.bi d0x0 uk h.q.he.2 ζ
         ·rcases splitGap53 h.modT (by decide) (3) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (-2) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 19 h.q.hL kwz h.q.hi h.cz h.q.hc d2x2 h.q.hX y0 d8x0 d3x1 d7x0 h.bi d0x0 um h.q.he.2 d6x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 20 h.q.hL kwz h.q.hi h.cz h.q.hc d2x2 h.q.hX y0 d4x0 d8x0 d3x1 d7x0 h.bi d0x0 um d6x0 ζ
          ·exact False.elim (FQ.f2 frk2000 6 d2x0 d7x0 d5x0)
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exact False.elim (FQ.f2 frk2000 7 d5x0 d6x0 um)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 19 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d4x0 d6x0 h.bi d0x0 uk um h.q.he.2 ζ
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 20 d0x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz d1x0 h.q.hc h.pay.pos d0x3 h.q.hX y0 tf h.bi d0x5 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 21 d0x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX y0 kz tf h.bi d1x1 d0x5 ζ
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 h.so ie d2x0 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.pay.pos hg h.q.hX z0x1 d1x0 cm h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 21 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz un h.pay.pos hg h.q.hX z0x0 d2x0 z0x1 cm h.bi ζ
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 21 h.so d2x0 av h.q.hL h.q.hi h.cz h.q.ha h.q.he.1 h.pay.pos hg h.q.hX ut z0x0 z0x1 cm h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 21 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz un h.pay.pos hg h.q.hX z0x0 d2x0 z0x1 cm h.bi ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 22 h.so d3x0 av h.q.hL h.q.hi h.cz h.q.ha h.q.he.1 h.pay.pos d0x0 hg h.q.hX z0x1 d2x0 cm h.bi d0x1 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 23 h.so ie av h.q.hL h.cz h.q.hv.1 h.pay.pos d0x0 hg h.q.hX z0x0 d1x1 d3x0 z0x1 cm h.bi um ζ
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 0 h.so d3x0 av h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos d0x0 hg h.q.hX z0x0 z0x1 cm h.bi ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 23 h.so ie av h.q.hL h.cz h.q.hv.1 h.pay.pos d0x0 hg h.q.hX z0x0 d1x1 d3x0 z0x1 cm h.bi um ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 22 her h.so ie uv h.q.hL z0x0 h.q.hi h.cz h.pay.pos hg z0x1 h.q.hX ut cm h.bi gr ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 19 hk h.so av hX h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax1 d0x0 h.bi wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 1 hk h.so h.q.hv.2 ie uv hX h.pay.pole.1 h.cz hL un h.q.hc h.pay.pos hg wax1 d0x0 h.bi wax0 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 20 hk h.so av h.q.hi h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax3 wax1 d0x0 h.bi wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 2 hk h.so h.q.hv.2 ie uv h.pay.pole.1 h.cz wax2 un h.q.hc h.pay.pos hg wax3 wax1 d0x0 h.bi wax0 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 21 hk h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax2 wax1 d0x0 wax3 h.bi wax0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 3 hk h.so h.q.hv.2 ie uv h.pay.pole.1 h.cz un h.q.hc h.pay.pos hg wax2 wax1 wax3 d0x0 h.bi wax0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16011 23 g0x0 hk h.so h.q.hi h.cz h.q.hr h.q.he.1 h.q.hc h.pay.pos rv ur ut wax1 wax2 wax0 h.bi ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 22 hk y h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.he.1 h.pay.pos g0x0 d0x0 cm lmu xmu h.bi ζ
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 4 hk y h.so h.q.hv.2 ie uv h.pay.pole.1 h.cz un h.pay.pos g0x0 d0x0 cm lmu xmu h.bi d1x0 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 2 d2x0 g0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 5 hk d2x1 y h.so h.q.hi h.cz h.q.hr h.q.he.1 h.pay.pos g0x0 rv ur ut d1x0 d1x1 xmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 6 d2x0 hk y h.so h.q.hi h.cz h.q.hr h.q.he.1 h.pay.pos d2x1 rv ur ut d1x0 d1x1 xmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 7 hk y h.so h.q.hi h.cz h.q.he.1 h.pay.pos rv ur ut d2x1 d1x0 d1x1 d0x0 cm xmu h.bi ζ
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
   ·exact False.elim (FQ.f8 frk8000 11 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 12 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 8 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ζ
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 9 wax0 high.eq h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 h.q.hX d0x0 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 0 wax0 g0x0 d0x0 h.so h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax1 h.q.hX h.bi d1x0 d2x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 10 wax0 high.eq h.so h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d2x1 d2x2 hg wax1 h.q.hX h.bi d1x0 um ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 11 wax0 d1x1 d1x0 high.eq h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax1 h.q.hX h.bi d1x5 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 12 wax0 high.eq h.so av wax2 h.q.hi h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax3 h.bi ζ
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact False.elim (FQ.f8 frk8000 13 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 13 wax0 high.eq d1x0 av la h.q.hL h.b0 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 ut d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 14 wax0 g0x0 high.eq h.so ie av h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 d0x0 ut h.bi ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 15 wax0 g0x0 high.eq lm h.pay.floor ie av uv h.q.hi h.cz wax1 h.q.hc wax2 h.q.hX d1x1 h.bi high.w2 ζ
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact False.elim (FQ.f6 frk6000 3 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d1x0 h.q.he.2)
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact False.elim (FQ.f5 frk5000 2 high.eq d0x1 h.q.ha hg d1x0 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (185) with d4x0|d4x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
         ·rcases step53 p (158) with d6x0|d6x0
          ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 7 wax0 high.eq g0x0 h.q.hv.2 d0x1 h.q.hv.1 d0x3 d5x0 h.q.he.2 d6x0)
          ·rcases step53 k (53) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 16 wax0 g0x0 high.eq d6x0 d2x0 h.cz wax1 h.q.hc wax2 h.q.hX ut d0x2 d5x0 h.bi d0x0 d3x0 d7x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 17 wax0 g0x0 d7x0 h.cz wax1 h.q.ha h.q.hc wax2 h.q.hX ut d0x3 d5x0 h.bi d0x0 d3x0 h.q.he.2 d4x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 18 wax0 g0x0 high.eq d0x1 h.q.hi h.cz wax1 h.q.he.1 h.q.hc wax2 h.q.hX d5x0 ut d0x3 h.bi d0x0 d3x0 ζ
        ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 19 wax0 g0x0 high.eq d4x0 d2x0 h.cz wax1 h.q.hc wax2 h.q.hX ut d0x2 d0x3 d5x0 h.bi d0x0 d3x0 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 20 wax0 g0x0 high.eq d4x0 d0x1 h.q.hi h.cz wax1 h.q.he.1 h.q.hc wax2 h.q.hX d5x0 ut h.bi d0x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 21 wax0 g0x0 d3x1 d3x0 high.eq h.q.hv.2 ie h.pay.pole.1 h.cz wax1 h.q.hc wax2 h.q.hX d0x3 h.bi d3x5 high.w2 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11001 8 wax0 high.eq g0x0 lm d0x1 d3x0 d1x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 22 wax0 g0x0 high.eq d4x0 h.q.hi h.cz wax1 h.q.ha h.q.hc wax2 h.q.hX ut d0x3 d2x0 d0x0 d1x0 h.q.he.2 ζ
       ·exact False.elim (FQ.f3 frk3000 1 d3x0 d0x1 d1x0 h.q.he.2)
      ·exact False.elim (FQ.f4 frk4000 0 d2x0 d0x1 h.bi d1x0 h.q.he.2)
     ·exact False.elim (FQ.f6 frk6000 0 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 23 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 23 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX y7 wax0 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 1 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ge8 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 2 g0x0 high.eq g0x1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 3 g0x0 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 4 high.eq lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos h.q.hX y g0x0 g0x1 h.bi high.w2 ζ
theorem cashF128x68p86cb2384ee:Rules53 .f 128 ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩:=by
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
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 22 ezr ez h.so h.q.hv.2 h.cz l0 x0 y0 h.q.hv.1 h.q.hc h.pay.pos d0x0 d1x0 h.bi uk ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15001 23 t0 ezr ez h.so h.cz l0 x0 y0 h.q.hr un h.q.hc h.pay.pos d1x0 h.bi re ζ
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 0 t0 ez h.so h.q.hv.2 h.cz l0 x0 y0 h.q.hv.1 h.q.hr h.q.hc h.pay.pos ut d0x0 d1x0 ζ
    ·rcases step53 r (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 1 t0 ezr d1x0 h.q.hi h.pay.pole.1 h.cz l0 x0 y0 un h.q.hc h.pay.pos h.bi d2x0 re ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 2 t0 ezr ez d2x0 erz h.cz l0 x0 y0 h.q.hc h.pay.pos ut h.bi d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 1 t0 ez d0x1 d0x2 erz h.q.hi h.cz l0 x0 y0 h.q.hc h.pay.pos ut h.bi d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 1 t0 ez d0x1 d0x2 erz h.q.hi h.cz l0 x0 y0 h.q.hc h.pay.pos ut h.bi d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 1 t0 ez d0x1 d0x2 erz h.q.hi h.cz l0 x0 y0 h.q.hc h.pay.pos ut h.bi d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 2 t0 ez d0x1 d0x2 erz h.cz l0 x0 y0 h.q.hv.1 h.q.hc h.pay.pos ut d0x3 h.bi d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 3 t0 ez h.so d0x1 d0x2 h.cz l0 x0 y0 h.q.hv.1 h.q.hc h.pay.pos ut d0x3 h.bi d0x0 ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact False.elim (FQ.f1 frk1000 0 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 4 ez h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut rb h.bi d0x0 h.limit d1x1 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 5 ezr ez d1x2 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 d1x3 h.bi d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 6 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 7 ezr ez erz h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 8 ez d1x2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 9 ezr ez h.q.hL d2x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 10 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·exact False.elim (FQ.f3 frk3000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 11 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 12 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 13 ez erz h.q.hL d2x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 14 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 15 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 10 ez erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 16 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 frk8000 14 d2x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 17 ezr h.q.hv.2 h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 d1x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 18 ezr ez h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 13 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 19 ezr h.q.hv.2 erz h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 d1x3 h.bi hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 20 ezr ez h.q.hv.2 h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 21 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 22 ezr ez h.q.hv.2 h.q.hL d3x1 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 d1x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 6 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 23 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 1 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 21 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 2 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 3 ezr ez h.q.hv.2 h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 d1x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 4 ezr ez h.q.hv.2 h.q.hL d4x0 h.cz h.q.hv.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 23 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 1 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 21 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 5 ezr ez h.q.hv.2 h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 d1x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 12 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 23 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 1 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 21 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (FQ.f8 frk8000 14 d2x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d0x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 6 ezr h.q.hv.2 h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 d1x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 18 ezr ez h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 7 ezr ez erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 7 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 8 ezr h.q.hv.2 erz h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 9 ezr h.q.hv.2 erz h.q.hL d4x0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 10 ezr ez h.q.hv.2 h.q.hL d3x1 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 d1x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 6 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 23 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 7 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 1 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 10 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 11 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 12 ezr ez h.q.hv.2 h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 d1x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 13 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 23 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 7 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 1 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 10 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d0x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 14 ezr ez h.q.hv.2 h.q.hL d3x0 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 d1x3 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 13 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 13 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 15 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut d1x3 h.bi d0x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 15 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16012 10 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi d0x0 h.limit ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 16 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 d1x1 h.bi ζ
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 frk6000 6 ez kwz h.q.hv.1 tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 3 ez h.so h.q.hv.2 h.q.hL kwz h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut d3x0 h.bi d1x0 ζ
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 4 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX y0 d3x0 d2x0 ut d1x0 d5x0 ζ
        ·rcases step53 a (1) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 5 d5x0 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 d2x0 ut h.bi d1x0 d0x0 d7x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 17 d7x0 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 ut h.bi d1x0 d6x0 d0x0 d4x1 h.q.he.2 ζ
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
          ·exact False.elim (FQ.f2 frk2000 1 d6x0 d7x0 ay)
          ·rcases step53 r (32) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 5 d5x0 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 d2x0 ut h.bi d1x0 d0x0 d8x0 ζ
           ·rcases step53 w (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 6 d8x0 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 ut h.bi d1x0 d0x0 h.q.he.2 d9x0 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 7 ez d9x0 d8x0 h.so h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut tf h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 18 h.pay.floor ez h.so d4x1 d4x2 h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut tf h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 19 ez h.so d4x1 d4x2 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX y0 ut tf d4x3 h.bi d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 18 h.pay.floor ez h.so d4x1 d4x2 h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut tf h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 20 ez h.so d4x1 d4x2 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX y0 ut tf d4x3 h.bi d1x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 21 ez h.so d4x1 h.q.hv.2 d4x2 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX y0 ut tf d4x3 h.bi d1x0 ζ
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 6 ez kwz h.q.hv.1 tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 4 d1x0 d4x0 d2x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 8 ez h.so h.q.hv.2 h.q.hL kwz h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 d4x0 d5x0 h.bi d2x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 9 ez h.so h.q.hv.2 h.q.hL h.cz h.q.hc h.pay.pos h.q.hX y0 d5x0 d3x0 d4x0 h.bi d0x0 d2x0 ζ
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 6 ez kwz h.q.hv.1 tf d3x0)
      ·rcases step53 T (15) with d4x0|d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 22 ez h.q.hL h.q.hi h.cz h.q.hc d2x0 d2x2 h.q.hX y0 d3x0 tf d1x1 h.bi d6x0 d0x0 uk ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16013 23 ez d6x0 h.q.hL h.cz d5x0 h.q.hc h.pay.pos d2x2 h.q.hX y0 d3x0 d1x1 h.bi d0x0 uk um ζ
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 0 h.q.hL h.q.hi h.cz h.q.hv.1 h.q.hc d2x2 h.q.hX y0 d3x0 d1x1 d6x0 h.bi d5x1 um h.q.he.2 d5x0 ζ
         ·exact False.elim (FQ.f2 frk2000 6 d2x0 d6x0 d4x0)
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 10 ez d4x0 h.q.hv.2 h.q.hL h.cz d5x0 h.q.hc h.pay.pos h.q.hX y0 d3x0 h.bi d0x0 uk um ζ
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exact False.elim (FQ.f2 frk2000 7 d4x0 d6x0 um)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 11 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 d3x0 d6x0 h.bi d5x1 d0x0 um h.q.he.2 d5x0 ζ
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 12 d0x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz d1x0 h.q.hc h.pay.pos d0x3 h.q.hX y0 tf h.bi d0x5 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 13 d0x0 ve h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX y0 kz tf h.bi d1x1 d0x5 ζ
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 5 h.so ie d2x0 h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX ut z0x1 d1x0 cm h.bi d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 1 h.so ie h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX ut z0x0 d2x0 z0x1 cm h.bi d0x0 h.q.he.2 ζ
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 6 h.so h.q.hv.2 d2x0 h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX ut z0x0 z0x1 cm h.bi d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 1 h.so ie h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX ut z0x0 d2x0 z0x1 cm h.bi d0x0 h.q.he.2 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 7 h.so h.q.hv.2 d3x0 av h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg d0x0 h.q.hX z0x1 d2x0 cm h.bi h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 8 h.so h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX z0x0 d1x1 d3x0 z0x1 cm h.bi um h.q.he.2 ζ
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 9 h.so h.q.hv.2 d3x0 av h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg d0x0 h.q.hX z0x0 z0x1 cm h.bi h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 8 h.so h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX z0x0 d1x1 d3x0 z0x1 cm h.bi um h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 2 her h.so h.q.hv.2 ie uv h.q.hL z0x0 h.q.hi h.cz h.pay.pos z0x1 h.q.hX ut cm h.bi gr ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 23 hk h.so h.q.hv.2 av hX h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 10 hk h.so h.q.hv.2 hX h.cz hL h.q.hv.1 h.q.hc h.pay.pos hg wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 0 hk h.so h.q.hv.2 av h.pay.pole.1 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 d0x0 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 11 hk h.so h.q.hv.2 h.cz wax2 h.q.hv.1 h.q.hc h.pay.pos hg wax3 wax1 ut d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 1 hk h.so h.q.hv.2 av h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 d0x0 wax3 h.bi wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 12 hk h.so h.q.hv.2 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax2 wax1 ut wax3 d0x0 h.bi wax0 um h.q.he.2 ζ
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 3 g0x0 hk h.so ie h.cz h.q.hr h.q.hc h.pay.pos ut wax1 wax2 wax0 h.bi d1x0 d0x0 re ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 13 g0x0 hk ie av h.cz h.q.hc h.pay.pos d1x0 ur wax1 wax2 wax0 d1x1 h.bi d0x0 uk re ζ
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 4 g0x0 d0x0 hk h.so h.q.hv.2 h.pay.pole.1 h.cz h.q.hc h.pay.pos vr wax1 wax2 wax0 h.bi d0x5 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 2 hk y h.so ie av h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 d0x0 cm lmu xmu h.bi h.q.he.2 re ζ
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 14 hk y h.so h.q.hv.2 h.cz h.q.hv.1 h.pay.pos g0x0 ut d0x0 cm lmu xmu h.bi d1x0 um h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 3 d2x0 g0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 15 hk d2x1 y h.so h.q.hv.2 ie ue h.cz h.pay.pos g0x0 rv ut d1x0 d1x1 xmu h.bi re ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 16 d2x0 hk y h.so ie h.cz h.q.hr h.pay.pos d2x1 ut d1x0 d1x1 xmu h.bi d4x0 d3x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 3 d2x0 hk y ie av h.cz h.pay.pos d4x0 d2x1 ur d1x0 d1x1 d4x1 xmu h.bi d3x0 uk re ζ
      ·have vr:=hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 17 d2x0 d3x0 hk y h.so h.q.hv.2 h.pay.pole.1 h.cz h.pay.pos vr d2x1 d1x0 d1x1 xmu h.bi d3x5 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 18 hk y h.so h.q.hv.2 ie ue h.cz h.pay.pos rv ut d2x1 d1x0 d1x1 cm xmu h.bi re ζ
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
   ·exact False.elim (FQ.f8 frk8000 15 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 16 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 19 wax0 high.eq h.so h.q.hv.2 ie av hw la h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 20 wax0 high.eq h.q.hv.2 ie av la h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax1 h.q.hX ut h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 21 wax0 high.eq h.q.hv.2 ie av la wax2 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.bi ζ
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 22 wax0 high.eq h.q.hv.2 ie av la h.q.hL h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 d0x0 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (44) with d4x0|d4x0
        ·exact False.elim (FQ.f2 frk2000 14 d0x0 d4x0 h.q.he.2)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 5 wax0 g0x0 d0x0 h.so ie h.q.hL h.cz wax1 h.q.hc h.pay.pos d3x0 wax2 d4x0 h.bi d1x0 d2x0 ζ
       ·rcases splitGap53 h.q.hp (by decide) (44) with d4x0|d4x0
        ·exact False.elim (FQ.f2 frk2000 14 d0x0 d4x0 h.q.he.2)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 6 wax0 g0x0 d0x0 h.so ie h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 d4x0 h.bi d1x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17008 23 wax0 high.eq h.so h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d3x1 wax2 h.bi d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 0 wax0 high.eq h.pay.floor h.so h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc hg wax2 d3x2 d2x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 1 wax0 high.eq h.so h.q.hv.2 h.q.hL h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d2x1 d2x2 wax2 h.bi um h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 2 wax0 d1x1 d1x0 high.eq h.so h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 h.bi d1x5 h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 3 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX d1x1 h.bi high.w2 ζ
    ·rcases step53 p (373) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 4 wax0 g0x0 high.eq h.q.hv.2 d0x1 h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x3 h.bi d0x0 h.q.he.2 d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 5 wax0 g0x0 lm d1x0 h.q.hv.2 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc wax2 h.q.hX ut h.bi d0x0 h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 6 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc d0x1 wax2 h.q.hX ut d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 7 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 7 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 8 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX y7 wax0 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 9 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ge8 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 10 g0x0 high.eq g0x1 lm h.q.hv.2 ie av la h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos h.q.hX y h.bi ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 11 g0x0 high.eq lm h.q.hv.2 ie av la h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos h.q.hX y g0x1 h.bi ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 12 high.eq lm h.q.hv.2 av la h.q.hL h.cz h.q.hv.1 h.pay.pos h.q.hX y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
theorem cashA512x68p9fc0872810:Rules53 .a 512 ⟨1575128074,1228713971,-1694103795,490793641,899601780,-1390379421,0,0,393908558,5000,28214704,42004858,-826227739,197970351,55032830,37058930,32995042⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 14 z0x0 ezr h.so erz ue h.q.hi h.cz z0x1 z0x2 z0x3 un h.q.hc h.pay.pos h.pay.pole.1 h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 15 z0x0 ezr h.so erz ue h.q.hi z0x1 z0x2 un h.q.hc h.pay.pos h.pay.pole.1 z0x3 z0x4 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 6 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases splitGap53 h.modT (by decide) (258) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 7 z0x0 h.pay.floor ezr erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d1x1 az d2x0 h.bi hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 8 z0x0 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 d2x0 az h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 9 z0x0 ezr ez av erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc h.q.hX z0x1 d2x1 d0x0 h.bi hz.hw ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 10 z0x0 ezr ez h.q.hL h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 2 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 11 z0x0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 12 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 13 z0x0 ezr h.q.hv.2 erz h.q.hL d2x1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 14 z0x0 h.q.hv.2 d1x2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 15 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 16 z0x0 ezr h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit ζ
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 2 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 2 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 2 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 17 z0x0 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d4x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 18 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 19 z0x0 ezr erz h.q.hL d4x1 d4x0 h.cz h.q.hr un h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 20 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 22 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 2 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 23 z0x0 ezr erz h.q.hL d3x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 18 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 0 z0x0 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 20 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 1 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d2x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 2 z0x0 ezr h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 2 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 3 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 18 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 4 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 20 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 22 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 2 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 5 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d4x0 d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 6 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 20 z0x0 ezr h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 22 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d2x0 d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 7 z0x0 ezr erz h.q.hL h.q.hi h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX z0x1 d1x3 h.bi d2x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 8 z0x0 ezr ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d1x0 ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 2 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 2 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 9 z0x0 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 12 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 10 z0x0 ezr erz h.q.hL d3x1 d3x0 h.cz h.q.hv.1 h.q.hr un h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 11 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 12 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 13 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 2 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 14 z0x0 ezr erz h.q.hL d2x1 d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi d3x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 18 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit hz.hw d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 15 z0x0 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 16 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 12 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 13 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 17 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 2 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 18 z0x0 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 re d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 19 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 15 z0x0 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 20 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 21 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 22 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 2 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 23 z0x0 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 re d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 19 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 15 z0x0 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 20 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 21 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 22 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·exact False.elim (FQ.f3 frk3000 2 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 2 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 0 z0x0 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 19 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 10 z0x0 ezr erz h.q.hL d3x1 d3x0 h.cz h.q.hv.1 h.q.hr un h.q.hc h.pay.pole.1 h.q.hX z0x1 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 1 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 12 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 13 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 2 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 2 z0x0 ezr erz h.q.hL d2x1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16014 12 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 15 z0x0 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 3 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 12 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 13 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 4 z0x0 h.q.hv.2 erz h.q.hL d2x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 2 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 5 z0x0 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 re d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 19 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 15 z0x0 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 6 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi hz.hw d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 21 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 22 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 2 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 7 z0x0 ezr erz h.q.hL d2x0 h.cz h.q.hr h.q.hc h.q.hX z0x1 ut d1x3 h.bi d3x0 re d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 19 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 15 z0x0 ez erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 8 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX z0x1 ut d1x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 21 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16015 22 z0x0 ez h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX z0x1 ut h.bi h.limit d1x0 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 9 z0x0 h.pay.floor ezr ez erz h.q.hL h.q.hr h.q.hc z0x1 h.q.hX z0x2 az rb h.bi hz.hw re ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 10 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hr h.q.hc h.q.hX z0x1 z0x0 rb h.bi hz.hw re ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with d1x0|d1x0
    ·exact False.elim (FQ.f6 frk6000 7 z0x0 ez kwz h.q.hv.1 d1x0)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 16 z0x0 h.so h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d1x0 ut h.bi d3x0 h.q.he.2 d0x0 ζ
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 17 z0x0 d3x0 ve h.q.hL z0x1 h.q.hi h.cz d2x0 h.q.hc h.pay.pos h.pay.pole.1 d3x3 z0x2 h.bi d3x5 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 18 z0x0 ez h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d1x0 ut h.bi d2x0 d2x1 d0x0 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 7 z0x0 ez kwz h.q.hv.1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 19 z0x0 h.so h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos d0x0 z0x2 d3x0 h.bi d0x1 d2x0 h.q.he.2 ζ
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact False.elim (FQ.f6 frk6000 7 z0x0 ez kwz h.q.hv.1 d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 11 z0x0 h.q.hL z0x1 h.q.hi h.cz h.q.hc d2x0 d2x2 z0x2 d3x0 d1x1 h.bi d0x1 uk h.q.he.2 d4x0 ζ
       ·rcases splitGap53 h.modT (by decide) (2) with d5x0|d5x0
        ·exact False.elim (FQ.f2 frk2000 5 d4x0 d5x0 um)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 0 h.q.hL z0x1 h.q.hi h.cz h.q.hc h.pay.pos z0x2 d3x0 d5x0 h.bi d0x1 uk um h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 20 z0x0 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos z0x1 h.q.hX z0x2 ut h.bi uk um ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15002 21 ez z0x1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX ut z0x0 h.bi uk um ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 12 z0x1 h.q.hv.2 uv h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 hg h.q.hX d0x0 cm h.bi uk h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 13 z0x1 d0x0 h.so av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.pay.pos h.pay.pole.1 hg h.q.hX z0x0 cm h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 13 h.so h.q.hv.2 uv h.q.hL z0x0 h.cz h.pay.pos h.pay.pole.1 hg h.q.hX z0x2 ut d0x0 cm h.bi h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 14 d0x0 h.so av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.pay.pos h.pay.pole.1 hg h.q.hX z0x2 z0x1 cm h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 14 z0x0 her h.so h.q.hv.2 uv h.q.hi h.cz z0x1 h.pay.pos h.pay.pole.1 h.q.hX z0x2 cm h.bi gr h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 15 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.cz h.pay.pole.1 h.q.hX z0x1 z0x0 cm h.bi gr hw h.q.he.2 ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 4 hk h.so av hX h.q.hi h.b0 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax1 d0x0 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 16 hk h.so ie uv hX h.q.hi h.cz hL h.q.hc h.pay.pos hg wax1 ut d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 5 hk h.so av h.q.hi h.b0 h.cz wax2 h.q.ha h.q.hv.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax3 wax1 d0x0 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 17 hk h.so ie uv h.q.hi h.cz wax2 h.q.hc h.pay.pos hg wax3 wax1 ut d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 6 hk h.so av h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax2 wax1 d0x0 wax3 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 18 hk h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos hg wax2 wax1 ut wax3 d0x0 h.bi wax0 h.q.he.2 ζ
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 15 g0x0 hk ue h.q.hi h.cz h.q.hc h.pay.pos h.pay.pole.1 wax2 ur wax1 wax0 h.bi d1x0 d0x0 re ζ
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 16 g0x0 hk d1x0 h.so h.cz h.q.hv.1 h.q.hc h.pay.pos h.pay.pole.1 wax2 wax1 hs wax0 d2x0 h.q.he.2 re ζ
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact False.elim (FQ.f1 frk1000 0 d2x1 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 19 g0x0 hk h.q.hv.2 h.cz h.q.hc h.pay.pos d2x0 d2x2 wax2 ur wax1 wax0 d3x1 h.bi d0x0 uk h.q.he.2 ζ
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 frk2000 10 vr d1x0 h.q.he.2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16016 17 g0x0 d0x0 hk h.so h.q.hi h.cz h.q.hc h.pay.pos h.pay.pole.1 wax2 d1x0 wax1 wax0 h.bi d0x5 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 7 hk y h.so av ue h.q.hi h.cz h.q.ha h.q.hv.1 h.pay.pos h.pay.pole.1 g0x0 hs d0x0 cm lmu xmu h.q.he.2 ζ
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 20 hk y h.so ie uv h.q.hi h.cz h.pay.pos g0x0 ut d0x0 cm lmu xmu h.bi d1x0 h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 4 d2x0 g0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 21 hk d2x1 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ut d1x0 d1x1 xmu h.bi h.q.he.2 ζ
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 22 d2x0 hk y ue h.q.hi h.cz h.pay.pos h.pay.pole.1 d2x1 ur d1x0 d1x1 xmu h.bi d4x0 d3x0 re ζ
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17009 23 d2x0 hk d4x0 y h.so h.cz h.q.hv.1 h.pay.pos h.pay.pole.1 d2x1 hs d1x0 d1x1 xmu d5x0 h.q.he.2 re ζ
        ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
         ·exact False.elim (FQ.f1 frk1000 0 d5x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18001 8 d2x0 hk y h.q.hv.2 h.cz h.pay.pos d5x0 d5x2 d2x1 ur d1x0 d1x1 d6x1 xmu h.bi d3x0 uk h.q.he.2 ζ
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 10 vr d4x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 0 d2x0 d3x0 hk y h.so h.q.hi h.cz h.pay.pos h.pay.pole.1 d4x0 d2x1 d1x0 d1x1 xmu h.bi d3x5 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 1 hk y h.so uv ue h.q.hi h.cz h.pay.pos rv ut d2x1 d1x0 d1x1 cm xmu h.bi h.q.he.2 ζ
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 2 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 3 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 4 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg ut wax3 h.q.he.2 ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (358) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 9 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 10 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d2x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 5 wax0 g0x0 high.eq d1x0 h.so la h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos h.pay.pole.1 wax2 d2x0 d0x0 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 11 wax0 high.eq d2x1 d2x3 hg d3x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 6 wax0 g0x0 high.eq d2x1 d2x0 h.pay.floor ie h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pole.1 wax2 d3x0 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 7 wax0 high.eq h.so uv h.q.hL h.q.hi h.b0 h.cz wax1 h.q.hc h.pay.pos d0x1 d0x2 hg wax2 um h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.modT (by decide) (174) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 8 wax0 g0x0 high.eq lm h.pay.floor av h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 d1x1 d3x0 h.bi d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 9 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 d3x0 h.bi high.w2 h.q.he.2 ζ
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d2x4)
    ·rcases step53 p (1653) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 10 wax0 g0x0 high.eq h.q.hv.2 d0x1 h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut d0x2 d0x3 h.bi d1x0 d0x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 11 wax0 g0x0 high.eq d1x0 av h.cz wax1 un h.q.hc h.pay.pole.1 h.q.hX wax2 d0x2 d0x3 h.bi high.w2 h.q.he.2 ζ
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 12 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc d0x1 h.q.hX wax2 ut d0x3 h.bi d1x0 h.q.he.2 d0x0 ζ
     ·exact False.elim (FQ.f6 frk6000 0 d1x0 d1x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 13 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut d0x1 d0x3 h.bi h.q.he.2 d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 13 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut d0x1 d0x3 h.bi h.q.he.2 d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 14 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.hc h.pay.pole.1 h.q.hX wax1 wax0 h.bi high.w2 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 15 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.hc h.pay.pole.1 h.q.hX wax1 ge8 h.bi high.w2 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 16 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y ut high.w2 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 17 g0x0 high.eq lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y g0x1 ut high.w2 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17010 18 high.eq lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y ut g0x0 g0x1 high.w2 h.q.he.2 ζ
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
