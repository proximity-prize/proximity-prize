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
private noncomputable def fr15:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1640378946 (.sub (.v 0) (.v 1))) (.mul 1206922565 (.v 1))) (.mul (-1733098001) (.v 2))) (.mul 337863939 (.v 3))) (.mul 1035582910 (.sub (.v 4) (.v 5)))) (.mul (-1373430849) (.v 6))) (.mul (-252113106) (.sub (.v 7) (.v 5)))) (.mul 27831230 (.v 8))) (.mul 27906776 (.v 9))) (.mul 41546485 (.v 10))) (.mul 100 (.v 11))) (.mul 56034455 (.v 12))) (.mul 4790453 (.v 13))) (.mul 48656917 (.v 14))) (.k 0)
private noncomputable def fr16:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 512)) (.v 14)
private noncomputable def fr18:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 512)
private noncomputable def fr19:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr20:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr21:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr24:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr25:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr26:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr27:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr28:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def fr29:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr30:FQ.R:=.le (.k (-512)) (.v 12)
private noncomputable def fr31:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr32:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr33:FQ.R:=.le (.mul (-3) (.k 512)) (.v 14)
private noncomputable def fr34:FQ.R:=.le (.mul (-4) (.k 512)) (.v 13)
private noncomputable def fr35:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr36:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 258))
private noncomputable def fr37:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr38:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr39:FQ.R:=.le (.mul 4 (.add (.k 258) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr40:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr41:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr42:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr43:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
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
private noncomputable def fr56:FQ.R:=.le (.v 6) (.v 4)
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
private noncomputable def fr67:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr68:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def fr69:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr70:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr72:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr73:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 512))
private noncomputable def fr74:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 512))
private noncomputable def fr75:FQ.R:=.le (.mul (-6) (.k 512)) (.v 14)
private noncomputable def fr76:FQ.R:=.le (.mul (-8) (.k 512)) (.v 13)
private noncomputable def fr77:FQ.R:=.le (.mul 3 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr78:FQ.R:=.le (.mul (-12) (.k 512)) (.v 13)
private noncomputable def fr79:FQ.R:=.le (.mul 3 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr80:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr81:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def fr82:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr83:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr84:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-512))
private noncomputable def fr85:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr86:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr87:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def fr88:FQ.R:=.le (.add (.mul (-12) (.k 512)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr89:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr90:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr91:FQ.R:=.le (.k (-512)) (.v 13)
private noncomputable def fr92:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr93:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def fr94:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1640378946 (.sub (.v 0) (.v 1))) (.mul 1206922565 (.v 1))) (.mul (-1733098001) (.v 2))) (.mul 337863939 (.v 3))) (.mul 1035582910 (.sub (.v 4) (.v 5)))) (.mul (-1373430849) (.v 6))) (.mul (-252113106) (.sub (.v 7) (.v 5)))) (.mul 27831230 (.v 8))) (.mul 5000 (.v 6))) (.mul 27906776 (.v 9))) (.mul 41546485 (.v 10))) (.mul (-559187399) (.v 11))) (.mul 100 (.v 12))) (.mul 56034455 (.v 13))) (.mul 4790453 (.v 14))) (.mul 48656917 (.v 15))) (.k 0)
private noncomputable def fr95:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr96:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def fr97:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr98:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr99:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr100:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr101:FQ.R:=.le (.mul (-12) (.k 512)) (.v 14)
private noncomputable def fr102:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def fr103:FQ.R:=.le (.mul 2 (.k 512)) (.v 0)
private noncomputable def fr104:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr105:FQ.R:=.le (.mul 2 (.k 512)) (.v 11)
private noncomputable def fr106:FQ.R:=.eq (.v 11) (.mul 3 (.k 512))
private noncomputable def fr107:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr108:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr109:FQ.R:=.le (.mul 4 (.k 512)) (.v 11)
private noncomputable def fr110:FQ.R:=.le (.mul 4 (.k 512)) (.v 8)
private noncomputable def fr111:FQ.R:=.le (.mul 2 (.k 512)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr112:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)
private noncomputable def fr113:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def fr114:FQ.R:=.le (.mul 2 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr115:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 512))) (.v 14)
private noncomputable def fr116:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr117:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 512))
private noncomputable def fr118:FQ.R:=.le (.mul 3 (.k 512)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr119:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr120:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr121:FQ.R:=.le (.mul (-4) (.k 512)) (.v 14)
private noncomputable def fr122:FQ.R:=.le (.mul 5 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr123:FQ.R:=.le (.mul 7 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr124:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def fr125:FQ.R:=.le (.mul (-5) (.k 512)) (.v 14)
private noncomputable def fr126:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr127:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr128:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def fr129:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr130:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def fr131:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def fr132:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr133:FQ.R:=.le (.v 1) (.k 512)
private noncomputable def fr134:FQ.R:=.le (.mul 0 (.k 512)) (.v 15)
private noncomputable def fr135:FQ.R:=.le (.mul 2 (.k 512)) (.v 13)
private noncomputable def fr136:FQ.R:=.le (.mul 2 (.k 512)) (.v 14)
private noncomputable def fr137:FQ.R:=.le (.v 17) (.mul 2 (.k 512))
private noncomputable def fr138:FQ.R:=.le (.v 16) (.mul 2 (.k 512))
private noncomputable def fr139:FQ.R:=.le (.v 1) (.mul 2 (.k 512))
private noncomputable def fr140:FQ.R:=.le (.mul 9 (.k 512)) (.v 14)
private noncomputable def fr141:FQ.R:=.le (.v 17) (.mul 3 (.k 512))
private noncomputable def fr142:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def fr143:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 512))
private noncomputable def fr144:FQ.R:=.le (.v 1) (.mul 3 (.k 512))
private noncomputable def fr145:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr146:FQ.R:=.le (.mul 6 (.k 512)) (.v 15)
private noncomputable def fr147:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def fr148:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr149:FQ.R:=.le (.mul 4 (.k 512)) (.v 13)
private noncomputable def fr150:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr151:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr152:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr153:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr154:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr155:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr156:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr157:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr158:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr159:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr160:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr161:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr162:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr163:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr164:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr165:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr166:FQ.R:=.le (.sub (.v 18) (.k 512)) (.v 13)
private noncomputable def fr167:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr168:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr169:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 512))
private noncomputable def fr170:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr171:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr172:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def fr173:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def fr174:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr175:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr176:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 512))
private noncomputable def fr177:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr178:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr179:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr180:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr181:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def fr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 512))
private noncomputable def fr183:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr184:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr185:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr186:FQ.R:=.le (.mul (-9) (.k 512)) (.v 14)
private noncomputable def fr187:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 512))
private noncomputable def fr188:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr189:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 512))
private noncomputable def fr191:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def fr192:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 512))
private noncomputable def fr193:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr194:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def fr195:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 178))
private noncomputable def fr196:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr197:FQ.R:=.le (.mul 2 (.add (.k 178) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr198:FQ.R:=.le (.v 4) (.k 358)
private noncomputable def fr199:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 512))
private noncomputable def fr200:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def fr201:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 512))
private noncomputable def fr202:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 1))
private noncomputable def fr203:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr204:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr205:FQ.R:=.le (.k 512) (.v 4)
private noncomputable def fr206:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 179))
private noncomputable def fr207:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr208:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr209:FQ.R:=.le (.mul 2 (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr210:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 512))
private noncomputable def fr211:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr212:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def fr213:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 174))
private noncomputable def fr214:FQ.R:=.le (.mul 4 (.add (.k 174) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr215:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr216:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr217:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr218:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr219:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def fr220:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def fr221:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr222:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr223:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr224:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr225:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr226:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr227:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr228:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr229:FQ.R:=.le (.mul (-8) (.k 512)) (.v 14)
private noncomputable def fr230:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr231:FQ.R:=.le (.mul 8 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr232:FQ.R:=.eq (.v 11) (.mul 2 (.k 512))
private noncomputable def fr233:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 512))
private noncomputable def fr234:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 512))
private noncomputable def fr235:FQ.R:=.eq (.v 4) (.mul 2 (.k 512))
private noncomputable def fr236:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr237:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr238:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 340))
private noncomputable def fr239:FQ.R:=.le (.mul 11 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr240:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr241:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 88))
private noncomputable def fr242:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr243:FQ.R:=.le (.v 9) (.k 286)
private noncomputable def fr244:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr245:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def fr246:FQ.R:=.le (.mul 4 (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr247:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def fr248:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr249:FQ.R:=.eq (.v 6) (.mul 2 (.k 512))
private noncomputable def fr250:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr251:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr252:FQ.R:=.le (.mul 11 (.k 512)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr253:FQ.R:=.le (.v 2) (.k 724)
private noncomputable def fr254:FQ.R:=.le (.add (.k 355) (.k 1)) (.v 10)
private noncomputable def fr255:FQ.R:=.le (.add (.k 724) (.k 1)) (.v 3)
private noncomputable def fr256:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr257:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 341))
private noncomputable def fr258:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr259:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr260:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr261:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr262:FQ.R:=.le (.v 2) (.k 725)
private noncomputable def fr263:FQ.R:=.le (.add (.k 725) (.k 1)) (.v 3)
private noncomputable def fr264:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr265:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr266:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 512))
private noncomputable def fr267:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 512))
private noncomputable def fr268:FQ.R:=.le (.mul 17 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr269:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1642020581 (.sub (.v 0) (.v 1))) (.mul 1206375063 (.v 1))) (.mul (-1732580043) (.v 2))) (.mul 337305552 (.v 3))) (.mul 1035715074 (.sub (.v 4) (.v 5)))) (.mul (-1373004627) (.v 6))) (.mul (-254772275) (.sub (.v 7) (.v 5)))) (.mul 32756540 (.v 8))) (.mul 27899027 (.v 9))) (.mul 41732139 (.v 10))) (.mul 100 (.v 11))) (.mul 56523228 (.v 12))) (.mul 5323562 (.v 13))) (.mul 47722381 (.v 14))) (.k 0)
private noncomputable def fr270:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1642020581 (.sub (.v 0) (.v 1))) (.mul 1206375063 (.v 1))) (.mul (-1732580043) (.v 2))) (.mul 337305552 (.v 3))) (.mul 1035715074 (.sub (.v 4) (.v 5)))) (.mul (-1373004627) (.v 6))) (.mul (-254772275) (.sub (.v 7) (.v 5)))) (.mul 32756540 (.v 8))) (.mul 2746014253 (.v 6))) (.mul 27899027 (.v 9))) (.mul 41732139 (.v 10))) (.mul (-560333261) (.v 11))) (.mul 100 (.v 12))) (.mul 56523228 (.v 13))) (.mul 5323562 (.v 14))) (.mul 47722381 (.v 15))) (.k 0)
private noncomputable def fr271:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr272:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 512))
private noncomputable def fr273:FQ.R:=.le (.v 4) (.k 460)
private noncomputable def fr274:FQ.R:=.le (.add (.k 460) (.k 1)) (.v 4)
private noncomputable def fr275:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 230))
private noncomputable def fr276:FQ.R:=.le (.mul 2 (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr277:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 512))
private noncomputable def fr278:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr279:FQ.R:=.le (.mul 2 (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr280:FQ.R:=.le (.v 4) (.k 462)
private noncomputable def fr281:FQ.R:=.le (.add (.k 462) (.k 1)) (.v 4)
private noncomputable def fr282:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 179))
private noncomputable def fr283:FQ.R:=.le (.v 7) (.k 666)
private noncomputable def fr284:FQ.R:=.le (.add (.k 666) (.k 1)) (.v 7)
private noncomputable def fr285:FQ.R:=.le (.v 3) (.k 333)
private noncomputable def fr286:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr287:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 512))
private noncomputable def fr288:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr289:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 0)
private noncomputable def fr290:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr291:FQ.R:=.le (.k 512) (.v 3)
private noncomputable def fr292:FQ.R:=.le (.v 1) (.k 360)
private noncomputable def fr293:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 3)
private noncomputable def fr294:FQ.R:=.le (.add (.k 360) (.k 1)) (.v 4)
private noncomputable def fr295:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 170))
private noncomputable def fr296:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 5))) (.mul 6 (.k 512))
private noncomputable def fr297:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 2))
private noncomputable def fr298:FQ.R:=.eq (.v 8) (.k 512)
private noncomputable def fr299:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr300:FQ.R:=.le (.mul 2 (.add (.k 170) (.k 1))) (.sub (.v 2) (.v 4))
private noncomputable def fr301:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 9)) (.v 4))) (.mul 4 (.v 7))) (.mul 10 (.v 3))) (.mul 48 (.v 0))) (.k 28)) (.v 6)
private noncomputable def fr302:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 3))) (.mul 4 (.k 170))
private noncomputable def fr303:FQ.R:=.le (.v 6) (.k 658)
private noncomputable def fr304:FQ.R:=.le (.v 9) (.k 1)
private noncomputable def fr305:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr306:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr307:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 512))
private noncomputable def fr308:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def fr309:FQ.R:=.eq (.v 9) (.k 512)
private noncomputable def fr310:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5))
private noncomputable def fr311:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr312:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr313:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 7)
private noncomputable def fr314:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 170))
private noncomputable def fr315:FQ.R:=.le (.v 2) (.k 426)
private noncomputable def fr316:FQ.R:=.le (.v 7) (.k 658)
private noncomputable def fr317:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def fr318:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 170))
private noncomputable def fr319:FQ.R:=.le (.v 9) (.k 658)
private noncomputable def fr320:FQ.R:=.le (.mul 2 (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr321:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def fr322:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 171))
private noncomputable def fr323:FQ.R:=.le (.mul 4 (.add (.k 171) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr324:FQ.R:=.le (.v 1) (.k 686)
private noncomputable def fr325:FQ.R:=.le (.add (.k 686) (.k 1)) (.v 1)
private noncomputable def fr326:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 171))
private noncomputable def fr327:FQ.R:=.le (.mul 4 (.add (.k 171) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr328:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 171))
private noncomputable def fr329:FQ.R:=.le (.mul 2 (.add (.k 171) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr330:FQ.R:=.le (.v 9) (.k 1679)
private noncomputable def fr331:FQ.R:=.le (.add (.k 1679) (.k 1)) (.v 9)
private noncomputable def fr332:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1660117325 (.sub (.v 0) (.v 1))) (.mul 1200339612 (.v 1))) (.mul (-1726870284) (.v 2))) (.mul 349815745 (.v 3))) (.mul 1018506370 (.sub (.v 4) (.v 5)))) (.mul (-1368306115) (.v 6))) (.mul (-275252656) (.sub (.v 7) (.v 5)))) (.mul 43492825 (.v 8))) (.mul 27813599 (.v 9))) (.mul 38862536 (.v 10))) (.mul 100 (.v 11))) (.mul 50050568 (.v 12))) (.mul 30000815 (.v 13))) (.mul 11097800 (.v 14))) (.k 0)
private noncomputable def fr333:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr334:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def fr335:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr336:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr337:FQ.R:=.le (.k (-64)) (.v 12)
private noncomputable def fr338:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def fr339:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fr340:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr341:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr342:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr343:FQ.R:=.le (.v 7) (.k (-1))
private noncomputable def fr344:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 34))
private noncomputable def fr345:FQ.R:=.le (.v 3) (.k 15)
private noncomputable def fr346:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 3)
private noncomputable def fr347:FQ.R:=.le (.mul 4 (.add (.k 34) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr348:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr349:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fr350:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def fr351:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr352:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr353:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def fr354:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr355:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr356:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-64))
private noncomputable def fr357:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr358:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr359:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 4)) (.v 6)
private noncomputable def fr360:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 64 (.k (-49)))
private noncomputable def fr361:FQ.R:=.le (.neg (.v 0)) (.v 2)
private noncomputable def fr362:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 63))
private noncomputable def fr363:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr364:FQ.R:=.le (.v 6) (.k 2509)
private noncomputable def fr365:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr366:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr367:FQ.R:=.le (.k (-64)) (.v 13)
private noncomputable def fr368:FQ.R:=.le (.mul 64 (.add (.k (-49)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr369:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr370:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def fr371:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 63))
private noncomputable def fr372:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1660117325 (.sub (.v 0) (.v 1))) (.mul 1200339612 (.v 1))) (.mul (-1726870284) (.v 2))) (.mul 349815745 (.v 3))) (.mul 1018506370 (.sub (.v 4) (.v 5)))) (.mul (-1368306115) (.v 6))) (.mul (-275252656) (.sub (.v 7) (.v 5)))) (.mul 43492825 (.v 8))) (.mul 1248135780 (.v 6))) (.mul 27813599 (.v 9))) (.mul 38862536 (.v 10))) (.mul (-536790404) (.v 11))) (.mul 100 (.v 12))) (.mul 50050568 (.v 13))) (.mul 30000815 (.v 14))) (.mul 11097800 (.v 15))) (.k 0)
private noncomputable def fr373:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr374:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k (-49)))
private noncomputable def fr375:FQ.R:=.le (.v 7) (.k (-646))
private noncomputable def fr376:FQ.R:=.le (.add (.k (-646)) (.k 1)) (.v 5)
private noncomputable def fr377:FQ.R:=.le (.add (.k 2509) (.k 1)) (.v 9)
private noncomputable def fr378:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fr379:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr380:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def fr381:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def fr382:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr383:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr384:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr385:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def fr386:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def fr387:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr388:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr389:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr390:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr391:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fr392:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr393:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr394:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 14)
private noncomputable def fr395:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def fr396:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr397:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr398:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr399:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr400:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def fr401:FQ.R:=.le (.mul (-5) (.k 64)) (.v 14)
private noncomputable def fr402:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr403:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr404:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fr405:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def fr406:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def fr407:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr408:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def fr409:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr410:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr411:FQ.R:=.le (.v 1) (.mul 2 (.k 64))
private noncomputable def fr412:FQ.R:=.le (.mul 9 (.k 64)) (.v 14)
private noncomputable def fr413:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def fr414:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def fr415:FQ.R:=.le (.v 1) (.mul 3 (.k 64))
private noncomputable def fr416:FQ.R:=.le (.mul 6 (.k 64)) (.v 15)
private noncomputable def fr417:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def fr418:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def fr419:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr420:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr421:FQ.R:=.le (.sub (.v 18) (.k 64)) (.v 13)
private noncomputable def fr422:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr423:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr424:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def fr425:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr426:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr427:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr428:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr429:FQ.R:=.le (.mul (-9) (.k 64)) (.v 14)
private noncomputable def fr430:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr431:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def fr432:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 0)
private noncomputable def fr433:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 28))
private noncomputable def fr434:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def fr435:FQ.R:=.le (.mul 2 (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr436:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr437:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fr438:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr439:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr440:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr441:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr442:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fr443:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr444:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr445:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 64))
private noncomputable def fr446:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr447:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 22))
private noncomputable def fr448:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr449:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr450:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr451:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr452:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def fr453:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 23))
private noncomputable def fr454:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def fr455:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr456:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr457:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def fr458:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr459:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr460:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr461:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr462:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 1)
private noncomputable def fr463:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 21))
private noncomputable def fr464:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr465:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fr466:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr467:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr468:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr469:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr470:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr471:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr472:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr473:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr474:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr475:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr476:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr477:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 4)) (.v 6)
private noncomputable def fr478:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 3)
private noncomputable def fr479:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr480:FQ.R:=.le (.v 6) (.k 23)
private noncomputable def fr481:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 24))
private noncomputable def fr482:FQ.R:=.le (.v 9) (.k 23)
private noncomputable def fr483:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr484:FQ.R:=.le (.v 1) (.k 99)
private noncomputable def fr485:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def fr486:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr487:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fr488:FQ.R:=.le (.add (.k 99) (.k 1)) (.v 10)
private noncomputable def fr489:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 0)
private noncomputable def fr490:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 21))
private noncomputable def fr491:FQ.R:=.le (.mul 4 (.add (.k 23) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr492:FQ.R:=.le (.v 9) (.k 30)
private noncomputable def fr493:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 64))
private noncomputable def fr494:FQ.R:=.eq (.v 9) (.k 64)
private noncomputable def fr495:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def fr496:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 24))
private noncomputable def fr497:FQ.R:=.le (.v 10) (.k 1)
private noncomputable def fr498:FQ.R:=.le (.v 7) (.k 27)
private noncomputable def fr499:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 16)
private noncomputable def fr500:FQ.R:=.le (.add (.k 30) (.k 1)) (.v 9)
private noncomputable def fr501:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 9)
private noncomputable def fr502:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr503:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr504:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 4))
private noncomputable def fr505:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr506:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr507:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr508:FQ.R:=.le (.v 9) (.k 158)
private noncomputable def fr509:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def fr510:FQ.R:=.le (.mul (-8) (.k 64)) (.v 14)
private noncomputable def fr511:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr512:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def fr513:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def fr514:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr515:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr516:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr517:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc1000:List FQ.C:=[⟨[fr26,fr27],[1,1]⟩,⟨[fr102,fr103],[1,1]⟩,⟨[fr387,fr388],[1,1]⟩]
private theorem frk1000:FQ.allOk 1 frc1000=true:=by decide +kernel
@[reducible] private noncomputable def frc2000:List FQ.C:=[⟨[fr26,fr159,fr160],[1,1,1]⟩,⟨[fr5,fr246,fr247],[2,1,1]⟩,⟨[fr305,fr159,fr306],[1,1,1]⟩,⟨[fr5,fr323,fr324],[2,1,1]⟩,⟨[fr325,fr326,fr27],[1,1,2]⟩,⟨[fr404,fr132,fr405],[4,1,1]⟩,⟨[fr404,fr132,fr411],[4,1,1]⟩,⟨[fr404,fr132,fr415],[4,1,1]⟩,⟨[fr432,fr433,fr160],[1,1,1]⟩,⟨[fr462,fr463,fr27],[1,1,2]⟩,⟨[fr5,fr483,fr484],[2,1,1]⟩,⟨[fr489,fr490,fr242],[1,1,1]⟩]
private theorem frk2000:FQ.allOk 2 frc2000=true:=by decide +kernel
@[reducible] private noncomputable def frc3000:List FQ.C:=[⟨[fr47,fr48],[1,1]⟩,⟨[fr111,fr112],[1,1]⟩,⟨[fr154,fr264,fr242,fr207],[2,1,1,3]⟩,⟨[fr390,fr391],[1,1]⟩,⟨[fr395,fr396],[1,1]⟩]
private theorem frk3000:FQ.allOk 3 frc3000=true:=by decide +kernel
@[reducible] private noncomputable def frc4000:List FQ.C:=[⟨[fr244,fr265,fr14,fr150,fr225],[2,1,2,1,3]⟩]
private theorem frk4000:FQ.allOk 4 frc4000=true:=by decide +kernel
@[reducible] private noncomputable def frc5000:List FQ.C:=[⟨[fr503,fr504,fr32,fr505,fr506,fr507],[-1,1,2,2,1,4]⟩]
private theorem frk5000:FQ.allOk 5 frc5000=true:=by decide +kernel
@[reducible] private noncomputable def frc6000:List FQ.C:=[⟨[fr223,fr203,fr5,fr224,fr225,fr226],[-3,1,1,1,2,1]⟩,⟨[fr236,fr237,fr22,fr11,fr449,fr450,fr225],[1,3,3,3,4,6,5]⟩,⟨[fr236,fr237,fr22,fr256,fr449,fr459,fr225],[1,3,3,3,4,6,5]⟩,⟨[fr236,fr458,fr22,fr11,fr449,fr473,fr474],[1,3,3,3,4,2,8]⟩,⟨[fr223,fr203,fr458,fr515,fr226],[-5,1,1,1,1]⟩]
private theorem frk6000:FQ.allOk 6 frc6000=true:=by decide +kernel
@[reducible] private noncomputable def frc7000:List FQ.C:=[⟨[fr455,fr456,fr457,fr458,fr22,fr41,fr459,fr460],[2,1,2,3,3,1,4,6]⟩]
private theorem frk7000:FQ.allOk 7 frc7000=true:=by decide +kernel
@[reducible] private noncomputable def frc8000:List FQ.C:=[⟨[fr18,fr19,fr20,fr21,fr22,fr23,fr11,fr24,fr25],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr73,fr19,fr20,fr21,fr22,fr23,fr11,fr24,fr25],[-1,1,2,43,2,51,1,1,4]⟩,⟨[fr19,fr20,fr21,fr22,fr23,fr11,fr77,fr24,fr25],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr176,fr177,fr178,fr21,fr179,fr22,fr23,fr180,fr181],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr182,fr177,fr178,fr21,fr179,fr22,fr23,fr180,fr181],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr19,fr20,fr21,fr22,fr23,fr11,fr352,fr24,fr25],[1,2,43,2,51,1,1,1,4]⟩,⟨[fr426,fr177,fr178,fr21,fr179,fr22,fr23,fr180,fr427],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr428,fr177,fr178,fr21,fr179,fr22,fr23,fr180,fr427],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr438,fr177,fr178,fr21,fr22,fr23,fr180,fr427,fr439],[1,-6,2,6,2,14,6,12,10]⟩]
private theorem frk8000:FQ.allOk 8 frc8000=true:=by decide +kernel
@[reducible] private noncomputable def frc9000:List FQ.C:=[⟨[fr445,fr193,fr20,fr21,fr22,fr23,fr278,fr446,fr447,fr189],[1,-6,2,6,2,14,6,12,10,10]⟩]
private theorem frk9000:FQ.allOk 9 frc9000=true:=by decide +kernel
@[reducible] private noncomputable def frc11000:List FQ.C:=[⟨[fr117,fr118],[1,1]⟩,⟨[fr131,fr132,fr133],[4,1,1]⟩,⟨[fr131,fr132,fr139],[4,1,1]⟩,⟨[fr131,fr132,fr144],[4,1,1]⟩,⟨[fr192,fr193,fr20,fr21,fr22,fr23,fr12,fr194,fr195,fr189],[1,-6,2,6,2,14,6,12,10,10]⟩,⟨[fr192,fr193,fr20,fr196,fr22,fr23,fr12,fr194,fr197,fr198],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr201,fr202,fr203,fr204,fr205,fr206,fr207],[1,-6,-6,2,12,10,10]⟩,⟨[fr235,fr236,fr237,fr22,fr11,fr238,fr225],[-4,1,3,3,3,6,5]⟩,⟨[fr248,fr249,fr250,fr237,fr251,fr22,fr252,fr253],[12,8,4,8,4,12,3,12]⟩,⟨[fr235,fr236,fr237,fr22,fr256,fr257,fr225],[-4,1,3,3,3,6,5]⟩,⟨[fr248,fr249,fr250,fr261,fr252,fr27,fr242,fr262],[36,24,12,4,9,28,4,36]⟩,⟨[fr272,fr177,fr178,fr21,fr22,fr23,fr180,fr181,fr273],[1,-6,2,6,2,14,6,12,10]⟩,⟨[fr277,fr193,fr20,fr196,fr22,fr23,fr278,fr194,fr279,fr280],[1,-6,2,6,2,14,6,12,6,16]⟩,⟨[fr192,fr193,fr20,fr196,fr22,fr23,fr278,fr194,fr285,fr153],[-1,-4,8,24,8,56,4,8,20,24]⟩,⟨[fr287,fr288,fr289,fr290,fr291,fr292],[1,-4,4,4,8,8]⟩,⟨[fr296,fr297,fr298,fr5,fr299,fr32,fr300,fr301,fr302,fr303,fr304],[-10,60,120,48,2,105,100,1,4,1,55]⟩,⟨[fr307,fr308,fr309,fr310,fr311,fr22,fr32,fr312,fr313,fr314,fr315,fr316],[-139,316,584,92,292,292,16,80,8,32,236,8]⟩,⟨[fr359,fr237,fr22,fr180,fr360,fr361,fr362,fr363,fr364],[1,43,43,1,1,12,4,3,1]⟩,⟨[fr376,fr237,fr22,fr360,fr361,fr362,fr363],[4,4,4,1,4,4,4]⟩,⟨[fr467,fr248,fr468,fr250,fr251,fr22,fr469,fr470],[-3,12,8,4,12,12,12,8]⟩,⟨[fr467,fr475,fr476,fr477,fr478,fr251,fr22,fr479,fr470,fr480],[-10,5,54,5,1,210,210,11,183,5]⟩,⟨[fr467,fr248,fr468,fr250,fr237,fr251,fr22,fr485],[-3,12,8,4,8,4,12,12]⟩,⟨[fr493,fr308,fr494,fr244,fr495,fr478,fr32,fr313,fr496,fr14,fr497,fr498],[-10,60,120,48,5,100,2,1,4,48,55,1]⟩,⟨[fr467,fr248,fr468,fr250,fr261,fr27,fr242,fr469],[-9,36,24,12,4,28,4,36]⟩]
private theorem frk11000:FQ.allOk 11 frc11000=true:=by decide +kernel
@[reducible] private noncomputable def frc15000:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[-675695878,553143911,1179954090,1013763697,32000,220095343,83092970,200,112068910,9580906,97313834,553111911,55662460,55813552,866912762,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr11,fr12,fr13,fr16,fr17,fr14,fr15],[-675695878,553143911,1179954090,1013763697,32000,220095343,83092970,112068910,9580906,553111911,55662460,55813552,200,97313834,866912762,2]⟩,⟨[fr38,fr80,fr30,fr4,fr5,fr7,fr12,fr13,fr81,fr82,fr50,fr83,fr84,fr14,fr85,fr15],[2746861698,386977820,112068910,1566939608,2413813130,200,55662460,55813552,97313834,166178242,83092970,9580906,489048737,866912762,1013775848,2]⟩,⟨[fr38,fr80,fr30,fr4,fr5,fr12,fr13,fr16,fr17,fr82,fr50,fr83,fr84,fr14,fr85,fr15],[2746861698,386977820,112068910,1566939608,2413813130,55662460,55813552,200,97313834,166178242,83092970,9580906,489048737,866912762,1013775848,2]⟩,⟨[fr38,fr86,fr80,fr30,fr4,fr5,fr7,fr12,fr13,fr82,fr50,fr83,fr87,fr14,fr85,fr15],[2746861698,97313834,386977820,112068910,1566939608,2413813130,200,55662460,55813552,166178242,83092970,9580906,391734903,866912762,1013775848,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr269],[-674579106,548424389,1184155654,1013429211,31998,215133263,83464278,200,113046456,10647124,95444762,548392391,65513080,55798054,871291036,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr11,fr12,fr13,fr16,fr17,fr14,fr269],[-674579106,548424389,1184155654,1013429211,31998,215133263,83464278,113046456,10647124,548392391,65513080,55798054,200,95444762,871291036,2]⟩,⟨[fr38,fr80,fr30,fr4,fr5,fr7,fr12,fr13,fr81,fr82,fr50,fr83,fr84,fr14,fr85,fr269],[8238027762,1140753608,339139368,4685656794,7238154384,600,196539240,167394162,286334286,508349444,250392834,31941372,1457748495,2613873108,3044117518,6]⟩,⟨[fr38,fr80,fr30,fr4,fr5,fr12,fr13,fr16,fr17,fr82,fr50,fr83,fr84,fr14,fr85,fr269],[8238027762,1140753608,339139368,4685656794,7238154384,196539240,167394162,600,286334286,508349444,250392834,31941372,1457748495,2613873108,3044117518,6]⟩,⟨[fr38,fr86,fr80,fr30,fr4,fr5,fr7,fr12,fr13,fr82,fr50,fr83,fr87,fr14,fr85,fr269],[8238027762,286334286,1140753608,339139368,4685656794,7238154384,600,196539240,167394162,508349444,250392834,31941372,1171414209,2613873108,3044117518,6]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr332],[-349799745,238366741,625068401,504870973,16000,70384238,38862536,100,50050568,30000815,11097800,238350741,43492825,27813599,459777713,1]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr11,fr12,fr13,fr333,fr334,fr14,fr332],[-349799745,238366741,625068401,504870973,16000,70384238,38862536,50050568,30000815,238350741,43492825,27813599,100,11097800,459777713,1]⟩,⟨[fr38,fr80,fr337,fr4,fr5,fr7,fr12,fr13,fr355,fr82,fr50,fr83,fr356,fr14,fr85,fr332],[8209836690,878969302,300303408,4459522284,7201941672,600,260956950,166881594,66586800,636207856,233175216,180004890,987744885,2758666278,3114202550,6]⟩,⟨[fr38,fr80,fr337,fr4,fr5,fr12,fr13,fr333,fr334,fr82,fr50,fr83,fr356,fr14,fr85,fr332],[8209836690,878969302,300303408,4459522284,7201941672,260956950,166881594,600,66586800,636207856,233175216,180004890,987744885,2758666278,3114202550,6]⟩,⟨[fr38,fr357,fr80,fr337,fr4,fr5,fr7,fr12,fr13,fr82,fr50,fr83,fr358,fr14,fr85,fr332],[8209836690,66586800,878969302,300303408,4459522284,7201941672,600,260956950,166881594,636207856,233175216,180004890,921158085,2758666278,3114202550,6]⟩]
private theorem frk15000:FQ.allOk 15 frc15000=true:=by decide +kernel
@[reducible] private noncomputable def frc16000:List FQ.C:=[⟨[fr28,fr29,fr1,fr2,fr30,fr7,fr31,fr23,fr32,fr12,fr33,fr34,fr35,fr36,fr14,fr37,fr15],[-36052129693,1128256832,41091180316,116425071168,6948272420,12400,12789173792,100128350844,4902380212,3451072520,6033457708,594016172,2332183392,4176969428,53748591244,110202167916,124]⟩,⟨[fr28,fr29,fr1,fr38,fr2,fr30,fr7,fr31,fr23,fr32,fr12,fr33,fr34,fr39,fr14,fr37,fr15],[-561118147,111627104,1400753668,2332183392,1649159232,224137820,400,111627104,1499617188,1286617132,111324920,194627668,19161812,166185940,1733825524,2050274196,4]⟩,⟨[fr28,fr29,fr1,fr21,fr40,fr2,fr30,fr23,fr32,fr41,fr12,fr16,fr34,fr17,fr35,fr14,fr15],[-893490027,70080619,942487617,1044242357,277813044,5693664708,224137820,7661968047,1080139423,1420241973,111324920,400,19161812,194627668,41546485,1733825524,4]⟩,⟨[fr28,fr1,fr38,fr2,fr30,fr7,fr23,fr32,fr12,fr33,fr34,fr35,fr42,fr43,fr14,fr37,fr15],[-2960792557,4077621549,4814661927,6615286342,672413460,1200,5403301697,1975202979,333974760,583883004,57485436,124639455,70080619,1674406560,5201476572,8798829518,12]⟩,⟨[fr28,fr1,fr38,fr2,fr30,fr23,fr32,fr12,fr16,fr34,fr17,fr35,fr42,fr43,fr14,fr37,fr15],[-2960792557,4077621549,4814661927,6615286342,672413460,5403301697,1975202979,333974760,1200,57485436,583883004,124639455,70080619,1674406560,5201476572,8798829518,12]⟩,⟨[fr28,fr1,fr38,fr30,fr5,fr6,fr7,fr11,fr12,fr33,fr34,fr42,fr14,fr44,fr45,fr46,fr15],[-1393550138,1513206132,2172881739,168103365,172583211,124639455,300,676002852,83493690,145970751,14371359,27906776,1300369143,3025736055,3444337695,294670796,3]⟩,⟨[fr28,fr1,fr38,fr30,fr5,fr6,fr11,fr12,fr16,fr34,fr17,fr42,fr14,fr44,fr45,fr46,fr15],[-1393550138,1513206132,2172881739,168103365,172583211,124639455,676002852,83493690,300,14371359,145970751,27906776,1300369143,3025736055,3444337695,294670796,3]⟩,⟨[fr28,fr38,fr49,fr2,fr30,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr51,fr14,fr52,fr53,fr15],[-895999459,249296240,371680952,4965359396,224137820,400,2131351988,3132651032,111324920,194627668,19161812,1566939608,55813552,1733825524,1400753668,1301497424,4]⟩,⟨[fr28,fr38,fr2,fr30,fr54,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr15],[-895999459,1550793664,5708721300,224137820,55813552,400,4919573220,901337136,4556469168,111324920,194627668,19161812,1566939608,1733825524,1400753668,558135520,4]⟩,⟨[fr28,fr21,fr2,fr30,fr55,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr56,fr15],[-895999459,1550793664,3476179220,224137820,55813552,400,1570760100,1674470560,111324920,194627668,19161812,1566939608,1733825524,1400753668,558135520,343137616,4]⟩,⟨[fr28,fr21,fr49,fr2,fr30,fr57,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr15],[-895999459,1550793664,837203280,4034314740,224137820,55813552,400,2687031140,1180404896,1331268944,111324920,194627668,19161812,1566939608,1733825524,1400753668,4]⟩,⟨[fr28,fr21,fr2,fr30,fr58,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr56,fr15],[-2687998377,4652380992,10428537660,672413460,27906776,1200,4712280300,5581547200,333974760,583883004,57485436,4700818824,5201476572,4202261004,1116271040,471277328,12]⟩,⟨[fr28,fr21,fr2,fr30,fr59,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr15],[-2687998377,4652380992,11544808700,672413460,13953388,1200,6944822380,6052824528,644993712,333974760,583883004,57485436,4700818824,5201476572,4202261004,558135520,12]⟩,⟨[fr28,fr21,fr2,fr30,fr23,fr32,fr41,fr12,fr16,fr34,fr17,fr50,fr51,fr14,fr52,fr44,fr15],[-895999459,1550793664,5708721300,224137820,4919573220,901337136,494065664,111324920,400,19161812,194627668,1566939608,55813552,1733825524,1400753668,558135520,4]⟩,⟨[fr28,fr1,fr2,fr30,fr60,fr7,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr53,fr62,fr15],[-4479997295,263809870,18617025060,1120689100,154985492,2000,19750812450,556624600,973138340,95809060,7570888170,124082268,8669127620,6739958470,5272322960,218096110,20]⟩,⟨[fr28,fr1,fr2,fr30,fr63,fr7,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr53,fr62,fr15],[-4479997295,4913374630,12417605380,1120689100,154985492,2000,18200957530,556624600,973138340,95809060,2921323410,124082268,8669127620,2090393710,5272322960,4867660870,20]⟩,⟨[fr28,fr1,fr2,fr30,fr64,fr7,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr53,fr62,fr15],[-4479997295,4913374630,12417605380,1120689100,77492746,2000,16651102610,556624600,973138340,95809060,2921323410,201575014,8669127620,2090393710,3722468040,5255124600,20]⟩,⟨[fr28,fr1,fr2,fr30,fr65,fr7,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr53,fr62,fr15],[-58239964835,70073289870,155229450260,14568958300,309970984,26000,227313318370,7236119800,12650798420,1245517780,31777784650,1768054976,112698659060,20975698550,65440488640,60954808930,260]⟩,⟨[fr28,fr1,fr2,fr30,fr66,fr7,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr53,fr62,fr15],[-31359981065,34393622410,86923237660,7844823700,77492746,14000,124306992870,3896372200,6811968380,670663420,20449263870,1023561368,60683893340,14632755970,33806550880,34848553550,140]⟩,⟨[fr28,fr21,fr2,fr30,fr54,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr15],[-895999459,1550793664,5708721300,224137820,55813552,400,4919573220,901337136,3005675504,111324920,194627668,19161812,1566939608,1733825524,1400753668,558135520,4]⟩,⟨[fr28,fr21,fr2,fr30,fr55,fr67,fr7,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr62,fr15],[-895999459,1236641644,2847875180,224137820,40105951,15707601,400,2331760196,111324920,194627668,19161812,1566939608,1733825524,1400753668,872287540,971441656,4]⟩,⟨[fr28,fr21,fr2,fr30,fr57,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr62,fr15],[-895999459,992658144,3476179220,224137820,27906776,400,1012624580,2575743696,111324920,194627668,19161812,1566939608,27906776,1733825524,1400753668,482671496,4]⟩,⟨[fr28,fr21,fr2,fr30,fr58,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr62,fr15],[-2687998377,4652380992,10428537660,672413460,27906776,1200,4712280300,6052824528,333974760,583883004,57485436,4700818824,5201476572,4202261004,1116271040,471277328,12]⟩,⟨[fr28,fr1,fr2,fr30,fr5,fr6,fr7,fr23,fr11,fr12,fr33,fr34,fr61,fr14,fr68,fr46,fr15],[-895999459,3133879216,1243637140,224137820,1239883936,166185940,400,1822640708,3133879216,111324920,194627668,19161812,55813552,1733825524,1674406560,837139280,4]⟩]
private theorem frk16000:FQ.allOk 16 frc16000=true:=by decide +kernel
@[reducible] private noncomputable def frc16001:List FQ.C:=[⟨[fr28,fr1,fr38,fr2,fr30,fr6,fr23,fr11,fr12,fr16,fr34,fr17,fr61,fr14,fr44,fr46,fr15],[-895999459,3133879216,434522624,1243637140,224137820,166185940,2257163332,3133879216,111324920,400,19161812,194627668,55813552,1733825524,1674406560,402616656,4]⟩,⟨[fr28,fr38,fr21,fr49,fr2,fr30,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr69,fr14,fr52,fr15],[-895999459,1180340896,370452768,837203280,4034314740,224137820,400,2687031140,1180404896,111324920,194627668,19161812,1566939608,55813552,1733825524,1400753668,4]⟩,⟨[fr28,fr38,fr21,fr49,fr2,fr30,fr23,fr32,fr12,fr16,fr34,fr17,fr50,fr69,fr14,fr52,fr15],[-895999459,1180340896,370452768,837203280,4034314740,224137820,2687031140,1180404896,111324920,400,19161812,194627668,1566939608,55813552,1733825524,1400753668,4]⟩,⟨[fr28,fr2,fr30,fr60,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr53,fr15],[-4479997295,21098670420,1120689100,217026626,2000,3194848300,20014622320,4791590410,556624600,973138340,95809060,7834698040,62041134,8669127620,7003768340,7133556980,20]⟩,⟨[fr28,fr38,fr2,fr30,fr55,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr15],[-895999459,1550793664,3476179220,224137820,55813552,400,1570760100,2017608176,1207656048,111324920,194627668,19161812,1566939608,1733825524,1400753668,558135520,4]⟩,⟨[fr28,fr38,fr2,fr30,fr57,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr15],[-9855994049,15384323744,42703055580,2465516020,446508416,4400,24534122860,22193689936,20819046048,1224574120,2140904348,210779932,17236335688,167440656,19072080764,15408290348,44]⟩,⟨[fr28,fr38,fr2,fr30,fr58,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr15],[-2687998377,4652380992,10428537660,672413460,27906776,1200,4712280300,6052824528,4181103664,333974760,583883004,57485436,4700818824,5201476572,4202261004,1116271040,12]⟩,⟨[fr28,fr38,fr2,fr30,fr59,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr15],[-2687998377,4652380992,11544808700,672413460,13953388,1200,6944822380,6052824528,5297374704,333974760,583883004,57485436,4700818824,5201476572,4202261004,558135520,12]⟩,⟨[fr28,fr1,fr2,fr30,fr63,fr71,fr7,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr53,fr56,fr15],[-4479997295,4913374630,12417605380,1120689100,154985492,124082268,2000,16435353360,556624600,973138340,95809060,2921323410,8669127620,2090393710,5272322960,1765604170,20]⟩,⟨[fr28,fr38,fr21,fr2,fr30,fr55,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr15],[-895999459,343137616,1207656048,3476179220,224137820,55813552,400,1570760100,2017608176,111324920,194627668,19161812,1566939608,1733825524,1400753668,558135520,4]⟩,⟨[fr28,fr21,fr2,fr30,fr57,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr15],[-9855994049,15384323744,42703055580,2465516020,446508416,4400,24534122860,22193689936,5434722304,1224574120,2140904348,210779932,17236335688,167440656,19072080764,15408290348,44]⟩,⟨[fr28,fr38,fr21,fr2,fr30,fr58,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr15],[-2687998377,471277328,4181103664,10428537660,672413460,27906776,1200,4712280300,6052824528,333974760,583883004,57485436,4700818824,5201476572,4202261004,1116271040,12]⟩,⟨[fr28,fr21,fr2,fr30,fr64,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr37,fr15],[-9855994049,15384323744,37268333276,2465516020,446508416,4400,13664678252,22193689936,1224574120,2140904348,210779932,17236335688,167440656,19072080764,15408290348,5434722304,44]⟩,⟨[fr28,fr1,fr2,fr30,fr65,fr7,fr32,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr53,fr56,fr15],[-111999932375,140196495830,293078004420,28017227500,868106504,50000,393362494080,13915615000,24328458500,2395226500,55670955170,1768054976,216728190500,34897712670,176168658240,70979348570,500]⟩,⟨[fr28,fr21,fr2,fr30,fr57,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr37,fr15],[-9855994049,15384323744,37268333276,2465516020,446508416,4400,13664678252,22193689936,1224574120,2140904348,210779932,17236335688,167440656,19072080764,15408290348,5434722304,44]⟩,⟨[fr28,fr1,fr2,fr30,fr66,fr7,fr32,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr53,fr56,fr15],[-58239964835,63873870190,161428869940,14568958300,217026626,26000,208541786840,7236119800,12650798420,1245517780,37977204330,1023561368,112698659060,27175118230,90565974480,39860823370,260]⟩,⟨[fr28,fr1,fr38,fr30,fr5,fr6,fr11,fr12,fr16,fr34,fr17,fr42,fr70,fr14,fr44,fr46,fr15],[-4315179805,10088040880,14485878260,1120689100,8039230130,830929700,4506685680,556624600,2000,95809060,973138340,32963498,229622513,8669127620,17875348570,1581767785,20]⟩,⟨[fr28,fr2,fr30,fr60,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr53,fr15],[-4479997295,20271455300,1120689100,196346248,2000,1954025620,21669052560,3033758280,556624600,973138340,95809060,7834698040,82721512,8669127620,7003768340,7753968320,20]⟩,⟨[fr28,fr38,fr2,fr30,fr57,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr15],[-4479997295,7753968320,20171573700,1120689100,195347432,2000,13435155700,10088040880,10642898280,556624600,973138340,95809060,7834698040,83720328,8669127620,7003768340,20]⟩,⟨[fr28,fr1,fr2,fr30,fr63,fr7,fr32,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr53,fr56,fr15],[-4479997295,4913374630,12417605380,1120689100,196346248,2000,16848960920,556624600,973138340,95809060,2921323410,82721512,8669127620,2090393710,7753968320,3833641970,20]⟩,⟨[fr28,fr21,fr2,fr30,fr57,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr15],[-4479997295,7753968320,20171573700,1120689100,195347432,2000,13435155700,10088040880,2888929960,556624600,973138340,95809060,7834698040,83720328,8669127620,7003768340,20]⟩,⟨[fr28,fr21,fr2,fr30,fr64,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr15],[-4479997295,7753968320,20171573700,1120689100,195347432,2000,13435155700,10088040880,2888929960,556624600,973138340,95809060,7834698040,83720328,8669127620,7003768340,20]⟩,⟨[fr28,fr1,fr2,fr30,fr65,fr7,fr32,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr53,fr56,fr15],[-85119948605,105134892850,224153727340,21293092900,589038744,38000,315221601280,10575867400,18489628460,1820372140,43724369910,1768054976,164713424780,27936705610,147325398080,65967078750,380]⟩,⟨[fr28,fr1,fr2,fr30,fr66,fr7,fr32,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr53,fr56,fr15],[-22399986475,24566873150,62088026900,5603445500,73629843,10000,84735670220,2783123000,4865691700,479045300,14606617050,511780684,43345638100,10451968550,38769841600,18677344230,100]⟩]
private theorem frk16001:FQ.allOk 16 frc16001=true:=by decide +kernel
@[reducible] private noncomputable def frc16002:List FQ.C:=[⟨[fr28,fr1,fr38,fr2,fr30,fr5,fr6,fr11,fr12,fr16,fr34,fr17,fr72,fr14,fr44,fr46,fr15],[-895999459,2017608176,2642443452,127366100,224137820,1091649788,166185940,901337136,111324920,400,19161812,194627668,55813552,1733825524,3906948640,427237908,4]⟩,⟨[fr74,fr29,fr1,fr38,fr40,fr2,fr30,fr7,fr23,fr32,fr41,fr12,fr75,fr76,fr35,fr14,fr15],[-893490027,70080619,942487617,1044242357,277813044,5693664708,224137820,400,7661968047,1080139423,2464484330,111324920,194627668,19161812,41546485,1733825524,4]⟩,⟨[fr74,fr1,fr38,fr2,fr30,fr7,fr23,fr32,fr12,fr75,fr76,fr35,fr42,fr43,fr14,fr37,fr15],[-2960792557,4077621549,4814661927,6615286342,672413460,1200,5403301697,1975202979,333974760,583883004,57485436,124639455,70080619,1674406560,5201476572,8798829518,12]⟩,⟨[fr74,fr1,fr38,fr30,fr5,fr6,fr7,fr11,fr12,fr75,fr76,fr42,fr14,fr44,fr45,fr46,fr15],[-1393550138,1513206132,2172881739,168103365,172583211,124639455,300,676002852,83493690,145970751,14371359,27906776,1300369143,3025736055,3444337695,294670796,3]⟩,⟨[fr74,fr21,fr2,fr30,fr7,fr23,fr32,fr41,fr12,fr75,fr76,fr50,fr51,fr14,fr52,fr44,fr15],[-895999459,1550793664,5708721300,224137820,400,4919573220,901337136,494065664,111324920,194627668,19161812,1566939608,55813552,1733825524,1400753668,558135520,4]⟩,⟨[fr74,fr1,fr38,fr2,fr30,fr6,fr7,fr23,fr11,fr12,fr75,fr76,fr61,fr14,fr44,fr46,fr15],[-895999459,3133879216,434522624,1243637140,224137820,166185940,400,2257163332,3133879216,111324920,194627668,19161812,55813552,1733825524,1674406560,402616656,4]⟩,⟨[fr74,fr38,fr21,fr49,fr2,fr30,fr7,fr23,fr32,fr12,fr75,fr76,fr50,fr69,fr14,fr52,fr15],[-895999459,1180340896,370452768,837203280,4034314740,224137820,400,2687031140,1180404896,111324920,194627668,19161812,1566939608,55813552,1733825524,1400753668,4]⟩,⟨[fr74,fr1,fr38,fr30,fr5,fr6,fr7,fr11,fr12,fr75,fr76,fr42,fr70,fr14,fr44,fr46,fr15],[-4315179805,10088040880,14485878260,1120689100,8039230130,830929700,2000,4506685680,556624600,973138340,95809060,32963498,229622513,8669127620,17875348570,1581767785,20]⟩,⟨[fr74,fr1,fr38,fr2,fr30,fr5,fr6,fr7,fr11,fr12,fr75,fr76,fr72,fr14,fr44,fr46,fr15],[-895999459,2017608176,2642443452,127366100,224137820,1091649788,166185940,400,901337136,111324920,194627668,19161812,55813552,1733825524,3906948640,427237908,4]⟩,⟨[fr29,fr1,fr38,fr2,fr30,fr7,fr31,fr23,fr32,fr12,fr78,fr75,fr79,fr35,fr14,fr37,fr15],[70080619,1359207183,1044242357,2812460812,224137820,400,277813044,2455186343,663419857,111324920,19161812,194627668,893490027,41546485,1733825524,2881203896,4]⟩,⟨[fr1,fr38,fr2,fr30,fr7,fr23,fr32,fr12,fr78,fr75,fr79,fr35,fr42,fr43,fr14,fr37,fr15],[4077621549,4814661927,6615286342,672413460,1200,5403301697,1975202979,333974760,57485436,583883004,2960792557,124639455,70080619,1674406560,5201476572,8798829518,12]⟩,⟨[fr1,fr38,fr30,fr5,fr6,fr7,fr11,fr12,fr78,fr75,fr79,fr42,fr14,fr44,fr45,fr46,fr15],[1513206132,2172881739,168103365,172583211,124639455,300,676002852,83493690,14371359,145970751,1393550138,27906776,1300369143,3025736055,3444337695,294670796,3]⟩,⟨[fr21,fr2,fr30,fr7,fr23,fr32,fr41,fr12,fr78,fr75,fr50,fr79,fr51,fr14,fr52,fr44,fr15],[1550793664,5708721300,224137820,400,4919573220,901337136,494065664,111324920,19161812,194627668,1566939608,895999459,55813552,1733825524,1400753668,558135520,4]⟩,⟨[fr1,fr38,fr2,fr30,fr6,fr7,fr23,fr11,fr12,fr78,fr75,fr79,fr61,fr14,fr44,fr46,fr15],[3133879216,434522624,1243637140,224137820,166185940,400,2257163332,3133879216,111324920,19161812,194627668,895999459,55813552,1733825524,1674406560,402616656,4]⟩,⟨[fr38,fr21,fr49,fr2,fr30,fr7,fr23,fr32,fr12,fr78,fr75,fr50,fr79,fr69,fr14,fr52,fr15],[1180340896,370452768,837203280,4034314740,224137820,400,2687031140,1180404896,111324920,19161812,194627668,1566939608,895999459,55813552,1733825524,1400753668,4]⟩,⟨[fr1,fr38,fr30,fr5,fr6,fr7,fr11,fr12,fr78,fr75,fr79,fr42,fr70,fr14,fr44,fr46,fr15],[10088040880,14485878260,1120689100,8039230130,830929700,2000,4506685680,556624600,95809060,973138340,4315179805,32963498,229622513,8669127620,17875348570,1581767785,20]⟩,⟨[fr1,fr38,fr2,fr30,fr5,fr6,fr7,fr11,fr12,fr78,fr75,fr79,fr72,fr14,fr44,fr46,fr15],[2017608176,2642443452,127366100,224137820,1091649788,166185940,400,901337136,111324920,19161812,194627668,895999459,55813552,1733825524,3906948640,427237908,4]⟩,⟨[fr88,fr89,fr90,fr21,fr80,fr91,fr5,fr6,fr8,fr13,fr16,fr92,fr93,fr14,fr85,fr46,fr94],[4790453,48656917,2,1539605228,193492765,56034455,1373080944,41546485,100,27906776,1035583443,783469806,27831230,433456379,589977039,1373425849,1]⟩,⟨[fr88,fr90,fr21,fr80,fr91,fr95,fr6,fr8,fr13,fr16,fr96,fr50,fr92,fr93,fr14,fr46,fr94],[19161812,786636060,666097136,3119750628,224137820,2031345,159121646,400,111627104,5715605876,194627668,7064294,3920515276,111324920,947189464,5493703396,4]⟩,⟨[fr28,fr90,fr21,fr80,fr91,fr6,fr8,fr13,fr16,fr101,fr96,fr50,fr92,fr93,fr14,fr46,fr94],[55454091,786636060,666097136,3119750628,224137820,159121646,400,111627104,5715605876,19161812,194627668,7064294,3920515276,111324920,947189464,5493703396,4]⟩,⟨[fr28,fr104,fr90,fr21,fr80,fr91,fr6,fr8,fr13,fr101,fr96,fr105,fr50,fr92,fr14,fr46,fr94],[55454091,-111324920,786636060,666097136,3119750628,224137820,159121646,400,111627104,19161812,194627668,5715605876,7064294,3920515276,947189464,5493703396,4]⟩,⟨[fr28,fr106,fr90,fr21,fr80,fr91,fr6,fr8,fr13,fr101,fr96,fr107,fr50,fr92,fr14,fr46,fr94],[166362273,-17035492708,2359908180,1998291408,9359251884,672413460,477364938,1200,334881312,57485436,583883004,111324920,21192882,11761545828,2841568392,16481110188,12]⟩,⟨[fr28,fr90,fr108,fr80,fr91,fr6,fr8,fr13,fr101,fr96,fr50,fr109,fr110,fr92,fr14,fr46,fr94],[55454091,786636060,666097136,3119750628,224137820,159121646,400,111627104,19161812,194627668,7064294,5604280956,111324920,3920515276,947189464,6159800532,4]⟩,⟨[fr113,fr90,fr21,fr80,fr5,fr6,fr8,fr9,fr13,fr96,fr114,fr115,fr93,fr14,fr116,fr46,fr94],[1795090600,786636060,651968548,3133879216,3906386688,166185940,400,224137820,111627104,194627668,2031345,19161812,111324920,947189464,2125424676,3698612796,4]⟩]
private theorem frk16002:FQ.allOk 16 frc16002=true:=by decide +kernel
@[reducible] private noncomputable def frc16003:List FQ.C:=[⟨[fr142,fr148,fr3,fr5,fr6,fr8,fr12,fr13,fr149,fr146,fr140,fr14,fr150,fr85,fr56,fr151,fr94],[559187399,-337842939,783448804,423452761,41546485,100,27831230,27906776,56034455,48656917,4790453,433456381,1733098001,21000,589977045,589956045,1]⟩,⟨[fr142,fr152,fr90,fr6,fr8,fr23,fr12,fr13,fr126,fr149,fr146,fr140,fr27,fr14,fr153,fr46,fr94],[1118374798,2940386457,337863939,83092970,200,2027591394,55662460,55813552,1035582910,112068910,97313834,9580906,1368631478,529048823,1566939608,2746851698,2]⟩,⟨[fr142,fr148,fr154,fr90,fr6,fr8,fr12,fr13,fr149,fr146,fr140,fr14,fr150,fr153,fr46,fr56,fr94],[559187399,55454091,813604535,196659015,41546485,100,27831230,27906776,56034455,48656917,4790453,236797366,946461941,783469804,393297030,980128819,1]⟩,⟨[fr142,fr158,fr90,fr5,fr6,fr8,fr12,fr13,fr161,fr126,fr149,fr146,fr140,fr14,fr153,fr46,fr94],[1118374798,1892923882,337863939,1571754979,83092970,200,55662460,55813552,1960257638,55454091,112068910,97313834,9580906,529048823,1566939608,786594060,2]⟩,⟨[fr28,fr29,fr1,fr21,fr40,fr2,fr30,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr35,fr14,fr269],[-894354880,69863969,935437907,1047747391,278524664,5710607276,226092912,400,7688042249,1074234633,1432551339,131026160,190889524,21294248,41732139,1742582072,4]⟩,⟨[fr28,fr29,fr1,fr21,fr40,fr2,fr30,fr23,fr32,fr41,fr12,fr16,fr34,fr17,fr35,fr14,fr269],[-894354880,69863969,935437907,1047747391,278524664,5710607276,226092912,7688042249,1074234633,1432551339,131026160,400,21294248,190889524,41732139,1742582072,4]⟩,⟨[fr28,fr1,fr38,fr2,fr30,fr7,fr23,fr32,fr12,fr33,fr34,fr35,fr42,fr43,fr14,fr37,fr269],[-2962520516,4059674709,4819977429,6621101456,678278736,1200,5390569243,1963755639,393078480,572668572,63882744,125196417,69863969,1673941620,5227746216,8839572388,12]⟩,⟨[fr28,fr1,fr38,fr2,fr30,fr23,fr32,fr12,fr16,fr34,fr17,fr35,fr42,fr43,fr14,fr37,fr269],[-2962520516,4059674709,4819977429,6621101456,678278736,5390569243,1963755639,393078480,1200,63882744,572668572,125196417,69863969,1673941620,5227746216,8839572388,12]⟩,⟨[fr28,fr1,fr38,fr30,fr5,fr6,fr7,fr11,fr12,fr33,fr34,fr42,fr14,fr44,fr45,fr46,fr269],[-5578052837,6023430348,8744099820,678278736,715403748,500785668,1200,2675547108,393078480,572668572,63882744,111596108,5227746216,12126758784,13800700404,1150544816,12]⟩,⟨[fr28,fr1,fr38,fr30,fr5,fr6,fr11,fr12,fr16,fr34,fr17,fr42,fr14,fr44,fr45,fr46,fr269],[-5578052837,6023430348,8744099820,678278736,715403748,500785668,2675547108,393078480,1200,63882744,572668572,111596108,5227746216,12126758784,13800700404,1150544816,12]⟩,⟨[fr28,fr38,fr49,fr2,fr30,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr51,fr14,fr52,fr53,fr269],[-1790572184,499124094,752728357,9926932382,452185824,800,4260426354,6273805303,262052320,381779048,42588496,3123771196,111596108,3485164144,2789914084,2621417794,8]⟩,⟨[fr28,fr38,fr2,fr30,fr54,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr269],[-447643046,780135472,2858097274,113046456,27899027,200,2473189394,445924518,2287174842,65513080,95444762,10647124,780942799,871291036,697478521,278990270,2]⟩,⟨[fr28,fr21,fr2,fr30,fr55,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr56,fr269],[-447643046,780135472,1742136194,113046456,27899027,200,799247774,837002808,65513080,95444762,10647124,780942799,871291036,697478521,278990270,166902250,2]⟩,⟨[fr28,fr21,fr49,fr2,fr30,fr57,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr269],[-447643046,780135472,418485405,2021126464,113046456,27899027,200,1357228314,585419653,670068560,65513080,95444762,10647124,780942799,871291036,697478521,2]⟩,⟨[fr28,fr21,fr2,fr30,fr58,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr56,fr269],[-2685858276,4680812832,10452817164,678278736,27899027,1200,4795486644,5579997388,393078480,572668572,63882744,4685656794,5227746216,4184871126,1115961080,443432960,12]⟩,⟨[fr28,fr21,fr2,fr30,fr59,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr269],[-5371716552,9361625664,23137556488,1356557472,27899027,2400,14054817608,12046860696,1345056240,786156960,1145337144,127765488,9371313588,10455492432,8369742252,1115961080,24]⟩,⟨[fr28,fr21,fr2,fr30,fr23,fr32,fr41,fr12,fr16,fr34,fr17,fr50,fr51,fr14,fr52,fr44,fr269],[-447643046,780135472,2858097274,113046456,2473189394,445924518,251583155,65513080,200,10647124,95444762,780942799,27899027,871291036,697478521,278990270,2]⟩,⟨[fr28,fr1,fr2,fr30,fr60,fr7,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr53,fr62,fr269],[-8952860920,609542850,37116137400,2260929120,307407939,4000,39514366390,1310261600,1908895240,212942480,15009313130,250572601,17425820720,13340027570,10591257420,571244875,40]⟩,⟨[fr28,fr1,fr2,fr30,fr63,fr7,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr53,fr62,fr269],[-8952860920,9831781020,24819819840,2260929120,307407939,4000,36440287000,1310261600,1908895240,212942480,5787074960,250572601,17425820720,4117789400,10591257420,9793483045,40]⟩,⟨[fr28,fr1,fr2,fr30,fr64,fr7,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr53,fr62,fr269],[-17905721840,19663562040,49639639680,4521858240,307407939,8000,66732415220,2620523200,3817790480,425884960,11574149920,808553141,34851641440,8235578800,15034356060,21124005785,80]⟩,⟨[fr28,fr1,fr2,fr30,fr65,fr7,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr53,fr62,fr269],[-58193595980,70054735410,155180670180,14696039280,307407939,26000,227639627330,8516700400,12407819060,1384126120,31467828460,1782425876,113267834680,20617472320,65769093840,61352080250,260]⟩,⟨[fr28,fr1,fr2,fr30,fr66,fr7,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr53,fr62,fr269],[-125340052880,137644934280,347477477760,31653007680,307407939,56000,497867700440,18343662400,26724533360,2981194720,81019049440,4122832292,243961490080,57649051600,135981286320,140182842020,560]⟩,⟨[fr28,fr21,fr2,fr30,fr54,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr269],[-447643046,780135472,2858097274,113046456,27899027,200,2473189394,445924518,1507039370,65513080,95444762,10647124,780942799,871291036,697478521,278990270,2]⟩,⟨[fr28,fr21,fr2,fr30,fr55,fr67,fr7,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr62,fr269],[-22382152300,31014295860,71121854220,5652322800,995327463,399623887,10000,58187730640,3275654000,4772238100,532356200,39047139950,43564551800,34873926050,21941991240,24330067980,100]⟩]
private theorem frk16003:FQ.allOk 16 frc16003=true:=by decide +kernel
@[reducible] private noncomputable def frc16004:List FQ.C:=[⟨[fr28,fr21,fr2,fr30,fr57,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr61,fr14,fr52,fr62,fr269],[-895286092,1002290404,3484272388,226092912,27899027,400,1040515008,2565790656,131026160,190889524,21294248,1561885598,27899027,1742582072,1394957042,473299635,4]⟩,⟨[fr28,fr21,fr2,fr30,fr58,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr62,fr269],[-2685858276,4680812832,10452817164,678278736,27899027,1200,4795486644,6023430348,393078480,572668572,63882744,4685656794,5227746216,4184871126,1115961080,443432960,12]⟩,⟨[fr28,fr1,fr2,fr30,fr5,fr6,fr7,fr23,fr11,fr12,fr33,fr34,fr61,fr14,fr68,fr46,fr269],[-447643046,1561885598,626175114,113046456,614815878,83464278,200,910961338,1561885598,65513080,95444762,10647124,27899027,871291036,836970810,418453407,2]⟩,⟨[fr28,fr1,fr38,fr2,fr30,fr6,fr23,fr11,fr12,fr16,fr34,fr17,fr61,fr14,fr44,fr46,fr269],[-447643046,1561885598,222154932,626175114,113046456,83464278,1133116270,1561885598,65513080,200,10647124,95444762,27899027,871291036,836970810,196298475,2]⟩,⟨[fr28,fr38,fr21,fr49,fr2,fr30,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr69,fr14,fr52,fr269],[-447643046,585387655,194747817,418485405,2021126464,113046456,200,1357228314,585419653,65513080,95444762,10647124,780942799,27899027,871291036,697478521,2]⟩,⟨[fr28,fr38,fr21,fr49,fr2,fr30,fr23,fr32,fr12,fr16,fr34,fr17,fr50,fr69,fr14,fr52,fr269],[-447643046,585387655,194747817,418485405,2021126464,113046456,1357228314,585419653,65513080,200,10647124,95444762,780942799,27899027,871291036,697478521,2]⟩,⟨[fr28,fr2,fr30,fr60,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr53,fr269],[-17905721840,84255178840,4521858240,865388479,8000,12596184660,80247818480,18937095635,2620523200,3817790480,425884960,31237711960,250572601,34851641440,27899140840,28699692870,80]⟩,⟨[fr28,fr38,fr2,fr30,fr55,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr269],[-447643046,780135472,1742136194,113046456,27899027,200,799247774,1003905058,613233222,65513080,95444762,10647124,780942799,871291036,697478521,278990270,2]⟩,⟨[fr28,fr38,fr2,fr30,fr57,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr269],[-4924073506,7744519382,21395420294,1243511016,223192216,2200,12418599024,11042955638,10511934087,720643880,1049892382,117118364,8590370789,83697081,9584201396,7672263731,22]⟩,⟨[fr28,fr38,fr2,fr30,fr58,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr269],[-2685858276,4680812832,10452817164,678278736,27899027,1200,4795486644,6023430348,4237379872,393078480,572668572,63882744,4685656794,5227746216,4184871126,1115961080,12]⟩,⟨[fr28,fr38,fr2,fr30,fr59,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr269],[-5371716552,9361625664,23137556488,1356557472,27899027,2400,14054817608,12046860696,10706681904,786156960,1145337144,127765488,9371313588,10455492432,8369742252,1115961080,24]⟩,⟨[fr28,fr1,fr2,fr30,fr63,fr71,fr7,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr53,fr56,fr269],[-8952860920,9831781020,24819819840,2260929120,307407939,250572601,4000,32911118980,1310261600,1908895240,212942480,5787074960,17425820720,4117789400,10591257420,3529168020,40]⟩,⟨[fr28,fr38,fr21,fr2,fr30,fr55,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr269],[-447643046,166902250,613233222,1742136194,113046456,27899027,200,799247774,1003905058,65513080,95444762,10647124,780942799,871291036,697478521,278990270,2]⟩,⟨[fr28,fr21,fr2,fr30,fr57,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr269],[-4924073506,7744519382,21395420294,1243511016,223192216,2200,12418599024,11042955638,2767414705,720643880,1049892382,117118364,8590370789,83697081,9584201396,7672263731,22]⟩,⟨[fr28,fr38,fr21,fr2,fr30,fr58,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr14,fr52,fr44,fr269],[-2685858276,443432960,4237379872,10452817164,678278736,27899027,1200,4795486644,6023430348,393078480,572668572,63882744,4685656794,5227746216,4184871126,1115961080,12]⟩,⟨[fr28,fr21,fr2,fr30,fr64,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr37,fr269],[-4924073506,7744519382,18628005589,1243511016,223192216,2200,6883769614,11042955638,720643880,1049892382,117118364,8590370789,83697081,9584201396,7672263731,2767414705,22]⟩,⟨[fr28,fr1,fr2,fr30,fr65,fr7,fr32,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr53,fr56,fr269],[-111910761500,140205032330,292939978420,28261614000,865388479,50000,393822973080,16378270000,23861190500,2661781000,55030667420,1782425876,217822759000,34164597920,177209609240,71367477570,500]⟩,⟨[fr28,fr21,fr2,fr30,fr57,fr7,fr23,fr32,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr37,fr269],[-4924073506,7744519382,18628005589,1243511016,223192216,2200,6883769614,11042955638,720643880,1049892382,117118364,8590370789,83697081,9584201396,7672263731,2767414705,22]⟩,⟨[fr28,fr1,fr2,fr30,fr66,fr7,fr32,fr12,fr33,fr34,fr50,fr70,fr14,fr52,fr53,fr56,fr269],[-232774383920,255626306520,645315315840,58784157120,865388479,104000,835074932020,34066801600,49631276240,5536504480,150463948960,4122832292,453071338720,107062524400,364442122520,160213636660,1040]⟩,⟨[fr28,fr1,fr38,fr30,fr5,fr6,fr11,fr12,fr16,fr34,fr17,fr42,fr70,fr14,fr44,fr46,fr269],[-64697527070,150585758700,218602495500,16956968400,121390346730,12519641700,66888677700,9826962000,30000,1597068600,14316714300,489785966,3450175101,130693655400,268667218590,23013328565,300]⟩,⟨[fr28,fr2,fr30,fr60,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr53,fr269],[-13429291380,60685658120,3391393680,586398209,6000,5688549480,65197315880,8878153955,1965392400,2863342860,319413720,23428283970,250572601,26138731080,20924355630,23404064160,60]⟩,⟨[fr28,fr38,fr2,fr30,fr57,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr269],[-4476430460,7801354720,20211264640,1130464560,195293189,2000,13572283140,10039050580,10735671675,655130800,954447620,106471240,7809427990,83697081,8712910360,6974785210,20]⟩,⟨[fr28,fr1,fr2,fr30,fr63,fr7,fr32,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr53,fr56,fr269],[-13429291380,14747671530,37229729760,3391393680,586398209,6000,50619541475,1965392400,2863342860,319413720,8680612440,250572601,26138731080,6176684100,23404064160,11558067055,60]⟩,⟨[fr28,fr21,fr2,fr30,fr57,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr269],[-4476430460,7801354720,20211264640,1130464560,195293189,2000,13572283140,10039050580,2934316955,655130800,954447620,106471240,7809427990,83697081,8712910360,6974785210,20]⟩]
private theorem frk16004:FQ.allOk 16 frc16004=true:=by decide +kernel
@[reducible] private noncomputable def frc16005:List FQ.C:=[⟨[fr28,fr21,fr2,fr30,fr64,fr7,fr23,fr32,fr41,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr269],[-4476430460,7801354720,20211264640,1130464560,195293189,2000,13572283140,10039050580,2934316955,655130800,954447620,106471240,7809427990,83697081,8712910360,6974785210,20]⟩,⟨[fr28,fr1,fr2,fr30,fr65,fr7,fr32,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr53,fr56,fr269],[-85052178740,105129883870,224060324300,21478826640,586398209,38000,315703777600,12447485200,18134504780,2022953560,43249247940,1782425876,165545296840,27391035120,148225739680,66359778910,380]⟩,⟨[fr28,fr1,fr2,fr30,fr66,fr7,fr32,fr12,fr33,fr34,fr50,fr72,fr14,fr52,fr53,fr56,fr269],[-179057218400,196635620400,496396396800,45218582400,586398209,80000,678836541060,26205232000,38177904800,4258849600,115741499200,4122832292,348516414400,82355788000,312054188800,150198239340,800]⟩,⟨[fr28,fr1,fr38,fr2,fr30,fr5,fr6,fr11,fr12,fr16,fr34,fr17,fr72,fr14,fr44,fr46,fr269],[-447643046,1003905058,1320960822,68194574,113046456,540825350,83464278,445924518,65513080,200,10647124,95444762,27899027,871291036,1952931890,213453665,2]⟩,⟨[fr74,fr29,fr1,fr38,fr40,fr2,fr30,fr7,fr23,fr32,fr41,fr12,fr75,fr76,fr35,fr14,fr269],[-894354880,69863969,935437907,1047747391,278524664,5710607276,226092912,400,7688042249,1074234633,2480298730,131026160,190889524,21294248,41732139,1742582072,4]⟩,⟨[fr74,fr1,fr38,fr2,fr30,fr7,fr23,fr32,fr12,fr75,fr76,fr35,fr42,fr43,fr14,fr37,fr269],[-2962520516,4059674709,4819977429,6621101456,678278736,1200,5390569243,1963755639,393078480,572668572,63882744,125196417,69863969,1673941620,5227746216,8839572388,12]⟩,⟨[fr74,fr1,fr38,fr30,fr5,fr6,fr7,fr11,fr12,fr75,fr76,fr42,fr14,fr44,fr45,fr46,fr269],[-5578052837,6023430348,8744099820,678278736,715403748,500785668,1200,2675547108,393078480,572668572,63882744,111596108,5227746216,12126758784,13800700404,1150544816,12]⟩,⟨[fr74,fr21,fr2,fr30,fr7,fr23,fr32,fr41,fr12,fr75,fr76,fr50,fr51,fr14,fr52,fr44,fr269],[-447643046,780135472,2858097274,113046456,200,2473189394,445924518,251583155,65513080,95444762,10647124,780942799,27899027,871291036,697478521,278990270,2]⟩,⟨[fr74,fr1,fr38,fr2,fr30,fr6,fr7,fr23,fr11,fr12,fr75,fr76,fr61,fr14,fr44,fr46,fr269],[-447643046,1561885598,222154932,626175114,113046456,83464278,200,1133116270,1561885598,65513080,95444762,10647124,27899027,871291036,836970810,196298475,2]⟩,⟨[fr74,fr38,fr21,fr49,fr2,fr30,fr7,fr23,fr32,fr12,fr75,fr76,fr50,fr69,fr14,fr52,fr269],[-447643046,585387655,194747817,418485405,2021126464,113046456,200,1357228314,585419653,65513080,95444762,10647124,780942799,27899027,871291036,697478521,2]⟩,⟨[fr74,fr1,fr38,fr30,fr5,fr6,fr7,fr11,fr12,fr75,fr76,fr42,fr70,fr14,fr44,fr46,fr269],[-64697527070,150585758700,218602495500,16956968400,121390346730,12519641700,30000,66888677700,9826962000,14316714300,1597068600,489785966,3450175101,130693655400,268667218590,23013328565,300]⟩,⟨[fr74,fr1,fr38,fr2,fr30,fr5,fr6,fr7,fr11,fr12,fr75,fr76,fr72,fr14,fr44,fr46,fr269],[-447643046,1003905058,1320960822,68194574,113046456,540825350,83464278,200,445924518,65513080,95444762,10647124,27899027,871291036,1952931890,213453665,2]⟩,⟨[fr29,fr1,fr38,fr2,fr30,fr7,fr31,fr23,fr32,fr12,fr78,fr75,fr79,fr35,fr14,fr37,fr269],[69863969,1353224903,1047747391,2812521550,226092912,400,278524664,2448920125,656447637,131026160,21294248,190889524,894354880,41732139,1742582072,2898085726,4]⟩,⟨[fr1,fr38,fr2,fr30,fr7,fr23,fr32,fr12,fr78,fr75,fr79,fr35,fr42,fr43,fr14,fr37,fr269],[4059674709,4819977429,6621101456,678278736,1200,5390569243,1963755639,393078480,63882744,572668572,2962520516,125196417,69863969,1673941620,5227746216,8839572388,12]⟩,⟨[fr1,fr38,fr30,fr5,fr6,fr7,fr11,fr12,fr78,fr75,fr79,fr42,fr14,fr44,fr45,fr46,fr269],[6023430348,8744099820,678278736,715403748,500785668,1200,2675547108,393078480,63882744,572668572,5578052837,111596108,5227746216,12126758784,13800700404,1150544816,12]⟩,⟨[fr21,fr2,fr30,fr7,fr23,fr32,fr41,fr12,fr78,fr75,fr50,fr79,fr51,fr14,fr52,fr44,fr269],[780135472,2858097274,113046456,200,2473189394,445924518,251583155,65513080,10647124,95444762,780942799,447643046,27899027,871291036,697478521,278990270,2]⟩,⟨[fr1,fr38,fr2,fr30,fr6,fr7,fr23,fr11,fr12,fr78,fr75,fr79,fr61,fr14,fr44,fr46,fr269],[1561885598,222154932,626175114,113046456,83464278,200,1133116270,1561885598,65513080,10647124,95444762,447643046,27899027,871291036,836970810,196298475,2]⟩,⟨[fr38,fr21,fr49,fr2,fr30,fr7,fr23,fr32,fr12,fr78,fr75,fr50,fr79,fr69,fr14,fr52,fr269],[585387655,194747817,418485405,2021126464,113046456,200,1357228314,585419653,65513080,10647124,95444762,780942799,447643046,27899027,871291036,697478521,2]⟩,⟨[fr1,fr38,fr30,fr5,fr6,fr7,fr11,fr12,fr78,fr75,fr79,fr42,fr70,fr14,fr44,fr46,fr269],[150585758700,218602495500,16956968400,121390346730,12519641700,30000,66888677700,9826962000,1597068600,14316714300,64697527070,489785966,3450175101,130693655400,268667218590,23013328565,300]⟩,⟨[fr1,fr38,fr2,fr30,fr5,fr6,fr7,fr11,fr12,fr78,fr75,fr79,fr72,fr14,fr44,fr46,fr269],[1003905058,1320960822,68194574,113046456,540825350,83464278,200,445924518,65513080,10647124,95444762,447643046,27899027,871291036,1952931890,213453665,2]⟩,⟨[fr88,fr89,fr90,fr21,fr108,fr80,fr91,fr5,fr6,fr8,fr13,fr16,fr92,fr93,fr14,fr85,fr270],[5323562,47722381,7,170705396,1373009626,188864993,56523228,1377069459,41732139,100,27899027,1034308891,780942806,32756540,435645511,592077806,1]⟩,⟨[fr88,fr90,fr108,fr91,fr95,fr5,fr8,fr41,fr13,fr16,fr96,fr50,fr92,fr93,fr14,fr189,fr270],[31941372,1184155654,5658857642,339139368,9704617,4658984264,600,2579200114,167394162,8574164570,286334286,250392834,5869812448,196539240,1429717454,4184871126,6]⟩,⟨[fr28,fr90,fr108,fr91,fr5,fr8,fr41,fr13,fr16,fr101,fr96,fr50,fr92,fr93,fr14,fr189,fr270],[86119499,1184155654,5658857642,339139368,4658984264,600,2579200114,167394162,8574164570,31941372,286334286,250392834,5869812448,196539240,1429717454,4184871126,6]⟩,⟨[fr28,fr104,fr90,fr108,fr91,fr5,fr8,fr41,fr13,fr101,fr96,fr105,fr50,fr92,fr14,fr189,fr270],[86119499,-196539240,1184155654,5658857642,339139368,4658984264,600,2579200114,167394162,31941372,286334286,8574164570,250392834,5869812448,1429717454,4184871126,6]⟩]
private theorem frk16005:FQ.allOk 16 frc16005=true:=by decide +kernel
@[reducible] private noncomputable def frc16006:List FQ.C:=[⟨[fr28,fr106,fr90,fr108,fr91,fr5,fr8,fr41,fr13,fr101,fr96,fr107,fr50,fr92,fr14,fr189,fr270],[86119499,-8508651490,1184155654,5658857642,339139368,4658984264,600,2579200114,167394162,31941372,286334286,65513080,250392834,5869812448,1429717454,4184871126,6]⟩,⟨[fr28,fr90,fr108,fr91,fr5,fr8,fr41,fr13,fr101,fr96,fr50,fr109,fr110,fr92,fr14,fr189,fr270],[86119499,1184155654,5658857642,339139368,4658984264,600,2579200114,167394162,31941372,286334286,250392834,8377625330,196539240,5869812448,1429717454,4184871126,6]⟩,⟨[fr90,fr108,fr22,fr8,fr9,fr41,fr13,fr16,fr96,fr114,fr50,fr115,fr93,fr14,fr116,fr189,fr270],[1184155654,5658857642,10528796712,600,339139368,2579200114,167394162,2704352122,286334286,9704617,250392834,31941372,196539240,11958514166,5869812448,4184871126,6]⟩,⟨[fr142,fr90,fr108,fr5,fr6,fr8,fr11,fr41,fr12,fr13,fr271,fr126,fr149,fr146,fr140,fr14,fr270],[1680999783,505958328,2829428821,2243372633,125196417,300,3526984051,1289600057,98269620,83697081,2934906224,86119499,169569684,143167143,15970686,800978226,3]⟩,⟨[fr187,fr142,fr90,fr108,fr91,fr5,fr6,fr8,fr41,fr12,fr13,fr124,fr75,fr276,fr14,fr153,fr270],[86119499,3361999566,1184155654,5658857642,339139368,10528796712,250392834,600,8449012562,196539240,167394162,286334286,31941372,5869812448,1429717454,4685656794,6]⟩,⟨[fr187,fr142,fr281,fr90,fr80,fr91,fr5,fr8,fr41,fr12,fr13,fr155,fr188,fr124,fr75,fr14,fr270],[86119499,3361999566,5869812448,1184155654,5658857642,339139368,4869939070,600,8238057756,196539240,167394162,973200848,250392834,286334286,31941372,1429717454,6]⟩,⟨[fr199,fr142,fr108,fr91,fr5,fr6,fr8,fr41,fr12,fr13,fr17,fr134,fr209,fr14,fr153,fr283,fr270],[-84326388,560333261,1732580043,56523228,2938955106,41732139,100,1013450209,32756540,27899027,5323562,47722381,1373020626,435645518,780942799,592077827,1]⟩,⟨[fr199,fr142,fr284,fr90,fr108,fr91,fr22,fr6,fr8,fr23,fr41,fr12,fr13,fr17,fr134,fr153,fr270],[517857537,1120666522,2934906224,1373020626,835020716,113046456,501729590,83464278,200,2861943134,1910998536,65513080,55798054,10647124,95444762,1561885598,2]⟩,⟨[fr335,fr336,fr21,fr2,fr337,fr7,fr23,fr41,fr12,fr13,fr338,fr339,fr50,fr43,fr14,fr52,fr332],[-3322830601,1486507428,61618734560,17365347884,200202272,400,89441949192,13378630852,173971300,111254396,44391200,120003260,1486507428,1486507428,1839110852,1331057284,4]⟩,⟨[fr335,fr1,fr38,fr337,fr5,fr6,fr7,fr11,fr12,fr338,fr339,fr42,fr14,fr44,fr45,fr46,fr332],[-2853006169,2790706344,4779809016,300303408,554882958,233175216,600,1121890404,260956950,66586800,180004890,55627198,2758666278,6253634316,7088042286,361185340,6]⟩,⟨[fr335,fr38,fr49,fr2,fr337,fr7,fr23,fr32,fr12,fr338,fr339,fr50,fr51,fr14,fr52,fr53,fr332],[-1812175450,504984418,895309223,9885192522,400404544,800,4235319270,6406869461,347942600,88782400,240006520,2973014856,111254396,3678221704,2662114568,2903162406,8]⟩,⟨[fr335,fr38,fr2,fr337,fr54,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr332],[-906087725,1704073412,5837905484,200202272,55627198,400,5359859284,747926936,4850114336,173971300,44391200,120003260,1486507428,1839110852,1331057284,556271980,4]⟩,⟨[fr335,fr21,fr2,fr337,fr55,fr7,fr23,fr32,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr56,fr332],[-906087725,1704073412,3612817564,200202272,55627198,400,2022227404,1668879940,173971300,44391200,120003260,1486507428,1839110852,1331057284,556271980,191590956,4]⟩,⟨[fr335,fr21,fr49,fr2,fr337,fr57,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr14,fr52,fr332],[-906087725,1704073412,834407970,4169089544,200202272,55627198,400,3134771364,1026062926,1477224984,173971300,44391200,120003260,1486507428,1839110852,1331057284,4]⟩,⟨[fr335,fr21,fr2,fr337,fr58,fr7,fr23,fr32,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr56,fr332],[-2718263175,5112220236,10838452692,600606816,27813599,1200,6066682212,5562911800,521913900,133173600,360009780,4459522284,5517332556,3993171852,1112543960,18500888,12]⟩,⟨[fr335,fr21,fr2,fr337,fr59,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr332],[-5436526350,10224440472,23901993304,1201213632,27813599,2400,16583540264,11162825376,2188086144,1043827800,266347200,720019560,8919044568,11034665112,7986343704,1112543960,24]⟩,⟨[fr335,fr1,fr2,fr337,fr5,fr6,fr7,fr32,fr11,fr12,fr338,fr339,fr61,fr14,fr53,fr62,fr332],[-906087725,2066010924,1387729644,200202272,1077286488,155450144,400,4244635812,1159006992,173971300,44391200,120003260,55627198,1839110852,1668815940,1741347902,4]⟩,⟨[fr335,fr21,fr2,fr337,fr54,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr332],[-906087725,1704073412,5837905484,200202272,55627198,400,5359859284,747926936,3146040924,173971300,44391200,120003260,1486507428,1839110852,1331057284,556271980,4]⟩,⟨[fr335,fr21,fr2,fr337,fr55,fr67,fr7,fr32,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr62,fr332],[-22652193125,32490698280,70098165060,5005056800,885123099,505556851,10000,56622909420,4349282500,1109780000,3000081500,37162685700,45977771300,33276432100,24017936520,25012047940,100]⟩,⟨[fr335,fr21,fr2,fr337,fr57,fr7,fr23,fr32,fr12,fr338,fr339,fr50,fr61,fr14,fr52,fr62,fr332],[-906087725,1147801432,3612817564,200202272,27813599,400,1465955424,2416742876,173971300,44391200,120003260,1486507428,27813599,1839110852,1331057284,330658951,4]⟩,⟨[fr335,fr21,fr2,fr337,fr58,fr7,fr23,fr32,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr62,fr332],[-2718263175,5112220236,10838452692,600606816,27813599,1200,6066682212,5581412688,521913900,133173600,360009780,4459522284,5517332556,3993171852,1112543960,18500888,12]⟩,⟨[fr335,fr1,fr2,fr337,fr5,fr6,fr7,fr23,fr11,fr12,fr338,fr339,fr61,fr14,fr68,fr46,fr332],[-906087725,2973014856,1387729644,200202272,1077286488,155450144,400,1814007864,2973014856,173971300,44391200,120003260,55627198,1839110852,1668815940,834343970,4]⟩,⟨[fr335,fr38,fr21,fr49,fr2,fr337,fr7,fr23,fr32,fr12,fr338,fr339,fr50,fr69,fr14,fr52,fr332],[-906087725,1025998926,678074486,834407970,4169089544,200202272,400,3134771364,1026062926,173971300,44391200,120003260,1486507428,55627198,1839110852,1331057284,4]⟩,⟨[fr335,fr2,fr337,fr60,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr70,fr14,fr52,fr53,fr332],[-9060877250,41162033360,2002022720,412796801,4000,4993319340,41560737600,7787004705,1739713000,443912000,1200032600,14865074280,143475179,18391108520,13310572840,15605982330,40]⟩]
private theorem frk16006:FQ.allOk 16 frc16006=true:=by decide +kernel
@[reducible] private noncomputable def frc16007:List FQ.C:=[⟨[fr335,fr21,fr2,fr337,fr57,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr70,fr14,fr52,fr332],[-906087725,1552362872,4017379004,200202272,40456144,400,2679639744,1860470896,642817014,173971300,44391200,120003260,1486507428,15171054,1839110852,1331057284,4]⟩,⟨[fr335,fr2,fr337,fr63,fr71,fr7,fr32,fr12,fr338,fr339,fr50,fr14,fr52,fr53,fr150,fr56,fr332],[-4530438625,12325080660,1001011360,134660811,143475179,2000,16776623080,869856500,221956000,600016300,7432537140,9195554260,6655286420,5650863480,9887244360,6696961940,20]⟩,⟨[fr335,fr38,fr2,fr337,fr55,fr67,fr7,fr32,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr150,fr332],[-13591315875,17998688900,39067438900,3003034080,456287356,378120614,6000,35469475720,2609569500,665868000,1800048900,22297611420,27586662780,19965859260,15906491980,7478650340,60]⟩,⟨[fr335,fr38,fr2,fr337,fr57,fr7,fr32,fr12,fr338,fr339,fr50,fr70,fr14,fr52,fr150,fr37,fr332],[-906087725,1552362872,1822199118,200202272,40456144,400,1860470896,173971300,44391200,120003260,1486507428,15171054,1839110852,1331057284,1710720028,2195179886,4]⟩,⟨[fr335,fr38,fr2,fr337,fr58,fr7,fr32,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr150,fr37,fr332],[-2718263175,5112220236,5744733344,600606816,27813599,1200,5581412688,521913900,133173600,360009780,4459522284,5517332556,3993171852,1112543960,4120756484,5093719348,12]⟩,⟨[fr335,fr38,fr2,fr337,fr64,fr7,fr32,fr12,fr338,fr339,fr50,fr70,fr14,fr52,fr150,fr37,fr332],[-906087725,1552362872,1822199118,200202272,40456144,400,1860470896,173971300,44391200,120003260,1486507428,15171054,1839110852,1331057284,1710720028,2195179886,4]⟩,⟨[fr335,fr2,fr337,fr65,fr7,fr32,fr12,fr338,fr339,fr50,fr70,fr14,fr52,fr53,fr150,fr56,fr332],[-113260965625,291615144460,25025284000,825593602,50000,401160450290,21746412500,5548900000,15000407500,185813428500,1999838138,229888856500,166382160500,193010795120,280204853080,217420001950,500]⟩,⟨[fr335,fr38,fr2,fr337,fr55,fr7,fr32,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr150,fr37,fr332],[-906087725,1704073412,2100335108,200202272,55627198,400,1860470896,173971300,44391200,120003260,1486507428,1839110852,1331057284,556271980,1002737508,1512482456,4]⟩,⟨[fr335,fr2,fr337,fr66,fr7,fr32,fr12,fr338,fr339,fr50,fr70,fr14,fr52,fr53,fr150,fr56,fr332],[-117791404250,320452097160,26026295360,412796801,52000,424802329440,22616269000,5770856000,15600423800,193245965640,2277974128,239084410760,173037446920,198749802280,257068353360,214558491600,520]⟩,⟨[fr335,fr38,fr21,fr2,fr337,fr58,fr7,fr23,fr32,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr332],[-2718263175,18500888,5093719348,10838452692,600606816,27813599,1200,6066682212,5581412688,521913900,133173600,360009780,4459522284,5517332556,3993171852,1112543960,12]⟩,⟨[fr335,fr340,fr158,fr341,fr337,fr5,fr6,fr7,fr180,fr12,fr342,fr338,fr339,fr70,fr14,fr153,fr332],[-906087725,4450175840,6907481136,5195088470,200202272,2465016132,155450144,400,837358276,173971300,9923464300,44391200,120003260,55627198,1839110852,2973014856,4]⟩,⟨[fr335,fr1,fr337,fr60,fr5,fr6,fr7,fr32,fr11,fr41,fr12,fr338,fr339,fr14,fr44,fr343,fr332],[-906087725,4010012548,200202272,55627198,4133832072,155450144,400,2575819872,5047010240,1318147988,173971300,44391200,120003260,1839110852,556271980,5837905484,4]⟩,⟨[fr335,fr1,fr3,fr337,fr63,fr6,fr7,fr32,fr11,fr41,fr12,fr338,fr339,fr14,fr44,fr343,fr332],[-906087725,3453740568,1908744152,200202272,55627198,155450144,400,110803740,5843210432,1558076200,173971300,44391200,120003260,1839110852,556271980,3612817564,4]⟩,⟨[fr335,fr1,fr337,fr64,fr5,fr6,fr7,fr31,fr32,fr11,fr41,fr12,fr338,fr339,fr14,fr343,fr332],[-906087725,3453740568,200202272,55627198,2465016132,155450144,400,1668815940,907003932,3934466280,761876008,173971300,44391200,120003260,1839110852,5837905484,4]⟩,⟨[fr335,fr1,fr3,fr337,fr65,fr6,fr7,fr32,fr11,fr41,fr12,fr338,fr339,fr14,fr44,fr343,fr332],[-2718263175,10361221704,5726232456,600606816,27813599,466350432,1200,332411220,17529631296,5230500580,521913900,133173600,360009780,5517332556,1112543960,10838452692,12]⟩,⟨[fr335,fr1,fr3,fr337,fr66,fr6,fr7,fr32,fr11,fr41,fr12,fr338,fr339,fr14,fr44,fr343,fr332],[-5436526350,20722443408,13677552832,1201213632,27813599,932700864,2400,664822440,37284350512,12686089080,1043827800,266347200,720019560,11034665112,1112543960,23901993304,24]⟩,⟨[fr335,fr2,fr337,fr60,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr72,fr14,fr52,fr53,fr332],[-13591315875,58873546460,3003034080,547457612,6000,3185723640,68080113560,5582811950,2609569500,665868000,1800048900,22297611420,286950358,27586662780,19965859260,25561101180,60]⟩,⟨[fr335,fr38,fr2,fr337,fr55,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr332],[-906087725,1704073412,3612817564,200202272,55627198,400,2022227404,1860470896,1512482456,173971300,44391200,120003260,1486507428,1839110852,1331057284,556271980,4]⟩,⟨[fr335,fr38,fr2,fr337,fr57,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr72,fr14,fr52,fr332],[-4530438625,8520367060,20845447720,1001011360,194695193,2000,15673856820,9302354480,12151656115,869856500,221956000,600016300,7432537140,83440797,9195554260,6655286420,20]⟩,⟨[fr335,fr38,fr2,fr337,fr58,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr332],[-2718263175,5112220236,10838452692,600606816,27813599,1200,6066682212,5581412688,5093719348,521913900,133173600,360009780,4459522284,5517332556,3993171852,1112543960,12]⟩,⟨[fr335,fr38,fr2,fr337,fr59,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr332],[-5436526350,10224440472,23901993304,1201213632,27813599,2400,16583540264,11162825376,12412526616,1043827800,266347200,720019560,8919044568,11034665112,7986343704,1112543960,24]⟩,⟨[fr335,fr1,fr2,fr337,fr63,fr7,fr32,fr12,fr338,fr339,fr50,fr72,fr14,fr52,fr53,fr56,fr332],[-13591315875,14830866540,36975241980,3003034080,547457612,6000,51764621030,2609569500,665868000,1800048900,7466744880,286950358,27586662780,5134992720,25561101180,12433778230,60]⟩,⟨[fr335,fr38,fr21,fr2,fr337,fr55,fr7,fr23,fr32,fr12,fr338,fr339,fr50,fr14,fr52,fr44,fr332],[-906087725,191590956,1512482456,3612817564,200202272,55627198,400,2022227404,1860470896,173971300,44391200,120003260,1486507428,1839110852,1331057284,556271980,4]⟩,⟨[fr335,fr21,fr2,fr337,fr57,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr72,fr14,fr52,fr332],[-4530438625,8520367060,20845447720,1001011360,194695193,2000,15673856820,9302354480,3631289055,869856500,221956000,600016300,7432537140,83440797,9195554260,6655286420,20]⟩]
private theorem frk16007:FQ.allOk 16 frc16007=true:=by decide +kernel
@[reducible] private noncomputable def frc16008:List FQ.C:=[⟨[fr335,fr38,fr2,fr337,fr64,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr50,fr72,fr14,fr52,fr332],[-4530438625,8520367060,20845447720,1001011360,194695193,2000,15673856820,9302354480,12151656115,869856500,221956000,600016300,7432537140,83440797,9195554260,6655286420,20]⟩,⟨[fr335,fr1,fr2,fr337,fr65,fr7,fr32,fr12,fr338,fr339,fr50,fr72,fr14,fr52,fr53,fr56,fr332],[-86078333875,104877973660,223227380300,19019215840,547457612,38000,323280453090,16527273500,4217164000,11400309700,36340232000,1999838138,174715530940,21572468320,161886974140,72360256650,380]⟩,⟨[fr335,fr1,fr2,fr337,fr66,fr7,fr32,fr12,fr338,fr339,fr50,fr72,fr14,fr52,fr53,fr56,fr332],[-45304386250,49436221800,123250806600,10010113600,136864403,20000,173461166120,8698565000,2219560000,6000163000,24889149600,1138987064,91955542600,17116642400,85203670600,40533498080,200]⟩,⟨[fr335,fr1,fr40,fr2,fr337,fr7,fr23,fr32,fr41,fr12,fr338,fr339,fr35,fr344,fr14,fr345,fr332],[-851933864,192697459,278135990,5070784728,100101136,200,7351359796,181266009,2805005947,86985650,22195600,60001630,55627198,144783720,919555426,483016046,2]⟩,⟨[fr335,fr29,fr1,fr346,fr2,fr3,fr337,fr7,fr31,fr23,fr12,fr338,fr339,fr35,fr14,fr56,fr332],[-141561805,36195930,365525051,1200202430,1650161612,561144646,100101136,200,133352270,577632758,86985650,22195600,60001630,19431268,919555426,26428651,2]⟩,⟨[fr335,fr29,fr1,fr21,fr2,fr337,fr7,fr31,fr23,fr32,fr11,fr12,fr338,fr339,fr347,fr14,fr332],[-572324537,111254396,1526643708,2482854184,3835326356,200202272,400,111254396,6299313176,1001353564,391172848,173971300,44391200,120003260,155450144,1839110852,4]⟩,⟨[fr335,fr336,fr21,fr2,fr337,fr23,fr41,fr12,fr13,fr333,fr339,fr334,fr50,fr43,fr14,fr52,fr332],[-3322830601,1486507428,61618734560,17365347884,200202272,89441949192,13378630852,173971300,111254396,400,120003260,44391200,1486507428,1486507428,1839110852,1331057284,4]⟩,⟨[fr335,fr1,fr38,fr337,fr5,fr6,fr11,fr12,fr333,fr339,fr334,fr42,fr14,fr44,fr45,fr46,fr332],[-2853006169,2790706344,4779809016,300303408,554882958,233175216,1121890404,260956950,600,180004890,66586800,55627198,2758666278,6253634316,7088042286,361185340,6]⟩,⟨[fr335,fr21,fr2,fr337,fr23,fr32,fr41,fr12,fr333,fr339,fr334,fr50,fr51,fr14,fr52,fr44,fr332],[-906087725,1704073412,5837905484,200202272,5359859284,747926936,642817014,173971300,400,120003260,44391200,1486507428,55627198,1839110852,1331057284,556271980,4]⟩,⟨[fr335,fr1,fr38,fr2,fr337,fr6,fr23,fr11,fr12,fr333,fr339,fr334,fr61,fr14,fr44,fr46,fr332],[-906087725,2973014856,591529452,1387729644,200202272,155450144,2405537316,2973014856,173971300,400,120003260,44391200,55627198,1839110852,1668815940,242814518,4]⟩,⟨[fr335,fr38,fr21,fr49,fr2,fr337,fr23,fr32,fr12,fr333,fr339,fr334,fr50,fr69,fr14,fr52,fr332],[-906087725,1025998926,678074486,834407970,4169089544,200202272,3134771364,1026062926,173971300,400,120003260,44391200,1486507428,55627198,1839110852,1331057284,4]⟩,⟨[fr335,fr1,fr38,fr3,fr337,fr5,fr6,fr11,fr12,fr333,fr339,fr334,fr42,fr70,fr14,fr44,fr332],[-131726367370,266918069305,502286031790,12152565095,30030340800,280282129475,23317521600,100036475305,26095695000,60000,18000489000,6658680000,837358276,7088042286,275866627800,554483008740,600]⟩,⟨[fr335,fr1,fr38,fr2,fr3,fr337,fr5,fr6,fr11,fr12,fr333,fr339,fr334,fr72,fr14,fr44,fr332],[-906087725,1648838939,3059431890,275185684,211631957,200202272,1143726521,155450144,536294979,173971300,400,120003260,44391200,55627198,1839110852,3893903860,4]⟩,⟨[fr335,fr29,fr1,fr21,fr40,fr2,fr337,fr23,fr32,fr41,fr12,fr333,fr339,fr334,fr35,fr14,fr332],[-883224825,72391860,892137938,1278115568,266704540,5700728084,200202272,7823071016,1014058758,1386346102,173971300,400,120003260,44391200,38862536,1839110852,4]⟩,⟨[fr348,fr1,fr38,fr21,fr337,fr7,fr23,fr12,fr349,fr350,fr50,fr351,fr14,fr52,fr44,fr45,fr332],[-2853006169,1121890404,7087946286,1420274018,300303408,600,390779408,260956950,66586800,180004890,1441633926,55627198,2758666278,2543511462,7088042286,7088042286,6]⟩,⟨[fr348,fr21,fr2,fr337,fr7,fr23,fr32,fr41,fr12,fr349,fr350,fr50,fr51,fr14,fr52,fr44,fr332],[-906087725,1704073412,5837905484,200202272,400,5359859284,747926936,642817014,173971300,44391200,120003260,1486507428,55627198,1839110852,1331057284,556271980,4]⟩,⟨[fr348,fr1,fr38,fr2,fr337,fr6,fr7,fr23,fr11,fr12,fr349,fr350,fr61,fr14,fr44,fr46,fr332],[-906087725,2973014856,591529452,1387729644,200202272,155450144,400,2405537316,2973014856,173971300,44391200,120003260,55627198,1839110852,1668815940,242814518,4]⟩,⟨[fr348,fr38,fr21,fr49,fr2,fr337,fr7,fr23,fr32,fr12,fr349,fr350,fr50,fr69,fr14,fr52,fr332],[-906087725,1025998926,678074486,834407970,4169089544,200202272,400,3134771364,1026062926,173971300,44391200,120003260,1486507428,55627198,1839110852,1331057284,4]⟩,⟨[fr348,fr1,fr38,fr337,fr5,fr6,fr7,fr11,fr12,fr349,fr350,fr351,fr70,fr14,fr44,fr46,fr332],[-65863183685,126974943060,264111199080,15015170400,126947236844,1610461488,30000,25949622264,13047847500,3329340000,9000244500,418679138,3544021143,137933313900,283521691440,1685586645,300]⟩,⟨[fr348,fr1,fr38,fr2,fr337,fr5,fr6,fr7,fr11,fr12,fr349,fr350,fr72,fr14,fr44,fr46,fr332],[-906087725,1860470896,2636167976,275185684,200202272,932094564,155450144,400,747926936,173971300,44391200,120003260,55627198,1839110852,3893903860,423263914,4]⟩,⟨[fr348,fr29,fr1,fr21,fr40,fr2,fr337,fr7,fr23,fr32,fr41,fr12,fr349,fr350,fr35,fr14,fr332],[-883224825,72391860,892137938,1278115568,266704540,5700728084,200202272,400,7823071016,1014058758,1386346102,173971300,44391200,120003260,38862536,1839110852,4]⟩,⟨[fr29,fr1,fr38,fr2,fr337,fr7,fr31,fr23,fr32,fr12,fr353,fr349,fr354,fr35,fr14,fr37,fr332],[72391860,1292194748,1278115568,2636209604,200202272,400,266704540,2227443136,614001948,173971300,120003260,44391200,883224825,38862536,1839110852,3064518480,4]⟩,⟨[fr1,fr38,fr40,fr2,fr337,fr6,fr7,fr23,fr32,fr41,fr12,fr353,fr349,fr354,fr42,fr14,fr332],[1956298374,10118668056,1668815940,14176084572,600606816,466350432,1200,23329806480,287482434,10387649602,521913900,360009780,133173600,2161991195,111254396,5517332556,12]⟩,⟨[fr365,fr366,fr373,fr108,fr367,fr8,fr333,fr50,fr374,fr369,fr92,fr370,fr371,fr14,fr52,fr46,fr372],[90002445,33293400,27813599,5180610852,150151704,300,373108663,1281762165,42206752,3544021143,926500700,130478475,365555498,1379333139,1832700933,5906677355,3]⟩]
private theorem frk16008:FQ.allOk 16 frc16008=true:=by decide +kernel
@[reducible] private noncomputable def frc16009:List FQ.C:=[⟨[fr365,fr366,fr373,fr108,fr367,fr8,fr333,fr50,fr368,fr92,fr370,fr371,fr14,fr52,fr46,fr375,fr372],[360009780,133173600,111254396,20722443408,600606816,1200,29844603796,5127048660,3375194135,17882087372,521913900,1462221992,5517332556,7330803732,23626709420,14176084572,12]⟩,⟨[fr377,fr365,fr366,fr21,fr367,fr8,fr333,fr50,fr368,fr369,fr92,fr370,fr371,fr14,fr52,fr46,fr372],[27813599,30000815,11097800,1726870284,50050568,100,4110985411,371626857,32287081,625068401,2302141495,43492825,1558887781,459777713,332764321,1679058116,1]⟩,⟨[fr365,fr90,fr108,fr80,fr367,fr95,fr6,fr8,fr13,fr333,fr385,fr50,fr92,fr370,fr14,fr46,fr372],[360009780,2500273604,2015790036,8705558956,600606816,879339773,359607626,1200,333763188,16919065396,133173600,106742806,11419318172,521913900,3017058952,3457834056,12]⟩,⟨[fr335,fr90,fr108,fr80,fr367,fr6,fr8,fr13,fr333,fr386,fr385,fr50,fr92,fr370,fr14,fr46,fr372],[200689567,2500273604,2015790036,8705558956,600606816,359607626,1200,333763188,16919065396,360009780,133173600,106742806,11419318172,521913900,3017058952,3457834056,12]⟩,⟨[fr335,fr104,fr90,fr21,fr80,fr367,fr6,fr8,fr13,fr386,fr385,fr389,fr50,fr92,fr14,fr46,fr372],[200689567,-521913900,2500273604,2015790036,8705558956,600606816,359607626,1200,333763188,360009780,133173600,16919065396,106742806,11419318172,3017058952,1442044020,12]⟩,⟨[fr335,fr381,fr90,fr21,fr80,fr367,fr6,fr8,fr13,fr386,fr385,fr107,fr50,fr92,fr14,fr46,fr372],[200689567,-16745094096,2500273604,2015790036,8705558956,600606816,359607626,1200,333763188,360009780,133173600,173971300,106742806,11419318172,3017058952,1442044020,12]⟩,⟨[fr335,fr90,fr108,fr80,fr367,fr6,fr8,fr13,fr386,fr385,fr50,fr382,fr383,fr92,fr14,fr46,fr372],[200689567,2500273604,2015790036,8705558956,600606816,359607626,1200,333763188,360009780,133173600,106742806,16397151496,521913900,11419318172,3017058952,3457834056,12]⟩,⟨[fr392,fr90,fr108,fr80,fr5,fr8,fr9,fr13,fr333,fr385,fr393,fr50,fr394,fr370,fr14,fr116,fr372],[4177049308,2500273604,2735005288,7986343704,12138533424,1200,600606816,333763188,1322697916,133173600,879339773,466350432,360009780,521913900,3017058952,7242268864,12]⟩,⟨[fr378,fr90,fr5,fr6,fr8,fr11,fr12,fr13,fr145,fr271,fr126,fr418,fr416,fr412,fr14,fr56,fr372],[3220742424,1049447235,2192774673,233175216,600,157077372,260956950,166881594,2680337248,2308299828,200689567,300303408,66586800,180004890,1709219043,721022010,6]⟩,⟨[fr430,fr378,fr434,fr90,fr367,fr5,fr6,fr8,fr12,fr13,fr400,fr349,fr435,fr14,fr150,fr153,fr372],[200689567,6441484848,9977274152,2500273604,600606816,9403528136,466350432,1200,521913900,333763188,133173600,360009780,1442044020,3017058952,10721348992,8919044568,12]⟩]
private theorem frk16009:FQ.allOk 16 frc16009=true:=by decide +kernel
@[reducible] private noncomputable def frc17000:List FQ.C:=[⟨[fr88,fr89,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr23,fr11,fr13,fr16,fr99,fr93,fr14,fr46,fr94],[95809060,973138340,11761545828,7853695576,11761545828,1120689100,8431060148,830929700,2000,8514368112,19615241404,558135520,12895968276,976962573,556624600,815432044,27468516980,20]⟩,⟨[fr88,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr100,fr23,fr13,fr16,fr96,fr99,fr93,fr14,fr46,fr94],[287427180,35284637484,23561086728,15669396080,3362067300,25293180444,2492789100,6000,19615241404,5927862932,1674406560,38687904828,2919415020,5850302739,1669873800,2446296132,82405550940,60]⟩,⟨[fr28,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr100,fr23,fr13,fr16,fr101,fr96,fr93,fr14,fr46,fr94],[6712584279,35284637484,23561086728,15669396080,3362067300,25293180444,2492789100,6000,19615241404,5927862932,1674406560,38687904828,287427180,2919415020,1669873800,2446296132,82405550940,60]⟩,⟨[fr28,fr104,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr100,fr23,fr13,fr101,fr96,fr105,fr14,fr46,fr94],[6712584279,-1669873800,35284637484,23561086728,15669396080,3362067300,25293180444,2492789100,6000,19615241404,5927862932,1674406560,287427180,2919415020,38687904828,2446296132,82405550940,60]⟩,⟨[fr28,fr106,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr100,fr23,fr13,fr101,fr96,fr107,fr14,fr46,fr94],[6712584279,-38131280228,35284637484,23561086728,15669396080,3362067300,25293180444,2492789100,6000,19615241404,5927862932,1674406560,287427180,2919415020,556624600,2446296132,82405550940,60]⟩,⟨[fr28,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr100,fr23,fr13,fr101,fr96,fr109,fr110,fr14,fr46,fr94],[6712584279,35284637484,23561086728,15669396080,3362067300,25293180444,2492789100,6000,19615241404,5927862932,1674406560,287427180,2919415020,37018031028,1669873800,2446296132,82405550940,60]⟩,⟨[fr119,fr113,fr21,fr98,fr80,fr91,fr5,fr6,fr8,fr96,fr79,fr115,fr93,fr14,fr116,fr46,fr120,fr94],[111627104,561946124,4021766996,111627104,2798997904,224137820,5389017032,166185940,400,194627668,618603583,19161812,111324920,1733825524,2125424676,4820130168,3699433428,4]⟩,⟨[fr119,fr113,fr21,fr98,fr80,fr91,fr5,fr6,fr8,fr121,fr96,fr122,fr93,fr14,fr116,fr46,fr120,fr94],[111627104,561946124,4021766996,111627104,2798997904,224137820,5389017032,166185940,400,19161812,194627668,561118147,111324920,1733825524,2125424676,4820130168,3699433428,4]⟩,⟨[fr119,fr113,fr21,fr98,fr80,fr91,fr22,fr6,fr8,fr101,fr96,fr123,fr93,fr14,fr116,fr46,fr120,fr94],[111627104,561946124,4021766996,111627104,2798997904,224137820,5389017032,166185940,400,19161812,194627668,561118147,111324920,7122842556,2125424676,4820130168,3699433428,4]⟩,⟨[fr90,fr108,fr80,fr5,fr8,fr9,fr12,fr13,fr16,fr124,fr125,fr50,fr126,fr129,fr14,fr130,fr46,fr94],[337863939,492170214,1400753668,103667555,200,112068910,55662460,55813552,2802140478,97313834,9580906,83092970,55454091,980128819,529048823,980128819,3239021912,2]⟩,⟨[fr90,fr108,fr80,fr5,fr8,fr12,fr13,fr16,fr134,fr135,fr136,fr50,fr126,fr129,fr14,fr138,fr46,fr94],[337863939,492170214,1400753668,103667555,200,55662460,55813552,2802140478,97313834,112068910,9580906,83092970,55454091,980128819,529048823,980128819,3239021912,2]⟩,⟨[fr142,fr90,fr108,fr80,fr5,fr8,fr12,fr13,fr134,fr135,fr50,fr126,fr140,fr129,fr14,fr143,fr46,fr94],[1118374798,337863939,492170214,1400753668,103667555,200,55662460,55813552,97313834,112068910,83092970,55454091,9580906,980128819,529048823,980128819,3239021912,2]⟩,⟨[fr142,fr148,fr21,fr3,fr8,fr12,fr13,fr155,fr156,fr149,fr146,fr140,fr157,fr14,fr150,fr85,fr46,fr94],[2236749596,1839382124,333725256,2302949516,400,111324920,70080619,4437232430,207732425,224137820,194627668,19161812,41546485,1733825524,6598666748,4852697280,2983021455,4]⟩,⟨[fr142,fr158,fr90,fr21,fr6,fr8,fr12,fr13,fr126,fr149,fr146,fr140,fr129,fr14,fr143,fr153,fr46,fr94],[1118374798,1504421223,337863939,388502659,83092970,200,55662460,55813552,55454091,112068910,97313834,9580906,980128819,529048823,980128819,1566939608,2746851698,2]⟩,⟨[fr74,fr183,fr90,fr98,fr184,fr185,fr22,fr8,fr9,fr23,fr12,fr13,fr16,fr96,fr186,fr50,fr46,fr94],[10690093145,-50690967632,4490055448,19610551352,6462375772,31080416280,30240552004,8400,4706894220,16312206180,2337823320,2344169184,54410193748,4087181028,402398052,3489904740,84287355036,84]⟩,⟨[fr187,fr183,fr98,fr185,fr91,fr5,fr22,fr6,fr8,fr100,fr12,fr13,fr16,fr124,fr75,fr153,fr46,fr94],[2237528093,-11761545828,3247177716,7853695576,1120689100,1392796616,7038263532,830929700,2000,660672536,556624600,558135520,12339343676,973138340,95809060,5927862932,19614821404,20]⟩,⟨[fr187,fr183,fr90,fr80,fr91,fr5,fr8,fr12,fr13,fr188,fr156,fr16,fr124,fr75,fr14,fr189,fr46,fr94],[2237528093,-11761545828,7853695576,3247177716,1120689100,8431060148,2000,556624600,558135520,830929700,11761545828,12339343676,973138340,95809060,815432044,12422218364,27468516980,20]⟩,⟨[fr190,fr183,fr90,fr98,fr185,fr5,fr22,fr8,fr9,fr23,fr12,fr13,fr16,fr191,fr33,fr50,fr46,fr94],[6712584279,-35284637484,2283985924,14007536680,21277100804,6462375772,18830804672,6000,3362067300,4266003532,1669873800,1674406560,37018031028,2919415020,287427180,2492789100,61128450136,60]⟩,⟨[fr199,fr142,fr183,fr200,fr90,fr185,fr91,fr5,fr6,fr8,fr12,fr13,fr17,fr134,fr150,fr153,fr46,fr94],[86926387,407982700,-355196049,1368264223,156520664,355196049,112068910,1390411704,83092970,200,55662460,55813552,9580906,97313834,1419329150,1566939608,2391655649,2]⟩,⟨[fr199,fr142,fr208,fr158,fr183,fr119,fr108,fr91,fr5,fr6,fr8,fr12,fr17,fr134,fr209,fr14,fr153,fr94],[-561118147,9635616452,3587806324,2228230640,3699433428,111627104,4704161364,224137820,6071411400,166185940,400,111324920,19161812,194627668,10086237656,1733825524,3133879216,4]⟩,⟨[fr199,fr183,fr90,fr80,fr91,fr5,fr8,fr12,fr13,fr188,fr156,fr16,fr17,fr134,fr14,fr189,fr46,fr94],[2237528093,-11761545828,7853695576,3247177716,1120689100,8431060148,2000,556624600,558135520,830929700,11761545828,12339343676,95809060,973138340,815432044,12422218364,27468516980,20]⟩,⟨[fr210,fr142,fr183,fr211,fr119,fr98,fr8,fr9,fr100,fr12,fr212,fr121,fr157,fr213,fr14,fr150,fr46,fr94],[-153871674207,811151793092,962158817124,343716385972,2032764792,101907048520,46800,26224124940,24254088944,13025015640,22771437156,2241932004,11027606376,24666670524,202857586308,709182815948,241876114688,468]⟩,⟨[fr210,fr142,fr183,fr211,fr119,fr21,fr98,fr8,fr9,fr23,fr12,fr212,fr121,fr214,fr14,fr46,fr215,fr94],[-1683354441,8734374044,7969439932,3478688652,334881312,9463176200,2801507336,1200,672413460,3982948932,333974760,583883004,57485436,498557820,5201476572,12667540224,3128860352,12]⟩,⟨[fr210,fr142,fr183,fr21,fr216,fr8,fr9,fr23,fr12,fr212,fr121,fr50,fr217,fr218,fr14,fr52,fr219,fr94],[-134482958265,716024862540,341236809300,667279216696,113746023100,6000,3362067300,661369123656,1669873800,2919415020,287427180,23504094120,98075787020,12941499918,26007382860,21011305020,24208593276,60]⟩]
private theorem frk17000:FQ.allOk 17 frc17000=true:=by decide +kernel
@[reducible] private noncomputable def frc17001:List FQ.C:=[⟨[fr210,fr142,fr183,fr220,fr98,fr6,fr8,fr9,fr11,fr12,fr212,fr121,fr217,fr218,fr14,fr46,fr215,fr94],[-84003795919,430081210212,-32120225252,22802416904,478161608800,36727092740,88400,49534458220,741897519664,24602807320,43012714628,4234760452,436705518148,933586540,383175440804,340697414220,154297876484,884]⟩,⟨[fr210,fr142,fr183,fr211,fr8,fr9,fr100,fr12,fr221,fr212,fr121,fr50,fr222,fr14,fr52,fr150,fr46,fr94],[-2687998377,14092475036,17126163900,6717525388,1200,672413460,1352005704,333974760,3002193348,583883004,57485436,4700818824,167440656,5201476572,4202261004,27148182480,25467791084,12]⟩,⟨[fr210,fr142,fr183,fr211,fr108,fr8,fr9,fr23,fr12,fr212,fr121,fr50,fr227,fr228,fr14,fr52,fr46,fr94],[-1454134979,7674214452,11075142596,4178205084,10051094176,400,224137820,3118702172,111324920,194627668,19161812,1566939608,2017608176,111627104,1733825524,1400753668,4883900152,4]⟩,⟨[fr142,fr183,fr211,fr119,fr21,fr98,fr80,fr91,fr8,fr12,fr96,fr229,fr123,fr157,fr14,fr46,fr215,fr94],[42156972372,41769632594,15378259795,630725571,13763328004,6865464187,3869336733,2017240380,3600,1001924280,1751649012,172456308,8041410243,373918365,15604429716,31564753373,9473349778,36]⟩,⟨[fr142,fr183,fr21,fr91,fr8,fr23,fr12,fr96,fr229,fr50,fr123,fr217,fr218,fr14,fr52,fr46,fr215,fr94],[14092475036,3691113124,4652380992,672413460,1200,18150035912,333974760,583883004,57485436,4700818824,2687998377,2016706564,167440656,5201476572,4202261004,12447697060,8069531092,12]⟩,⟨[fr142,fr183,fr211,fr108,fr91,fr8,fr12,fr96,fr229,fr50,fr230,fr123,fr222,fr14,fr52,fr46,fr215,fr94],[14092475036,1405808730,1026738430,4652380992,672413460,1200,333974760,583883004,57485436,4700818824,2169390627,2687998377,167440656,5201476572,4202261004,22465597736,4873402035,12]⟩,⟨[fr142,fr183,fr211,fr108,fr91,fr8,fr23,fr12,fr96,fr229,fr50,fr123,fr227,fr228,fr14,fr52,fr46,fr94],[7674214452,11075142596,4178205084,10051094176,224137820,400,3118702172,111324920,194627668,19161812,1566939608,1454134979,2017608176,111627104,1733825524,1400753668,4883900152,4]⟩,⟨[fr142,fr183,fr211,fr119,fr21,fr98,fr80,fr91,fr8,fr12,fr101,fr96,fr231,fr157,fr14,fr46,fr215,fr94],[42156972372,41769632594,15378259795,630725571,13763328004,6865464187,3869336733,2017240380,3600,1001924280,172456308,1751649012,8041410243,373918365,15604429716,31564753373,9473349778,36]⟩,⟨[fr142,fr183,fr21,fr91,fr8,fr23,fr12,fr101,fr96,fr50,fr231,fr217,fr218,fr14,fr52,fr46,fr215,fr94],[14092475036,3691113124,4652380992,672413460,1200,18150035912,333974760,57485436,583883004,4700818824,2687998377,2016706564,167440656,5201476572,4202261004,12447697060,8069531092,12]⟩,⟨[fr142,fr183,fr211,fr108,fr91,fr8,fr12,fr101,fr96,fr50,fr230,fr231,fr222,fr14,fr52,fr46,fr215,fr94],[14092475036,1405808730,1026738430,4652380992,672413460,1200,333974760,57485436,583883004,4700818824,2169390627,2687998377,167440656,5201476572,4202261004,22465597736,4873402035,12]⟩,⟨[fr142,fr183,fr211,fr108,fr91,fr8,fr23,fr12,fr101,fr96,fr50,fr231,fr227,fr228,fr14,fr52,fr46,fr94],[7674214452,11075142596,4178205084,10051094176,224137820,400,3118702172,111324920,19161812,194627668,1566939608,1454134979,2017608176,111627104,1733825524,1400753668,4883900152,4]⟩,⟨[fr232,fr183,fr104,fr90,fr98,fr185,fr91,fr5,fr22,fr8,fr23,fr13,fr191,fr33,fr50,fr233,fr46,fr94],[-38687904828,-35284637484,-1669873800,2283985924,14007536680,21277100804,3362067300,6462375772,18830804672,6000,4266003532,1674406560,2919415020,287427180,2492789100,6712584279,61128450136,60]⟩,⟨[fr234,fr232,fr183,fr104,fr90,fr98,fr185,fr5,fr22,fr8,fr9,fr23,fr13,fr191,fr33,fr50,fr46,fr94],[6712584279,-38687904828,-35284637484,-1669873800,2283985924,14007536680,21277100804,6462375772,18830804672,6000,3362067300,4266003532,1674406560,2919415020,287427180,2492789100,61128450136,60]⟩,⟨[fr232,fr183,fr104,fr211,fr119,fr91,fr8,fr191,fr33,fr239,fr240,fr157,fr241,fr242,fr150,fr153,fr243,fr94],[1868585608848,1916168708160,-22598958760,598803254175,16878419205,45499977460,81200,39509416604,3889847836,308104270887,396659589578,20576105286,48568675324,351966581372,1407275576812,527553778636,14794222379,812]⟩,⟨[fr232,fr183,fr104,fr211,fr244,fr91,fr8,fr191,fr33,fr239,fr240,fr157,fr241,fr14,fr150,fr153,fr46,fr94],[26723884948,27172603260,-333974760,8499398900,5059177056,672413460,1200,583883004,57485436,4362404937,6052824528,334881312,840967428,10260653628,20797176012,7734759384,254480200,12]⟩,⟨[fr232,fr183,fr104,fr211,fr119,fr91,fr5,fr8,fr191,fr33,fr239,fr240,fr157,fr242,fr150,fr153,fr46,fr94],[6291618540,5693664708,-111324920,1805283888,70080619,224137820,967396211,400,194627668,19161812,893490027,2578253128,41546485,1733825524,6932392004,2718414366,832353336,4]⟩,⟨[fr232,fr183,fr104,fr211,fr244,fr245,fr91,fr8,fr191,fr33,fr239,fr240,fr157,fr14,fr150,fr153,fr46,fr94],[16912598288,14558091840,-333974760,4644964855,6530870055,210241857,672413460,1200,583883004,57485436,2259986367,8155243098,124639455,11732346627,20797176012,8155243098,3057704960,12]⟩,⟨[fr232,fr183,fr104,fr211,fr119,fr254,fr255,fr91,fr8,fr191,fr33,fr239,fr240,fr14,fr150,fr153,fr46,fr94],[3260178908,1478877140,-111324920,455750012,111627104,166185940,2220556288,224137820,400,194627668,19161812,5979075,2910625008,1733825524,6932392004,3133879216,2015701272,4]⟩,⟨[fr232,fr183,fr104,fr119,fr21,fr108,fr91,fr8,fr191,fr33,fr239,fr258,fr230,fr157,fr14,fr150,fr189,fr94],[35068660476,1389065220,-556624600,350403095,772777693,3059368872,1120689100,2000,973138340,95809060,4467450135,18307117304,5415851664,207732425,8669127620,30829813455,13592071830,20]⟩,⟨[fr232,fr183,fr104,fr211,fr91,fr8,fr191,fr33,fr239,fr240,fr50,fr218,fr14,fr52,fr259,fr150,fr215,fr94],[7772297528,4252450910,-111324920,714507242,224137820,400,194627668,19161812,895999459,4779196154,1566939608,55813552,1733825524,1400753668,1550793664,5572394604,339999350,4]⟩,⟨[fr232,fr183,fr104,fr260,fr91,fr216,fr8,fr191,fr33,fr239,fr50,fr217,fr218,fr14,fr52,fr150,fr46,fr94],[13758500276,3691113124,-333974760,8069531092,672413460,6360956042,1200,583883004,57485436,2687998377,4700818824,3725281614,167440656,5201476572,4202261004,17071894398,15391503002,12]⟩,⟨[fr232,fr208,fr158,fr183,fr104,fr21,fr91,fr6,fr8,fr191,fr33,fr239,fr218,fr14,fr153,fr46,fr215,fr94],[13758500276,2016706564,-22183449040,3691113124,-333974760,2635674428,672413460,498557820,1200,583883004,57485436,2687998377,167440656,5201476572,9401637648,16481110188,10086237656,12]⟩,⟨[fr232,fr183,fr104,fr211,fr263,fr91,fr5,fr8,fr100,fr191,fr33,fr50,fr222,fr242,fr52,fr150,fr46,fr94],[549208717,531180866,-27831230,261127296,895999459,56034455,829090282,100,112667142,48656917,4790453,391734902,13953388,433456381,350188417,2012165761,1670434073,1]⟩,⟨[fr232,fr183,fr104,fr211,fr108,fr91,fr8,fr23,fr191,fr33,fr239,fr50,fr227,fr228,fr14,fr52,fr46,fr94],[7562889532,11075142596,-111324920,4178205084,10051094176,224137820,400,3118702172,194627668,19161812,1454134979,1566939608,2017608176,111627104,1733825524,1400753668,4883900152,4]⟩]
private theorem frk17001:FQ.allOk 17 frc17001=true:=by decide +kernel
@[reducible] private noncomputable def frc17002:List FQ.C:=[⟨[fr106,fr183,fr90,fr98,fr185,fr91,fr5,fr22,fr8,fr23,fr13,fr191,fr33,fr107,fr50,fr266,fr46,fr94],[-38131280228,-35284637484,2283985924,14007536680,21277100804,3362067300,6462375772,18830804672,6000,4266003532,1674406560,2919415020,287427180,556624600,2492789100,6712584279,61128450136,60]⟩,⟨[fr267,fr106,fr183,fr211,fr90,fr98,fr185,fr5,fr22,fr8,fr9,fr13,fr191,fr33,fr107,fr50,fr46,fr94],[7415200605,-42344733448,-38502161802,1066500883,2100882579,16809044016,24892620435,9034651986,20677264017,7200,4034480760,2009287872,3503298024,344912616,667949520,2991346920,72927539810,72]⟩,⟨[fr106,fr183,fr211,fr119,fr21,fr98,fr91,fr6,fr8,fr100,fr191,fr33,fr268,fr107,fr14,fr46,fr215,fr94],[59582069428,64416721148,28666141376,2344169184,70557554212,21937154512,4706894220,3489904740,8400,1988717652,4087181028,402398052,11783481087,779274440,36410336004,84357460756,13271380840,84]⟩,⟨[fr183,fr211,fr90,fr98,fr185,fr91,fr5,fr8,fr13,fr191,fr33,fr50,fr109,fr110,fr14,fr46,fr215,fr94],[-2947119794,2003322651,700294193,5603014672,3354073075,1344826920,9903972001,2400,669762624,1167766008,114970872,997115640,487032616,667949520,2994512801,27604824650,4943467070,24]⟩,⟨[fr88,fr89,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr23,fr11,fr41,fr13,fr16,fr99,fr93,fr14,fr270],[53235620,477223810,5869812448,3930196906,5869812448,565232280,4203356818,417321390,1000,4264799642,9800009354,13730096260,278990270,6463857686,484903903,327565400,426258274,10]⟩,⟨[fr88,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr100,fr23,fr41,fr13,fr16,fr96,fr99,fr93,fr14,fr270],[159706860,17609437344,11790590718,7809427990,1695696840,12610070454,1251964170,3000,9800009354,2994389572,41190288780,836970810,19391573058,1431671430,2886383139,982696200,1278774822,30]⟩,⟨[fr28,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr100,fr23,fr41,fr13,fr16,fr101,fr96,fr93,fr14,fr270],[3365503719,17609437344,11790590718,7809427990,1695696840,12610070454,1251964170,3000,9800009354,2994389572,41190288780,836970810,19391573058,159706860,1431671430,982696200,1278774822,30]⟩,⟨[fr28,fr104,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr100,fr23,fr41,fr13,fr101,fr96,fr105,fr14,fr270],[3365503719,-982696200,17609437344,11790590718,7809427990,1695696840,12610070454,1251964170,3000,9800009354,2994389572,41190288780,836970810,159706860,1431671430,19391573058,1278774822,30]⟩,⟨[fr28,fr106,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr100,fr23,fr41,fr13,fr101,fr96,fr107,fr14,fr270],[3365503719,-19064007658,17609437344,11790590718,7809427990,1695696840,12610070454,1251964170,3000,9800009354,2994389572,41190288780,836970810,159706860,1431671430,327565400,1278774822,30]⟩,⟨[fr28,fr97,fr90,fr98,fr91,fr5,fr6,fr8,fr100,fr23,fr41,fr13,fr101,fr96,fr109,fr110,fr14,fr270],[3365503719,17609437344,11790590718,7809427990,1695696840,12610070454,1251964170,3000,9800009354,2994389572,41190288780,836970810,159706860,1431671430,18408876858,982696200,1278774822,30]⟩,⟨[fr119,fr113,fr108,fr98,fr80,fr91,fr22,fr8,fr96,fr50,fr79,fr115,fr93,fr14,fr116,fr189,fr120,fr270],[27899027,141769970,1542678623,27899027,162002393,56523228,1884183849,100,47722381,41732139,156095128,5323562,32756540,2319829367,527576721,451779047,926866151,1]⟩,⟨[fr119,fr108,fr98,fr80,fr91,fr22,fr8,fr16,fr121,fr96,fr50,fr122,fr93,fr14,fr116,fr189,fr120,fr270],[27899027,1400908653,27899027,303772363,56523228,1742413879,100,141769970,5323562,47722381,41732139,140124442,32756540,2178059397,669346691,310009077,926866151,1]⟩,⟨[fr119,fr108,fr98,fr80,fr91,fr5,fr8,fr16,fr101,fr96,fr50,fr123,fr93,fr14,fr116,fr189,fr120,fr270],[27899027,1400908653,27899027,303772363,56523228,1742413879,100,141769970,5323562,47722381,41732139,140124442,32756540,435645518,669346691,310009077,926866151,1]⟩,⟨[fr90,fr108,fr5,fr8,fr9,fr41,fr12,fr13,fr16,fr124,fr125,fr50,fr126,fr129,fr14,fr130,fr189,fr270],[505958328,2829428821,2243372633,300,169569684,1289600057,98269620,83697081,4188812665,143167143,15970686,125196417,86119499,1467453112,800978226,1467453112,2092435563,3]⟩,⟨[fr90,fr108,fr5,fr8,fr41,fr12,fr13,fr16,fr134,fr135,fr136,fr50,fr126,fr129,fr14,fr138,fr189,fr270],[505958328,2829428821,2243372633,300,1289600057,98269620,83697081,4188812665,143167143,169569684,15970686,125196417,86119499,1467453112,800978226,1467453112,2092435563,3]⟩,⟨[fr142,fr90,fr108,fr5,fr8,fr41,fr12,fr13,fr134,fr135,fr50,fr126,fr140,fr129,fr14,fr143,fr189,fr270],[1680999783,505958328,2829428821,2243372633,300,1289600057,98269620,83697081,143167143,169569684,125196417,86119499,15970686,1467453112,800978226,1467453112,2092435563,3]⟩,⟨[fr74,fr183,fr90,fr108,fr98,fr184,fr185,fr22,fr6,fr8,fr9,fr23,fr12,fr13,fr16,fr96,fr186,fr270],[2509071879,-5357858604,2234087408,12034030762,1561885598,9179855676,3795973006,7212160312,250392834,600,339139368,27320677758,196539240,167394162,7353717642,286334286,31941372,6]⟩,⟨[fr187,fr183,fr274,fr90,fr98,fr185,fr91,fr22,fr8,fr23,fr12,fr13,fr16,fr124,fr75,fr50,fr275,fr270],[4364023777,-23083840698,60888251840,85449044,8369742252,14714098446,2034836208,13830407288,3600,5195050664,1179235440,1004364972,25995684000,1718005716,191648232,1502357004,64142444982,36]⟩,⟨[fr190,fr183,fr90,fr98,fr185,fr5,fr22,fr6,fr8,fr9,fr23,fr41,fr12,fr13,fr16,fr191,fr33,fr270],[3365503719,-17609437344,1990581364,7809427990,9800009354,4088835922,8521234532,1251964170,3000,1695696840,2994389572,50990298134,982696200,836970810,18408876858,1431671430,159706860,30]⟩,⟨[fr199,fr183,fr200,fr185,fr91,fr5,fr22,fr6,fr8,fr12,fr13,fr16,fr17,fr134,fr282,fr150,fr153,fr270],[254772275,-1184155654,8615809700,1184155654,226092912,1831459708,625729236,166928556,400,131026160,111596108,126978264,21294248,190889524,6676194158,2193697556,3123771196,4]⟩,⟨[fr199,fr183,fr286,fr90,fr91,fr22,fr8,fr23,fr12,fr13,fr188,fr156,fr16,fr17,fr134,fr285,fr189,fr270],[1114720733,-7969697956,16476115512,6568082324,678278736,1340336108,1200,5481368780,393078480,334788324,500785668,7969697956,9215396780,63882744,572668572,4629615092,9371313588,12]⟩,⟨[fr199,fr142,fr183,fr293,fr294,fr91,fr5,fr8,fr41,fr12,fr13,fr17,fr134,fr157,fr14,fr150,fr189,fr270],[1645071185,10634617736,834642780,18654315812,10825799224,904371648,27314571696,1600,22802796796,524104640,279455876,85176992,763558096,166928556,6970328288,27721280688,10825799224,16]⟩,⟨[fr210,fr142,fr183,fr211,fr119,fr108,fr98,fr8,fr9,fr100,fr12,fr212,fr121,fr157,fr295,fr14,fr215,fr270],[-10732258560,20764710282,62555011367,32810327245,838367628,48448939060,10825799224,4800,2713114944,28392467112,1572313920,2290674288,255530976,500785668,53608146201,20910984864,5972275945,48]⟩,⟨[fr210,fr142,fr183,fr317,fr108,fr5,fr8,fr9,fr41,fr12,fr212,fr121,fr157,fr318,fr14,fr153,fr319,fr270],[14261864735,53651042400,15618855980,195490528860,69303201720,267499221648,4000,2260929120,1236039300,1310261600,1908895240,212942480,3123771196,10825799224,17425820720,21651598448,2007810116,40]⟩]
private theorem frk17002:FQ.allOk 17 frc17002=true:=by decide +kernel
@[reducible] private noncomputable def frc17003:List FQ.C:=[⟨[fr210,fr142,fr183,fr108,fr8,fr9,fr23,fr12,fr212,fr121,fr320,fr230,fr157,fr318,fr14,fr321,fr153,fr270],[-21453412885,79674358632,1115961080,70835486108,800,452185824,56974845764,262052320,381779048,42588496,22255562828,18239942596,223192216,558911752,3485164144,74187518484,5133443736,8]⟩,⟨[fr210,fr142,fr183,fr317,fr108,fr5,fr8,fr9,fr41,fr12,fr212,fr121,fr320,fr157,fr318,fr14,fr153,fr270],[168314420,839323531,139495135,2126524312,1732580043,4278108402,100,56523228,281877247,32756540,47722381,5323562,501952529,27899027,69863969,435645518,641680467,1]⟩,⟨[fr210,fr142,fr183,fr119,fr108,fr8,fr9,fr23,fr12,fr212,fr121,fr320,fr230,fr157,fr14,fr321,fr153,fr270],[-61291398421,230389377712,2228197312,558911752,222700019340,3200,1808743296,167257457964,1048209280,1527116192,170353984,72534354628,52000579684,333857112,13940656576,216546237524,21651598448,32]⟩,⟨[fr210,fr142,fr183,fr317,fr108,fr5,fr8,fr9,fr41,fr12,fr212,fr121,fr320,fr157,fr322,fr14,fr153,fr270],[168314420,839323531,139495135,2126524312,1732580043,4278108402,100,56523228,281877247,32756540,47722381,5323562,501952529,27899027,69863969,435645518,641680467,1]⟩,⟨[fr210,fr142,fr183,fr119,fr317,fr108,fr5,fr8,fr9,fr41,fr12,fr212,fr121,fr320,fr327,fr14,fr153,fr270],[84617339,616131315,27899027,27899027,898967124,1732580043,2074085269,100,56523228,393473355,32756540,47722381,5323562,725144745,41732139,435645518,697478521,1]⟩,⟨[fr210,fr142,fr183,fr211,fr119,fr108,fr80,fr8,fr9,fr12,fr156,fr212,fr121,fr157,fr328,fr14,fr189,fr270],[-7154839040,13843140188,45684858208,23864310145,558911752,34290051355,21152510021,3200,1808743296,1048209280,28136269539,1527116192,170353984,333857112,35738764134,13940656576,499088427,32]⟩,⟨[fr210,fr142,fr183,fr119,fr108,fr80,fr8,fr9,fr41,fr12,fr155,fr212,fr121,fr329,fr230,fr157,fr14,fr270],[-4471774400,35720242308,1392623320,349319845,3846113635,30805487225,2000,1130464560,54136559381,655130800,17273238195,954447620,106471240,18265691952,5432082612,208660695,8712910360,20]⟩,⟨[fr210,fr142,fr183,fr108,fr8,fr9,fr100,fr23,fr12,fr212,fr121,fr50,fr218,fr295,fr14,fr52,fr215,fr270],[-895286092,2408631750,83649353,2034602131,400,226092912,474331187,13170618419,131026160,190889524,21294248,1561885598,55798054,3457436373,1742582072,1394957042,4516584115,4]⟩,⟨[fr210,fr142,fr183,fr108,fr216,fr5,fr8,fr9,fr12,fr212,fr121,fr320,fr50,fr218,fr14,fr52,fr330,fr270],[-2950125790,22058420430,8227543910,17325800430,6120682000,20540731038,1000,565232280,327565400,477223810,53235620,9716386170,3904713995,210686191,4356455180,3487392605,142382112,10]⟩,⟨[fr210,fr142,fr183,fr331,fr108,fr216,fr5,fr8,fr9,fr41,fr12,fr212,fr121,fr320,fr50,fr14,fr52,fr270],[-168652776,2304822176,592077827,55798054,3465160086,592077827,5877910212,200,113046456,842744764,65513080,95444762,10647124,2153963425,780942799,871291036,697478521,2]⟩,⟨[fr210,fr142,fr183,fr211,fr5,fr8,fr9,fr100,fr12,fr221,fr212,fr121,fr50,fr222,fr14,fr52,fr150,fr270],[-447643046,2356794666,2858097274,1120016601,830285451,200,113046456,222962259,65513080,916691591,95444762,10647124,780942799,27899027,871291036,697478521,4939832217,2]⟩,⟨[fr210,fr142,fr183,fr211,fr108,fr8,fr9,fr23,fr41,fr12,fr212,fr121,fr50,fr227,fr228,fr14,fr52,fr270],[-2179899948,11534228318,16607831856,6260858740,15059603244,600,339139368,4664122986,9146794906,196539240,286334286,31941372,2342828397,3011715174,167394162,2613873108,2092435563,6]⟩,⟨[fr142,fr183,fr211,fr119,fr108,fr98,fr91,fr5,fr8,fr41,fr12,fr96,fr229,fr123,fr157,fr14,fr215,fr270],[14125868604,14844555836,5571810550,209591907,8935446742,2706449806,678278736,3921328755,1200,13948053312,393078480,572668572,63882744,2683064640,125196417,5227746216,2287265992,12]⟩,⟨[fr142,fr183,fr108,fr91,fr216,fr8,fr23,fr41,fr12,fr96,fr229,fr50,fr123,fr218,fr14,fr52,fr215,fr270],[2356794666,618064072,101987868,113046456,339073802,200,2008743222,2304957582,65513080,95444762,10647124,780942799,447643046,27899027,871291036,697478521,1342978860,2]⟩,⟨[fr142,fr211,fr108,fr91,fr5,fr8,fr12,fr221,fr96,fr229,fr50,fr230,fr123,fr222,fr14,fr52,fr215,fr270],[7070383998,278990270,3315820998,339139368,3819092278,600,196539240,1421838848,286334286,31941372,2342828397,1206086378,1342929138,83697081,2613873108,2092435563,2543859932,6]⟩,⟨[fr142,fr183,fr211,fr108,fr91,fr8,fr23,fr41,fr12,fr96,fr229,fr50,fr123,fr227,fr228,fr14,fr52,fr270],[11534228318,16607831856,6260858740,15059603244,339139368,600,4664122986,9146794906,196539240,286334286,31941372,2342828397,2179899948,3011715174,167394162,2613873108,2092435563,6]⟩,⟨[fr142,fr183,fr211,fr119,fr108,fr98,fr91,fr5,fr8,fr41,fr12,fr101,fr96,fr231,fr157,fr14,fr215,fr270],[14125868604,14844555836,5571810550,209591907,8935446742,2706449806,678278736,3921328755,1200,13948053312,393078480,63882744,572668572,2683064640,125196417,5227746216,2287265992,12]⟩,⟨[fr142,fr183,fr108,fr91,fr216,fr8,fr23,fr41,fr12,fr101,fr96,fr50,fr231,fr218,fr14,fr52,fr215,fr270],[2356794666,618064072,101987868,113046456,339073802,200,2008743222,2304957582,65513080,10647124,95444762,780942799,447643046,27899027,871291036,697478521,1342978860,2]⟩,⟨[fr142,fr211,fr108,fr91,fr5,fr8,fr12,fr221,fr101,fr96,fr50,fr230,fr231,fr222,fr14,fr52,fr215,fr270],[7070383998,278990270,3315820998,339139368,3819092278,600,196539240,1421838848,31941372,286334286,2342828397,1206086378,1342929138,83697081,2613873108,2092435563,2543859932,6]⟩,⟨[fr142,fr183,fr211,fr108,fr91,fr8,fr23,fr41,fr12,fr101,fr96,fr50,fr231,fr227,fr228,fr14,fr52,fr270],[11534228318,16607831856,6260858740,15059603244,339139368,600,4664122986,9146794906,196539240,31941372,286334286,2342828397,2179899948,3011715174,167394162,2613873108,2092435563,6]⟩,⟨[fr232,fr183,fr104,fr90,fr98,fr185,fr91,fr5,fr22,fr6,fr8,fr23,fr41,fr13,fr191,fr33,fr233,fr270],[-19391573058,-17609437344,-982696200,1990581364,7809427990,9800009354,1695696840,4088835922,8521234532,1251964170,3000,2994389572,50990298134,836970810,1431671430,159706860,3365503719,30]⟩,⟨[fr234,fr232,fr183,fr104,fr90,fr98,fr185,fr5,fr22,fr6,fr8,fr9,fr23,fr41,fr13,fr191,fr33,fr270],[3365503719,-19391573058,-17609437344,-982696200,1990581364,7809427990,9800009354,4088835922,8521234532,1251964170,3000,1695696840,2994389572,50990298134,836970810,1431671430,159706860,30]⟩,⟨[fr232,fr183,fr104,fr211,fr119,fr108,fr98,fr91,fr5,fr8,fr41,fr191,fr33,fr239,fr157,fr14,fr215,fr270],[13732790124,14844555836,-393078480,5571810550,209591907,8935446742,2706449806,678278736,3921328755,1200,13948053312,572668572,63882744,2683064640,125196417,5227746216,2287265992,12]⟩,⟨[fr232,fr183,fr104,fr108,fr91,fr216,fr8,fr23,fr41,fr191,fr33,fr239,fr50,fr218,fr14,fr52,fr215,fr270],[2291281586,618064072,-65513080,101987868,113046456,339073802,200,2008743222,2304957582,95444762,10647124,447643046,780942799,27899027,871291036,697478521,1342978860,2]⟩]
private theorem frk17003:FQ.allOk 17 frc17003=true:=by decide +kernel
@[reducible] private noncomputable def frc17004:List FQ.C:=[⟨[fr232,fr104,fr211,fr108,fr91,fr5,fr8,fr221,fr191,fr33,fr239,fr50,fr230,fr222,fr14,fr52,fr215,fr270],[6873844758,-196539240,278990270,3315820998,339139368,3819092278,600,1421838848,286334286,31941372,1342929138,2342828397,1206086378,83697081,2613873108,2092435563,2543859932,6]⟩,⟨[fr232,fr183,fr104,fr211,fr108,fr91,fr8,fr23,fr41,fr191,fr33,fr239,fr50,fr227,fr228,fr14,fr52,fr270],[11337689078,16607831856,-196539240,6260858740,15059603244,339139368,600,4664122986,9146794906,286334286,31941372,2179899948,2342828397,3011715174,167394162,2613873108,2092435563,6]⟩,⟨[fr106,fr183,fr90,fr98,fr185,fr91,fr5,fr22,fr6,fr8,fr23,fr41,fr13,fr191,fr33,fr107,fr266,fr270],[-19064007658,-17609437344,1990581364,7809427990,9800009354,1695696840,4088835922,8521234532,1251964170,3000,2994389572,50990298134,836970810,1431671430,159706860,327565400,3365503719,30]⟩,⟨[fr106,fr183,fr211,fr90,fr98,fr185,fr5,fr6,fr8,fr9,fr41,fr13,fr191,fr33,fr107,fr14,fr215,fr270],[-445861796,-1359530030,1047187137,646513067,3123771196,1377320245,4894308703,500785668,1200,678278736,18900622894,334788324,572668572,63882744,131026160,1826592659,2392964018,12]⟩,⟨[fr106,fr183,fr211,fr119,fr108,fr98,fr91,fr6,fr8,fr100,fr41,fr191,fr33,fr268,fr107,fr14,fr215,fr270],[2130525623,2307257162,1024868851,83697081,2523432166,780942799,169569684,125196417,300,70103673,2704162644,143167143,15970686,420373326,32756540,1306936554,473341291,3]⟩,⟨[fr183,fr211,fr90,fr98,fr185,fr91,fr5,fr6,fr8,fr41,fr13,fr191,fr33,fr109,fr110,fr14,fr215,fr270],[-1359530030,1047187137,646513067,3123771196,1377320245,678278736,4894308703,500785668,1200,18900622894,334788324,572668572,63882744,183809476,393078480,1826592659,2392964018,12]⟩,⟨[fr119,fr365,fr366,fr21,fr98,fr367,fr8,fr333,fr50,fr368,fr369,fr92,fr370,fr371,fr14,fr52,fr46,fr372],[55627198,60001630,22195600,3398113370,55627198,100101136,200,3326777398,659812917,8946964,1917663178,2156686278,86985650,892687642,919555426,582087845,1077401114,2]⟩,⟨[fr378,fr119,fr365,fr366,fr373,fr21,fr108,fr98,fr80,fr367,fr8,fr11,fr12,fr379,fr369,fr14,fr52,fr372],[536790404,21103376,30000815,11097800,2236741,387504481,425568791,21103376,892693636,50050568,100,185909158,43492825,524635750,1012513373,459777713,14819248,1]⟩,⟨[fr380,fr104,fr119,fr365,fr366,fr373,fr21,fr98,fr80,fr367,fr8,fr50,fr369,fr92,fr14,fr52,fr46,fr372],[-555973921,-43492825,21103376,30000815,11097800,2236741,1337709022,21103376,368057886,50050568,100,169363296,1012513373,524635750,459777713,184182544,99066959,1]⟩,⟨[fr381,fr119,fr365,fr366,fr373,fr21,fr98,fr80,fr367,fr8,fr107,fr50,fr369,fr92,fr14,fr52,fr46,fr372],[-1624428938,63310128,90002445,33293400,6710223,4013127066,63310128,1104173658,150151704,300,43492825,508089888,3037540119,1573907250,1379333139,552547632,297200877,3]⟩,⟨[fr119,fr365,fr366,fr373,fr108,fr98,fr80,fr367,fr8,fr50,fr382,fr383,fr369,fr92,fr14,fr52,fr46,fr372],[21103376,30000815,11097800,2236741,1337709022,21103376,368057886,50050568,100,169363296,512481096,43492825,1012513373,524635750,459777713,184182544,1436775981,1]⟩,⟨[fr119,fr365,fr366,fr384,fr21,fr367,fr8,fr100,fr13,fr333,fr369,fr92,fr370,fr14,fr150,fr85,fr46,fr372],[193427389,270007335,99880200,19431268,9832761418,450455112,900,290583729,37463734,6614218809,2617649611,5526948510,391435425,4137999417,5709071138,6494970746,790949286,9]⟩,⟨[fr365,fr366,fr97,fr90,fr98,fr367,fr5,fr6,fr8,fr100,fr23,fr13,fr333,fr99,fr370,fr14,fr46,fr372],[600016300,221956000,11419318172,7973562064,4955024760,1001011360,8059668112,777250720,2000,6464293412,2311867336,556271980,12972684764,215697407,869856500,1221992196,2403406700,20]⟩,⟨[fr365,fr97,fr90,fr98,fr367,fr5,fr6,fr8,fr100,fr23,fr13,fr333,fr385,fr99,fr370,fr14,fr46,fr372],[600016300,11419318172,7973562064,4955024760,1001011360,8059668112,777250720,2000,6464293412,2311867336,556271980,12972684764,221956000,437653407,869856500,1221992196,2403406700,20]⟩,⟨[fr335,fr97,fr90,fr98,fr367,fr5,fr6,fr8,fr100,fr23,fr13,fr333,fr386,fr385,fr370,fr14,fr46,fr372],[2237702307,11419318172,7973562064,4955024760,1001011360,8059668112,777250720,2000,6464293412,2311867336,556271980,12972684764,600016300,221956000,869856500,1221992196,2403406700,20]⟩,⟨[fr335,fr104,fr97,fr90,fr98,fr367,fr5,fr6,fr8,fr100,fr23,fr13,fr386,fr385,fr389,fr14,fr46,fr372],[2237702307,-869856500,11419318172,7973562064,4955024760,1001011360,8059668112,777250720,2000,6464293412,2311867336,556271980,600016300,221956000,12972684764,1221992196,2403406700,20]⟩,⟨[fr335,fr381,fr97,fr90,fr98,fr367,fr5,fr6,fr8,fr100,fr23,fr13,fr386,fr385,fr107,fr14,fr46,fr372],[6713106921,-38048197792,34257954516,23920686192,14865074280,3003034080,24179004336,2331752160,6000,19392880236,6935602008,1668815940,1800048900,665868000,869856500,3665976588,7210220100,60]⟩,⟨[fr335,fr97,fr90,fr98,fr367,fr5,fr6,fr8,fr100,fr23,fr13,fr386,fr385,fr382,fr383,fr14,fr46,fr372],[2237702307,11419318172,7973562064,4955024760,1001011360,8059668112,777250720,2000,6464293412,2311867336,556271980,600016300,221956000,12102828264,869856500,1221992196,2403406700,20]⟩,⟨[fr119,fr392,fr21,fr108,fr98,fr80,fr367,fr5,fr6,fr8,fr385,fr354,fr394,fr370,fr14,fr116,fr120,fr372],[111254396,554806956,3971595060,185380012,111254396,2639251668,200202272,5509447244,155450144,400,44391200,932334317,120003260,173971300,1839110852,1973190316,3835326356,4]⟩,⟨[fr119,fr392,fr21,fr108,fr98,fr80,fr367,fr5,fr6,fr8,fr397,fr385,fr398,fr370,fr14,fr116,fr120,fr372],[111254396,554806956,3971595060,185380012,111254396,2639251668,200202272,5509447244,155450144,400,120003260,44391200,572324537,173971300,1839110852,1973190316,3835326356,4]⟩,⟨[fr119,fr392,fr21,fr108,fr98,fr80,fr367,fr5,fr6,fr8,fr386,fr385,fr399,fr370,fr14,fr116,fr120,fr372],[111254396,554806956,3971595060,185380012,111254396,2639251668,200202272,5509447244,155450144,400,120003260,44391200,572324537,173971300,1839110852,1973190316,3835326356,4]⟩,⟨[fr90,fr21,fr80,fr6,fr8,fr9,fr12,fr13,fr333,fr400,fr401,fr50,fr126,fr129,fr14,fr403,fr46,fr372],[2098894470,2417169170,8304179822,158918059,1200,600606816,521913900,333763188,16397151496,133173600,360009780,307432373,401379134,5709659086,3418438086,5709659086,1442044020,12]⟩,⟨[fr90,fr21,fr80,fr6,fr8,fr12,fr13,fr333,fr406,fr407,fr408,fr50,fr126,fr129,fr14,fr410,fr46,fr372],[2098894470,2417169170,8304179822,158918059,1200,521913900,333763188,16397151496,133173600,600606816,360009780,307432373,401379134,5709659086,3418438086,5709659086,1442044020,12]⟩,⟨[fr378,fr90,fr21,fr80,fr6,fr8,fr12,fr13,fr406,fr407,fr50,fr126,fr412,fr129,fr14,fr414,fr46,fr372],[6441484848,2098894470,2417169170,8304179822,158918059,1200,521913900,333763188,133173600,600606816,307432373,401379134,360009780,5709659086,3418438086,5709659086,1442044020,12]⟩]
private theorem frk17004:FQ.allOk 17 frc17004=true:=by decide +kernel
@[reducible] private noncomputable def frc17005:List FQ.C:=[⟨[fr348,fr183,fr90,fr98,fr184,fr185,fr22,fr6,fr8,fr9,fr100,fr23,fr12,fr13,fr333,fr385,fr429,fr372],[2030446745,-7539416264,4717743940,2973014856,3439126804,1442044020,2084499424,466350432,1200,600606816,3124357388,6889723288,521913900,333763188,8637347680,133173600,360009780,12]⟩,⟨[fr430,fr183,fr90,fr98,fr367,fr22,fr6,fr8,fr100,fr23,fr12,fr13,fr333,fr400,fr349,fr431,fr46,fr372],[2270787415,-12420587088,6640469300,2973014856,600606816,1123136744,466350432,1200,9447572232,8812448648,521913900,333763188,18399689328,133173600,360009780,9281660308,1442044020,12]⟩,⟨[fr430,fr183,fr90,fr367,fr5,fr8,fr12,fr13,fr188,fr156,fr333,fr400,fr349,fr14,fr150,fr189,fr46,fr372],[2237702307,-11419318172,7973562064,1001011360,8059668112,2000,869856500,556271980,777250720,11419318172,12102828264,221956000,600016300,1221992196,2643157424,14865074280,2403406700,20]⟩,⟨[fr430,fr208,fr158,fr183,fr90,fr367,fr5,fr6,fr8,fr12,fr13,fr333,fr400,fr349,fr14,fr153,fr46,fr372],[2237702307,-11419318172,2643157424,-11419318172,7973562064,1001011360,8059668112,777250720,2000,869856500,556271980,12102828264,221956000,600016300,1221992196,14865074280,2403406700,20]⟩,⟨[fr436,fr183,fr90,fr98,fr185,fr5,fr22,fr6,fr8,fr9,fr100,fr23,fr12,fr13,fr333,fr437,fr338,fr372],[2237702307,-11419318172,5570155364,4955024760,2403406700,6878253608,1181414504,777250720,2000,1001011360,4060886712,2311867336,869856500,556271980,12102828264,221956000,600016300,20]⟩,⟨[fr440,fr378,fr183,fr90,fr108,fr98,fr367,fr5,fr8,fr41,fr12,fr13,fr334,fr406,fr448,fr50,fr14,fr372],[1933125985,3351767136,-7986343704,10162935380,13529245000,7986343704,1801820448,36415600272,3600,3092004616,1565741700,1001289564,1080029340,399520800,20947381676,1399051296,6389062288,36]⟩,⟨[fr451,fr183,fr98,fr5,fr8,fr9,fr100,fr41,fr12,fr333,fr452,fr397,fr157,fr453,fr14,fr150,fr454,fr372],[-4387079115,-29770392900,2439605776,30424708368,1200,600606816,28999603064,226771920,521913900,53099300952,133173600,360009780,333763188,868702320,5517332556,18282837632,57297004992,12]⟩,⟨[fr451,fr378,fr183,fr211,fr119,fr108,fr8,fr9,fr41,fr12,fr452,fr397,fr461,fr157,fr14,fr150,fr153,fr372],[-2649674475,18909759176,17102184252,5434023544,217175580,3034233084,1200,600606816,9076677388,521913900,133173600,360009780,7318817328,116587608,5517332556,17688210324,7753168488,12]⟩,⟨[fr451,fr378,fr183,fr211,fr119,fr108,fr8,fr9,fr41,fr12,fr452,fr397,fr461,fr464,fr14,fr150,fr153,fr372],[-572324537,4852385048,3835326356,1241357320,111254396,2371599788,400,200202272,1250836652,173971300,44391200,120003260,2750506064,155450144,1839110852,4535881348,2662114568,4]⟩,⟨[fr451,fr378,fr183,fr211,fr286,fr465,fr8,fr9,fr12,fr452,fr397,fr466,fr157,fr453,fr14,fr150,fr153,fr372],[-1462359705,10020751880,10697841436,3380523152,3794280616,1522304072,400,200202272,173971300,44391200,120003260,338166824,111254396,289567440,1839110852,6907481136,2439605776,4]⟩,⟨[fr451,fr378,fr183,fr211,fr286,fr8,fr9,fr12,fr156,fr452,fr397,fr157,fr453,fr242,fr150,fr471,fr189,fr372],[-3105231861,14079532328,17410075260,5990340154,6103726114,600,300303408,260956950,1395353172,66586800,180004890,166881594,434351160,2758666278,10361221704,3646769214,3659408664,6]⟩,⟨[fr451,fr378,fr183,fr119,fr472,fr5,fr8,fr9,fr12,fr156,fr452,fr397,fr157,fr242,fr150,fr189,fr46,fr372],[780231783,240964920,-953098348,72391860,6653826432,6261723368,400,200202272,173971300,1219802888,44391200,120003260,38862536,1839110852,6907481136,2584389496,213976800,4]⟩,⟨[fr451,fr378,fr183,fr244,fr108,fr8,fr9,fr23,fr12,fr452,fr397,fr461,fr230,fr157,fr453,fr14,fr189,fr372],[-7311798525,50775589416,2781359900,43149624192,35538103832,2000,1001011360,1000698152,869856500,221956000,600016300,17921619864,8619265384,556271980,1447837200,52345178452,12198028880,20]⟩,⟨[fr451,fr378,fr183,fr211,fr119,fr286,fr8,fr9,fr12,fr452,fr397,fr157,fr481,fr14,fr150,fr153,fr482,fr372],[-2023603836009,10772040728120,12386062908660,3826926628336,3299616672,4439474715928,243600,121923183648,105948521700,27034240800,73081985340,180396681396,626917587888,1120018508868,4206656011824,1260434409120,115942370904,2436]⟩,⟨[fr451,fr378,fr183,fr119,fr486,fr487,fr488,fr8,fr9,fr12,fr452,fr397,fr242,fr150,fr153,fr46,fr482,fr372],[13513184311,79842948696,6640469300,6640469300,78882521936,150553644024,4818954464,12400,6206270432,5393110300,1376127200,3720101060,57012436412,214131915216,92163460536,8260652240,3191583024,124]⟩,⟨[fr451,fr378,fr183,fr119,fr244,fr486,fr487,fr8,fr9,fr12,fr452,fr397,fr157,fr14,fr150,fr153,fr46,fr372],[475281061,2680570696,266704540,72391860,4422612516,2439605776,5434023544,400,200202272,173971300,44391200,120003260,38862536,6261723368,6907481136,2584389496,213976800,4]⟩,⟨[fr451,fr378,fr183,fr211,fr119,fr108,fr8,fr9,fr41,fr12,fr452,fr397,fr461,fr491,fr14,fr150,fr153,fr372],[-572324537,4852385048,3835326356,1241357320,111254396,2371599788,400,200202272,1250836652,173971300,44391200,120003260,2750506064,155450144,1839110852,4535881348,2662114568,4]⟩,⟨[fr451,fr378,fr183,fr211,fr119,fr286,fr8,fr9,fr12,fr452,fr397,fr157,fr481,fr242,fr150,fr153,fr492,fr372],[-289086262287,1538862961160,1769437558380,546703804048,4412325636,634210673704,34800,17417597664,15135503100,3862034400,10440283620,24982764120,86406893952,160002644124,600950858832,181638439176,19715957304,348]⟩,⟨[fr451,fr378,fr183,fr211,fr244,fr286,fr499,fr8,fr9,fr12,fr452,fr397,fr157,fr481,fr14,fr150,fr153,fr372],[-1462359705,7765568568,9175537364,3183166944,592068624,3258757584,930235448,400,200202272,173971300,44391200,120003260,111254396,289567440,2431179476,6907481136,2439605776,4]⟩,⟨[fr451,fr378,fr183,fr244,fr286,fr487,fr8,fr9,fr12,fr452,fr397,fr157,fr481,fr14,fr150,fr153,fr492,fr372],[6950666135,25600882360,7432537140,95359148784,5029130440,94259276560,2000,1001011360,869856500,221956000,600016300,1486507428,5168778992,104554703044,34537405680,10337557984,930235448,20]⟩,⟨[fr451,fr378,fr183,fr211,fr119,fr286,fr486,fr8,fr9,fr12,fr452,fr397,fr491,fr27,fr242,fr150,fr153,fr372],[-572324537,4852385048,3835326356,1241357320,111254396,871930376,2750506064,400,200202272,173971300,44391200,120003260,155450144,532488936,1839110852,6907481136,2662114568,4]⟩,⟨[fr451,fr378,fr183,fr211,fr154,fr286,fr500,fr486,fr8,fr9,fr12,fr452,fr397,fr491,fr242,fr150,fr153,fr372],[-1049447235,11442032056,7500820812,2500273604,12420587088,1058229584,333763188,8919044568,1200,600606816,521913900,133173600,360009780,466350432,5517332556,20722443408,7986343704,12]⟩,⟨[fr451,fr378,fr183,fr244,fr286,fr486,fr487,fr8,fr9,fr12,fr452,fr397,fr157,fr481,fr14,fr150,fr153,fr372],[692456641,3259705576,556271980,10141569456,75590640,1860470896,8619265384,400,200202272,173971300,44391200,120003260,111254396,289567440,11980680308,6907481136,2439605776,4]⟩,⟨[fr451,fr378,fr183,fr211,fr119,fr286,fr501,fr486,fr8,fr9,fr12,fr452,fr397,fr502,fr242,fr150,fr153,fr372],[-1640903763,14202162520,11049559980,3584610572,295728264,2438294816,38034924,8327588040,1200,600606816,521913900,133173600,360009780,466350432,5517332556,20722443408,7986343704,12]⟩]
private theorem frk17005:FQ.allOk 17 frc17005=true:=by decide +kernel
@[reducible] private noncomputable def frc17006:List FQ.C:=[⟨[fr451,fr378,fr183,fr244,fr501,fr486,fr487,fr8,fr9,fr12,fr452,fr397,fr157,fr14,fr150,fr153,fr46,fr372],[210493583,1267893488,97156340,3333380088,36195930,1292194748,2318856542,200,100101136,86985650,22195600,60001630,19431268,4252935514,3453740568,1292194748,143184330,2]⟩,⟨[fr451,fr378,fr183,fr119,fr108,fr8,fr9,fr23,fr12,fr452,fr397,fr461,fr491,fr230,fr14,fr471,fr189,fr372],[-3949552209,19673545984,222508792,222508792,15962812116,800,400404544,2147849844,347942600,88782400,240006520,9234563420,310900288,3733551292,3678221704,11219612540,5324229136,8]⟩,⟨[fr451,fr183,fr119,fr472,fr5,fr8,fr9,fr12,fr156,fr333,fr452,fr397,fr461,fr491,fr14,fr150,fr189,fr372],[656328343,-1079285164,111254396,4914611520,1352472172,400,200202272,173971300,1190539560,11408712,44391200,120003260,369426944,155450144,1839110852,6907481136,2662114568,4]⟩,⟨[fr451,fr378,fr183,fr486,fr216,fr5,fr8,fr9,fr12,fr452,fr397,fr50,fr218,fr14,fr52,fr150,fr62,fr372],[-906087725,7428795120,2640816752,3945015668,2084544772,2465016132,400,200202272,173971300,44391200,120003260,1486507428,55627198,1839110852,1331057284,6907481136,2565226112,4]⟩,⟨[fr451,fr378,fr183,fr21,fr216,fr8,fr9,fr23,fr12,fr452,fr397,fr50,fr218,fr14,fr52,fr46,fr508,fr372],[-43980595305,234394759000,111829475460,153365577396,69597958880,2000,1001011360,118828171716,869856500,221956000,600016300,7432537140,4223151658,9195554260,6655286420,72001365580,7890031336,20]⟩,⟨[fr451,fr378,fr183,fr286,fr509,fr486,fr8,fr9,fr12,fr452,fr397,fr50,fr217,fr14,fr52,fr150,fr471,fr372],[-231271739,1737130016,600169806,1080169277,27813599,1343423520,100,50050568,43492825,11097800,30000815,371626857,600169806,459777713,332764321,1126700478,575271211,1]⟩,⟨[fr378,fr183,fr286,fr486,fr472,fr5,fr8,fr9,fr12,fr452,fr397,fr50,fr217,fr218,fr14,fr52,fr150,fr372],[1902222110,414320651,32028652,1066420109,1812175450,960138744,200,100101136,86985650,22195600,60001630,743253714,136184661,27813599,919555426,665528642,3317555907,2]⟩,⟨[fr451,fr378,fr208,fr158,fr183,fr21,fr6,fr8,fr9,fr12,fr452,fr397,fr218,fr14,fr153,fr46,fr215,fr372],[-2718263175,14396354024,2308618648,-22875758116,3977434588,2803601588,466350432,1200,600606816,521913900,133173600,360009780,166881594,5517332556,8919044568,1442044020,10198649984,12]⟩,⟨[fr451,fr378,fr183,fr472,fr5,fr8,fr9,fr100,fr12,fr452,fr397,fr50,fr222,fr242,fr52,fr150,fr46,fr372],[392973754,143345360,-465117724,3384070466,3264607452,200,100101136,186981734,86985650,22195600,60001630,743253714,27813599,919555426,665528642,4010012548,1352884630,2]⟩,⟨[fr451,fr378,fr183,fr211,fr108,fr8,fr9,fr23,fr41,fr12,fr452,fr397,fr50,fr227,fr228,fr14,fr52,fr372],[-1462359705,7765568568,11036008260,4113402392,9875191044,400,200202272,2967709908,68176744,173971300,44391200,120003260,1486507428,1860470896,111254396,1839110852,1331057284,4]⟩,⟨[fr378,fr183,fr211,fr119,fr21,fr108,fr98,fr80,fr367,fr8,fr12,fr385,fr510,fr399,fr157,fr14,fr215,fr372],[14030547624,14081195252,5143331932,217175580,681745716,4501401532,2148914164,1306425996,600606816,1200,521913900,133173600,360009780,2649674475,116587608,5517332556,3020989000,12]⟩,⟨[fr378,fr183,fr21,fr108,fr367,fr8,fr23,fr12,fr385,fr510,fr50,fr399,fr217,fr218,fr14,fr52,fr215,fr372],[14396354024,3977434588,1937026960,3175193276,600606816,1200,18258520820,521913900,133173600,360009780,4459522284,2718263175,2308618648,166881594,5517332556,3993171852,7890031336,12]⟩,⟨[fr378,fr183,fr211,fr108,fr367,fr8,fr12,fr385,fr510,fr50,fr230,fr399,fr222,fr14,fr52,fr46,fr215,fr372],[14396354024,310837914,659884618,5112220236,600606816,1200,521913900,133173600,360009780,4459522284,2493182955,2718263175,166881594,5517332556,3993171852,7583277488,4736963763,12]⟩,⟨[fr378,fr183,fr211,fr108,fr367,fr8,fr23,fr41,fr12,fr385,fr510,fr50,fr399,fr227,fr228,fr14,fr52,fr372],[7765568568,11036008260,4113402392,9875191044,200202272,400,2967709908,68176744,173971300,44391200,120003260,1486507428,1462359705,1860470896,111254396,1839110852,1331057284,4]⟩,⟨[fr378,fr183,fr211,fr119,fr21,fr108,fr98,fr80,fr367,fr8,fr12,fr386,fr385,fr511,fr157,fr14,fr215,fr372],[14030547624,14081195252,5143331932,217175580,681745716,4501401532,2148914164,1306425996,600606816,1200,521913900,360009780,133173600,2649674475,116587608,5517332556,3020989000,12]⟩,⟨[fr378,fr183,fr21,fr108,fr367,fr8,fr23,fr12,fr386,fr385,fr50,fr511,fr217,fr218,fr14,fr52,fr215,fr372],[14396354024,3977434588,1937026960,3175193276,600606816,1200,18258520820,521913900,360009780,133173600,4459522284,2718263175,2308618648,166881594,5517332556,3993171852,7890031336,12]⟩,⟨[fr378,fr183,fr211,fr108,fr367,fr8,fr12,fr386,fr385,fr50,fr230,fr511,fr222,fr14,fr52,fr46,fr215,fr372],[14396354024,310837914,659884618,5112220236,600606816,1200,521913900,360009780,133173600,4459522284,2493182955,2718263175,166881594,5517332556,3993171852,7583277488,4736963763,12]⟩,⟨[fr378,fr183,fr211,fr108,fr367,fr8,fr23,fr41,fr12,fr386,fr385,fr50,fr511,fr227,fr228,fr14,fr52,fr372],[7765568568,11036008260,4113402392,9875191044,200202272,400,2967709908,68176744,173971300,120003260,44391200,1486507428,1462359705,1860470896,111254396,1839110852,1331057284,4]⟩,⟨[fr380,fr183,fr104,fr90,fr98,fr185,fr367,fr5,fr22,fr6,fr8,fr100,fr23,fr13,fr437,fr338,fr512,fr372],[-12972684764,-11419318172,-869856500,5570155364,4955024760,2403406700,1001011360,6878253608,1181414504,777250720,2000,4060886712,2311867336,556271980,221956000,600016300,2237702307,20]⟩,⟨[fr513,fr380,fr183,fr104,fr90,fr98,fr185,fr5,fr22,fr6,fr8,fr9,fr100,fr23,fr13,fr437,fr338,fr372],[2237702307,-12972684764,-11419318172,-869856500,5570155364,4955024760,2403406700,6878253608,1181414504,777250720,2000,1001011360,4060886712,2311867336,556271980,221956000,600016300,20]⟩,⟨[fr380,fr183,fr104,fr211,fr119,fr108,fr98,fr367,fr8,fr13,fr437,fr338,fr514,fr157,fr14,fr150,fr215,fr372],[732066923364,808051365344,-28705264500,302403052366,10922038326,266074261792,142141422280,33033374880,66000,1022618574,7324548000,19800537900,143686858977,6412318440,303453290580,250329320856,120297345628,660]⟩,⟨[fr380,fr183,fr104,fr21,fr367,fr216,fr8,fr23,fr437,fr338,fr514,fr50,fr218,fr14,fr52,fr46,fr215,fr372],[13874440124,3977434588,-521913900,494982940,600606816,2308618648,1200,11332664876,133173600,360009780,2718263175,4459522284,166881594,5517332556,3993171852,3750662668,7890031336,12]⟩,⟨[fr380,fr183,fr104,fr211,fr367,fr8,fr100,fr221,fr437,fr338,fr514,fr50,fr222,fr14,fr52,fr150,fr46,fr372],[13874440124,17513716452,-521913900,6768140932,600606816,1200,1121890404,3117055320,133173600,360009780,2718263175,4459522284,166881594,5517332556,3993171852,27177130608,10700332808,12]⟩,⟨[fr380,fr183,fr104,fr211,fr108,fr367,fr8,fr23,fr41,fr437,fr338,fr514,fr50,fr227,fr228,fr14,fr52,fr372],[7591597268,11036008260,-173971300,4113402392,9875191044,200202272,400,2967709908,68176744,44391200,120003260,1462359705,1486507428,1860470896,111254396,1839110852,1331057284,4]⟩]
private theorem frk17006:FQ.allOk 17 frc17006=true:=by decide +kernel
@[reducible] private noncomputable def frc17007:List FQ.C:=[⟨[fr380,fr183,fr104,fr211,fr108,fr367,fr5,fr8,fr23,fr437,fr338,fr514,fr50,fr227,fr228,fr14,fr52,fr372],[7591597268,11036008260,-173971300,4113402392,9943367788,200202272,68176744,400,3035886652,44391200,120003260,1462359705,1486507428,1860470896,111254396,1839110852,1331057284,4]⟩,⟨[fr380,fr208,fr158,fr183,fr104,fr21,fr367,fr6,fr8,fr437,fr338,fr514,fr218,fr14,fr153,fr46,fr215,fr372],[13874440124,2308618648,-22875758116,3977434588,-521913900,2803601588,600606816,466350432,1200,133173600,360009780,2718263175,166881594,5517332556,8919044568,1442044020,10198649984,12]⟩,⟨[fr381,fr183,fr90,fr98,fr185,fr367,fr5,fr22,fr6,fr8,fr100,fr23,fr13,fr437,fr338,fr107,fr516,fr372],[-38048197792,-34257954516,16710466092,14865074280,7210220100,3003034080,20634760824,3544243512,2331752160,6000,12182660136,6935602008,1668815940,665868000,1800048900,869856500,6713106921,60]⟩,⟨[fr381,fr183,fr211,fr90,fr98,fr185,fr5,fr6,fr8,fr9,fr11,fr13,fr437,fr338,fr107,fr14,fr215,fr372],[-224496088,-401637586,616998010,945423235,2148607616,104024000,2248442885,233175216,600,300303408,1986300564,166881594,66586800,180004890,86985650,1605195043,1003706287,6]⟩,⟨[fr381,fr183,fr211,fr119,fr108,fr98,fr367,fr6,fr8,fr11,fr437,fr338,fr517,fr107,fr14,fr46,fr215,fr372],[8708200416,9720603784,4206637350,333763188,10347870818,3233071454,600606816,466350432,1200,780169794,133173600,360009780,1716973611,173971300,5517332556,7249514300,1785375284,12]⟩,⟨[fr183,fr211,fr90,fr98,fr185,fr367,fr5,fr6,fr8,fr23,fr13,fr437,fr338,fr382,fr383,fr14,fr215,fr372],[-354579258,95315972,204791047,495502476,145024698,100101136,859830993,77725072,200,662100188,55627198,22195600,60001630,16841596,86985650,424714983,555268825,2]⟩]
private theorem frk17007:FQ.allOk 17 frc17007=true:=by decide +kernel
@[reducible] private noncomputable def frc18000:List FQ.C:=[⟨[fr90,fr98,fr5,fr6,fr8,fr9,fr100,fr23,fr12,fr13,fr16,fr124,fr125,fr126,fr127,fr14,fr128,fr46,fr94],[10135918170,15669396080,11868011886,2492789100,6000,3362067300,19615241404,5927862932,1669873800,1674406560,37018031028,2919415020,287427180,13425168558,8821159371,15871464690,8821159371,82405550940,60]⟩,⟨[fr90,fr98,fr5,fr6,fr8,fr100,fr23,fr12,fr13,fr16,fr134,fr135,fr136,fr126,fr127,fr14,fr137,fr46,fr94],[10135918170,15669396080,11868011886,2492789100,6000,19615241404,5927862932,1669873800,1674406560,37018031028,2919415020,3362067300,287427180,13425168558,8821159371,15871464690,8821159371,82405550940,60]⟩,⟨[fr90,fr98,fr5,fr6,fr8,fr100,fr23,fr12,fr13,fr16,fr134,fr135,fr126,fr127,fr140,fr14,fr141,fr46,fr94],[10135918170,15669396080,11868011886,2492789100,6000,19615241404,5927862932,1669873800,1674406560,37018031028,2919415020,3362067300,13425168558,8821159371,287427180,15871464690,8821159371,82405550940,60]⟩,⟨[fr142,fr90,fr98,fr3,fr5,fr6,fr8,fr11,fr12,fr13,fr145,fr126,fr127,fr146,fr140,fr147,fr14,fr46,fr94],[665470554,1013591817,1344826920,2368973631,1001464386,249278910,600,1702635567,166987380,167440656,1270421083,614637913,336206730,291941502,28742718,336206730,1587146469,5871581463,6]⟩,⟨[fr170,fr168,fr90,fr108,fr80,fr6,fr8,fr13,fr105,fr50,fr126,fr129,fr171,fr93,fr172,fr14,fr143,fr46,fr94],[194627668,19161812,675727878,777005318,3008842446,103667555,400,111627104,558089692,62518385,110908182,1902772202,57485436,111324920,224137820,1058097646,1289379046,6270708714,4]⟩,⟨[fr170,fr168,fr90,fr80,fr3,fr5,fr8,fr13,fr105,fr145,fr50,fr126,fr174,fr175,fr171,fr93,fr14,fr46,fr94],[291941502,28742718,1013591817,888886814,3313374190,1229434439,600,167440656,837134538,2394942416,249278910,166362273,336206730,583883004,86228154,166987380,1587146469,4927180904,6]⟩,⟨[fr90,fr98,fr5,fr6,fr8,fr9,fr100,fr23,fr41,fr12,fr13,fr16,fr124,fr125,fr126,fr127,fr14,fr128,fr270],[2529791640,3904713995,2939531508,625982085,1500,847848420,4900004677,1497194786,20595144390,491348100,418485405,9204438429,715835715,79853430,3365503719,2201179668,4004891130,2201179668,15]⟩,⟨[fr90,fr98,fr5,fr6,fr8,fr100,fr23,fr41,fr12,fr13,fr16,fr134,fr135,fr136,fr126,fr127,fr14,fr137,fr270],[2529791640,3904713995,2939531508,625982085,1500,4900004677,1497194786,20595144390,491348100,418485405,9204438429,715835715,847848420,79853430,3365503719,2201179668,4004891130,2201179668,15]⟩,⟨[fr90,fr98,fr5,fr6,fr8,fr100,fr23,fr41,fr12,fr13,fr16,fr134,fr135,fr126,fr127,fr140,fr14,fr141,fr270],[2529791640,3904713995,2939531508,625982085,1500,4900004677,1497194786,20595144390,491348100,418485405,9204438429,715835715,847848420,3365503719,2201179668,79853430,4004891130,2201179668,15]⟩,⟨[fr142,fr90,fr108,fr5,fr6,fr8,fr100,fr11,fr41,fr12,fr13,fr271,fr126,fr127,fr146,fr140,fr147,fr14,fr270],[324442311,505958328,1925057173,1791186809,125196417,300,678278736,1266054931,2193971705,98269620,83697081,1804441664,312212411,169569684,143167143,15970686,169569684,800978226,3]⟩,⟨[fr170,fr168,fr90,fr108,fr5,fr8,fr41,fr13,fr105,fr50,fr126,fr129,fr171,fr93,fr172,fr14,fr143,fr189,fr270],[143167143,15970686,505958328,2829428821,2243372633,300,1289600057,83697081,432533949,125196417,86119499,1419541054,47912058,98269620,169569684,800978226,963637084,2092435563,3]⟩,⟨[fr170,fr168,fr90,fr108,fr5,fr6,fr8,fr11,fr41,fr13,fr105,fr271,fr126,fr174,fr129,fr171,fr93,fr14,fr270],[143167143,15970686,505958328,2829428821,2243372633,125196417,300,2189998675,1289600057,83697081,432533949,2266413536,86119499,169569684,286334286,47912058,98269620,800978226,3]⟩,⟨[fr90,fr98,fr5,fr6,fr8,fr9,fr100,fr23,fr12,fr13,fr333,fr400,fr401,fr126,fr127,fr14,fr402,fr46,fr372],[3498157450,4955024760,3584263498,777250720,2000,1001011360,6464293412,2311867336,869856500,556271980,12102828264,221956000,600016300,4475404614,2854829543,5697396810,2854829543,2403406700,20]⟩,⟨[fr90,fr98,fr5,fr6,fr8,fr100,fr23,fr12,fr13,fr333,fr406,fr407,fr408,fr126,fr127,fr14,fr409,fr46,fr372],[3498157450,4955024760,3584263498,777250720,2000,6464293412,2311867336,869856500,556271980,12102828264,221956000,1001011360,600016300,4475404614,2854829543,5697396810,2854829543,2403406700,20]⟩,⟨[fr90,fr98,fr5,fr6,fr8,fr100,fr23,fr12,fr13,fr333,fr406,fr407,fr126,fr127,fr412,fr14,fr413,fr46,fr372],[3498157450,4955024760,3584263498,777250720,2000,6464293412,2311867336,869856500,556271980,12102828264,221956000,1001011360,4475404614,2854829543,600016300,5697396810,2854829543,2403406700,20]⟩,⟨[fr378,fr90,fr98,fr3,fr5,fr6,fr8,fr11,fr12,fr13,fr145,fr271,fr126,fr127,fr416,fr412,fr417,fr14,fr372],[818315160,1049447235,1201213632,721022010,871145847,233175216,600,3280526646,260956950,166881594,1278921344,1707693012,601094111,300303408,66586800,180004890,300303408,1709219043,6]⟩,⟨[fr422,fr423,fr90,fr21,fr80,fr6,fr8,fr13,fr389,fr50,fr126,fr129,fr171,fr370,fr424,fr14,fr414,fr46,fr372],[133173600,360009780,2098894470,2417169170,8304179822,158918059,1200,333763188,1868362476,307432373,401379134,4629629746,1080029340,521913900,600606816,3418438086,3762675730,1442044020,12]⟩,⟨[fr422,fr423,fr90,fr80,fr3,fr5,fr8,fr13,fr389,fr145,fr271,fr50,fr126,fr174,fr175,fr171,fr370,fr14,fr372],[133173600,360009780,2098894470,815608866,1442044020,2535700893,1200,333763188,1868362476,4952870063,2864345409,466350432,401379134,600606816,266347200,1080029340,521913900,3418438086,12]⟩,⟨[fr440,fr183,fr441,fr98,fr185,fr367,fr442,fr22,fr6,fr8,fr12,fr13,fr333,fr334,fr406,fr443,fr444,fr153,fr372],[960485835,-4960156742,1704822848,534023672,3320234650,400404544,1105898420,2962247596,310900288,800,347942600,222508792,5625990252,240006520,88782400,1105898420,2358871970,4343958696,8]⟩]
private theorem frk18000:FQ.allOk 18 frc18000=true:=by decide +kernel
@[reducible] private noncomputable def frc19000:List FQ.C:=[⟨[fr162,fr163,fr90,fr98,fr5,fr6,fr8,fr9,fr100,fr23,fr13,fr105,fr126,fr127,fr164,fr93,fr147,fr14,fr46,fr94],[2919415020,287427180,10135918170,15669396080,11868011886,2492789100,6000,1242019509,19615241404,5927862932,1674406560,38687904828,13425168558,7958877831,862281540,1669873800,2120047791,15871464690,82405550940,60]⟩,⟨[fr162,fr163,fr90,fr98,fr5,fr6,fr8,fr100,fr23,fr13,fr105,fr126,fr127,fr165,fr93,fr147,fr166,fr14,fr46,fr94],[2043590514,201199026,7095142719,10968577256,7313992713,1744952370,4200,12240245572,2162272838,1172084592,29068764594,8900810187,5802205707,1242019509,1168911660,1715024679,638422431,11110025283,57683885658,42]⟩,⟨[fr167,fr168,fr90,fr108,fr98,fr5,fr6,fr8,fr11,fr13,fr105,fr126,fr127,fr165,fr93,fr147,fr14,fr169,fr46,fr94],[291941502,28742718,1013591817,1736046062,1689739536,1697031109,249278910,600,368399784,167440656,2526874074,729608785,422434884,1532270177,166987380,336206730,1587146469,948387173,9976601156,6]⟩,⟨[fr167,fr168,fr90,fr98,fr3,fr5,fr6,fr8,fr11,fr13,fr105,fr145,fr126,fr127,fr173,fr93,fr147,fr14,fr46,fr94],[291941502,28742718,1013591817,1689739536,2196517323,829008078,249278910,600,2564917107,167440656,2526874074,868023031,729608785,422434884,583883004,166987380,336206730,1587146469,6044037771,6]⟩,⟨[fr162,fr163,fr90,fr98,fr5,fr6,fr8,fr9,fr100,fr23,fr41,fr13,fr105,fr126,fr127,fr164,fr93,fr147,fr14,fr270],[715835715,79853430,2529791640,3904713995,2939531508,625982085,1500,317900472,4900004677,1497194786,20595144390,418485405,9695786529,3365503719,1961619378,239560290,491348100,529947948,4004891130,15]⟩,⟨[fr162,fr163,fr90,fr98,fr5,fr6,fr8,fr100,fr23,fr41,fr13,fr105,fr126,fr127,fr165,fr93,fr147,fr166,fr14,fr270],[1002170001,111794802,3541708296,5466599593,3606703356,876374919,2100,6097045415,1078791190,28833202146,585879567,14591382651,4457384829,2890911252,635800944,687887340,886571250,300416538,5606847582,21]⟩,⟨[fr167,fr168,fr90,fr108,fr98,fr5,fr6,fr8,fr11,fr41,fr13,fr105,fr126,fr127,fr165,fr93,fr147,fr14,fr169,fr270],[143167143,15970686,505958328,799599229,869926968,793494353,125196417,300,266952507,3319429649,83697081,1302460917,376095155,217481742,742513972,98269620,169569684,800978226,456179686,3]⟩,⟨[fr167,fr168,fr90,fr108,fr98,fr5,fr6,fr8,fr100,fr41,fr13,fr105,fr271,fr126,fr127,fr165,fr93,fr147,fr14,fr270],[429501429,47912058,1517874984,4490468938,518109653,4472154310,375589251,900,2091671251,7866617696,251091243,3907382751,2737078116,1128285465,652445226,859002858,294808860,508709052,2402934678,9]⟩,⟨[fr419,fr420,fr90,fr98,fr5,fr6,fr8,fr9,fr100,fr23,fr13,fr389,fr126,fr127,fr164,fr370,fr417,fr14,fr46,fr372],[221956000,600016300,3498157450,4955024760,3584263498,777250720,2000,390142717,6464293412,2311867336,556271980,12972684764,4475404614,1054780643,1800048900,869856500,610868643,5697396810,2403406700,20]⟩,⟨[fr419,fr420,fr90,fr108,fr98,fr3,fr5,fr6,fr8,fr11,fr13,fr389,fr145,fr126,fr127,fr165,fr370,fr417,fr14,fr372],[66586800,180004890,1049447235,722632944,1733908032,1443654954,966115119,233175216,600,2185856766,166881594,2668089270,296128072,778658911,433477008,540014670,260956950,300303408,1709219043,6]⟩,⟨[fr419,fr420,fr90,fr98,fr5,fr6,fr8,fr100,fr23,fr13,fr389,fr126,fr164,fr171,fr370,fr417,fr421,fr14,fr46,fr372],[155369200,420011410,2448710215,3468517332,2196870275,544075504,1400,4056834128,994078788,389390386,9705107682,2976726143,1881337865,390142717,608899550,79404317,621303635,3988177767,1682384690,14]⟩,⟨[fr425,fr423,fr90,fr98,fr3,fr5,fr6,fr8,fr100,fr23,fr13,fr389,fr126,fr127,fr173,fr370,fr417,fr14,fr46,fr372],[199760400,540014670,3148341705,4351983718,322615698,3096790869,699525648,1800,5731833218,1715049478,500644782,12886360650,3963341013,2520954234,399520800,782870850,900910224,5127657129,1840450332,18]⟩]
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
theorem cashG512x68pd97a308cbb:MixRules62 .psi 512 ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917:=by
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
     ·rcases splitGap53 h.modT (by decide) (258) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 0 z0x0 h.pay.floor ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d1x1 d3x0 h.bi hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 1 z0x0 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d3x0 h.bi hz.hw ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 3 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 ezr ez erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d3x2 d2x1 d0x0 az h.bi hz.hw ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 5 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 9 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 10 z0x0 h.q.hv.2 d1x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 13 z0x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 h.limit ζ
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 ezr erz h.q.hL d5x1 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 18 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 20 z0x0 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 21 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 22 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi d3x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc d2x1 z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 1 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 3 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 4 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 5 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 ezr erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 12 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 13 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 14 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 15 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 4 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 18 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 7 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 19 z0x0 ezr erz h.q.hL d3x1 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 21 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 23 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 0 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 1 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 z0x0 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 2 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 3 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 4 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 5 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 6 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 7 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 8 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 2 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 9 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 z0x0 d1x1 h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 10 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d3x1 z0x0 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 11 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 12 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 13 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 14 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 15 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 16 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 17 z0x1 d1x1 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg d0x0 cm h.bi uk h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 18 z0x1 h.so h.q.hv.2 uv h.q.hL d1x0 h.pay.pole.1 h.cz h.pay.pos hg d1x2 ut d0x0 cm h.bi h.q.he.2 ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 0 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.pay.pos hg z0x0 cm h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 1 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg d1x2 z0x0 cm h.bi h.q.he.2 ζ
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 19 z0x0 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg z0x1 d2x2 ut d0x0 cm h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 20 z0x0 d2x1 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d1x0 ut d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 21 z0x0 d2x0 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d2x1 ut d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 22 z0x0 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d0x0 h.bi h.q.he.2 ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 23 her h.so h.q.hv.2 uv h.q.hi h.pay.pole.1 h.cz d0x1 h.pay.pos d1x2 z0x0 z0x2 cm h.bi gr h.q.he.2 ζ
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 0 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 0 d1x0 d0x0)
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
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 1 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 1 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 10 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 2 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 11 g0x0 h.so ie uv h.q.hi h.cz h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 3 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 3 g0x0 h.so av ue h.q.hi h.pay.pole.1 h.cz un h.q.hc h.pay.pos rv hs d0x0 d2x2 wax2 lmu2 h.bi h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 w (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 0 g0x0 hk ue h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax0 d2x2 wax2 h.bi d3x0 uk re d4x0 ζ
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 1 g0x0 d4x0 h.so h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hs wax0 d2x2 wax2 d6x0 h.bi d5x0 h.q.he.2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 2 g0x0 hk d6x0 h.so h.pay.pole.1 h.cz h.q.hc h.pay.pos wax0 d2x2 wax2 h.bi d3x0 d5x0 h.q.he.2 re ζ
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d5x1 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 g0x0 hk h.q.hv.2 ue h.cz h.q.hc h.pay.pos d5x0 d5x2 wax0 d2x2 wax2 d6x1 h.bi d3x0 uk h.q.he.2 ζ
     ·have vr:=hv d3x0
      rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 13 g0x0 d3x0 h.so h.q.hv.2 h.pay.pole.1 h.cz h.q.hc h.pay.pos hs wax0 d2x2 wax2 d0x0 h.bi d4x0 d3x5 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 frk2000 0 vr d5x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 3 g0x0 d3x0 h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d5x0 hs wax0 d2x2 wax2 h.bi d3x5 h.q.he.2 ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 15 wax0 high.eq av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hc h.pay.pos hg d0x1 wax1 d1x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 16 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos d1x1 d1x2 hg d0x1 wax1 h.bi um h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 17 wax0 high.eq h.so av la h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x3 wax3 ut h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (358) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (178) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 4 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d3x0 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 5 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d3x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 18 wax0 g0x0 high.eq d2x0 h.so la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 d0x2 d3x0 d1x0 h.q.he.2 ζ
      ·rcases splitGap53 h.q.hp (by decide) (179) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 6 wax0 high.eq d3x1 d3x3 hg d4x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 19 wax0 g0x0 d3x1 d3x0 high.eq h.pay.floor ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc wax2 d0x2 d4x0 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 20 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos d1x1 d1x2 hg wax2 d0x2 h.bi um h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.modT (by decide) (174) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 21 wax0 g0x0 high.eq lm h.pay.floor av h.cz wax1 h.q.ha h.q.hc d2x2 wax2 d1x1 d4x0 h.bi d3x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 22 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d4x0 h.bi h.q.he.2 high.w2 ζ
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d3x4)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (1653) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 23 wax0 g0x0 high.eq h.q.hv.2 d0x1 h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x2 d0x3 h.bi d0x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 0 wax0 g0x0 high.eq d2x0 av h.pay.pole.1 h.cz wax1 un h.q.hc d1x2 wax2 d0x2 d0x3 h.bi h.q.he.2 high.w2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 1 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc d0x1 d1x2 wax2 ut d0x3 h.bi d0x0 d2x0 h.q.he.2 ζ
     ·exact False.elim (FQ.f6 frk6000 0 d2x0 d2x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 2 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 2 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 3 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc d2x1 y7 wax0 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 4 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 5 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 6 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 6 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 7 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 d2x1 ge8 d1x1 h.bi h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 8 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x2 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 12 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz d0x1 h.q.hv.1 h.pay.pos y2 y ut h.q.he.2 ζ
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 7 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d4x0 h.q.he.2)
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 T (355) with d6x0|d6x0
         ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
          ·rcases step53 p (286) with d8x0|d8x0
           ·rcases step53 b (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 13 g0x0 high.eq g0x1 lm h.pay.floor h.q.hL h.cz y2 y d0x0 d4x0 d2x1 d7x0 d9x0 d3x0 d5x0 d8x0 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 g0x0 high.eq g0x1 lm d9x0 h.q.hL h.cz y2 y d0x0 d4x0 d2x1 d7x0 h.bi d3x0 d5x0 h.q.he.2 ζ
           ·rcases step53 b (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 15 g0x0 high.eq g0x1 lm h.pay.floor h.q.hL h.q.hi h.cz y2 y d0x0 d4x0 d2x1 d9x0 d3x0 d5x0 h.q.he.2 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 16 g0x0 high.eq g0x1 lm d9x0 d8x0 h.q.hL h.cz y2 y d0x0 d4x0 d2x1 h.bi d3x0 d5x0 h.q.he.2 ζ
          ·exact False.elim (FQ.f2 frk2000 1 un d7x0 d6x0)
         ·rcases step53 k (724) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 8 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d0x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 17 g0x0 high.eq g0x1 lm h.pay.floor d6x0 d7x0 h.q.hL h.cz y2 y d0x0 d4x0 h.bi d3x0 d5x0 h.q.he.2 ζ
        ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 9 g0x0 lm h.q.hv.2 h.q.hv.1 d5x2 d6x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 18 g0x0 high.eq g0x1 h.pay.floor h.q.hv.2 ie h.q.hL h.cz y2 y d0x0 d6x0 high.w5 d2x1 h.bi d3x0 um ζ
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d3x4)
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 7 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d2x0 h.q.he.2)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 19 g0x0 high.eq g0x1 lm h.q.hL h.cz y2 y d0x0 d2x0 ut d1x3 h.bi d1x0 d4x0 d3x0 high.w2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 20 g0x0 high.eq g0x1 d4x0 h.q.hL d1x1 h.cz y2 y d0x0 ut d1x2 d1x3 h.bi d1x0 d3x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 21 g0x0 d3x1 d3x0 high.eq g0x1 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz y2 y d0x0 d1x3 h.bi d3x5 h.q.he.2 high.w2 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (725) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 10 high.eq g0x0 lm d1x1 d0x0 d4x0 d2x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 22 g0x0 high.eq g0x1 lm d5x0 h.q.hL h.q.hi h.cz h.q.ha y2 y ut d1x3 d3x0 d1x0 d2x0 h.q.he.2 ζ
       ·exact False.elim (FQ.f3 frk3000 2 d4x0 d1x1 d2x0 h.q.he.2)
      ·exact False.elim (FQ.f4 frk4000 0 d3x0 d1x1 h.bi d2x0 h.q.he.2)
     ·exact False.elim (FQ.f6 frk6000 0 d2x0 d2x1 h.q.hi d1x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 23 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 23 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 h.q.he.2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 0 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y g0x1 ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 1 d0x0 g0x0 high.eq lm h.so av la h.q.hi h.b0 h.cz d0x1 h.pay.pos y2 y g0x1 ut h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 2 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha y2 y d0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 3 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos y2 y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
theorem cashG512x68p9e20c25c59:MixRules62 .psi 512 ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ 47722381:=by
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 4 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 5 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 6 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 7 z0x0 ezr ez erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d3x2 d2x1 d0x0 az h.bi hz.hw ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 8 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 9 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 10 z0x0 ez d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 z0x0 ez erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 12 z0x0 h.q.hv.2 erz h.q.hL d3x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 13 z0x0 h.q.hv.2 d1x2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 14 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 16 z0x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 h.limit ζ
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
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 17 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 18 z0x0 ezr erz h.q.hL d5x1 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 19 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 20 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 21 z0x0 ezr erz h.q.hL d5x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 22 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 23 z0x0 h.q.hv.2 erz h.q.hL d4x1 d4x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 0 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 1 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit d3x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 2 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi d3x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 3 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc d2x1 z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 4 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 5 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 d2x2 ut d1x3 h.bi d1x0 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 6 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 22 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 7 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 8 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 11 z0x0 ezr erz h.q.hL d3x1 d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 15 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 16 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 17 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 hz.hw ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 18 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 13 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 19 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact False.elim (FQ.f3 frk3000 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 20 z0x0 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 22 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 7 z0x0 ez erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 21 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 9 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 10 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 22 z0x0 ezr erz h.q.hL d3x1 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 0 z0x0 h.q.hv.2 erz h.q.hL d3x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 1 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 2 z0x0 ezr erz h.q.hL d3x0 h.cz h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 d4x0 re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 11 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 12 z0x0 ez h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 23 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16004 14 z0x0 ez h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16003 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut h.bi d1x0 h.limit ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 3 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d2x1 z0x1 d2x2 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 1 z0x0 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 4 z0x0 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 5 z0x0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d3x1 z0x1 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 6 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 7 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 8 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 9 z0x0 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d2x1 z0x1 ut d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 10 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 11 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d2x1 z0x1 d1x3 h.bi h.limit h.q.he.2 ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 2 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 12 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 z0x0 d1x1 h.bi hz.hw ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 13 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d3x1 z0x0 d2x1 d0x0 az h.bi hz.hw ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 14 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 h.bi h.limit d1x1 h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 15 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 h.limit ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 16 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 17 ez h.q.hv.2 d1x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 ut z0x0 d1x3 h.bi d1x0 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 18 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d0x0 d1x3 h.bi h.limit h.q.he.2 ζ
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 19 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc z0x1 d2x1 z0x0 d1x3 h.bi h.limit h.q.he.2 ζ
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 20 z0x1 d1x1 h.so h.q.hv.2 ie uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg d0x0 cm h.bi uk ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 21 z0x1 h.so ie h.q.hL d1x0 h.q.hi h.cz h.q.he.1 h.pay.pos hg d1x2 ut d0x0 cm h.bi um ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 4 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.pay.pos hg z0x0 cm h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 5 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg d1x2 z0x0 cm h.bi ζ
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 22 z0x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos hg z0x1 d2x2 ut d0x0 cm h.bi um ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16005 23 z0x0 d2x1 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 d1x0 ut d0x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 0 z0x0 d2x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 ut d0x0 h.bi um ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 1 z0x0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d0x0 h.bi um ζ
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 6 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg z0x1 d2x2 cm h.bi ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 1 d2x0 d1x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 7 z0x0 d2x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d1x0 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 8 z0x0 d2x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x1 h.bi ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 9 z0x0 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 1 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 2 h.so ie h.b0 h.cz d0x1 h.q.he.1 h.pay.pos hg d1x2 z0x0 ut z0x2 cm h.bi gr um ζ
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 0 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 0 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 10 h.pay.floor her ie av uv h.q.hL h.b0 h.cz d1x1 ut d0x0 z0x2 cm h.bi gr um hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 11 h.pay.floor ie av uv h.q.hL h.b0 h.cz hg z0x2 d0x1 ut z0x0 cm h.bi gr um hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 12 h.pay.floor ie av uv h.q.hL h.q.hi h.cz hg z0x1 d0x1 ut z0x0 cm h.bi gr um hw ζ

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
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 13 h.so ie h.q.hi h.cz hL h.q.he.1 h.q.hc h.pay.pos hg d3x1 wax1 ut hs d0x0 h.bi d3x0 um ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 1 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 7 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 14 h.so ie h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 um ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 8 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 15 g0x0 h.so ie h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 um ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 3 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 9 g0x0 h.so ie h.q.hi h.pay.pole.1 h.cz h.q.ha un h.q.he.1 h.q.hc h.pay.pos ur hs d0x0 d2x2 wax2 lmu2 h.bi ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 3 g0x0 h.so ie h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.pay.pos ur hs wax0 d2x2 wax2 h.bi ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 4 y2 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 5 y2 y h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 lmu h.bi ζ
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 6 y2 y h.so ie av h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos g0x0 hs d2x0 d0x0 cm lmu h.bi d1x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 10 y2 y h.so ie h.q.hi h.cz h.q.he.1 h.pay.pos g0x0 ut hs d0x0 d2x0 cm lmu2 h.bi d1x0 um ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 7 y2 y h.so ie av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos g0x0 ur hs d2x0 d0x0 cm lmu h.bi ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 11 y2 y h.so ie h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos g0x0 ur hs d1x0 d0x0 d2x0 cm h.bi ζ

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
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 16 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
    ·rcases step53 r (460) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 11 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 17 wax0 high.eq d2x0 h.so av la h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg d0x1 wax1 ut d1x0 ζ
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 4 wax0 g0x0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos d0x1 wax1 d1x0 h.bi d2x0 ζ
     ·rcases step53 r (462) with d3x0|d3x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 12 wax0 high.eq h.so ie h.b0 h.q.hv.1 d2x2 hg d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 5 wax0 g0x0 d3x0 h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos d2x0 d2x1 d0x1 wax1 h.bi ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 18 wax0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg d0x3 wax3 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
     ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 4 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
     ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 5 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d2x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 19 wax0 high.eq d1x0 la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 d0x2 d3x0 d4x0 d2x0 ζ
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 6 wax0 high.eq d4x1 d4x3 hg d3x0 h.q.he.2)
      ·rcases step53 w (666) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 6 wax0 g0x0 ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d3x0 h.bi d2x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 7 wax0 g0x0 d4x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d2x0 ζ
     ·rcases step53 k (333) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 13 wax0 high.eq h.so ie h.b0 h.q.hv.1 d2x2 hg d3x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 20 wax0 high.eq d4x0 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos d2x1 d2x2 hg wax2 d0x2 d3x0 um ζ
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (FQ.f1 frk1000 0 d2x1 d4x0)
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d2x1 d5x0)
        ·rcases step53 r (360) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 14 wax0 high.eq d3x0 d2x2 hg d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 21 wax0 g0x0 high.eq d3x0 d6x0 h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d5x1 h.bi d4x1 um ζ
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 22 wax0 g0x0 high.eq lm h.pay.floor ie av h.cz wax1 h.q.ha h.q.hc d2x2 wax2 d1x1 d3x0 h.bi high.w2 ζ
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d5x0|d5x0
        ·rcases step53 p (658) with d6x0|d6x0
         ·rcases step53 a (1) with d7x0|d7x0
          ·exact False.elim (FQ.f11 (x10:=0) frk11000 15 wax0 high.eq g0x0 h.q.hi un h.q.he.1 d3x0 d1x1 d5x0 d6x0 d7x0)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·exact False.elim (FQ.f2 frk2000 2 d7x0 d8x0 ay)
           ·rcases step53 k (426) with d9x0|d9x0
            ·exact False.elim (FQ.f11 frk11000 16 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 d1x1 d5x0 d9x0 d6x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17002 23 wax0 g0x0 high.eq d9x0 ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc d2x2 wax2 d1x1 d5x0 h.bi d4x0 d6x0 ζ
         ·rcases step53 k (426) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 0 wax0 g0x0 high.eq ie h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d3x0 high.w5 d1x1 d5x0 h.bi d7x0 d4x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 1 wax0 g0x0 high.eq d7x0 ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc d2x2 wax2 d3x0 d1x1 d5x0 h.bi d4x0 ζ
        ·rcases step53 k (426) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 2 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc d2x2 wax2 d3x0 high.w5 d1x1 h.bi d6x0 d4x0 ζ
         ·rcases step53 T (686) with d7x0|d7x0
          ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 3 wax0 g0x0 high.eq d6x0 ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc d2x2 wax2 d3x0 d1x1 d8x0 h.bi d4x0 ζ
           ·exact False.elim (FQ.f2 frk2000 3 un d8x0 d7x0)
          ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
           ·exact False.elim (FQ.f2 frk2000 4 d7x0 d8x0 d4x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 4 wax0 g0x0 high.eq h.pay.floor d6x0 ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc d2x2 wax2 d3x0 d8x0 h.bi d4x0 ζ
       ·rcases splitGap53 h.q.hp (by decide) (171) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 5 wax0 g0x0 high.eq lm h.pay.floor ie uv h.cz wax1 h.q.hc d4x2 d2x2 wax2 d1x1 d5x0 h.bi um ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 6 wax0 g0x0 high.eq h.pay.floor ie uv h.cz wax1 h.q.he.1 h.q.hc d4x0 d2x2 wax2 d5x0 high.w5 d1x1 h.bi ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 7 wax0 g0x0 high.eq ie h.cz wax1 h.q.ha h.q.hv.1 h.q.hc d1x2 wax2 ut d0x3 d2x0 h.bi d0x0 high.w2 ζ
     ·rcases step53 p (1679) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 8 wax0 g0x0 high.eq ie d0x1 h.q.hi h.cz wax1 h.q.hc d1x2 wax2 d2x0 ut d0x3 h.bi d0x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 9 wax0 g0x0 high.eq d3x0 ie d0x1 h.q.hi h.cz wax1 h.q.he.1 h.q.hc d1x2 wax2 d2x0 ut h.bi d0x0 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 10 wax0 g0x0 high.eq lm h.q.hi h.cz wax1 h.q.ha h.q.hc d0x1 d1x2 wax2 ut d0x3 h.bi d0x0 d2x0 ζ
     ·exact False.elim (FQ.f6 frk6000 0 d2x0 d2x1 h.q.hi d0x2 h.q.he.2 high.w2)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 11 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 ζ
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 11 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d1x2 wax2 ut d0x1 d0x3 h.bi d0x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 12 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc d2x1 y7 wax0 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 13 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 14 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc d0x1 d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 15 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 15 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 16 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 d2x1 ge8 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 17 g0x0 high.eq ie h.q.hL d0x1 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 18 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc d0x1 wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 19 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 19 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 20 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 21 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz d0x1 h.q.hv.1 h.q.he.1 h.pay.pos y2 y ζ
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 22 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 y2 y d0x0 d2x1 h.bi high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17003 23 g0x0 high.eq g0x1 ie h.q.hL d1x1 h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x3 h.bi d1x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 0 g0x0 g0x1 lm ie h.q.hL h.q.hi h.cz d1x1 y2 y d0x0 ut high.w5 d1x3 h.bi d1x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 1 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 1 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d1x1 d1x3 h.bi d1x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 2 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 3 g0x0 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz d0x1 h.q.he.1 h.pay.pos y2 y g0x1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 4 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.he.1 y2 y d0x0 g0x1 h.bi high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 5 high.eq lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y2 y g0x0 g0x1 h.bi high.w2 ζ
theorem cashG64x68pc00a6ed276:MixRules62 .psi 64 ⟨1660117325,1200339612,-1726870284,349815745,1018506370,-1368306115,-275252656,0,43492825,1248135780,27813599,38862536,-536790404,100,50050568,0,30000815⟩ 11097800:=by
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 8 z0x0 d2x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 ut az h.bi d1x0 ζ
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 9 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d0x1 z0x1 d2x0 h.bi h.limit d3x1 h.q.he.2 ζ
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 10 z0x0 ez d3x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 11 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d4x1 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 13 z0x0 h.q.hv.2 d3x2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 14 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit re ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
      ·rcases h.zero66 with d4x0|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 16 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.hc d0x1 z0x1 d3x3 h.bi d5x0 d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 18 z0x0 h.q.hv.2 erz h.q.hL d5x1 d5x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 19 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 20 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 21 z0x0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d0x1 z0x1 d3x3 h.bi d4x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 22 z0x0 ez h.q.hv.2 d3x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.zero67 with d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 frk1000 0 d6x0 d1x0)
         ·exact False.elim (FQ.f3 frk3000 0 d3x1 d6x0)
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 23 z0x0 erz h.q.hL d6x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d7x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 12 z0x0 h.q.hv.2 erz h.q.hL d7x1 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 14 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 1 z0x0 erz h.q.hL d6x1 d6x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 d7x0 d5x0 re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 ez erz h.q.hL d7x1 d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 3 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 4 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 5 z0x0 ez erz h.q.hL d6x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 hz.hw ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 6 z0x0 erz h.q.hL d6x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d7x0 d5x0 re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 7 z0x0 ez erz h.q.hL d7x1 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 3 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 4 z0x0 ez erz h.q.hL d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 hz.hw ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
         ·rcases h.zero67plus with d7x0|d7x0|d7x0|d7x0|⟨d7x0,d7x1⟩|d7x0|d7x0|d7x0
          ·exact False.elim (FQ.f1 frk1000 0 d7x0 d1x0)
          ·exact False.elim (FQ.f3 frk3000 0 d3x1 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 8 z0x0 erz h.q.hL d6x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d7x0 d5x0 re ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 2 z0x0 ez erz h.q.hL d7x1 d7x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit d5x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 0 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 9 z0x0 ez h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d7x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 10 d0x0 d5x1 d5x0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz d4x0 h.q.hc vr d0x1 z0x1 d3x3 h.bi d5x5 ζ
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 11 z0x0 ezr h.q.hL d5x0 h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 h.bi h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 12 z0x0 ezr ue h.q.hL d5x1 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 h.bi h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 13 z0x0 ezr h.q.hL d5x0 h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 h.bi d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 14 z0x0 ezr ue h.q.hL d5x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 h.bi h.limit d4x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 15 z0x0 ezr ue h.q.hL d5x0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc d0x1 z0x1 h.bi h.limit d4x0 ζ
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x0)
       ·exact False.elim (FQ.f3 frk3000 0 d3x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 16 z0x0 erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 17 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 17 z0x0 ez erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 18 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 19 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 20 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 21 z0x0 ezr erz h.q.hL d4x1 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 11 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 22 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 23 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 9 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 15 z0x0 h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 0 z0x0 ez erz h.q.hL d4x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 1 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 11 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 22 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 18 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 9 z0x0 ez h.q.hv.2 erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 20 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d1x0)
        ·exact False.elim (FQ.f3 frk3000 0 d3x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 2 z0x0 ezr erz h.q.hL d4x0 h.cz h.q.hr h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 d5x0 re ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16006 11 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 22 z0x0 ez h.q.hv.2 erz h.q.hL d5x1 h.cz h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 18 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut d3x3 h.bi d1x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 19 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16007 20 z0x0 ez erz h.q.hL d5x0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 ut h.bi d1x0 h.limit ζ
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases splitGap53 h.modT (by decide) (34) with d3x0|d3x0
      ·rcases step53 k (15) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 3 z0x0 ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d2x1 d3x0 h.bi d4x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 4 z0x0 h.pay.floor ezr d4x0 erz ue h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc d0x1 z0x1 d2x1 h.bi re ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 5 z0x0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr un h.q.hc d0x1 z0x1 d3x0 h.bi ζ
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 6 z0x0 d2x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos d0x1 z0x1 d0x2 ut az h.bi d1x0 ζ
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (FQ.f1 frk1000 0 d3x0 d1x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 7 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d0x1 z0x1 d0x2 d2x0 h.bi h.limit d3x1 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 8 z0x0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d0x2 ut d3x3 h.bi d1x0 h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 9 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc d0x1 z0x1 d0x2 d3x3 h.bi h.limit h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 10 z0x0 ez h.q.hv.2 d3x2 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc d0x1 z0x1 d0x2 ut d3x3 h.bi d1x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 11 z0x0 ezr ez ue h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d0x1 z0x1 d0x2 d2x0 d3x3 h.bi h.limit ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 12 z0x0 ezr ez erz ue h.q.hL h.q.hi h.pay.pole.1 un h.q.hc d0x1 z0x1 d0x2 d3x3 h.bi h.limit ζ
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 13 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d0x1 z0x1 d0x2 d2x1 h.bi ζ
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact False.elim (FQ.f1 frk1000 0 d2x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 14 z0x0 ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 z0x1 ut rb h.bi d0x0 h.limit d2x1 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 15 z0x0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 h.limit ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 16 z0x0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc d1x1 z0x1 d2x3 h.bi h.limit h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 17 z0x0 ez h.q.hv.2 d2x2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc d1x1 z0x1 ut d2x3 h.bi d0x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 18 z0x0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d1x1 z0x1 rb d2x3 h.bi h.limit h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 19 z0x0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc d1x1 z0x1 d2x3 h.bi h.limit h.q.he.2 ζ
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 20 z0x0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc d2x1 z0x1 d1x1 h.bi ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 frk8000 5 d0x0 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 z0x0 az hz.hw)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 21 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc z0x1 d2x1 z0x0 d1x1 h.bi hz.hw ζ
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 22 ezr ez av erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc z0x1 d1x1 z0x0 d0x0 h.bi ζ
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
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·rcases step53 p (2509) with d4x0|d4x0
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 17 h.pay.floor h.q.hv.2 h.q.hv.1 h.q.ha d5x0 h.q.hK d3x0 h.q.he.2 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 6 h.pay.floor z0x1 d1x1 h.q.hv.2 av h.q.hL h.cz hg ut d5x0 h.q.hK d0x0 cm d3x0 h.bi d2x0 h.q.he.2 ζ
       ·rcases step53 w (-646) with d5x0|d5x0
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16008 23 z0x1 d1x1 lf ie h.q.hL h.cz hg ut d6x0 h.q.hK d0x0 cm d3x0 h.bi d2x0 h.q.he.2 ζ
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 0 z0x1 d1x1 lf ie h.q.hL h.cz hg ut d6x0 d0x0 cm d3x0 h.bi d2x0 h.q.he.2 d5x0 ζ
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 18 d5x0 h.q.hv.2 h.q.hv.1 d6x0 h.q.hK d3x0 h.q.he.2)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 1 d4x0 z0x1 d1x1 h.q.hv.2 h.q.hL h.cz hg ut d6x0 h.q.hK d0x0 cm d3x0 h.bi d2x0 h.q.he.2 ζ
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 7 d4x0 h.pay.floor z0x1 d1x1 lf h.q.hv.2 ie av uv h.q.hL h.cz un h.q.hc d3x0 h.q.hK h.bi d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 8 d4x0 d4x1 h.pay.floor z0x1 d1x1 lf h.q.hv.2 av uv h.q.hL h.cz ut h.q.hK d0x0 h.bi d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 9 d4x0 h.pay.floor z0x1 d1x1 lf h.q.hv.2 av uv h.q.hL h.cz d4x1 ut h.q.hK d0x0 h.bi d2x0 h.q.he.2 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 10 h.pay.floor z0x1 d1x1 lf ie av uv h.q.hL h.cz ut d4x0 d4x1 h.q.hK d0x0 h.bi d2x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 11 h.pay.floor z0x1 d1x1 d2x2 h.q.hv.2 h.q.hL h.cz h.q.ha h.pay.pos hg h.q.hK d0x0 cm h.bi d2x1 uk h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 2 z0x1 h.so ie uv h.q.hL d1x0 h.pay.pole.1 h.cz h.pay.pos hg d1x2 ut d0x0 cm h.bi h.q.he.2 ζ
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 12 z0x1 d1x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg z0x0 cm h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 13 z0x1 d0x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg d1x2 z0x0 cm h.bi h.q.he.2 ζ
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 3 z0x0 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg z0x1 d1x2 ut d2x0 cm h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 14 z0x0 d2x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg z0x1 d1x2 cm h.bi h.q.he.2 ζ
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 2 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 4 z0x0 d2x1 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d0x0 ut d1x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 5 z0x0 d2x0 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 d2x1 ut d1x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 6 z0x0 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos z0x1 d3x2 ut d2x0 d2x1 d1x0 h.bi h.q.he.2 ζ
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 2 d2x0 d0x0)
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 15 z0x0 d2x1 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d0x0 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 16 z0x0 d2x0 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d2x1 h.bi h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 17 z0x0 d1x0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos z0x1 d3x2 d2x0 d2x1 h.bi h.q.he.2 ζ
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 frk3000 3 z0x0 d0x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 7 her h.so ie uv h.q.hi h.cz d0x1 h.pay.pos hg d1x2 z0x0 ut z0x2 cm h.bi gr ζ
    ·exact False.elim (FQ.f3 frk3000 4 d0x0 d1x0)
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 frk3000 4 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 18 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz d1x1 d0x0 z0x2 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 19 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x2 d0x1 z0x0 cm h.bi gr hw ζ
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 20 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz z0x1 d0x1 z0x0 cm h.bi gr hw ζ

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
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 12 h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x1 wax1 hs d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 21 h.so h.q.hv.2 uv h.pay.pole.1 h.cz hL h.q.hc h.pay.pos hg d3x1 wax1 ut hs d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 5 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 13 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 wax3 hs d0x0 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 22 h.so h.q.hv.2 uv h.pay.pole.1 h.cz h.q.hc h.pay.pos hg d3x3 wax1 wax3 ut hs d0x0 h.bi d3x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 6 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 14 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d2x3 wax1 hs d0x0 wax3 h.bi d2x0 h.q.he.2 ζ
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17004 23 g0x0 h.so h.q.hv.2 uv h.pay.pole.1 h.cz h.q.hc h.pay.pos d3x3 wax1 ut hs wax3 d0x0 h.bi d1x0 h.q.he.2 ζ
     ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
      exact False.elim (FQ.f2 frk2000 7 hg d1x1 d3x0)
   ·rcases nu2 with d0x0|d0x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 15 g0x0 h.so av ue h.q.hi h.pay.pole.1 h.cz un h.q.hc h.pay.pos rv ur hs d0x0 d2x2 wax2 lmu2 h.bi ζ
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 8 g0x0 h.so h.q.hi h.pay.pole.1 h.cz un h.q.hc h.pay.pos rv ur hs wax0 d2x2 wax2 h.bi re ζ
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 8 y2 y h.so av h.q.hi h.pay.pole.1 h.cz hL h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d0x0 d1x0 cm lmu2 h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 9 y2 y h.so ie av ue h.q.hi h.pay.pole.1 h.cz un h.pay.pos g0x0 rv hs d0x0 d1x0 cm lmu2 h.bi ζ
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 10 y2 y h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d2x0 d0x0 cm lmu2 lmu h.bi h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 16 y2 y h.so h.q.hv.2 uv h.pay.pole.1 h.cz h.pay.pos g0x0 ut hs d0x0 d2x0 cm lmu2 h.bi d1x0 h.q.he.2 ζ
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19000 11 y2 y h.so av ue h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos g0x0 hs d2x0 d1x1 cm lmu h.bi h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 17 y2 y h.so uv ue h.q.hi h.cz h.pay.pos g0x0 rv ur ut hs d1x0 d1x1 d2x0 cm h.bi ζ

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
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 0 wax0 high.eq h.so av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d0x2 wax2 ζ
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (57) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 1 wax0 high.eq h.so av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d0x1 wax1 d1x0 h.q.he.2 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (28) with d4x0|d4x0
       ·exact False.elim (FQ.f2 frk2000 8 d1x0 d4x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16009 9 wax0 g0x0 d1x0 h.so h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos d0x1 wax1 d4x0 h.bi d2x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 2 wax0 high.eq h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos d3x1 d3x2 hg d0x1 wax1 h.bi d2x0 um h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 3 wax0 d2x1 d2x0 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg d0x1 wax1 h.bi d2x5 h.q.he.2 ζ
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 4 wax0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg d0x3 wax3 ζ
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exact False.elim (FQ.f8 frk8000 8 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 18 wax0 high.eq d2x0 av la h.q.hL yn h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 d0x2 ya d1x0 d3x0 ζ
      ·exact False.elim (FQ.f9 frk9000 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 d3x2 hg d1x0 h.q.he.2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 5 wax0 g0x0 high.eq h.so ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 d0x2 d1x0 ut h.bi ζ
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
       ·exact False.elim (FQ.f6 frk6000 1 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d4x0 h.q.he.2)
       ·rcases splitGap53 h.modT (by decide) (23) with d5x0|d5x0
        ·rcases step53 w (85) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 6 wax0 high.eq av h.q.hi h.cz wax1 h.q.ha h.q.he.1 h.q.hc hg d0x2 wax2 d2x1 d5x0 h.bi d3x0 d6x0 ζ
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 e (0) with d8x0|d8x0
           ·rcases step53 T (85) with d9x0|d9x0
            ·rcases splitGap53 h.q.hp (by decide) (21) with d10x0|d10x0
             ·exact False.elim (FQ.f7 frk7000 0 high.eq lm d6x0 ie h.q.hv.1 h.q.ha d10x0 d8x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 7 wax0 g0x0 high.eq lm h.pay.floor ie h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d10x0 d2x1 h.bi d3x0 d7x0 ζ
            ·rcases splitGap53 h.modT (by decide) (21) with d10x0|d10x0
             ·exact False.elim (FQ.f2 frk2000 9 d9x0 d10x0 d7x0)
             ·rcases splitGap53 h.q.hp (by decide) (21) with d11x0|d11x0
              ·exact False.elim (FQ.f7 frk7000 0 high.eq lm d6x0 ie h.q.hv.1 h.q.ha d11x0 d8x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 8 wax0 g0x0 high.eq lm h.pay.floor ie h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d11x0 d10x0 h.bi d3x0 d7x0 ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 9 wax0 g0x0 high.eq lm d8x0 d6x0 h.cz wax1 h.q.hc d0x2 wax2 d4x0 d2x1 d5x0 h.bi d3x0 d7x0 ζ
          ·rcases step53 b (0) with d8x0|d8x0
           ·rcases step53 k (53) with d9x0|d9x0
            ·rcases step53 e (0) with d10x0|d10x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 19 wax0 high.eq g0x0 lm ie h.q.hv.1 d9x0 d10x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 10 wax0 g0x0 high.eq lm d10x0 h.cz wax1 h.q.hc d7x2 d0x2 wax2 d2x1 d5x0 d8x0 d3x0 d9x0 um ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 11 wax0 g0x0 high.eq h.pay.floor d9x0 h.q.hi h.cz wax1 h.q.hc d7x2 d0x2 wax2 d2x1 d8x0 d3x0 um h.q.he.2 ζ
           ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
            ·exact False.elim (FQ.f6 frk6000 2 lm h.q.hv.2 h.q.hv.1 d7x2 hg d9x0 h.q.he.2)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 12 wax0 g0x0 high.eq d8x0 ie h.cz wax1 h.q.hv.1 h.q.hc d0x2 wax2 d9x0 high.w5 d2x1 d5x0 h.bi um ζ
        ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·rcases step53 r (42) with d7x0|d7x0
          ·exact False.elim (FQ.f6 frk6000 3 lm ie h.q.hv.1 h.q.ha hg d4x0 d7x0)
          ·rcases step53 p (23) with d8x0|d8x0
           ·rcases step53 e (0) with d9x0|d9x0
            ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 20 wax0 high.eq g0x0 h.pay.floor d7x0 ie h.q.hv.1 high.w5 d9x0 d8x0)
            ·rcases step53 T (99) with d10x0|d10x0
             ·rcases splitGap53 h.modT (by decide) (24) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 13 wax0 g0x0 high.eq lm h.pay.floor d9x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 d11x0 h.bi d3x0 d6x0 d8x0 ζ
              ·exact False.elim (FQ.f2 frk2000 10 un d11x0 d10x0)
             ·rcases step53 k (52) with d11x0|d11x0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 21 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d11x0)
              ·rcases step53 b (0) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 14 wax0 g0x0 high.eq h.pay.floor d7x0 d11x0 d10x0 h.cz wax1 h.q.hc d0x2 wax2 d12x0 d3x0 d6x0 h.q.he.2 d8x0 ζ
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 15 wax0 g0x0 high.eq h.pay.floor d12x0 d7x0 d11x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 h.bi d3x0 d6x0 h.q.he.2 ζ
           ·rcases step53 e (0) with d9x0|d9x0
            ·rcases splitGap53 h.q.hp (by decide) (21) with d10x0|d10x0
             ·exact False.elim (FQ.f2 frk2000 11 d7x0 d10x0 d9x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 16 wax0 g0x0 high.eq lm h.pay.floor ie h.cz wax1 h.q.he.1 h.q.hc d0x2 wax2 d10x0 d5x0 h.bi d3x0 d6x0 ζ
            ·rcases splitGap53 h.modT (by decide) (24) with d10x0|d10x0
             ·rcases step53 p (30) with d11x0|d11x0
              ·rcases step53 b (0) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 17 wax0 g0x0 high.eq lm h.pay.floor d9x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 d10x0 d12x0 d3x0 d6x0 d11x0 ζ
               ·rcases step53 p (27) with d13x0|d13x0
                ·rcases step53 a (1) with d14x0|d14x0
                 ·exact False.elim (FQ.f11 frk11000 22 wax0 high.eq g0x0 d12x0 d9x0 d7x0 un d2x1 d10x0 h.bi d14x0 d13x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 18 wax0 g0x0 high.eq lm d12x0 d9x0 d14x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 d10x0 h.bi d3x0 d6x0 ζ
                ·rcases step53 k (52) with d14x0|d14x0
                 ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 21 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d14x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 19 wax0 g0x0 high.eq d12x0 d9x0 d14x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 d10x0 h.bi d3x0 d6x0 d11x0 ζ
              ·rcases step53 b (0) with d12x0|d12x0
               ·rcases step53 i (0) with d13x0|d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 20 wax0 g0x0 high.eq lm h.pay.floor d9x0 d7x0 h.cz wax1 h.q.hc d0x2 wax2 d5x0 d13x0 d12x0 d3x0 d6x0 ζ
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 21 wax0 g0x0 high.eq lm d13x0 d9x0 d11x0 d7x0 h.cz wax1 h.q.hc d0x2 wax2 d5x0 d12x0 d3x0 d6x0 ζ
               ·rcases step53 k (52) with d13x0|d13x0
                ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 21 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d13x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 22 wax0 g0x0 high.eq d12x0 d9x0 d7x0 d13x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 d10x0 h.bi d3x0 d6x0 ζ
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17005 23 wax0 g0x0 high.eq lm h.pay.floor d9x0 d8x0 d7x0 h.cz wax1 h.q.hc d0x2 wax2 d10x0 d11x0 d3x0 d6x0 ζ
              ·rcases step53 k (52) with d12x0|d12x0
               ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 21 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d12x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 0 wax0 g0x0 high.eq d11x0 d8x0 d7x0 d12x0 h.cz wax1 h.q.hc d0x2 wax2 d2x1 h.bi d3x0 d6x0 h.q.he.2 ζ
         ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
          ·exact False.elim (FQ.f6 frk6000 2 lm h.q.hv.2 h.q.hv.1 d6x2 hg d7x0 h.q.he.2)
          ·rcases step53 k (53) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 1 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc d0x2 wax2 d7x0 d5x0 high.w5 h.bi d8x0 um ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 2 wax0 high.eq h.pay.floor d8x0 h.q.hi h.cz wax1 h.q.hc d6x2 hg d0x2 wax2 d7x0 d5x0 h.bi d3x0 um ζ
      ·exact False.elim (FQ.f1 frk1000 0 d1x0 d3x4)
    ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
     ·exact False.elim (FQ.f6 frk6000 1 lm h.q.hv.2 h.q.hv.1 h.q.ha hg d2x0 h.q.he.2)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (42) with d4x0|d4x0
       ·exact False.elim (FQ.f5 frk5000 0 high.eq d1x1 h.q.ha hg d2x0 d4x0)
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 3 wax0 g0x0 high.eq d4x0 d1x1 h.q.hi h.cz wax1 h.q.hc d0x2 wax2 ut d1x3 h.bi d1x0 d3x0 d5x0 ζ
        ·rcases step53 p (158) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 4 wax0 g0x0 high.eq h.q.hv.2 d1x1 h.cz wax1 h.q.hv.1 h.q.hc d0x2 wax2 ut d1x3 h.bi d1x0 h.q.he.2 d6x0 ζ
         ·rcases step53 k (53) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 5 wax0 g0x0 high.eq d5x0 d6x0 d4x0 h.cz wax1 h.q.hc d0x2 wax2 ut d1x2 h.bi d1x0 d3x0 d7x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 6 g0x0 high.eq d5x0 d4x0 d7x0 h.q.hi h.cz wax1 h.q.hc d0x2 wax2 ut d1x2 d1x3 h.bi d1x0 d3x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 7 wax0 g0x0 d3x1 d3x0 high.eq h.q.hv.2 h.pay.pole.1 h.cz wax1 h.q.hc d0x2 wax2 d1x3 h.bi d3x5 h.q.he.2 high.w2 ζ
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·rcases step53 k (53) with d5x0|d5x0
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 23 wax0 high.eq g0x0 lm d1x1 d4x0 d2x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 8 wax0 g0x0 high.eq d5x0 h.q.hi h.cz wax1 h.q.ha h.q.hc d0x2 wax2 ut d1x3 d3x0 d1x0 d2x0 h.q.he.2 ζ
       ·exact False.elim (FQ.f3 frk3000 2 d4x0 d1x1 d2x0 h.q.he.2)
      ·exact False.elim (FQ.f4 frk4000 0 d3x0 d1x1 h.bi d2x0 h.q.he.2)
     ·exact False.elim (FQ.f6 frk6000 0 d2x0 d2x1 h.q.hi d1x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d0x2 wax2 ut d1x1 d1x3 h.bi d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 9 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc d0x2 wax2 ut d1x1 d1x3 h.bi d1x0 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 10 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av uv h.q.hL h.cz h.q.hc d2x1 y7 wax0 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 11 g0x0 high.eq h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc d1x1 y7 ut wax0 d0x2 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 12 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc d1x1 y7 ut high.w5 wax0 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 13 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 13 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc d1x1 y7 ut wax0 d0x1 d0x3 h.bi d0x0 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 14 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av uv h.q.hL h.cz h.q.hc wax1 d2x1 ge8 d1x1 h.bi high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 15 g0x0 high.eq h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 d1x1 ut ge8 d0x2 d0x3 h.bi d0x0 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 16 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 d1x1 ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 17 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 d1x1 ut ge8 d0x1 d0x3 h.bi d0x0 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 18 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y2 y d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 19 d0x0 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz d0x1 h.q.ha h.q.hv.1 h.pay.pos y2 y ζ
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 frk1000 0 d2x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 20 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.cz h.pay.pos y2 y d0x0 d3x1 h.bi d1x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 21 g0x0 high.eq g0x1 h.q.hv.2 h.q.hL d2x1 h.cz h.q.hv.1 y2 y d0x0 ut d2x3 h.bi d2x0 h.q.he.2 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 22 g0x0 high.eq g0x1 lm h.q.hL h.cz h.q.ha d2x1 y2 y d0x0 ut d2x3 h.bi d2x0 d1x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17006 23 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y d0x0 ut d2x1 d2x3 h.bi d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 0 g0x0 high.eq g0x1 lm ie h.q.hL h.q.hi h.cz h.q.hv.1 y2 y d0x0 ut d2x1 d2x3 h.bi d2x0 ζ
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d1x4)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 1 g0x0 d1x1 d1x0 high.eq g0x1 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz y2 y d0x0 d2x3 h.bi d1x5 h.q.he.2 high.w2 ζ
     ·exact False.elim (FQ.f6 frk6000 0 d1x0 d1x1 h.q.hi d2x2 h.q.he.2 high.w2)
     ·exact False.elim (FQ.f6 frk6000 4 d1x0 d1x1 ie d2x1 high.w2)
     ·exact False.elim (FQ.f6 frk6000 4 d1x0 d1x1 ie d2x1 high.w2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 2 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y2 y g0x1 d0x0 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 3 g0x0 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz d0x1 un h.pay.pos y2 y g0x1 h.bi high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 4 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz un y2 y d0x0 g0x1 h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17007 5 high.eq lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.pay.pos y2 y g0x0 g0x1 h.bi high.w2 ζ
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
