import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofF6463x81tr1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpa8b74ec21ar0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpa8b74ec21ar1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpa8b74ec21ar2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def lpa8b74ec21ar3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def lpa8b74ec21ar4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpa8b74ec21ar5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lpa8b74ec21ar6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpa8b74ec21ar7:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lpa8b74ec21ar8:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lpa8b74ec21ar9:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lpa8b74ec21ar10:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def lpa8b74ec21ar11:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpa8b74ec21ar12:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def lpa8b74ec21ar13:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def lpa8b74ec21ar14:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lpa8b74ec21ar15:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lpa8b74ec21ar16:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpa8b74ec21ar17:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpa8b74ec21ar18:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpa8b74ec21ar19:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpa8b74ec21ar20:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpa8b74ec21ar21:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def lpa8b74ec21ar22:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lpa8b74ec21ar23:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpa8b74ec21ar24:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpa8b74ec21ar25:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def lpa8b74ec21ar26:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpa8b74ec21ar27:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lpa8b74ec21ar28:FQ.R:=.le (.v 5) (.k 42)
private noncomputable def lpa8b74ec21ar29:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpa8b74ec21ar30:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpa8b74ec21ar31:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpa8b74ec21ar32:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpa8b74ec21ar33:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpa8b74ec21ar34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lpa8b74ec21ar35:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lpa8b74ec21ar36:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lpa8b74ec21ar37:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def lpa8b74ec21ar38:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lpa8b74ec21ar39:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lpa8b74ec21ar40:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lpa8b74ec21ar41:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpa8b74ec21ar42:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpa8b74ec21ar43:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpa8b74ec21ar44:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa8b74ec21ar45:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lpa8b74ec21ar46:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpa8b74ec21ar47:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpa8b74ec21ar48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def lpa8b74ec21ar49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def lpa8b74ec21ar50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def lpa8b74ec21ar51:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def lpa8b74ec21ar52:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lpa8b74ec21ar53:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lpa8b74ec21ar54:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def lpa8b74ec21ar55:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 64))
private noncomputable def lpa8b74ec21ar56:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lpa8b74ec21ar57:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpa8b74ec21ar58:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def lpa8b74ec21ar59:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lpa8b74ec21ar60:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def lpa8b74ec21ar61:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lpa8b74ec21ar62:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lpa8b74ec21ar63:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 64))
private noncomputable def lpa8b74ec21ar64:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def lpa8b74ec21ar65:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lpa8b74ec21ar66:FQ.R:=.le (.v 8) (.k 46)
private noncomputable def lpa8b74ec21ar67:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpa8b74ec21ar68:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpa8b74ec21ar69:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def lpa8b74ec21ar70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 64))
private noncomputable def lpa8b74ec21ar71:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpa8b74ec21ar72:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpa8b74ec21ar73:FQ.R:=.le (.v 8) (.k 158)
private noncomputable def lpa8b74ec21ar74:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (28091377886) (.sub (.v 0) (.v 1))) (.mul (26704594742) (.v 1))) (.mul (-30444914684) (.v 2))) (.mul (6402957724) (.v 3))) (.mul (18452356975) (.sub (.v 4) (.v 5)))) (.mul (-24855314299) (.v 6))) (.mul (-2235014276) (.sub (.v 7) (.v 5)))) (.mul (4885921767) (.v 8))) (.mul (548192364) (.v 9))) (.mul (994008374) (.v 10))) (.mul (10) (.v 11))) (.mul (887551958) (.v 12))) (.mul (285720709) (.v 13))) (.mul (279376785) (.v 14))) (.k 0)
private noncomputable def lpa8b74ec21ar75:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpa8b74ec21ar76:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpa8b74ec21ar77:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpa8b74ec21ar78:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpa8b74ec21ar79:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpa8b74ec21ar80:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpa8b74ec21ar81:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpa8b74ec21ar82:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa8b74ec21ar83:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpa8b74ec21ar84:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpa8b74ec21ar85:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpa8b74ec21ar86:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpa8b74ec21ar87:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpa8b74ec21ar88:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpa8b74ec21ar89:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def lpa8b74ec21ar90:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def lpa8b74ec21ar91:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpa8b74ec21ar92:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpa8b74ec21ar93:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpa8b74ec21ar94:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpa8b74ec21ar95:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpa8b74ec21ar96:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpa8b74ec21ar97:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpa8b74ec21ar98:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 2)))
private noncomputable def lpa8b74ec21ar99:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpa8b74ec21ar100:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa8b74ec21ar101:FQ.R:=.le (.mul (64) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa8b74ec21ar102:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpa8b74ec21ar103:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpa8b74ec21ar104:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lpa8b74ec21ar105:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpa8b74ec21ar106:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpa8b74ec21ar107:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpa8b74ec21ar108:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpa8b74ec21ar109:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpa8b74ec21ar110:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpa8b74ec21ar111:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lpa8b74ec21ar112:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpa8b74ec21ar113:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpa8b74ec21ar114:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpa8b74ec21ar115:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpa8b74ec21ar116:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpa8b74ec21ar117:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpa8b74ec21ar118:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpa8b74ec21ar119:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpa8b74ec21ar120:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpa8b74ec21ar121:FQ.R:=.le (.k 64) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa8b74ec21ar122:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpa8b74ec21ar123:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lpa8b74ec21ar124:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpa8b74ec21ar125:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpa8b74ec21ar126:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpa8b74ec21ar127:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpa8b74ec21ar128:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpa8b74ec21ar129:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpa8b74ec21ar130:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpa8b74ec21ar131:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpa8b74ec21ar132:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpa8b74ec21ar133:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpa8b74ec21ar134:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpa8b74ec21ar135:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpa8b74ec21ar136:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpa8b74ec21ar137:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpa8b74ec21ar138:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpa8b74ec21ar139:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpa8b74ec21ar140:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpa8b74ec21ar141:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpa8b74ec21ar142:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpa8b74ec21ar143:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpa8b74ec21ar144:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpa8b74ec21ar145:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpa8b74ec21ar146:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lpa8b74ec21ar147:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpa8b74ec21ar148:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpa8b74ec21ar149:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpa8b74ec21ar150:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpa8b74ec21ar151:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpa8b74ec21ar152:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpa8b74ec21ar153:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpa8b74ec21ar154:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpa8b74ec21ar155:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa8b74ec21ar156:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpa8b74ec21ar157:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpa8b74ec21ar158:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpa8b74ec21ar159:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lpa8b74ec21ar160:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def lpa8b74ec21ar161:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (28091377886) (.sub (.v 0) (.v 1))) (.mul (26704594742) (.v 1))) (.mul (-30444914684) (.v 2))) (.mul (6402957724) (.v 3))) (.mul (18452356975) (.sub (.v 4) (.v 5)))) (.mul (-24855314299) (.v 6))) (.mul (-2235014276) (.sub (.v 7) (.v 5)))) (.mul (4885921767) (.v 8))) (.mul (40000000120) (.v 6))) (.mul (548192364) (.v 9))) (.mul (994008374) (.v 10))) (.mul (-12788673296) (.v 11))) (.mul (10) (.v 12))) (.mul (887551958) (.v 13))) (.mul (285720709) (.v 14))) (.mul (279376785) (.v 15))) (.k 0)
private noncomputable def lpa8b74ec21ar162:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def lpa8b74ec21ar163:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def lpa8b74ec21ar164:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpa8b74ec21ar165:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lpa8b74ec21ar166:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lpa8b74ec21ar167:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpa8b74ec21ar168:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 15)
private noncomputable def lpa8b74ec21ar169:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lpa8b74ec21ar170:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpa8b74ec21ar171:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpa8b74ec21ar172:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa8b74ec21ar173:FQ.R:=.le (.mul (-15) (.k 64)) (.v 15)
private noncomputable def lpa8b74ec21ar174:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpa8b74ec21ar175:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lpa8b74ec21ar176:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def lpa8b74ec21ar177:FQ.R:=.le (.mul (3) (.k 64)) (.v 14)
private noncomputable def lpa8b74ec21ar178:FQ.R:=.le (.mul (30) (.k 64)) (.v 15)
private noncomputable def lpa8b74ec21ar179:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def lpa8b74ec21ar180:FQ.R:=.le (.mul (-13) (.k 64)) (.v 15)
private noncomputable def lpa8b74ec21ar181:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def lpa8b74ec21ar182:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def lpa8b74ec21ar183:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def lpa8b74ec21ar184:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def lpa8b74ec21ar185:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def lpa8b74ec21ar186:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa8b74ec21ar187:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def lpa8b74ec21ar188:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpa8b74ec21ar189:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lpa8b74ec21ar190:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpa8b74ec21ar191:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpa8b74ec21ar192:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lpa8b74ec21ar193:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpa8b74ec21ar194:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def lpa8b74ec21ar195:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def lpa8b74ec21ar196:FQ.R:=.le (.mul (-10) (.k 64)) (.v 15)
private noncomputable def lpa8b74ec21ar197:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpa8b74ec21ar198:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def lpa8b74ec21ar199:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def lpa8b74ec21ar200:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def lpa8b74ec21ar201:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def lpa8b74ec21ar202:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def lpa8b74ec21ar203:FQ.R:=.le (.mul (6) (.k 64)) (.v 15)
private noncomputable def lpa8b74ec21ar204:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def lpa8b74ec21ar205:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lpa8b74ec21ar206:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def lpa8b74ec21ar207:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lpa8b74ec21ar208:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def lpa8b74ec21ar209:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpa8b74ec21ar210:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lpa8b74ec21ar211:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpa8b74ec21ar212:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lpa8b74ec21ar213:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpa8b74ec21ar214:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lpa8b74ec21ar215:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpa8b74ec21ar216:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpa8b74ec21ar217:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpa8b74ec21ar218:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def lpa8b74ec21ar219:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def lpa8b74ec21ar220:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def lpa8b74ec21ar221:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpa8b74ec21ar222:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpa8b74ec21ar223:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def lpa8b74ec21ar224:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def lpa8b74ec21ar225:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def lpa8b74ec21ar226:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpa8b74ec21ar227:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpa8b74ec21ar228:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpa8b74ec21ar229:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def lpa8b74ec21ar230:FQ.R:=.le (.mul (-12) (.k 64)) (.v 15)
private noncomputable def lpa8b74ec21ar231:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpa8b74ec21ar232:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lpa8b74ec21ar233:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 23))
private noncomputable def lpa8b74ec21ar234:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lpa8b74ec21ar235:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa8b74ec21ar236:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpa8b74ec21ar237:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def lpa8b74ec21ar238:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lpa8b74ec21ar239:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpa8b74ec21ar240:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def lpa8b74ec21ar241:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpa8b74ec21ar242:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lpa8b74ec21ar243:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpa8b74ec21ar244:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpa8b74ec21ar245:FQ.R:=.le (.v 9) (.k 189)
private noncomputable def lpa8b74ec21ar246:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lpa8b74ec21ar247:FQ.R:=.le (.add (.k 189) (.k 1)) (.v 9)
private noncomputable def lpa8b74ec21ar248:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpa8b74ec21ar249:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpa8b74ec21ar250:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpa8b74ec21ar251:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpa8b74ec21ar252:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpa8b74ec21ar253:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa8b74ec21ar254:FQ.R:=.le (.mul (-9) (.k 64)) (.v 15)
private noncomputable def lpa8b74ec21ar255:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa8b74ec21ar256:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lpa8b74ec21ar257:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def lpa8b74ec21ar258:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def lpa8b74ec21ar259:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def lpa8b74ec21ar260:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpa8b74ec21ar261:FQ.R:=.le (.v 17) (.mul (2) (.k 64))
private noncomputable def lpa8b74ec21ar262:FQ.R:=.le (.v 17) (.mul (3) (.k 64))
private noncomputable def lpa8b74ec21ar263:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpa8b74ec21ar264:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def lpa8b74ec21ar265:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lpa8b74ec21ar266:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lpa8b74ec21ac0:List FQ.C:=[⟨[lpa8b74ec21ar0,lpa8b74ec21ar1],[1,1]⟩,⟨[lpa8b74ec21ar1,lpa8b74ec21ar0],[1,1]⟩,⟨[lpa8b74ec21ar2,lpa8b74ec21ar3],[1,1]⟩]
private theorem lpa8b74ec21ak0:FQ.allOk 1 lpa8b74ec21ac0=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac1:List FQ.C:=[⟨[lpa8b74ec21ar1,lpa8b74ec21ar4,lpa8b74ec21ar5],[1,2,1]⟩,⟨[lpa8b74ec21ar6,lpa8b74ec21ar7,lpa8b74ec21ar8],[2,1,1]⟩,⟨[lpa8b74ec21ar9,lpa8b74ec21ar10,lpa8b74ec21ar11],[2,1,1]⟩,⟨[lpa8b74ec21ar6,lpa8b74ec21ar12,lpa8b74ec21ar13],[2,1,1]⟩,⟨[lpa8b74ec21ar14,lpa8b74ec21ar1,lpa8b74ec21ar15],[1,1,1]⟩]
private theorem lpa8b74ec21ak1:FQ.allOk 2 lpa8b74ec21ac1=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac2:List FQ.C:=[⟨[lpa8b74ec21ar16,lpa8b74ec21ar17],[1,1]⟩]
private theorem lpa8b74ec21ak2:FQ.allOk 3 lpa8b74ec21ac2=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac3:List FQ.C:=[⟨[lpa8b74ec21ar18,lpa8b74ec21ar19,lpa8b74ec21ar20,lpa8b74ec21ar21,lpa8b74ec21ar22],[4,4,4,1,4]⟩,⟨[lpa8b74ec21ar18,lpa8b74ec21ar23,lpa8b74ec21ar24,lpa8b74ec21ar25,lpa8b74ec21ar26,lpa8b74ec21ar27,lpa8b74ec21ar28],[3,2,3,4,1,1,6]⟩,⟨[lpa8b74ec21ar6,lpa8b74ec21ar29,lpa8b74ec21ar30,lpa8b74ec21ar31,lpa8b74ec21ar32,lpa8b74ec21ar33],[2,1,1,1,-3,1]⟩]
private theorem lpa8b74ec21ak3:FQ.allOk 6 lpa8b74ec21ac3=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac4:List FQ.C:=[⟨[lpa8b74ec21ar18,lpa8b74ec21ar23,lpa8b74ec21ar24,lpa8b74ec21ar25,lpa8b74ec21ar34,lpa8b74ec21ar35,lpa8b74ec21ar36,lpa8b74ec21ar37],[3,3,5,6,1,-1,1,9]⟩,⟨[lpa8b74ec21ar6,lpa8b74ec21ar38,lpa8b74ec21ar25,lpa8b74ec21ar39,lpa8b74ec21ar40,lpa8b74ec21ar41,lpa8b74ec21ar42,lpa8b74ec21ar33],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lpa8b74ec21ak4:FQ.allOk 7 lpa8b74ec21ac4=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac5:List FQ.C:=[⟨[lpa8b74ec21ar18,lpa8b74ec21ar23,lpa8b74ec21ar24,lpa8b74ec21ar43,lpa8b74ec21ar44,lpa8b74ec21ar45,lpa8b74ec21ar46,lpa8b74ec21ar47,lpa8b74ec21ar48],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpa8b74ec21ar18,lpa8b74ec21ar23,lpa8b74ec21ar24,lpa8b74ec21ar43,lpa8b74ec21ar44,lpa8b74ec21ar45,lpa8b74ec21ar46,lpa8b74ec21ar47,lpa8b74ec21ar49],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpa8b74ec21ar18,lpa8b74ec21ar23,lpa8b74ec21ar24,lpa8b74ec21ar43,lpa8b74ec21ar44,lpa8b74ec21ar45,lpa8b74ec21ar47,lpa8b74ec21ar50,lpa8b74ec21ar51],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lpa8b74ec21ar6,lpa8b74ec21ar52,lpa8b74ec21ar53,lpa8b74ec21ar54,lpa8b74ec21ar55,lpa8b74ec21ar56,lpa8b74ec21ar57,lpa8b74ec21ar58],[14,4,12,8,-3,6,6,12]⟩]
private theorem lpa8b74ec21ak5:FQ.allOk 8 lpa8b74ec21ac5=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac6:List FQ.C:=[⟨[lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar59,lpa8b74ec21ar60,lpa8b74ec21ar61,lpa8b74ec21ar62,lpa8b74ec21ar63,lpa8b74ec21ar64,lpa8b74ec21ar65,lpa8b74ec21ar66],[14,2,2,12,6,-6,1,6,6,16]⟩,⟨[lpa8b74ec21ar6,lpa8b74ec21ar29,lpa8b74ec21ar67,lpa8b74ec21ar68,lpa8b74ec21ar69,lpa8b74ec21ar70,lpa8b74ec21ar71,lpa8b74ec21ar72,lpa8b74ec21ar41,lpa8b74ec21ar73],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpa8b74ec21ak6:FQ.allOk 9 lpa8b74ec21ac6=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac7:List FQ.C:=[⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar18,lpa8b74ec21ar76,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar81,lpa8b74ec21ar82,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar85,lpa8b74ec21ar86,lpa8b74ec21ar87,lpa8b74ec21ar88],[1,4885921767,8433765785,80,1386783144,10,548192364,994008374,6584485902,9632856957,6584485822,8637971520,-6402957404,887551958,285720709,279376785]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar94,lpa8b74ec21ar95,lpa8b74ec21ar96,lpa8b74ec21ar97,lpa8b74ec21ar98],[4,19543687068,3550207832,1142882836,46745374460,60073002908,5547132576,40,2192769456,32434685398,52675882736,34551888000,64869370796,1117507140,28458651902,6159778435]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar96,lpa8b74ec21ar97,lpa8b74ec21ar100,lpa8b74ec21ar101,lpa8b74ec21ar102,lpa8b74ec21ar57],[2,9771843534,1775103916,571441418,800,53409189484,2773566288,20,1096384728,16217342699,558753570,14229325951,49710629398,9347768132,60889829368,17275944000]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar24,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar104,lpa8b74ec21ar96,lpa8b74ec21ar97,lpa8b74ec21ar105],[4,19543687068,3550207832,1142882836,62654880546,113829235506,44163496822,49710629398,40,2192769456,32434685398,36766376650,6159778435,1117507140,28458651902,114580000194]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar104,lpa8b74ec21ar96,lpa8b74ec21ar106,lpa8b74ec21ar42,lpa8b74ec21ar107,lpa8b74ec21ar108,lpa8b74ec21ar109],[4,19543687068,3550207832,1142882836,106818378968,5547132576,40,2192769456,3976033496,6159778435,1117507140,114580000194,121779658736,49710629398,64869370796,99421257196]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar95,lpa8b74ec21ar96,lpa8b74ec21ar97,lpa8b74ec21ar100,lpa8b74ec21ar101,lpa8b74ec21ar110,lpa8b74ec21ar102],[2,9771843534,1775103916,571441418,53409188684,2773566288,20,1096384728,16217342699,800,558753570,14229325951,49710628598,9347767932,17275944000,60889829368]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar94,lpa8b74ec21ar104,lpa8b74ec21ar96,lpa8b74ec21ar111,lpa8b74ec21ar42,lpa8b74ec21ar108,lpa8b74ec21ar109],[4,19543687068,3550207832,1142882836,72266490968,5547132576,40,2192769456,3976033496,34551888000,6159778435,1117507140,64869370796,-12193488060,64869370796,99421257196]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar112,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar95,lpa8b74ec21ar96,lpa8b74ec21ar102,lpa8b74ec21ar108,lpa8b74ec21ar113,lpa8b74ec21ar98],[4,19543687068,3550207832,1142882836,99421257196,7397120172,34551888000,5547132576,40,2192769456,64869370796,1117507140,121779658736,56917303804,3976033496,6159778435]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar96,lpa8b74ec21ar102,lpa8b74ec21ar108,lpa8b74ec21ar100,lpa8b74ec21ar113,lpa8b74ec21ar101],[1,4885921767,887551958,285720709,5758647600,19453405886,1492540856,2879324000,10,548192364,279376785,18927618684,14229325951,19096666699,994008374,3234222066]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar114,lpa8b74ec21ar104,lpa8b74ec21ar96,lpa8b74ec21ar102,lpa8b74ec21ar115,lpa8b74ec21ar106,lpa8b74ec21ar116],[4,19543687068,3550207832,1142882836,99421257196,7397120172,5547132576,40,2192769456,99421258796,6159778435,1117507140,121779658736,42503954992,64869370796,3976033496]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar117,lpa8b74ec21ar114,lpa8b74ec21ar95,lpa8b74ec21ar96,lpa8b74ec21ar102,lpa8b74ec21ar118,lpa8b74ec21ar98],[4,19543687068,3550207832,1142882836,99421257196,7397120172,5547132576,40,2192769456,22365415804,34551888000,64869370796,1117507140,121779658736,3976033496,6159778435]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar117,lpa8b74ec21ar114,lpa8b74ec21ar96,lpa8b74ec21ar102,lpa8b74ec21ar100,lpa8b74ec21ar118,lpa8b74ec21ar101],[1,4885921767,887551958,285720709,8637971600,18066622742,1386783144,10,548192364,5591353951,8637972000,279376785,30444914684,16217342699,994008374,2514391066]⟩]
private theorem lpa8b74ec21ak7:FQ.allOk 15 lpa8b74ec21ac7=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac8:List FQ.C:=[⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar119,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar120,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar123],[2,9771843534,1775103916,571441418,145956085091,959221403185,661212490573,2773566288,20,1096384728,16217342699,179449370990,16217342699,30607382130,558753570,14229325951,16217342699]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar80,lpa8b74ec21ar81,lpa8b74ec21ar93,lpa8b74ec21ar83,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar125,lpa8b74ec21ar126],[1,4885921767,887551958,285720709,4232164734,1823850564,1386783144,10,16860857460,994008374,5253495419,8974076566,10735419059,5814111066,279376785,182730788,19601819280]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar80,lpa8b74ec21ar81,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar127,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar128,lpa8b74ec21ar129],[1,4885921767,887551958,285720709,1072659458,11042828454,1386783144,10,994008374,5253495419,10735419059,12749414330,12334328590,1827310186,279376785,274096182,2740961820]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar131],[2,9771843534,1775103916,571441418,27866475442,31817899756,3336604724,10506990838,2773566288,20,5481923640,16217342699,50167485840,3654620372,558753570,14229325951,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar24,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar132,lpa8b74ec21ar133],[10,48859217670,8875519580,2857207090,28199429940,65545834980,13867831440,100,44092641820,22595334265,58491379230,107832909160,18273101860,2793767850,12655250525,834151181,1906810639]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar134,lpa8b74ec21ar135],[2,9771843534,1775103916,571441418,11420704522,9890205196,3336604724,13247952658,2773566288,20,16217342699,33721714920,3654620372,558753570,14229325951,8222885460,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar24,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar136],[2,9771843534,1775103916,571441418,5321874952,3336604724,18273079600,2773566288,20,3654615760,13019584181,3197758518,28239791280,3654620372,558753570,11031567433,91365394]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar137],[2,9771843534,1775103916,571441418,456857242,6235589436,3336604724,21470838118,2773566288,20,1827307880,16217342699,31894407040,3654620372,558753570,14229325951,45682697]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar127,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar138,lpa8b74ec21ar129],[2,9771843534,1775103916,571441418,13625827926,2145318916,21470838118,2773566288,20,16217342699,35926838324,14240647516,3654620372,558753570,14229325951,548192364,5481923640]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar127,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar131],[2,9771843534,1775103916,571441418,11957525564,3336604724,10506990838,2773566288,20,5481923640,16217342699,34258535962,15908949878,3654620372,558753570,14229325951,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar139,lpa8b74ec21ar132,lpa8b74ec21ar133],[10,48859217670,8875519580,2857207090,79645549950,13867831440,100,44092641820,36695049235,44391664260,107832909160,18273101860,2793767850,26754965495,14099714970,834151181,1906810639]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar134,lpa8b74ec21ar140,lpa8b74ec21ar135],[10,48859217670,8875519580,2857207090,3182718285,107648299900,13867831440,100,80787691055,299022440,151925550980,18273101860,2793767850,70847607315,16089891870,834151181,1906810639]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar139,lpa8b74ec21ar136],[2,9771843534,1775103916,571441418,3336604724,20934017076,2773566288,20,3654615760,15680521657,536821042,28239791280,3654620372,558753570,13692504909,2660937476,91365394]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar139,lpa8b74ec21ar141,lpa8b74ec21ar129],[2,9771843534,1775103916,571441418,2145318916,30229561994,2773566288,20,14012219295,2205123404,28239791280,3654620372,558753570,12024202547,2819942994,548192364,5481923640]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar139,lpa8b74ec21ar133],[2,9771843534,1775103916,571441418,3336604724,20934017076,2773566288,20,5481923640,15680521657,536821042,28239791280,3654620372,558753570,13692504909,4488245356,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar127,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar139,lpa8b74ec21ar137],[2,9771843534,1775103916,571441418,3336604724,21470838118,2773566288,20,1827307880,16217342699,28776612322,3117794718,3654620372,558753570,14229325951,2660937476,45682697]⟩]
private theorem lpa8b74ec21ak8:FQ.allOk 16 lpa8b74ec21ac8=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac9:List FQ.C:=[⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar142,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar140,lpa8b74ec21ar139,lpa8b74ec21ar143],[10,48859217670,8875519580,2857207090,2707964020,120731205310,13867831440,100,72065754115,6013972920,149217586960,18273101860,2793767850,62125670375,1270248028,19448626290,1470713792]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar139,lpa8b74ec21ar144,lpa8b74ec21ar129],[2,9771843534,1775103916,571441418,318011036,26574946234,2773566288,20,14012219295,2205123404,28239791280,3654620372,558753570,12024202547,992635114,91365394,3654615760]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar145],[2,9771843534,1775103916,571441418,456857242,6235589436,3336604724,21470838118,2773566288,20,1827307880,16217342699,31894407040,3654620372,558753570,14229325951,45682697]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar146,lpa8b74ec21ar138],[2,9771843534,1775103916,571441418,27866475442,2145318916,28481295032,10506990838,2773566288,20,16217342699,50167485840,3654620372,558753570,14229325951,5481923640,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar146,lpa8b74ec21ar141],[2,9771843534,1775103916,571441418,2145318916,5639885988,16445771720,2773566288,20,11192276301,5025066398,28239791280,3654620372,558753570,9204259553,5481923640,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar130,lpa8b74ec21ar147,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar134,lpa8b74ec21ar140,lpa8b74ec21ar143],[10,48859217670,8875519580,2857207090,109062841360,1414541460,13867831440,100,80787691055,299022440,151925550980,18273101860,2793767850,70847607315,13260808950,904878254,1836083566]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar148,lpa8b74ec21ar92,lpa8b74ec21ar82,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar146,lpa8b74ec21ar144],[2,9771843534,1775103916,571441418,18273079600,2773566288,20,674624078,13853213777,318011036,2205123404,28239791280,3654620372,558753570,11865197029,3654615760,91365394]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar148,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar134,lpa8b74ec21ar146,lpa8b74ec21ar145],[2,9771843534,1775103916,571441418,19663750094,2773566288,20,992635114,16157538211,59804488,30385110196,3654620372,558753570,14169521463,754648422,3336604724,45682697]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar24,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar148,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar134,lpa8b74ec21ar149],[2,9771843534,1775103916,571441418,9890205196,3336605524,2773566288,20,9911347134,16217342699,3336604724,33721714920,3654620372,558753570,14229325951,8222885460,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar138,lpa8b74ec21ar129],[2,9771843534,1775103916,571441418,27866475442,2145318916,28481295032,21470838118,2773566288,20,16217342699,50167485840,3654620372,558753570,14229325951,548192364,5481923640]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar148,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar102,lpa8b74ec21ar133],[2,9771843534,1775103916,571441418,3336604724,16445771720,2773566288,20,5481923640,5025066398,16217342699,28239791280,3654620372,558753570,14229325951,1073642084,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar150,lpa8b74ec21ar135],[22,107490278874,19526143076,6285855598,35176009682,59454944396,20256881044,236179219298,30509229168,220,178390769689,354493093200,40200824092,6146289270,156522585461,1644577092,4385538912]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar119,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar148,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar102,lpa8b74ec21ar136],[2,9771843534,1775103916,571441418,18273079600,3336604724,2773566288,20,3654615760,21470838118,16217342699,28239791280,3654620372,558753570,14229325951,1073642084,91365394]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar148,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar84,lpa8b74ec21ar127,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar102,lpa8b74ec21ar137],[2,9771843534,1775103916,571441418,2773566288,20,1827307880,21470838118,16217342699,3336604724,6630106956,25264300084,3654620372,558753570,14229325951,44293010732,45682697]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar148,lpa8b74ec21ar92,lpa8b74ec21ar82,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar102,lpa8b74ec21ar141,lpa8b74ec21ar129],[2,9771843534,1775103916,571441418,27409619000,2773566288,20,2879747482,15144683241,2145318916,28239791280,3654620372,558753570,13156666493,4410246808,548192364,5481923640]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar148,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar102,lpa8b74ec21ar133],[2,9771843534,1775103916,571441418,19782376444,2773566288,20,5481923640,1688461674,16217342699,3336604724,28239791280,3654620372,558753570,14229325951,1073642084,548192364]⟩]
private theorem lpa8b74ec21ak9:FQ.allOk 16 lpa8b74ec21ac9=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac10:List FQ.C:=[⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar102,lpa8b74ec21ar136],[2,9771843534,1775103916,571441418,138846206,21470838118,2773566288,20,3654615760,16217342699,3197758518,28239791280,3654620372,558753570,14229325951,1073642084,91365394]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar150,lpa8b74ec21ar143],[22,107490278874,19526143076,6285855598,35176009682,59454944396,20256881044,236179219298,30509229168,220,178390769689,354493093200,40200824092,6146289270,156522585461,1644577092,4385538912]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar148,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar106,lpa8b74ec21ar102,lpa8b74ec21ar144,lpa8b74ec21ar129],[2,9771843534,1775103916,571441418,25582311120,2773566288,20,2879747482,16217342699,28557802316,3654620372,558753570,14229325951,318011036,3774224736,91365394,3654615760]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar119,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar148,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar131],[2,9771843534,1775103916,571441418,38373466280,31817899756,3336604724,2773566288,20,5481923640,10506990838,16217342699,50167485840,3654620372,558753570,14229325951,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar84,lpa8b74ec21ar127,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar102,lpa8b74ec21ar145],[2,9771843534,1775103916,571441418,21470838118,2773566288,20,1827307880,16217342699,3336604724,28100945074,3793461966,3654620372,558753570,14229325951,1351334496,45682697]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar80,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar150,lpa8b74ec21ar106,lpa8b74ec21ar42,lpa8b74ec21ar151,lpa8b74ec21ar108,lpa8b74ec21ar109,lpa8b74ec21ar152],[1,4885921767,887551958,285720709,15192555098,1386783144,10,994008374,1827310186,279376785,274096182,7807798920,30444914684,21927694560,16217342699,23484833389,46783009259]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar80,lpa8b74ec21ar81,lpa8b74ec21ar83,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar110,lpa8b74ec21ar138],[1,4885921767,887551958,285720709,6812913963,23415440558,12373819177,1386783144,10,2740961820,994008374,19709495625,17963419162,1827310186,279376785,25083742920,274096182]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar80,lpa8b74ec21ar81,lpa8b74ec21ar82,lpa8b74ec21ar83,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar110,lpa8b74ec21ar141],[1,4885921767,887551958,285720709,11041621781,8222885860,1386783144,10,2740961820,994008374,15637543482,1409971497,15222457342,1827310186,279376785,14119895640,274096182]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar130,lpa8b74ec21ar147,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar80,lpa8b74ec21ar81,lpa8b74ec21ar83,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar110,lpa8b74ec21ar143],[1,4885921767,887551958,285720709,4071952143,15192555098,4150933717,8222885460,1386783144,10,994008374,14227571985,15222457342,1827310186,279376785,25083742920,274096182]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar80,lpa8b74ec21ar81,lpa8b74ec21ar82,lpa8b74ec21ar83,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar110,lpa8b74ec21ar144],[1,4885921767,887551958,285720709,9136539800,2818735921,1386783144,10,1827307880,994008374,23860429342,9632857357,15222457342,1827310186,279376785,14119895640,45682697]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar80,lpa8b74ec21ar81,lpa8b74ec21ar82,lpa8b74ec21ar83,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar110,lpa8b74ec21ar145],[2,9771843534,1775103916,571441418,27565167202,21927695360,2773566288,20,1827307880,1988016748,29447779084,992635114,30444914684,3654620372,558753570,31894407040,45682697]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar131],[2,9771843534,1775103916,571441418,31203080166,31817899756,10506990838,2773566288,20,5481923640,16217342699,3336604724,50167485840,3654620372,558753570,14229325951,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar80,lpa8b74ec21ar81,lpa8b74ec21ar93,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar127,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar153,lpa8b74ec21ar135],[5,24429608835,4437759790,1428603545,6029024335,6933915720,50,4970041870,26267477095,8341511810,53677095295,18264435510,66039851790,9136550930,1396883925,411144273,959336637]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar136],[2,9771843534,1775103916,571441418,675667248,20934017076,2773566288,20,3654615760,15680521657,3336604724,536821042,28239791280,3654620372,558753570,13692504909,91365394]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar80,lpa8b74ec21ar81,lpa8b74ec21ar93,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar127,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar137],[2,9771843534,1775103916,571441418,675667248,2773566288,20,1827307880,1988016748,10506990838,3336604724,21470838118,7305774204,24588632836,3654620372,558753570,45682697]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar141,lpa8b74ec21ar129],[2,9771843534,1775103916,571441418,2145318916,5639885988,27409619000,2773566288,20,11192276301,5025066398,28239791280,3654620372,558753570,9204259553,548192364,5481923640]⟩]
private theorem lpa8b74ec21ak10:FQ.allOk 16 lpa8b74ec21ac10=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac11:List FQ.C:=[⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar24,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar133],[2,9771843534,1775103916,571441418,2303281264,19782376444,2773566288,20,5481923640,14528881025,3336604724,1688461674,28239791280,3654620372,558753570,12540864277,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar153,lpa8b74ec21ar135],[10,48859217670,8875519580,2857207090,20100538040,49451025980,16683023620,107354190590,13867831440,100,81086713495,168608574600,18273101860,2793767850,71146629755,822288546,1918673274]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar137],[2,9771843534,1775103916,571441418,3793461966,6235589436,21470838118,2773566288,20,1827307880,16217342699,3336604724,31894407040,3654620372,558753570,14229325951,45682697]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar119,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar153,lpa8b74ec21ar143],[10,48859217670,8875519580,2857207090,20100538040,49451025980,16683023620,107354190590,13867831440,100,81086713495,168608574600,18273101860,2793767850,71146629755,822288546,1918673274]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar144,lpa8b74ec21ar129],[2,9771843534,1775103916,571441418,318011036,1985270228,25582311120,2773566288,20,13019584181,3197758518,28239791280,3654620372,558753570,11031567433,91365394,3654615760]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar124,lpa8b74ec21ar148,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar97,lpa8b74ec21ar133],[2,9771843534,1775103916,571441418,19782376444,2773566288,20,5481923640,1151640632,15680521657,3336604724,536821042,28239791280,3654620372,558753570,13692504909,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar130,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar154,lpa8b74ec21ar155,lpa8b74ec21ar83,lpa8b74ec21ar84,lpa8b74ec21ar120,lpa8b74ec21ar121,lpa8b74ec21ar122,lpa8b74ec21ar156],[2,9771843534,1775103916,571441418,10830221425,54023067726,12533560682,2773566288,20,599380541,4395831977,9336489787,48119958760,3084401476,4341499684,558753570,497004187]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar104,lpa8b74ec21ar96,lpa8b74ec21ar97,lpa8b74ec21ar102,lpa8b74ec21ar157,lpa8b74ec21ar134],[2,9771843534,1775103916,571441418,49710628598,38906811772,2985081712,5758648000,20,1096384728,16217342699,12628222567,558753570,14229325951,37855237368,76386666796,38193333398]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar104,lpa8b74ec21ar96,lpa8b74ec21ar97,lpa8b74ec21ar102,lpa8b74ec21ar157,lpa8b74ec21ar134,lpa8b74ec21ar140],[2,9771843534,1775103916,571441418,46969666778,10400808844,4812389592,7585955880,20,16217342699,13085049537,558753570,14229325951,30546005848,96487053476,40020641278,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar104,lpa8b74ec21ar96,lpa8b74ec21ar97,lpa8b74ec21ar102,lpa8b74ec21ar157,lpa8b74ec21ar134,lpa8b74ec21ar150],[2,9771843534,1775103916,571441418,46969666778,4918885204,6639697472,9413263760,20,16217342699,16282838327,558753570,14229325951,23236774328,105623592876,30884101878,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar78,lpa8b74ec21ar92,lpa8b74ec21ar93,lpa8b74ec21ar104,lpa8b74ec21ar96,lpa8b74ec21ar97,lpa8b74ec21ar102,lpa8b74ec21ar157,lpa8b74ec21ar134,lpa8b74ec21ar153],[2,9771843534,1775103916,571441418,46406628342,8467005352,11240571640,20,16217342699,563038436,16739665297,558753570,14229325951,15364504372,103796284996,32711409758,548192364]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar114,lpa8b74ec21ar104,lpa8b74ec21ar96,lpa8b74ec21ar102,lpa8b74ec21ar156,lpa8b74ec21ar115,lpa8b74ec21ar158,lpa8b74ec21ar106,lpa8b74ec21ar159],[4,19543687068,3550207832,1142882836,88457409916,24939275820,5547132576,40,187132037036,6159778435,1117507140,121779658736,2192769456,144190360800,10963847280,21013981676,4795044328]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar91,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar117,lpa8b74ec21ar95,lpa8b74ec21ar96,lpa8b74ec21ar102,lpa8b74ec21ar156,lpa8b74ec21ar158,lpa8b74ec21ar110,lpa8b74ec21ar160,lpa8b74ec21ar98],[4,19543687068,3550207832,1142882836,88457409916,24939275820,5547132576,40,52531764892,187132037036,1117507140,121779658736,2192769456,10963847280,166118055360,4795044328,6159778435]⟩,⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar78,lpa8b74ec21ar117,lpa8b74ec21ar95,lpa8b74ec21ar96,lpa8b74ec21ar102,lpa8b74ec21ar156,lpa8b74ec21ar158,lpa8b74ec21ar100,lpa8b74ec21ar110,lpa8b74ec21ar160,lpa8b74ec21ar101],[1,4885921767,887551958,285720709,28349171434,1386783144,10,13132941223,24668656780,279376785,30444914684,548192364,2740961820,22114352479,41529513840,1198761082,3988643511]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar164,lpa8b74ec21ar165,lpa8b74ec21ar166,lpa8b74ec21ar167,lpa8b74ec21ar104,lpa8b74ec21ar168,lpa8b74ec21ar97,lpa8b74ec21ar169],[2,1775103916,571441418,31002850016,2985081712,5758648000,20,1096384728,12434409836,7565865726,9771843534,60581163738,30289371642,12628222567,558753570,10446393088,38193333398]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar117,lpa8b74ec21ar165,lpa8b74ec21ar166,lpa8b74ec21ar104,lpa8b74ec21ar168,lpa8b74ec21ar170,lpa8b74ec21ar102,lpa8b74ec21ar169],[2,1775103916,571441418,30289371642,713478374,2985081712,5758648000,20,1096384728,32434685398,9771843534,60581163738,12628222567,558753570,1988016748,37855237368,38193333398]⟩]
private theorem lpa8b74ec21ak11:FQ.allOk 16 lpa8b74ec21ac11=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac12:List FQ.C:=[⟨[lpa8b74ec21ar161,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar117,lpa8b74ec21ar92,lpa8b74ec21ar164,lpa8b74ec21ar165,lpa8b74ec21ar166,lpa8b74ec21ar167,lpa8b74ec21ar171,lpa8b74ec21ar172,lpa8b74ec21ar173],[1,887551958,285720709,34598091707,1492540856,2879324000,10,548192364,10446393088,994008374,3782932863,4885921767,11193915170,15144685821,19096666699,161077431,279376785]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar130,lpa8b74ec21ar76,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar82,lpa8b74ec21ar167,lpa8b74ec21ar174,lpa8b74ec21ar175,lpa8b74ec21ar176,lpa8b74ec21ar177,lpa8b74ec21ar178],[1,4885921767,917113836,32294194727,1439662000,1439662000,1386783144,10,548192364,994008374,16217342699,30444914684,-644309724,12788673296,887551958,285720709,279376785]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar24,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar167,lpa8b74ec21ar175,lpa8b74ec21ar179,lpa8b74ec21ar180,lpa8b74ec21ar181,lpa8b74ec21ar108,lpa8b74ec21ar182],[12,58631061204,10650623496,3428648508,508174272956,156302857100,172944254828,120,6578308368,11928100488,181736229852,153464079552,-36531020879,3352521420,367552367216,194608112388,415177100484]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar175,lpa8b74ec21ar179,lpa8b74ec21ar180,lpa8b74ec21ar181,lpa8b74ec21ar108,lpa8b74ec21ar102,lpa8b74ec21ar183],[1,4885921767,887551958,285720709,15144685821,26704594742,1386783144,10,548192364,994008374,12788673296,558753569,279376785,16217342699,16217342699,30444914684,8637972000]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar162,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar167,lpa8b74ec21ar175,lpa8b74ec21ar184,lpa8b74ec21ar88,lpa8b74ec21ar185,lpa8b74ec21ar186,lpa8b74ec21ar108],[1,4885921767,887551958,15313733836,38381024570,1492540856,2879324000,10,548192364,994008374,18927618684,12788673296,-161077431,285720709,279376785,19096666699,16217342699]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar162,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar164,lpa8b74ec21ar175,lpa8b74ec21ar184,lpa8b74ec21ar88,lpa8b74ec21ar185,lpa8b74ec21ar115,lpa8b74ec21ar170,lpa8b74ec21ar187],[1,4885921767,887551958,15144685821,19453405886,1492540856,2879324000,10,548192364,18927618684,12788673296,-161077431,285720709,279376785,2710275985,994008374,19096666699]⟩]
private theorem lpa8b74ec21ak12:FQ.allOk 16 lpa8b74ec21ac12=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac13:List FQ.C:=[⟨[lpa8b74ec21ar74,lpa8b74ec21ar75,lpa8b74ec21ar89,lpa8b74ec21ar90,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar78,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar188,lpa8b74ec21ar96,lpa8b74ec21ar97,lpa8b74ec21ar100,lpa8b74ec21ar101,lpa8b74ec21ar102,lpa8b74ec21ar126,lpa8b74ec21ar189],[2,9771843534,1775103916,571441418,45817188892,681622672,3455188960,20,1096384728,16217342699,6910377120,558753570,14229325951,49710628598,9347767932,47069073528,6910377120,6910377120]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar190,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar165,lpa8b74ec21ar166,lpa8b74ec21ar167,lpa8b74ec21ar168,lpa8b74ec21ar97,lpa8b74ec21ar191,lpa8b74ec21ar192],[10,8875519580,2857207090,65665777482,141096025654,77621329584,40799185088,54667016528,100,5481923640,81086713495,48859217670,199410712578,85781080728,2793767850,71146629755,61597784350,77621329584]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar190,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar165,lpa8b74ec21ar166,lpa8b74ec21ar167,lpa8b74ec21ar104,lpa8b74ec21ar168,lpa8b74ec21ar97,lpa8b74ec21ar192],[20,17751039160,5714414180,229888009924,232913823828,229160000388,106237483916,133973146796,200,10963847280,162173426990,97718435340,300264970196,73005706496,30798892175,5587535700,142293259510,229160000388]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar190,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar193,lpa8b74ec21ar165,lpa8b74ec21ar166,lpa8b74ec21ar168,lpa8b74ec21ar170,lpa8b74ec21ar102,lpa8b74ec21ar191,lpa8b74ec21ar192],[15,13313279370,4285810635,227170287315,82972417389,35345280881,61198777632,82000524792,150,8222885460,81086713495,73288826505,299116068867,4190651775,14910125610,47584907597,92396676525,116431994376]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar190,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar193,lpa8b74ec21ar165,lpa8b74ec21ar166,lpa8b74ec21ar104,lpa8b74ec21ar168,lpa8b74ec21ar170,lpa8b74ec21ar192],[60,53253117480,17143242540,908681149260,479724351996,105329734492,363133147184,318712451748,401919440388,600,32891541840,324346853980,293155306020,900794910588,92396676525,16762607100,59640502440,687480001164]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar117,lpa8b74ec21ar92,lpa8b74ec21ar164,lpa8b74ec21ar166,lpa8b74ec21ar167,lpa8b74ec21ar174,lpa8b74ec21ar87,lpa8b74ec21ar194,lpa8b74ec21ar195,lpa8b74ec21ar196,lpa8b74ec21ar197],[2,9771843534,31002850016,2985081712,5758648000,20,1096384728,20892786176,1988016748,7565865726,50809320204,30289371642,-1288619448,1775103916,571441418,19096666699,558753570,19096666699]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar117,lpa8b74ec21ar92,lpa8b74ec21ar164,lpa8b74ec21ar166,lpa8b74ec21ar167,lpa8b74ec21ar174,lpa8b74ec21ar198,lpa8b74ec21ar199,lpa8b74ec21ar88,lpa8b74ec21ar200,lpa8b74ec21ar197],[2,9771843534,31002850016,2985081712,5758648000,20,1096384728,20892786176,1988016748,7565865726,50809320204,30289371642,-1288619448,19096666699,1775103916,571441418,558753570,19096666699]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar117,lpa8b74ec21ar92,lpa8b74ec21ar164,lpa8b74ec21ar166,lpa8b74ec21ar167,lpa8b74ec21ar174,lpa8b74ec21ar201,lpa8b74ec21ar199,lpa8b74ec21ar202,lpa8b74ec21ar203,lpa8b74ec21ar197],[2,9771843534,31002850016,2985081712,5758648000,20,1096384728,20892786176,1988016748,7565865726,50809320204,30289371642,-1288619448,19096666699,1775103916,571441418,558753570,19096666699]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar117,lpa8b74ec21ar92,lpa8b74ec21ar164,lpa8b74ec21ar165,lpa8b74ec21ar167,lpa8b74ec21ar174,lpa8b74ec21ar204,lpa8b74ec21ar205,lpa8b74ec21ar206,lpa8b74ec21ar207,lpa8b74ec21ar197,lpa8b74ec21ar208],[2,31002850016,2985081712,5758648000,20,1096384728,20892786176,1988016748,7565865726,9771843534,30289371642,-1288619448,1775103916,571441418,4755749678,558753570,19096666699,13956353515]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar130,lpa8b74ec21ar76,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar82,lpa8b74ec21ar167,lpa8b74ec21ar174,lpa8b74ec21ar205,lpa8b74ec21ar206,lpa8b74ec21ar207,lpa8b74ec21ar209,lpa8b74ec21ar210,lpa8b74ec21ar211],[1,917113836,32294194727,1439662000,1439662000,1386783144,10,548192364,994008374,16217342699,30444914684,-644309724,285720709,2377874839,279376785,887551958,1682604634,-4885921767]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar130,lpa8b74ec21ar76,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar82,lpa8b74ec21ar167,lpa8b74ec21ar174,lpa8b74ec21ar205,lpa8b74ec21ar207,lpa8b74ec21ar209,lpa8b74ec21ar210,lpa8b74ec21ar212,lpa8b74ec21ar213],[1,917113836,32294194727,1439662000,1439662000,1386783144,10,548192364,994008374,16217342699,30444914684,-644309724,285720709,279376785,887551958,1682604634,-749234250,1628640589]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar76,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar82,lpa8b74ec21ar165,lpa8b74ec21ar167,lpa8b74ec21ar174,lpa8b74ec21ar205,lpa8b74ec21ar207,lpa8b74ec21ar197,lpa8b74ec21ar209,lpa8b74ec21ar210,lpa8b74ec21ar214],[1,917113836,30854532727,1439662000,1386783144,10,548192364,994008374,16217342699,2508046928,30444914684,-644309724,285720709,279376785,719831000,887551958,962773634,2377874839]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar24,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar193,lpa8b74ec21ar166,lpa8b74ec21ar167,lpa8b74ec21ar215,lpa8b74ec21ar216,lpa8b74ec21ar217,lpa8b74ec21ar218,lpa8b74ec21ar87,lpa8b74ec21ar219],[6,29315530602,1714324254,345975228282,141580868452,23042687512,60,3289154184,5964050244,28458651902,107044143832,154297554828,63429439902,115700458438,-91888091804,33631627121,5325311748,1676260710]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar24,lpa8b74ec21ar29,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar81,lpa8b74ec21ar193,lpa8b74ec21ar166,lpa8b74ec21ar167,lpa8b74ec21ar215,lpa8b74ec21ar217,lpa8b74ec21ar179,lpa8b74ec21ar180,lpa8b74ec21ar220],[6,29315530602,5325311748,1714324254,461675686720,164623555964,60,3289154184,5964050244,266045212290,121116422828,338445060708,177340242340,86472127414,-207588550242,33631627121,1676260710,231400916876]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar166,lpa8b74ec21ar167,lpa8b74ec21ar217,lpa8b74ec21ar179,lpa8b74ec21ar180,lpa8b74ec21ar108,lpa8b74ec21ar42,lpa8b74ec21ar221],[10,48859217670,8875519580,2857207090,231400916876,53118741958,66986573398,100,5481923640,9940083740,101273267428,151446858210,-114580000194,17485892389,2793767850,162173426990,-114944004962,-114580000194]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar117,lpa8b74ec21ar164,lpa8b74ec21ar166,lpa8b74ec21ar217,lpa8b74ec21ar179,lpa8b74ec21ar180,lpa8b74ec21ar170,lpa8b74ec21ar222],[10,48859217670,8875519580,2857207090,151446858210,79954058666,53118741958,66986573398,100,5481923640,125670573742,36502853248,101273267428,-114580000194,17485892389,2793767850,9940083740,114580000194]⟩]
private theorem lpa8b74ec21ak13:FQ.allOk 17 lpa8b74ec21ac13=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac14:List FQ.C:=[⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar29,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar92,lpa8b74ec21ar193,lpa8b74ec21ar166,lpa8b74ec21ar215,lpa8b74ec21ar217,lpa8b74ec21ar223,lpa8b74ec21ar87,lpa8b74ec21ar194,lpa8b74ec21ar200],[10,48859217670,218433431608,12967485268,11090573548,120105315356,100,5481923640,243510439,9696573301,47593426796,101273267428,66986573398,-114580000194,17485892389,8875519580,2857207090,2793767850]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar162,lpa8b74ec21ar24,lpa8b74ec21ar190,lpa8b74ec21ar29,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar193,lpa8b74ec21ar166,lpa8b74ec21ar215,lpa8b74ec21ar217,lpa8b74ec21ar184,lpa8b74ec21ar88,lpa8b74ec21ar185,lpa8b74ec21ar224,lpa8b74ec21ar225],[12,58631061204,10650623496,28674862228,7975299512,151906869588,120,6578308368,11928100488,56917303804,144869394396,84274133658,-149166736974,22928193657,3428648508,3352521420,266010363510,246559135608]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar226,lpa8b74ec21ar193,lpa8b74ec21ar227,lpa8b74ec21ar217,lpa8b74ec21ar228,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar231,lpa8b74ec21ar232,lpa8b74ec21ar233,lpa8b74ec21ar234],[1284,6273523548828,366865390356,1780629556896,12840,354658648308,5857337942316,10582791694153,27991797523791,8308483127985,30073084783034,-6256870196700,1139616714072,358719791940,349220347068,32129328671965,120574636056,28727716917568]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar119,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar226,lpa8b74ec21ar193,lpa8b74ec21ar227,lpa8b74ec21ar217,lpa8b74ec21ar228,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar231,lpa8b74ec21ar232,lpa8b74ec21ar234],[24,117262122408,6857297016,20095772676,33282795456,240,7192566492,109858574112,191376665179,501284239137,150180901407,543989976662,-112443381768,21301246992,6705042840,5964050244,591861942595,537154482316]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar226,lpa8b74ec21ar167,lpa8b74ec21ar227,lpa8b74ec21ar217,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar231,lpa8b74ec21ar235,lpa8b74ec21ar108],[6,29315530602,1714324254,47453838824,205110188463,8320698864,60,1798141623,182669488104,51204360236,162866285136,197647169104,-28110845442,5325311748,1676260710,1491012561,78797647338,82393930584]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar24,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar226,lpa8b74ec21ar117,lpa8b74ec21ar167,lpa8b74ec21ar217,lpa8b74ec21ar236,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar231,lpa8b74ec21ar235,lpa8b74ec21ar237],[16,78174748272,4571531344,1409889600604,22188530304,160,4795044328,219717148224,1897008235548,24675211808,473296997012,2147157184400,-564174780305,14200831328,4470028560,3976033496,683424056580,1956850103172]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar226,lpa8b74ec21ar164,lpa8b74ec21ar217,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar231,lpa8b74ec21ar115,lpa8b74ec21ar222,lpa8b74ec21ar238],[8,39087374136,2285765672,133495092472,234738374756,11094265152,80,2397522164,243559317472,-40194158988,21921068392,26856174203,7100415664,2235014280,1988016748,133700743360,52531764892,257349205836]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar92,lpa8b74ec21ar217,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar97,lpa8b74ec21ar239,lpa8b74ec21ar232,lpa8b74ec21ar234,lpa8b74ec21ar102,lpa8b74ec21ar240,lpa8b74ec21ar237],[2,9771843534,571441418,2773566288,20,16217342699,26704594742,78986536076,-12234790233,1775103916,558753570,14229325951,26704594742,83698561126,142837841266,34185234626,1096384728,36133245484]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar18,lpa8b74ec21ar190,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar92,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar97,lpa8b74ec21ar241,lpa8b74ec21ar232,lpa8b74ec21ar234,lpa8b74ec21ar102,lpa8b74ec21ar238],[2,9771843534,571441418,30385110196,5481923640,2773566288,20,16217342699,25577346592,1117507138,1775103916,558753570,14229325951,548192364,30289371642,40796362480,60889829368,39203638560]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar92,lpa8b74ec21ar217,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar97,lpa8b74ec21ar241,lpa8b74ec21ar235,lpa8b74ec21ar102,lpa8b74ec21ar242],[2,9771843534,571441418,119203639600,30385110196,2773566288,20,16217342699,39203638560,103984623712,-8683402502,1775103916,558753570,14229325951,548192364,88914267958,60889829368,33721714920]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar92,lpa8b74ec21ar167,lpa8b74ec21ar217,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar97,lpa8b74ec21ar243,lpa8b74ec21ar235,lpa8b74ec21ar102,lpa8b74ec21ar244,lpa8b74ec21ar245],[62,302927149554,17714683958,85980554928,620,502737623669,783113303000,1719442713550,4231783171452,-679912077342,55028221396,17321360670,441109104481,1138776480930,982919263028,1104471407408,58066623262,82145319956]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar92,lpa8b74ec21ar217,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar97,lpa8b74ec21ar243,lpa8b74ec21ar102,lpa8b74ec21ar246,lpa8b74ec21ar247],[6,29315530602,1714324254,23881541528,160227568452,8320698864,60,48652028097,-15158741398,46414556980,-9604436586,5325311748,1676260710,42687977853,66986573398,182669488104,82145314796,3289154184]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar92,lpa8b74ec21ar217,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar97,lpa8b74ec21ar243,lpa8b74ec21ar235,lpa8b74ec21ar102,lpa8b74ec21ar248,lpa8b74ec21ar249],[6,29315530602,1714324254,194675750108,8320698864,60,48652028097,67028343300,210788726376,-26050207506,5325311748,1676260710,42687977853,102342782140,114995086734,234429697864,18868667920,1644577092]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar18,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar80,lpa8b74ec21ar167,lpa8b74ec21ar217,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar241,lpa8b74ec21ar235,lpa8b74ec21ar42,lpa8b74ec21ar221,lpa8b74ec21ar108],[1,4885921767,285720709,74794374898,1386783144,10,994008374,59601819800,19601819280,51992311856,-4341701251,887551958,279376785,274096182,44457133979,-29156905116,16860857460,16217342699]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar18,lpa8b74ec21ar190,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar92,lpa8b74ec21ar166,lpa8b74ec21ar217,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar97,lpa8b74ec21ar248,lpa8b74ec21ar250,lpa8b74ec21ar102,lpa8b74ec21ar238],[16,78174748272,4571531344,485395854704,25304609188,22188530304,160,129738741592,594640536,-102606706636,64881105405,14200831328,4470028560,113834607608,33446708328,4385538912,608276121512,537393301684]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar92,lpa8b74ec21ar167,lpa8b74ec21ar227,lpa8b74ec21ar217,lpa8b74ec21ar175,lpa8b74ec21ar229,lpa8b74ec21ar87,lpa8b74ec21ar230,lpa8b74ec21ar97,lpa8b74ec21ar251,lpa8b74ec21ar252],[6,29315530602,1714324254,136964566676,87731522136,8320698864,60,48652028097,270401010240,120518780276,313589597394,221836113460,-42495978426,5325311748,1676260710,42687977853,64412514354,3289154184]⟩]
private theorem lpa8b74ec21ak14:FQ.allOk 17 lpa8b74ec21ac14=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac15:List FQ.C:=[⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar80,lpa8b74ec21ar226,lpa8b74ec21ar193,lpa8b74ec21ar167,lpa8b74ec21ar227,lpa8b74ec21ar217,lpa8b74ec21ar228,lpa8b74ec21ar175,lpa8b74ec21ar253,lpa8b74ec21ar254],[3,14657765301,2662655874,857162127,31753394950,7685065044,4160349432,30,2982025122,1644577092,16217342699,31089712337,15764472732,32720652589,12928188515,40749434138,8091372477,838130355]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar24,lpa8b74ec21ar77,lpa8b74ec21ar86,lpa8b74ec21ar80,lpa8b74ec21ar226,lpa8b74ec21ar193,lpa8b74ec21ar167,lpa8b74ec21ar227,lpa8b74ec21ar217,lpa8b74ec21ar228,lpa8b74ec21ar175,lpa8b74ec21ar173,lpa8b74ec21ar255],[3,14657765301,2662655874,857162127,31753394950,7685065044,4160349432,30,2982025122,1644577092,16217342699,31089712337,15764472732,32720652589,12928188515,40749434138,838130355,8091372477]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar193,lpa8b74ec21ar215,lpa8b74ec21ar217,lpa8b74ec21ar228,lpa8b74ec21ar256,lpa8b74ec21ar211,lpa8b74ec21ar257],[3,2662655874,857162127,51590017659,31818971315,31255897799,11600047350,3448476390,30,1644577092,2982025122,14229325951,6155960196,-20385286147,17485892389,-17062317707,-14657765301,838130355]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar193,lpa8b74ec21ar215,lpa8b74ec21ar217,lpa8b74ec21ar228,lpa8b74ec21ar212,lpa8b74ec21ar213,lpa8b74ec21ar257],[3,2662655874,857162127,51590017659,31818971315,31255897799,11600047350,3448476390,30,1644577092,2982025122,14229325951,6155960196,-20385286147,17485892389,-12176395940,4885921767,838130355]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar162,lpa8b74ec21ar163,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar92,lpa8b74ec21ar193,lpa8b74ec21ar215,lpa8b74ec21ar217,lpa8b74ec21ar228,lpa8b74ec21ar258,lpa8b74ec21ar214,lpa8b74ec21ar257],[3,2662655874,857162127,51590017659,31818971315,31255897799,11600047350,3448476390,30,1644577092,2982025122,14229325951,6155960196,-20385286147,17485892389,2404552406,14657765301,838130355]⟩]
private theorem lpa8b74ec21ak15:FQ.allOk 17 lpa8b74ec21ac15=true:=by decide +kernel
@[reducible] private noncomputable def lpa8b74ec21ac16:List FQ.C:=[⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar190,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar193,lpa8b74ec21ar166,lpa8b74ec21ar174,lpa8b74ec21ar87,lpa8b74ec21ar194,lpa8b74ec21ar259,lpa8b74ec21ar196,lpa8b74ec21ar260],[60,293155306020,908681149260,479724351996,105329734492,363133147184,318712451748,401919440388,600,32891541840,59640502440,324346853980,607639604568,419661417336,53253117480,17143242540,171870000291,16762607100,171870000291]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar190,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar193,lpa8b74ec21ar166,lpa8b74ec21ar174,lpa8b74ec21ar261,lpa8b74ec21ar199,lpa8b74ec21ar88,lpa8b74ec21ar200,lpa8b74ec21ar260],[60,293155306020,908681149260,479724351996,105329734492,363133147184,318712451748,401919440388,600,32891541840,59640502440,324346853980,607639604568,419661417336,171870000291,53253117480,17143242540,16762607100,171870000291]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar75,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar24,lpa8b74ec21ar190,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar193,lpa8b74ec21ar166,lpa8b74ec21ar174,lpa8b74ec21ar262,lpa8b74ec21ar199,lpa8b74ec21ar202,lpa8b74ec21ar203,lpa8b74ec21ar260],[60,293155306020,908681149260,479724351996,105329734492,363133147184,318712451748,401919440388,600,32891541840,59640502440,324346853980,607639604568,419661417336,171870000291,53253117480,17143242540,16762607100,171870000291]⟩,⟨[lpa8b74ec21ar161,lpa8b74ec21ar99,lpa8b74ec21ar18,lpa8b74ec21ar190,lpa8b74ec21ar29,lpa8b74ec21ar103,lpa8b74ec21ar86,lpa8b74ec21ar79,lpa8b74ec21ar80,lpa8b74ec21ar193,lpa8b74ec21ar155,lpa8b74ec21ar165,lpa8b74ec21ar167,lpa8b74ec21ar263,lpa8b74ec21ar264,lpa8b74ec21ar265,lpa8b74ec21ar206,lpa8b74ec21ar266,lpa8b74ec21ar260],[3,42066470744,24999057016,18549115243,5444087154,9604436586,30,1644577092,2982025122,12292763861,5886868257,14657765301,3367586719,9314161782,2662655874,857162127,37975503621,838130355,7710469776]⟩]
private theorem lpa8b74ec21ak16:FQ.allOk 18 lpa8b74ec21ac16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF6463x81tr1:Rules53 .f 64 ⟨28091377886,26704594742,-30444914684,6402957724,18452356975,-24855314299,-2235014276,0,4885921767,40000000120,548192364,994008374,-12788673296,10,887551958,285720709,279376785⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut erz az t0 y0 d0x0 d1x0
    ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d1x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d1x0 d2x1
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d3x0
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 10 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut av erz t0 y0 d0x0 d2x3 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.q.ha h.bi h.cz ut ezr erz t0 y0 d0x0 d2x2 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue ezr erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ezr erz t0 y0 d0x0 d2x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz t0 y0 d0x0 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz t0 y0 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit re ut erz t0 y0 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 13 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit re ut ez erz hz.hw t0 y0 d0x0 d4x0 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue erz t0 y0 d0x0 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez erz t0 y0 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d5x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut erz t0 y0 d0x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut erz t0 y0 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez erz t0 y0 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ez erz hz.hw t0 y0 d0x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d4x0 d4x1 d4x5 ve vr
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr t0 y0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr t0 y0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.q.ha h.bi h.cz h.pay.pole.1 un ezr t0 y0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue ezr t0 y0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr t0 y0 d3x0 d4x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpa8b74ec21ak2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 5 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez ezr erz t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d3x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpa8b74ec21ak0 1 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ur ezr erz az t0 y0 d1x1
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exact False.elim (FQ.f6 lpa8b74ec21ak3 0 h.q.hv.1 ez kwz tf d1x0)
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ez kz kwz y0 d0x0 d2x0
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d5x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut ay y0 d0x0 d1x0 d2x0 d4x0 d5x1 d6x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez tf y0 d0x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut tf y0 d0x0 d4x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d4x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut tf y0 d0x0 d4x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d4x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz ut ez tf y0 d0x0 d4x0 d5x1 d5x2 d5x3
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d3x0 d4x0 d4x3 d4x5 ve
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d3x1 d4x0 d4x5 ve
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpa8b74ec21ak0 1 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lpa8b74ec21ak3 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lpa8b74ec21ak1 0 d0x0 d2x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos kwz y0 d0x1 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y0 d0x1 d2x0 d3x0 d4x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lpa8b74ec21ak3 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases step53 T (15) with d4x0|d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz uk tf y0 d0x1 d1x1 d2x0 d2x2 d5x0 d6x0
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exact False.elim (FQ.f2 lpa8b74ec21ak1 1 um d6x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk tf y0 d0x1 d2x0 d5x0 d7x0
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz um kwz y0 d0x1 d1x1 d2x2 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz um kwz y0 d0x1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0
         ·exact False.elim (FQ.f2 lpa8b74ec21ak1 2 d2x0 d4x0 d6x0)
       ·rcases splitGap53 h.modT (by decide) (3) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lpa8b74ec21ak1 3 um d4x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk kwz y0 d0x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa8b74ec21ak7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk y0 d0x1 d3x0 d5x0 d6x0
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg ie z0x1 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 14 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 14 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpa8b74ec21ak0 1 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak11 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak12 0 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie gr z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa8b74ec21ak16 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 5 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa8b74ec21ak16 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 6 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa8b74ec21ak16 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 7 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak12 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ue ie hk g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa8b74ec21ak16 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 8 ζ h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa8b74ec21ak0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 9 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ue ie hk xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 10 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ue ie hk xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 11 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ue cm ie hk xmu y d0x0 d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lpa8b74ec21ak5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpa8b74ec21ak5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 12 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (35) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak12 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lpa8b74ec21ak5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak12 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 r (46) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpa8b74ec21ak6 0 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d0x0 d1x2 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa8b74ec21ak12 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 wax0 wax1 wax2 d1x0 d1x1 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpa8b74ec21ak0 1 d0x0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (23) with d3x0|d3x0
       ·rcases step53 r (42) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lpa8b74ec21ak3 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 2 ζ h.q.hc h.q.hX h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0
       ·rcases step53 r (42) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lpa8b74ec21ak3 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 3 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x0 d4x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 5 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 6 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d3x2 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lpa8b74ec21ak4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (158) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lpa8b74ec21ak6 1 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d4x0)
        ·rcases step53 k (53) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 7 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 8 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0 d5x0
       ·exact False.elim (FQ.f7 lpa8b74ec21ak4 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact False.elim (FQ.f1 lpa8b74ec21ak0 0 d0x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lpa8b74ec21ak1 4 ay d3x1 d4x0)
        ·rcases step53 p (189) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 10 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 12 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 13 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lpa8b74ec21ak5 3 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 14 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact False.elim (FQ.f6 lpa8b74ec21ak3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak14 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak15 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak15 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak15 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpa8b74ec21ak15 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF6463x81tr1

section ProofsLocalPay72PriceProofF6463x82tr0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpd638090867r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpd638090867r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpd638090867r2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def lpd638090867r3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def lpd638090867r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpd638090867r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lpd638090867r6:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lpd638090867r7:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def lpd638090867r8:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpd638090867r9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpd638090867r10:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def lpd638090867r11:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def lpd638090867r12:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpd638090867r13:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpd638090867r14:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpd638090867r15:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpd638090867r16:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpd638090867r17:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lpd638090867r18:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpd638090867r19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lpd638090867r20:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpd638090867r21:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpd638090867r22:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpd638090867r23:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def lpd638090867r24:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lpd638090867r25:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpd638090867r26:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpd638090867r27:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpd638090867r28:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpd638090867r29:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpd638090867r30:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpd638090867r31:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpd638090867r32:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def lpd638090867r33:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lpd638090867r34:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lpd638090867r35:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lpd638090867r36:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def lpd638090867r37:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lpd638090867r38:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lpd638090867r39:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lpd638090867r40:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpd638090867r41:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpd638090867r42:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpd638090867r43:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpd638090867r44:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lpd638090867r45:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpd638090867r46:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpd638090867r47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def lpd638090867r48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def lpd638090867r49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def lpd638090867r50:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def lpd638090867r51:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lpd638090867r52:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lpd638090867r53:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def lpd638090867r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 64))
private noncomputable def lpd638090867r55:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lpd638090867r56:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpd638090867r57:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def lpd638090867r58:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpd638090867r59:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpd638090867r60:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def lpd638090867r61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 64))
private noncomputable def lpd638090867r62:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpd638090867r63:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpd638090867r64:FQ.R:=.le (.v 8) (.k 158)
private noncomputable def lpd638090867r65:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (38058492293) (.sub (.v 0) (.v 1))) (.mul (35233687096) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (8652685321) (.v 3))) (.mul (23995937114) (.sub (.v 4) (.v 5)))) (.mul (-32648622036) (.v 6))) (.mul (-2828480003) (.sub (.v 7) (.v 5)))) (.mul (6129214370) (.v 8))) (.mul (722874910) (.v 9))) (.mul (1972170910) (.v 10))) (.mul (10) (.v 11))) (.mul (1170361673) (.v 12))) (.mul (469731276) (.v 13))) (.mul (353560000) (.v 14))) (.k 0)
private noncomputable def lpd638090867r66:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpd638090867r67:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpd638090867r68:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpd638090867r69:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpd638090867r70:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpd638090867r71:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpd638090867r72:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpd638090867r73:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpd638090867r74:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpd638090867r75:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpd638090867r76:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpd638090867r77:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpd638090867r78:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpd638090867r79:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpd638090867r80:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def lpd638090867r81:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def lpd638090867r82:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpd638090867r83:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpd638090867r84:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpd638090867r85:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpd638090867r86:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpd638090867r87:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpd638090867r88:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpd638090867r89:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 2)))
private noncomputable def lpd638090867r90:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd638090867r91:FQ.R:=.le (.mul (64) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd638090867r92:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def lpd638090867r93:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpd638090867r94:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpd638090867r95:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lpd638090867r96:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpd638090867r97:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpd638090867r98:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpd638090867r99:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpd638090867r100:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpd638090867r101:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpd638090867r102:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def lpd638090867r103:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpd638090867r104:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpd638090867r105:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpd638090867r106:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpd638090867r107:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpd638090867r108:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lpd638090867r109:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpd638090867r110:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpd638090867r111:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpd638090867r112:FQ.R:=.le (.k 64) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd638090867r113:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpd638090867r114:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lpd638090867r115:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpd638090867r116:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpd638090867r117:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpd638090867r118:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpd638090867r119:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpd638090867r120:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpd638090867r121:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpd638090867r122:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpd638090867r123:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpd638090867r124:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpd638090867r125:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpd638090867r126:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpd638090867r127:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpd638090867r128:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpd638090867r129:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpd638090867r130:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpd638090867r131:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpd638090867r132:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpd638090867r133:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpd638090867r134:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpd638090867r135:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpd638090867r136:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpd638090867r137:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lpd638090867r138:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpd638090867r139:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpd638090867r140:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpd638090867r141:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpd638090867r142:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpd638090867r143:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpd638090867r144:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpd638090867r145:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpd638090867r146:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpd638090867r147:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpd638090867r148:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpd638090867r149:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpd638090867r150:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpd638090867r151:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lpd638090867r152:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def lpd638090867r153:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (38058492293) (.sub (.v 0) (.v 1))) (.mul (35233687096) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (8652685321) (.v 3))) (.mul (23995937114) (.sub (.v 4) (.v 5)))) (.mul (-32648622036) (.v 6))) (.mul (-2828480003) (.sub (.v 7) (.v 5)))) (.mul (6129214370) (.v 8))) (.mul (35605387282) (.v 6))) (.mul (722874910) (.v 9))) (.mul (1972170910) (.v 10))) (.mul (-16697440330) (.v 11))) (.mul (10) (.v 12))) (.mul (1170361673) (.v 13))) (.mul (469731276) (.v 14))) (.mul (353560000) (.v 15))) (.k 0)
private noncomputable def lpd638090867r154:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def lpd638090867r155:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def lpd638090867r156:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpd638090867r157:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lpd638090867r158:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lpd638090867r159:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpd638090867r160:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 15)
private noncomputable def lpd638090867r161:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lpd638090867r162:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpd638090867r163:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpd638090867r164:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def lpd638090867r165:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd638090867r166:FQ.R:=.le (.mul (-15) (.k 64)) (.v 15)
private noncomputable def lpd638090867r167:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpd638090867r168:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpd638090867r169:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lpd638090867r170:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def lpd638090867r171:FQ.R:=.le (.mul (3) (.k 64)) (.v 14)
private noncomputable def lpd638090867r172:FQ.R:=.le (.mul (30) (.k 64)) (.v 15)
private noncomputable def lpd638090867r173:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def lpd638090867r174:FQ.R:=.le (.mul (-13) (.k 64)) (.v 15)
private noncomputable def lpd638090867r175:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def lpd638090867r176:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def lpd638090867r177:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def lpd638090867r178:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpd638090867r179:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lpd638090867r180:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def lpd638090867r181:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpd638090867r182:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpd638090867r183:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpd638090867r184:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lpd638090867r185:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def lpd638090867r186:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def lpd638090867r187:FQ.R:=.le (.mul (-10) (.k 64)) (.v 15)
private noncomputable def lpd638090867r188:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpd638090867r189:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def lpd638090867r190:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def lpd638090867r191:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def lpd638090867r192:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def lpd638090867r193:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def lpd638090867r194:FQ.R:=.le (.mul (6) (.k 64)) (.v 15)
private noncomputable def lpd638090867r195:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def lpd638090867r196:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lpd638090867r197:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def lpd638090867r198:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lpd638090867r199:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def lpd638090867r200:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpd638090867r201:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lpd638090867r202:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpd638090867r203:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lpd638090867r204:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpd638090867r205:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lpd638090867r206:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpd638090867r207:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpd638090867r208:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpd638090867r209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def lpd638090867r210:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def lpd638090867r211:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def lpd638090867r212:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpd638090867r213:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpd638090867r214:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def lpd638090867r215:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def lpd638090867r216:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def lpd638090867r217:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def lpd638090867r218:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def lpd638090867r219:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd638090867r220:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpd638090867r221:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpd638090867r222:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpd638090867r223:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def lpd638090867r224:FQ.R:=.le (.mul (-12) (.k 64)) (.v 15)
private noncomputable def lpd638090867r225:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpd638090867r226:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpd638090867r227:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lpd638090867r228:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lpd638090867r229:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def lpd638090867r230:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def lpd638090867r231:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpd638090867r232:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lpd638090867r233:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpd638090867r234:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd638090867r235:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpd638090867r236:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpd638090867r237:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpd638090867r238:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd638090867r239:FQ.R:=.le (.mul (-9) (.k 64)) (.v 15)
private noncomputable def lpd638090867r240:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd638090867r241:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lpd638090867r242:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def lpd638090867r243:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def lpd638090867r244:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def lpd638090867r245:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpd638090867r246:FQ.R:=.le (.v 17) (.mul (2) (.k 64))
private noncomputable def lpd638090867r247:FQ.R:=.le (.v 17) (.mul (3) (.k 64))
private noncomputable def lpd638090867r248:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpd638090867r249:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def lpd638090867r250:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lpd638090867r251:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lpd638090867c0:List FQ.C:=[⟨[lpd638090867r0,lpd638090867r1],[1,1]⟩,⟨[lpd638090867r1,lpd638090867r0],[1,1]⟩,⟨[lpd638090867r2,lpd638090867r3],[1,1]⟩]
private theorem lpd638090867k0:FQ.allOk 1 lpd638090867c0=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c1:List FQ.C:=[⟨[lpd638090867r1,lpd638090867r4,lpd638090867r5],[1,2,1]⟩,⟨[lpd638090867r6,lpd638090867r7,lpd638090867r8],[2,1,1]⟩,⟨[lpd638090867r9,lpd638090867r10,lpd638090867r11],[2,1,1]⟩]
private theorem lpd638090867k1:FQ.allOk 2 lpd638090867c1=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c2:List FQ.C:=[⟨[lpd638090867r12,lpd638090867r13],[1,1]⟩,⟨[lpd638090867r9,lpd638090867r14,lpd638090867r4,lpd638090867r15],[3,1,1,2]⟩]
private theorem lpd638090867k2:FQ.allOk 3 lpd638090867c2=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c3:List FQ.C:=[⟨[lpd638090867r9,lpd638090867r16,lpd638090867r17,lpd638090867r18,lpd638090867r19],[3,2,1,1,2]⟩]
private theorem lpd638090867k3:FQ.allOk 4 lpd638090867c3=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c4:List FQ.C:=[⟨[lpd638090867r20,lpd638090867r21,lpd638090867r22,lpd638090867r23,lpd638090867r24],[4,4,4,1,4]⟩,⟨[lpd638090867r9,lpd638090867r25,lpd638090867r26,lpd638090867r27,lpd638090867r28,lpd638090867r29],[2,1,1,1,-3,1]⟩]
private theorem lpd638090867k4:FQ.allOk 6 lpd638090867c4=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c5:List FQ.C:=[⟨[lpd638090867r20,lpd638090867r30,lpd638090867r31,lpd638090867r32,lpd638090867r33,lpd638090867r34,lpd638090867r35,lpd638090867r36],[3,3,5,6,1,-1,1,9]⟩,⟨[lpd638090867r9,lpd638090867r37,lpd638090867r32,lpd638090867r38,lpd638090867r39,lpd638090867r40,lpd638090867r41,lpd638090867r29],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lpd638090867k5:FQ.allOk 7 lpd638090867c5=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c6:List FQ.C:=[⟨[lpd638090867r20,lpd638090867r30,lpd638090867r31,lpd638090867r42,lpd638090867r43,lpd638090867r44,lpd638090867r45,lpd638090867r46,lpd638090867r47],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpd638090867r20,lpd638090867r30,lpd638090867r31,lpd638090867r42,lpd638090867r43,lpd638090867r44,lpd638090867r45,lpd638090867r46,lpd638090867r48],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpd638090867r20,lpd638090867r30,lpd638090867r31,lpd638090867r42,lpd638090867r43,lpd638090867r44,lpd638090867r46,lpd638090867r49,lpd638090867r50],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lpd638090867r51,lpd638090867r52,lpd638090867r53,lpd638090867r54,lpd638090867r55,lpd638090867r56,lpd638090867r18,lpd638090867r57],[12,36,24,-9,4,4,28,36]⟩]
private theorem lpd638090867k6:FQ.allOk 8 lpd638090867c6=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c7:List FQ.C:=[⟨[lpd638090867r9,lpd638090867r25,lpd638090867r58,lpd638090867r59,lpd638090867r60,lpd638090867r61,lpd638090867r62,lpd638090867r63,lpd638090867r40,lpd638090867r64],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpd638090867k7:FQ.allOk 9 lpd638090867c7=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c8:List FQ.C:=[⟨[lpd638090867r65,lpd638090867r66,lpd638090867r20,lpd638090867r67,lpd638090867r68,lpd638090867r69,lpd638090867r70,lpd638090867r71,lpd638090867r72,lpd638090867r73,lpd638090867r74,lpd638090867r75,lpd638090867r76,lpd638090867r77,lpd638090867r78,lpd638090867r79],[5,30646071850,55519491180,399,14124025985,50,3614374550,9860854550,42594168673,63243117680,42594168274,57405824226,-43263425009,5851808365,2348656380,1767800000]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r83,lpd638090867r68,lpd638090867r69,lpd638090867r70,lpd638090867r84,lpd638090867r85,lpd638090867r86,lpd638090867r87,lpd638090867r88,lpd638090867r89],[2,12258428740,2340723346,939462552,65297244072,5170129322,22962330648,5649610394,20,1445749820,21167457111,42334914222,707120000,79999994000,17223115291,4219648557]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r83,lpd638090867r68,lpd638090867r69,lpd638090867r70,lpd638090867r84,lpd638090867r86,lpd638090867r87,lpd638090867r88,lpd638090867r90,lpd638090867r91,lpd638090867r92],[4,24516857480,4681446692,1878925104,95010087088,45924661296,11299220788,40,2891499640,42334914222,1414240000,159999988000,34446230582,130594488144,12728159997,45924659700]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r83,lpd638090867r68,lpd638090867r69,lpd638090867r70,lpd638090867r84,lpd638090867r86,lpd638090867r87,lpd638090867r88,lpd638090867r90,lpd638090867r91,lpd638090867r56],[2,12258428740,2340723346,939462552,70467373394,798,5649610394,20,1445749820,21167457111,707120000,79999994000,17223115291,65297244072,12104662461,22962329850]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r31,lpd638090867r25,lpd638090867r93,lpd638090867r69,lpd638090867r70,lpd638090867r84,lpd638090867r94,lpd638090867r95,lpd638090867r86,lpd638090867r88,lpd638090867r96],[2,12258428740,2340723346,939462552,43468361353,72423378459,26999012041,32648622435,20,1445749820,21167457111,21828882719,4219648557,707120000,17223115291,74983536657]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r83,lpd638090867r68,lpd638090867r69,lpd638090867r70,lpd638090867r85,lpd638090867r86,lpd638090867r87,lpd638090867r97,lpd638090867r98,lpd638090867r89],[2,12258428740,2340723346,939462552,65297244072,5170129322,22962330648,5649610394,20,1445749820,42334914222,707120000,79999994000,34446230582,3944341820,4219648557]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r69,lpd638090867r70,lpd638090867r86,lpd638090867r87,lpd638090867r97,lpd638090867r90,lpd638090867r98,lpd638090867r91],[4,24516857480,4681446692,1878925104,30616439268,106309307876,4008999644,15308220432,40,2891499640,1414240000,98767106272,68892461164,99978048876,7888683640,16555215105]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r68,lpd638090867r69,lpd638090867r70,lpd638090867r99,lpd638090867r95,lpd638090867r86,lpd638090867r87,lpd638090867r100,lpd638090867r101,lpd638090867r102],[2,12258428740,2340723346,939462552,65297244072,5170129322,5649610394,20,1445749820,65297244870,4219648557,707120000,79999994000,22962330648,42334914222,3944341820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r68,lpd638090867r69,lpd638090867r70,lpd638090867r103,lpd638090867r99,lpd638090867r85,lpd638090867r86,lpd638090867r87,lpd638090867r90,lpd638090867r104],[1,6129214370,1170361673,469731276,24209324922,11024361775,2824805197,10,722874910,5741949967,11481165324,12728159997,353560000,39999997000,8439297114,1972170910]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r68,lpd638090867r69,lpd638090867r70,lpd638090867r71,lpd638090867r95,lpd638090867r86,lpd638090867r41,lpd638090867r105,lpd638090867r97,lpd638090867r106,lpd638090867r101],[2,12258428740,2340723346,939462552,70467374192,5649610394,20,1445749820,3944341820,4219648557,707120000,79999994000,32648622435,42334914222,65297244072,74983536657]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r68,lpd638090867r69,lpd638090867r70,lpd638090867r71,lpd638090867r107,lpd638090867r95,lpd638090867r86,lpd638090867r41,lpd638090867r97,lpd638090867r106,lpd638090867r108],[2,12258428740,2340723346,939462552,47505043544,5649610394,20,1445749820,3944341820,22962330648,4219648557,707120000,-8259581518,42334914222,65297244072,42334914222]⟩]
private theorem lpd638090867k8:FQ.allOk 15 lpd638090867c8=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c9:List FQ.C:=[⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r110,lpd638090867r68,lpd638090867r69,lpd638090867r70,lpd638090867r84,lpd638090867r75,lpd638090867r111,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r114],[4,24516857480,4681446692,1878925104,381014229594,2503938843490,1725391224458,11299220788,40,2891499640,42334914222,469273803516,42334914222,80594353765,1414240000,34446230582,42334914222]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r71,lpd638090867r72,lpd638090867r94,lpd638090867r74,lpd638090867r112,lpd638090867r113,lpd638090867r116,lpd638090867r117],[12,73550572440,14044340076,5636775312,64590498364,31474282680,33897662364,120,267891467688,23666050920,80519506932,145470971736,167264496132,94504562935,4242720000,2891499640,311263962288]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r20,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r119,lpd638090867r120],[4,24516857480,4681446692,1878925104,9303911452,5373598248,76424316592,55754832044,11299220788,40,42334914222,132669650496,10382023521,1414240000,34446230582,1445749820,14457498200]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r94,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r121],[4,24516857480,4681446692,1878925104,83446553304,85508216544,26839835644,11299220788,40,14457498200,42334914222,9083899952,132669650496,10382023521,1414240000,34446230582,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r122,lpd638090867r123],[20,122584287400,23407233460,9394625520,72219995440,171442981220,56496103940,200,117706990760,58923892350,152750678760,283359288960,51910117605,7071200000,19480474150,2270974988,4957774112]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r124,lpd638090867r125],[4,24516857480,4681446692,1878925104,30990158752,27678223744,9083899952,34068584744,11299220788,40,42334914222,89297155896,10382023521,1414240000,34446230582,21686247300,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r110,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r71,lpd638090867r72,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r126],[12,73550572440,14044340076,5636775312,144574986788,330818674296,27251699856,33897662364,120,28914996400,23666050920,80519506932,167264496132,224518973088,31146070563,4242720000,722874910]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r110,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r71,lpd638090867r72,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r127],[12,73550572440,14044340076,5636775312,173489983188,388648667096,27251699856,33897662364,120,14457498200,23666050920,80519506932,167264496132,253433969488,31146070563,4242720000,361437455]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r20,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r75,lpd638090867r128,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r129,lpd638090867r120],[4,24516857480,4681446692,1878925104,36150495056,5373598248,55754832044,11299220788,40,42334914222,94457492200,38212158296,10382023521,1414240000,34446230582,1445749820,14457498200]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r75,lpd638090867r128,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r121],[4,24516857480,4681446692,1878925104,31608545080,9083899952,26839835644,11299220788,40,14457498200,42334914222,89915542224,42754108272,10382023521,1414240000,34446230582,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r130,lpd638090867r122,lpd638090867r123],[20,122584287400,23407233460,9394625520,207552978940,56496103940,200,117706990760,95033890070,116640681040,283359288960,51910117605,7071200000,55590471870,36109997720,2270974988,4957774112]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r124,lpd638090867r131,lpd638090867r125],[20,122584287400,23407233460,9394625520,7337419540,2132619440,283891673120,56496103940,200,211674571110,401066279720,51910117605,7071200000,172231152910,40301986860,2270974988,4957774112]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r130,lpd638090867r126],[12,73550572440,14044340076,5636775312,27251699856,165409337148,33897662364,120,28914996400,125149583682,1855158984,224518973088,31146070563,4242720000,101483532762,20834350360,722874910]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r110,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r71,lpd638090867r72,lpd638090867r74,lpd638090867r75,lpd638090867r128,lpd638090867r112,lpd638090867r113,lpd638090867r130,lpd638090867r127],[12,73550572440,14044340076,5636775312,27251699856,33897662364,120,14457498200,23666050920,80519506932,167264496132,59109635940,194324333548,31146070563,4242720000,20834350360,361437455]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r130,lpd638090867r132,lpd638090867r120],[4,24516857480,4681446692,1878925104,5373598248,79509492140,11299220788,40,37174577918,5160336304,74839657696,10382023521,1414240000,29285894278,7221999544,1445749820,14457498200]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r130,lpd638090867r123],[4,24516857480,4681446692,1878925104,9083899952,55136445716,11299220788,40,14457498200,41716527894,618386328,74839657696,10382023521,1414240000,33827844254,11763949520,1445749820]⟩]
private theorem lpd638090867k9:FQ.allOk 16 lpd638090867c9=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c10:List FQ.C:=[⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r127],[12,73550572440,14044340076,5636775312,6225487056,54119674832,27251699856,167264496132,33897662364,120,14457498200,127004742666,253433969488,31146070563,4242720000,103338691746,361437455]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r133,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r131,lpd638090867r130,lpd638090867r134],[220,1348427161400,257479568060,103340880720,89134451480,3500454622140,621457143340,2200,2096205148530,154810089120,4322594625440,571011293655,77783200000,1662327548330,37177951898,557298052890,42338288202]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r130,lpd638090867r135,lpd638090867r120],[12,73550572440,14044340076,5636775312,1663296544,209613480020,33897662364,120,111523733754,15481008912,224518973088,31146070563,4242720000,87857682834,7208500432,722874910,28914996400]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r136],[12,73550572440,14044340076,5636775312,6225487056,54119674832,27251699856,167264496132,33897662364,120,14457498200,127004742666,253433969488,31146070563,4242720000,103338691746,361437455]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r31,lpd638090867r68,lpd638090867r69,lpd638090867r71,lpd638090867r72,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r131,lpd638090867r137,lpd638090867r129],[20,122584287400,23407233460,9394625520,264991494760,293334684120,56496103940,200,39443418200,321296221260,372322681740,187101245440,51910117605,7071200000,5953087588,191349242760,1275661512]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r137,lpd638090867r132],[4,24516857480,4681446692,1878925104,5373598248,14443999088,43372496196,11299220788,40,29952578374,12382335848,74839657696,10382023521,1414240000,22063894734,14457498200,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r31,lpd638090867r118,lpd638090867r138,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r124,lpd638090867r131,lpd638090867r134],[36,220651717320,42133020228,16910325936,3838714992,516874947248,5869935632,101692987092,360,381014227998,721919303496,93438211689,12728160000,310016075238,60803705084,4381251760,8630496620]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r139,lpd638090867r84,lpd638090867r73,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r137,lpd638090867r135],[12,73550572440,14044340076,5636775312,144574986788,33897662364,120,5545203888,110692085482,1663296544,15481008912,224518973088,31146070563,4242720000,87026034562,28914996400,722874910]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r139,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r124,lpd638090867r137,lpd638090867r136],[12,73550572440,14044340076,5636775312,1279571664,154298680704,33897662364,120,6568714600,127004742666,240639767832,31146070563,4242720000,103338691746,6397100828,27251699856,361437455]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r139,lpd638090867r84,lpd638090867r94,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r124,lpd638090867r140],[4,24516857480,4681446692,1878925104,27678223744,9083901548,11299220788,40,24984683196,42334914222,9083899952,89297155896,10382023521,1414240000,34446230582,21686247300,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r20,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r129,lpd638090867r120],[4,24516857480,4681446692,1878925104,74362653352,5373598248,76424316592,55754832044,11299220788,40,42334914222,132669650496,10382023521,1414240000,34446230582,1445749820,14457498200]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r121],[4,24516857480,4681446692,1878925104,74362653352,85508216544,9083899952,26839835644,11299220788,40,14457498200,42334914222,132669650496,10382023521,1414240000,34446230582,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r139,lpd638090867r84,lpd638090867r94,lpd638090867r75,lpd638090867r128,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r87,lpd638090867r123],[4,24516857480,4681446692,1878925104,11299220788,40,14457498200,55754832044,42334914222,9083899952,22383261548,52456396148,10382023521,1414240000,34446230582,106149564952,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r141,lpd638090867r125],[44,269685432280,51495913612,20668176144,102343025972,174342977384,56550404872,613303152484,124291428668,440,465684056442,938896220256,114202258731,15556640000,378908536402,4337249460,11565998560]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r139,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r87,lpd638090867r126],[12,73550572440,14044340076,5636775312,27251699856,144574986788,33897662364,120,28914996400,22689509344,127004742666,224518973088,31146070563,4242720000,103338691746,3710317968,722874910]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r139,lpd638090867r84,lpd638090867r73,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r87,lpd638090867r132,lpd638090867r120],[4,24516857480,4681446692,1878925104,72287492596,11299220788,40,7008737600,39648115098,5373598248,74839657696,10382023521,1414240000,31759431458,10320672608,1445749820,14457498200]⟩]
private theorem lpd638090867k10:FQ.allOk 16 lpd638090867c10=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c11:List FQ.C:=[⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r139,lpd638090867r84,lpd638090867r94,lpd638090867r75,lpd638090867r128,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r87,lpd638090867r121],[4,24516857480,4681446692,1878925104,11299220788,40,14457498200,26839835644,42334914222,9083899952,22383261548,110286388948,10382023521,1414240000,34446230582,135064561352,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r139,lpd638090867r84,lpd638090867r94,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r87,lpd638090867r123],[4,24516857480,4681446692,1878925104,52456396148,11299220788,40,14457498200,3298435896,42334914222,9083899952,74839657696,10382023521,1414240000,34446230582,1236772656,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r94,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r87,lpd638090867r126],[12,73550572440,14044340076,5636775312,4562190512,167264496132,33897662364,120,28914996400,127004742666,22689509344,224518973088,31146070563,4242720000,103338691746,3710317968,722874910]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r141,lpd638090867r134],[44,269685432280,51495913612,20668176144,102343025972,174342977384,56550404872,613303152484,124291428668,440,465684056442,938896220256,114202258731,15556640000,378908536402,4337249460,11565998560]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r139,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r101,lpd638090867r87,lpd638090867r135,lpd638090867r120],[12,73550572440,14044340076,5636775312,202404979588,33897662364,120,21026212800,127004742666,226182269632,31146070563,4242720000,103338691746,1663296544,27635424736,722874910,28914996400]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r31,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r75,lpd638090867r128,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r127],[12,73550572440,14044340076,5636775312,41668700720,27251699856,167264496132,33897662364,120,14457498200,127004742666,247208482432,6225487056,31146070563,4242720000,103338691746,361437455]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r68,lpd638090867r69,lpd638090867r71,lpd638090867r112,lpd638090867r113,lpd638090867r141,lpd638090867r101,lpd638090867r41,lpd638090867r142,lpd638090867r97,lpd638090867r106,lpd638090867r143],[4,24516857480,4681446692,1878925104,80213255944,11299220788,40,7888683640,10382023521,1414240000,1445749820,40820327904,159999988000,115659985600,84669828444,123365739044,246254475340]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r20,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r71,lpd638090867r72,lpd638090867r74,lpd638090867r112,lpd638090867r113,lpd638090867r144,lpd638090867r129],[4,24516857480,4681446692,1878925104,36150495056,123585750544,65051993940,11299220788,40,14457498200,7888683640,104245155956,94457492200,10382023521,1414240000,132669650496,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r71,lpd638090867r72,lpd638090867r73,lpd638090867r74,lpd638090867r112,lpd638090867r113,lpd638090867r144,lpd638090867r132],[4,24516857480,4681446692,1878925104,58533758200,43372496196,11299220788,40,14457498200,7888683640,82552159100,7221999544,79999994000,10382023521,1414240000,74839657696,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r20,lpd638090867r118,lpd638090867r138,lpd638090867r68,lpd638090867r69,lpd638090867r71,lpd638090867r72,lpd638090867r74,lpd638090867r112,lpd638090867r113,lpd638090867r144,lpd638090867r134],[4,24516857480,4681446692,1878925104,21692996856,80213255944,21679499340,43372494600,11299220788,40,7888683640,75330159556,79999994000,10382023521,1414240000,132669650496,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r20,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r71,lpd638090867r72,lpd638090867r73,lpd638090867r74,lpd638090867r112,lpd638090867r113,lpd638090867r144,lpd638090867r135],[12,73550572440,14044340076,5636775312,144574986788,45483786012,33897662364,120,28914996400,23666050920,377773965888,151783487220,239999982000,31146070563,4242720000,224518973088,722874910]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r71,lpd638090867r72,lpd638090867r73,lpd638090867r74,lpd638090867r112,lpd638090867r113,lpd638090867r144,lpd638090867r136],[12,73550572440,14044340076,5636775312,218973769200,173489983188,33897662364,120,14457498200,23666050920,233198979100,7208500432,239999982000,31146070563,4242720000,253433969488,361437455]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r94,lpd638090867r74,lpd638090867r75,lpd638090867r128,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r121],[4,24516857480,4681446692,1878925104,40692445032,11299220788,40,14457498200,15495078578,9083899952,26839835644,63075706580,69593943916,10382023521,1414240000,7606394938,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r139,lpd638090867r84,lpd638090867r94,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r123],[4,24516857480,4681446692,1878925104,52456396148,11299220788,40,14457498200,2680049568,41716527894,9083899952,618386328,74839657696,10382023521,1414240000,33827844254,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r68,lpd638090867r69,lpd638090867r71,lpd638090867r72,lpd638090867r94,lpd638090867r74,lpd638090867r75,lpd638090867r128,lpd638090867r112,lpd638090867r113,lpd638090867r145,lpd638090867r125],[4,24516857480,4681446692,1878925104,6717324262,11299220788,40,7888683640,26839835644,9083899952,55754832044,19703211980,69593943916,10382023521,1414240000,433724946,1012024874]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r94,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r126],[12,73550572440,14044340076,5636775312,6417349496,165409337148,33897662364,120,28914996400,125149583682,27251699856,1855158984,224518973088,31146070563,4242720000,101483532762,722874910]⟩]
private theorem lpd638090867k11:FQ.allOk 16 lpd638090867c11=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c12:List FQ.C:=[⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r71,lpd638090867r72,lpd638090867r94,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r127],[12,73550572440,14044340076,5636775312,200741683044,388648667096,33897662364,120,14457498200,23666050920,80519506932,27251699856,167264496132,253433969488,31146070563,4242720000,361437455]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r132,lpd638090867r120],[4,24516857480,4681446692,1878925104,5373598248,14443999088,72287492596,11299220788,40,29952578374,12382335848,74839657696,10382023521,1414240000,22063894734,1445749820,14457498200]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r94,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r123],[4,24516857480,4681446692,1878925104,5360099136,52456396148,11299220788,40,14457498200,39036478326,9083899952,3298435896,74839657696,10382023521,1414240000,31147794686,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r145,lpd638090867r125],[4,24516857480,4681446692,1878925104,11472536182,27678223744,9083899952,55754832044,11299220788,40,42334914222,89297155896,10382023521,1414240000,34446230582,433724946,1012024874]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r94,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r127],[12,73550572440,14044340076,5636775312,33477186912,54119674832,167264496132,33897662364,120,14457498200,127004742666,27251699856,253433969488,31146070563,4242720000,103338691746,361437455]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r145,lpd638090867r134],[4,24516857480,4681446692,1878925104,11472536182,27678223744,9083899952,55754832044,11299220788,40,42334914222,89297155896,10382023521,1414240000,34446230582,433724946,1012024874]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r31,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r84,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r135,lpd638090867r120],[12,73550572440,14044340076,5636775312,1663296544,14417000864,202404979588,33897662364,120,104315233322,22689509344,224518973088,31146070563,4242720000,80649182402,722874910,28914996400]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r94,lpd638090867r75,lpd638090867r128,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r121],[4,24516857480,4681446692,1878925104,40692445032,26839835644,11299220788,40,14457498200,42334914222,9083899952,89915542224,42754108272,10382023521,1414240000,34446230582,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r31,lpd638090867r110,lpd638090867r118,lpd638090867r68,lpd638090867r69,lpd638090867r115,lpd638090867r84,lpd638090867r74,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r88,lpd638090867r126],[12,73550572440,14044340076,5636775312,41668700720,27251699856,144574986788,33897662364,120,28914996400,104315233322,22689509344,224518973088,31146070563,4242720000,80649182402,722874910]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r109,lpd638090867r31,lpd638090867r118,lpd638090867r138,lpd638090867r68,lpd638090867r69,lpd638090867r146,lpd638090867r133,lpd638090867r147,lpd638090867r75,lpd638090867r112,lpd638090867r113,lpd638090867r148],[4,24516857480,4681446692,1878925104,55472555792,191014505908,9736194546,10339410684,11299220788,40,919328730,440772596,31812900778,175286860656,17484891881,1414240000,1972170910]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r69,lpd638090867r70,lpd638090867r84,lpd638090867r95,lpd638090867r86,lpd638090867r87,lpd638090867r88,lpd638090867r149,lpd638090867r124],[4,24516857480,4681446692,1878925104,130594488144,106309307876,4008999644,15308220432,40,2891499640,42334914222,33433809333,1414240000,98767106272,34446230582,199956097752,99978048876]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r69,lpd638090867r84,lpd638090867r95,lpd638090867r86,lpd638090867r87,lpd638090867r88,lpd638090867r149,lpd638090867r124,lpd638090867r131],[12,73550572440,14044340076,5636775312,370097217132,93390951708,26484497132,60382159496,120,127004742666,103915802549,4242720000,238471326016,103338691746,758900773456,314391644828,4337249460]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r69,lpd638090867r84,lpd638090867r95,lpd638090867r86,lpd638090867r87,lpd638090867r88,lpd638090867r149,lpd638090867r124,lpd638090867r141],[12,73550572440,14044340076,5636775312,370097217132,50018457108,40941995332,74839657696,120,127004742666,129216424399,4242720000,180641333216,103338691746,831188264456,242104153828,4337249460]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r69,lpd638090867r84,lpd638090867r95,lpd638090867r86,lpd638090867r87,lpd638090867r88,lpd638090867r149,lpd638090867r124,lpd638090867r145],[4,24516857480,4681446692,1878925104,123365739044,2215320836,18466497844,29765718632,40,42334914222,44276932983,1414240000,40937113472,34446230582,272243588752,85520550676,1445749820]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r68,lpd638090867r69,lpd638090867r99,lpd638090867r95,lpd638090867r86,lpd638090867r87,lpd638090867r148,lpd638090867r100,lpd638090867r150,lpd638090867r101,lpd638090867r151],[2,12258428740,2340723346,939462552,58068494972,16736127882,5649610394,20,123127237670,4219648557,707120000,79999994000,1445749820,95249821648,7228749100,13419917822,1838657460]⟩,⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r68,lpd638090867r69,lpd638090867r103,lpd638090867r85,lpd638090867r86,lpd638090867r87,lpd638090867r148,lpd638090867r150,lpd638090867r144,lpd638090867r152,lpd638090867r89],[2,12258428740,2340723346,939462552,58068494972,16736127882,5649610394,20,31554730942,123127237670,707120000,79999994000,1445749820,7228749100,109707319848,1838657460,4219648557]⟩]
private theorem lpd638090867k12:FQ.allOk 16 lpd638090867c12=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c13:List FQ.C:=[⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r20,lpd638090867r68,lpd638090867r69,lpd638090867r103,lpd638090867r85,lpd638090867r86,lpd638090867r87,lpd638090867r148,lpd638090867r150,lpd638090867r90,lpd638090867r144,lpd638090867r152,lpd638090867r91],[1,6129214370,1170361673,469731276,37402311427,2824805197,10,15777365471,32529371349,353560000,39999997000,722874910,3614374550,29034247486,54853659924,919328730,5148737593]⟩,⟨[lpd638090867r153,lpd638090867r154,lpd638090867r155,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r72,lpd638090867r156,lpd638090867r157,lpd638090867r158,lpd638090867r159,lpd638090867r95,lpd638090867r160,lpd638090867r161],[4,4681446692,1878925104,18158319984,4008999644,15308220432,40,2891499640,7888683640,2270216844,86940045288,24516857480,157683193912,11827060984,33433809333,1414240000,99978048876]⟩,⟨[lpd638090867r153,lpd638090867r154,lpd638090867r155,lpd638090867r109,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r103,lpd638090867r157,lpd638090867r158,lpd638090867r95,lpd638090867r160,lpd638090867r162,lpd638090867r87,lpd638090867r161],[4,4681446692,1878925104,11827060984,6331259000,4008999644,15308220432,40,2891499640,84669828444,24516857480,157683193912,33433809333,1414240000,7888683640,98767106272,99978048876]⟩,⟨[lpd638090867r153,lpd638090867r154,lpd638090867r155,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r84,lpd638090867r156,lpd638090867r157,lpd638090867r158,lpd638090867r159,lpd638090867r163,lpd638090867r164,lpd638090867r165,lpd638090867r166],[4,4681446692,1878925104,136183952984,4008999644,15308220432,40,2891499640,7888683640,68892461164,24516857480,39657560912,29874645108,81930464752,18047584124,998575105,1414240000]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r109,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r72,lpd638090867r147,lpd638090867r167,lpd638090867r168,lpd638090867r169,lpd638090867r170,lpd638090867r171,lpd638090867r172],[1,6129214370,2956765246,13928703034,1002249911,3827055108,10,722874910,1972170910,4129790759,12648623935,-998575105,12345888284,16697440330,1170361673,469731276,353560000]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r154,lpd638090867r155,lpd638090867r31,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r159,lpd638090867r169,lpd638090867r173,lpd638090867r174,lpd638090867r175,lpd638090867r97,lpd638090867r176],[2,12258428740,2340723346,939462552,35287556596,21693894632,27343505026,20,1445749820,3944341820,5913530492,33394880660,-5421636255,707120000,69678419248,42334914222,59068184430]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r154,lpd638090867r155,lpd638090867r109,lpd638090867r20,lpd638090867r68,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r169,lpd638090867r173,lpd638090867r174,lpd638090867r175,lpd638090867r87,lpd638090867r97,lpd638090867r177],[4,24516857480,4681446692,1878925104,11827060984,140934748384,11299220788,40,2891499640,7888683640,66789761320,2828480003,1414240000,84669828444,159999988000,84669828444,45924661296]⟩]
private theorem lpd638090867k13:FQ.allOk 16 lpd638090867c13=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c14:List FQ.C:=[⟨[lpd638090867r65,lpd638090867r66,lpd638090867r80,lpd638090867r81,lpd638090867r82,lpd638090867r20,lpd638090867r68,lpd638090867r69,lpd638090867r70,lpd638090867r84,lpd638090867r178,lpd638090867r86,lpd638090867r87,lpd638090867r88,lpd638090867r91,lpd638090867r117,lpd638090867r179,lpd638090867r180],[4,24516857480,4681446692,1878925104,130594488144,140934748384,11299220788,40,2891499640,42334914222,45924661296,1414240000,159999988000,34446230582,35690490645,45924661296,45924661296,176519151036]⟩,⟨[lpd638090867r153,lpd638090867r154,lpd638090867r155,lpd638090867r20,lpd638090867r181,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r72,lpd638090867r182,lpd638090867r157,lpd638090867r158,lpd638090867r159,lpd638090867r160,lpd638090867r183,lpd638090867r184],[1,1170361673,469731276,11161666038,1442289825,4313292932,7138098129,10,722874910,1972170910,4305060603,8490839238,6129214370,26176626394,2956765246,353560000,8439297114,9933129063]⟩,⟨[lpd638090867r153,lpd638090867r154,lpd638090867r155,lpd638090867r20,lpd638090867r181,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r84,lpd638090867r182,lpd638090867r157,lpd638090867r158,lpd638090867r159,lpd638090867r95,lpd638090867r160,lpd638090867r88,lpd638090867r184],[10,11703616730,4697312760,145373848836,132573057846,60011523548,88259575518,100,7228749100,79746262353,17394015468,61292143700,194251887028,29567652460,21098242785,3535600000,60024553253,149967073314]⟩,⟨[lpd638090867r153,lpd638090867r154,lpd638090867r155,lpd638090867r109,lpd638090867r20,lpd638090867r181,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r182,lpd638090867r157,lpd638090867r158,lpd638090867r160,lpd638090867r162,lpd638090867r87,lpd638090867r183,lpd638090867r184],[1,1170361673,469731276,2956765246,8204900792,2877310026,4313292932,7138098129,10,722874910,7055819037,6129214370,26176626394,353560000,1972170910,4391785447,8439297114,9933129063]⟩,⟨[lpd638090867r153,lpd638090867r154,lpd638090867r155,lpd638090867r109,lpd638090867r20,lpd638090867r31,lpd638090867r181,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r182,lpd638090867r157,lpd638090867r158,lpd638090867r95,lpd638090867r160,lpd638090867r162,lpd638090867r184],[10,11703616730,4697312760,29567652460,115806196376,23596522442,79408882944,60011523548,88259575518,100,7228749100,70558190370,61292143700,194251887028,21098242785,3535600000,19721709100,149967073314]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r72,lpd638090867r156,lpd638090867r158,lpd638090867r159,lpd638090867r167,lpd638090867r78,lpd638090867r185,lpd638090867r186,lpd638090867r187,lpd638090867r188],[2,12258428740,9079159992,2004499822,7654110216,20,1445749820,3944341820,1135108422,43470022644,66583168216,5913530492,-1997150210,2340723346,939462552,24994512219,707120000,24994512219]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r72,lpd638090867r156,lpd638090867r158,lpd638090867r159,lpd638090867r167,lpd638090867r189,lpd638090867r190,lpd638090867r79,lpd638090867r191,lpd638090867r188],[2,12258428740,9079159992,2004499822,7654110216,20,1445749820,3944341820,1135108422,43470022644,66583168216,5913530492,-1997150210,24994512219,2340723346,939462552,707120000,24994512219]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r72,lpd638090867r156,lpd638090867r158,lpd638090867r159,lpd638090867r167,lpd638090867r192,lpd638090867r190,lpd638090867r193,lpd638090867r194,lpd638090867r188],[2,12258428740,9079159992,2004499822,7654110216,20,1445749820,3944341820,1135108422,43470022644,66583168216,5913530492,-1997150210,24994512219,2340723346,939462552,707120000,24994512219]⟩,⟨[lpd638090867r153,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r72,lpd638090867r156,lpd638090867r157,lpd638090867r159,lpd638090867r167,lpd638090867r195,lpd638090867r196,lpd638090867r197,lpd638090867r198,lpd638090867r188,lpd638090867r199],[2,9079159992,2004499822,7654110216,20,1445749820,3944341820,1135108422,43470022644,12258428740,5913530492,-1997150210,2340723346,939462552,6126691672,707120000,24994512219,18178726321]⟩,⟨[lpd638090867r153,lpd638090867r109,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r72,lpd638090867r147,lpd638090867r167,lpd638090867r168,lpd638090867r196,lpd638090867r197,lpd638090867r198,lpd638090867r200,lpd638090867r201,lpd638090867r202],[1,2956765246,13928703034,1002249911,3827055108,10,722874910,1972170910,4129790759,12648623935,-998575105,12345888284,469731276,3063345836,353560000,1170361673,2237531276,-6129214370]⟩,⟨[lpd638090867r153,lpd638090867r109,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r72,lpd638090867r147,lpd638090867r167,lpd638090867r168,lpd638090867r196,lpd638090867r198,lpd638090867r200,lpd638090867r201,lpd638090867r203,lpd638090867r204],[3,8870295738,41786109102,3006749733,11481165324,30,2168624730,5916512730,12389372277,37945871805,-2995725315,37037664852,1409193828,1060680000,3511085019,6712593828,-3060823138,6129214370]⟩,⟨[lpd638090867r153,lpd638090867r109,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r147,lpd638090867r157,lpd638090867r167,lpd638090867r168,lpd638090867r196,lpd638090867r198,lpd638090867r188,lpd638090867r200,lpd638090867r201,lpd638090867r205],[4,11827060984,55714812136,4008999644,15308220432,40,2891499640,7888683640,42334914222,12263474136,-3994300420,49383553136,1878925104,1414240000,4129790759,4681446692,4820334345,12253383344]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r155,lpd638090867r31,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r84,lpd638090867r182,lpd638090867r158,lpd638090867r159,lpd638090867r206,lpd638090867r207,lpd638090867r208,lpd638090867r209,lpd638090867r78,lpd638090867r210],[12,73550572440,5636775312,420760597320,270306164372,23918233576,120,8674498920,23666050920,68892461164,217701231528,175623979532,140142796580,145373848836,-209035257744,56072459115,14044340076,4242720000]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r154,lpd638090867r155,lpd638090867r31,lpd638090867r25,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r72,lpd638090867r182,lpd638090867r158,lpd638090867r159,lpd638090867r206,lpd638090867r208,lpd638090867r173,lpd638090867r174,lpd638090867r211],[4,24516857480,4681446692,1878925104,188711482052,98074799316,40,2891499640,7888683640,105678247980,63449358808,169482976400,66514071036,54687010052,-118136368860,18690819705,1414240000,96915899224]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r154,lpd638090867r155,lpd638090867r109,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r103,lpd638090867r158,lpd638090867r208,lpd638090867r173,lpd638090867r174,lpd638090867r87,lpd638090867r162,lpd638090867r212],[20,122584287400,23407233460,9394625520,59135304920,231612392752,120023047096,176519151036,200,14457498200,423349142220,265919486656,-299934146628,44996148913,7071200000,93923335856,39443418200,299934146628]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r154,lpd638090867r155,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r158,lpd638090867r159,lpd638090867r208,lpd638090867r173,lpd638090867r174,lpd638090867r41,lpd638090867r213,lpd638090867r97],[20,122584287400,23407233460,9394625520,290747697672,120023047096,176519151036,200,14457498200,39443418200,265919486656,59135304920,-299934146628,44996148913,7071200000,34788030936,-299934146628,423349142220]⟩]
private theorem lpd638090867k14:FQ.allOk 17 lpd638090867c14=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c15:List FQ.C:=[⟨[lpd638090867r153,lpd638090867r66,lpd638090867r109,lpd638090867r20,lpd638090867r31,lpd638090867r25,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r84,lpd638090867r182,lpd638090867r158,lpd638090867r206,lpd638090867r208,lpd638090867r214,lpd638090867r78,lpd638090867r185,lpd638090867r191],[20,122584287400,235654455956,55093241716,29491659736,296542198132,200,14457498200,12891340478,26552077722,123414995592,265919486656,176519151036,-299934146628,44996148913,23407233460,9394625520,7071200000]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r154,lpd638090867r31,lpd638090867r181,lpd638090867r25,lpd638090867r77,lpd638090867r70,lpd638090867r84,lpd638090867r182,lpd638090867r158,lpd638090867r206,lpd638090867r208,lpd638090867r215,lpd638090867r79,lpd638090867r216,lpd638090867r217,lpd638090867r218],[24,147101144880,28088680152,91188809360,43369017412,388906582788,240,17348997840,47332101840,137784922328,418271219076,228350953758,-409504893498,62259364953,11273550624,8485440000,299313319662,216673457088]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r154,lpd638090867r109,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r84,lpd638090867r182,lpd638090867r159,lpd638090867r208,lpd638090867r169,lpd638090867r215,lpd638090867r79,lpd638090867r216,lpd638090867r219],[36,220651717320,42133020228,255126954620,1156763115692,104973457960,206666445052,360,26023496760,70998152760,206677383492,406656728300,-206677383492,187753084896,25459054637,16910325936,12728160000,555340134064]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r155,lpd638090867r109,lpd638090867r20,lpd638090867r68,lpd638090867r77,lpd638090867r220,lpd638090867r182,lpd638090867r159,lpd638090867r221,lpd638090867r208,lpd638090867r222,lpd638090867r169,lpd638090867r223,lpd638090867r78,lpd638090867r224,lpd638090867r225],[12,73550572440,5636775312,56843810828,240154389630,33897662364,120,2757986190,64948119344,177323256800,166345334836,466428435004,59432146964,467844814624,-90639155643,14044340076,4242720000,5916512730]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r155,lpd638090867r68,lpd638090867r77,lpd638090867r84,lpd638090867r208,lpd638090867r169,lpd638090867r223,lpd638090867r78,lpd638090867r224,lpd638090867r88,lpd638090867r226,lpd638090867r227,lpd638090867r228,lpd638090867r87,lpd638090867r229,lpd638090867r230],[4,24516857480,1878925104,11299220788,40,42334914222,70467374192,207724509704,-32405207093,4681446692,1414240000,34446230582,70467374192,152761809368,307899012004,89532613808,2891499640,95010087088]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r155,lpd638090867r20,lpd638090867r181,lpd638090867r68,lpd638090867r77,lpd638090867r84,lpd638090867r169,lpd638090867r223,lpd638090867r78,lpd638090867r224,lpd638090867r88,lpd638090867r231,lpd638090867r227,lpd638090867r228,lpd638090867r87,lpd638090867r232],[4,24516857480,1878925104,80213255944,14457498200,11299220788,40,42334914222,66789761320,2828480003,4681446692,1414240000,34446230582,1445749820,11827060984,38666896628,159999988000,103754654096]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r155,lpd638090867r20,lpd638090867r68,lpd638090867r77,lpd638090867r84,lpd638090867r159,lpd638090867r208,lpd638090867r169,lpd638090867r223,lpd638090867r78,lpd638090867r224,lpd638090867r88,lpd638090867r233,lpd638090867r226,lpd638090867r231,lpd638090867r234],[4,24516857480,1878925104,170899672715,11299220788,40,42334914222,136895464257,59106076148,185001913616,-23110183521,4681446692,1414240000,34446230582,21544054205,23104523743,1445749820,100403409992]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r155,lpd638090867r82,lpd638090867r20,lpd638090867r181,lpd638090867r77,lpd638090867r84,lpd638090867r208,lpd638090867r169,lpd638090867r223,lpd638090867r78,lpd638090867r224,lpd638090867r88,lpd638090867r235,lpd638090867r87,lpd638090867r4,lpd638090867r232],[8,49033714960,3757850208,92005863632,298684939064,26839835644,80,84669828444,-55754832044,22069858552,34053166217,9362893384,2828480000,68892461164,2891499640,377829968800,22598441576,321094133036]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r155,lpd638090867r109,lpd638090867r31,lpd638090867r68,lpd638090867r77,lpd638090867r84,lpd638090867r159,lpd638090867r221,lpd638090867r208,lpd638090867r169,lpd638090867r223,lpd638090867r78,lpd638090867r224,lpd638090867r88,lpd638090867r236,lpd638090867r237],[12,73550572440,5636775312,157431792548,228760684920,33897662364,120,127004742666,708760648920,316466805584,825508415220,585518892064,-112703045163,14044340076,4242720000,103338691746,167264496132,8674498920]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r154,lpd638090867r155,lpd638090867r110,lpd638090867r181,lpd638090867r68,lpd638090867r77,lpd638090867r71,lpd638090867r220,lpd638090867r182,lpd638090867r159,lpd638090867r221,lpd638090867r208,lpd638090867r222,lpd638090867r169,lpd638090867r238,lpd638090867r239],[84,514854007080,98310380532,39457427184,254090783324,37921708680,237283636548,840,165662356440,60721492440,592688799108,931610578096,622520804992,1297673399628,395402396868,1507848567008,303149376621,29699040000]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r154,lpd638090867r155,lpd638090867r110,lpd638090867r181,lpd638090867r68,lpd638090867r77,lpd638090867r71,lpd638090867r220,lpd638090867r182,lpd638090867r159,lpd638090867r221,lpd638090867r208,lpd638090867r222,lpd638090867r169,lpd638090867r166,lpd638090867r240],[84,514854007080,98310380532,39457427184,254090783324,37921708680,237283636548,840,165662356440,60721492440,592688799108,931610578096,622520804992,1297673399628,395402396868,1507848567008,29699040000,303149376621]⟩,⟨[lpd638090867r153,lpd638090867r154,lpd638090867r155,lpd638090867r109,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r182,lpd638090867r221,lpd638090867r206,lpd638090867r208,lpd638090867r222,lpd638090867r241,lpd638090867r202,lpd638090867r242],[24,28088680152,11273550624,203707760174,289177153554,125706417531,14162705445,240,17348997840,47332101840,169339656888,43075875863,89669518407,-129781547706,93832843926,-178229175824,-147101144880,8485440000]⟩,⟨[lpd638090867r153,lpd638090867r154,lpd638090867r155,lpd638090867r109,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r182,lpd638090867r221,lpd638090867r206,lpd638090867r208,lpd638090867r222,lpd638090867r203,lpd638090867r204,lpd638090867r242],[24,28088680152,11273550624,203707760174,289177153554,125706417531,14162705445,240,17348997840,47332101840,169339656888,43075875863,89669518407,-129781547706,93832843926,-129195460864,49033714960,8485440000]⟩,⟨[lpd638090867r153,lpd638090867r154,lpd638090867r155,lpd638090867r109,lpd638090867r20,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r182,lpd638090867r221,lpd638090867r206,lpd638090867r208,lpd638090867r222,lpd638090867r243,lpd638090867r205,lpd638090867r242],[24,28088680152,11273550624,203707760174,289177153554,125706417531,14162705445,240,17348997840,47332101840,169339656888,43075875863,89669518407,-129781547706,93832843926,31128030944,147101144880,8485440000]⟩]
private theorem lpd638090867k15:FQ.allOk 17 lpd638090867c15=true:=by decide +kernel
@[reducible] private noncomputable def lpd638090867c16:List FQ.C:=[⟨[lpd638090867r153,lpd638090867r66,lpd638090867r109,lpd638090867r20,lpd638090867r31,lpd638090867r181,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r182,lpd638090867r158,lpd638090867r167,lpd638090867r78,lpd638090867r185,lpd638090867r244,lpd638090867r187,lpd638090867r245],[20,122584287400,59135304920,231612392752,47193044884,158817765888,120023047096,176519151036,200,14457498200,39443418200,141116380740,265919486656,179984595652,23407233460,9394625520,74983536657,7071200000,74983536657]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r109,lpd638090867r20,lpd638090867r31,lpd638090867r181,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r182,lpd638090867r158,lpd638090867r167,lpd638090867r246,lpd638090867r190,lpd638090867r79,lpd638090867r191,lpd638090867r245],[20,122584287400,59135304920,231612392752,47193044884,158817765888,120023047096,176519151036,200,14457498200,39443418200,141116380740,265919486656,179984595652,74983536657,23407233460,9394625520,7071200000,74983536657]⟩,⟨[lpd638090867r153,lpd638090867r66,lpd638090867r109,lpd638090867r20,lpd638090867r31,lpd638090867r181,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r182,lpd638090867r158,lpd638090867r167,lpd638090867r247,lpd638090867r190,lpd638090867r193,lpd638090867r194,lpd638090867r245],[20,122584287400,59135304920,231612392752,47193044884,158817765888,120023047096,176519151036,200,14457498200,39443418200,141116380740,265919486656,179984595652,74983536657,23407233460,9394625520,7071200000,74983536657]⟩,⟨[lpd638090867r153,lpd638090867r109,lpd638090867r20,lpd638090867r181,lpd638090867r25,lpd638090867r93,lpd638090867r77,lpd638090867r70,lpd638090867r71,lpd638090867r182,lpd638090867r147,lpd638090867r157,lpd638090867r248,lpd638090867r168,lpd638090867r249,lpd638090867r250,lpd638090867r197,lpd638090867r251,lpd638090867r245],[24,70962365904,264888814317,188357606106,36036899124,103832223852,240,17348997840,47332101840,138800116998,45809309835,147101144880,97069673108,8796111581,28088680152,11273550624,400678023168,8485440000,81789430776]⟩]
private theorem lpd638090867k16:FQ.allOk 18 lpd638090867c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF6463x82tr0:Rules53 .f 64 ⟨38058492293,35233687096,-39999997000,8652685321,23995937114,-32648622036,-2828480003,0,6129214370,35605387282,722874910,1972170910,-16697440330,10,1170361673,469731276,353560000⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd638090867k8 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut erz az t0 y0 d0x0 d1x0
    ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d1x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d1x0 d2x1
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d3x0
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw t0 y0 d3x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut av erz t0 y0 d0x0 d2x3 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz t0 y0 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.q.ha h.bi h.cz ut erz t0 y0 d0x0 d2x2 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue ezr erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut erz t0 y0 d0x0 d2x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz t0 y0 d0x0 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 12 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit re ut ez erz hz.hw t0 y0 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz t0 y0 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue erz t0 y0 d0x0 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 0 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit re ut ez erz hz.hw t0 y0 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez erz t0 y0 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d5x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut erz t0 y0 d0x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez erz t0 y0 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d4x0 d4x1 d4x5 ve vr
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr t0 y0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr t0 y0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.q.ha h.bi h.cz h.pay.pole.1 un ezr t0 y0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue ezr t0 y0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr t0 y0 d3x0 d4x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit ut ez ezr erz hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez ezr erz t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz t0 y0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd638090867k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lpd638090867k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez ezr erz t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d3x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpd638090867k0 1 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor av ur erz t0 y0 d1x1
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lpd638090867k4 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd638090867k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 lpd638090867k0 0 d1x0 d4x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (16) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd638090867k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ay y0 d0x0 d1x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd638090867k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd638090867k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez tf y0 d1x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd638090867k0 1 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpd638090867k4 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lpd638090867k1 0 d1x0 d3x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd638090867k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos kwz y0 d0x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd638090867k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y0 d0x0 d3x0 d4x0 d5x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lpd638090867k4 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases step53 T (10) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz uk tf y0 d0x0 d2x1 d3x0 d3x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd638090867k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk tf y0 d0x0 d3x0 d6x0 d7x0
         ·rcases splitGap53 h.modT (by decide) (3) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (-2) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k12 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz um kwz y0 d0x0 d2x1 d3x2 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k13 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz um kwz y0 d0x0 d2x1 d3x2 d4x0 d6x0 d7x0 d8x0
          ·exact False.elim (FQ.f2 lpd638090867k1 1 d3x0 d5x0 d7x0)
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lpd638090867k1 2 um d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd638090867k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk kwz y0 d0x0 d4x0 d6x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd638090867k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd638090867k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d0x0 d0x5 ve d1x1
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 1 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k13 1 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg ie z0x0 z0x1 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 2 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg ie z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k13 1 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg ie z0x0 z0x1 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpd638090867k0 1 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k13 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k13 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k13 3 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd638090867k16 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 5 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd638090867k16 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 6 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd638090867k16 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 7 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k13 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd638090867k16 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm hs rv lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 8 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd638090867k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 9 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 10 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 11 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur cm hk rv xmu y d0x0 d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lpd638090867k6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpd638090867k6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 12 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (35) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k13 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd638090867k13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k14 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lpd638090867k6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax1 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpd638090867k0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lpd638090867k5 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (158) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lpd638090867k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d4x0)
        ·rcases step53 k (53) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 4 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 5 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0 d5x0
       ·exact False.elim (FQ.f7 lpd638090867k5 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 6 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·exact False.elim (FQ.f8 lpd638090867k6 3 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d4x0
       ·exact False.elim (FQ.f3 lpd638090867k2 1 h.q.he.2 d0x1 d1x0 d3x0)
      ·exact False.elim (FQ.f4 lpd638090867k3 0 h.q.he.2 h.bi d0x1 d1x0 d2x0)
     ·exact False.elim (FQ.f6 lpd638090867k4 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd638090867k15 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF6463x82tr0

section ProofsLocalPay72PriceProofF6463x83tr0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp306375f687r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp306375f687r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp306375f687r2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def lp306375f687r3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def lp306375f687r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp306375f687r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp306375f687r6:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lp306375f687r7:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def lp306375f687r8:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp306375f687r9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp306375f687r10:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def lp306375f687r11:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def lp306375f687r12:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp306375f687r13:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp306375f687r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp306375f687r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp306375f687r16:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp306375f687r17:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp306375f687r18:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp306375f687r19:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp306375f687r20:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp306375f687r21:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp306375f687r22:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp306375f687r23:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def lp306375f687r24:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp306375f687r25:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lp306375f687r26:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp306375f687r27:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def lp306375f687r28:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp306375f687r29:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def lp306375f687r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 0))) (.mul (6) (.k 64))
private noncomputable def lp306375f687r31:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp306375f687r32:FQ.R:=.le (.v 4) (.k 53)
private noncomputable def lp306375f687r33:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 3)
private noncomputable def lp306375f687r34:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp306375f687r35:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp306375f687r36:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def lp306375f687r37:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lp306375f687r38:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp306375f687r39:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp306375f687r40:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp306375f687r41:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def lp306375f687r42:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp306375f687r43:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 20))
private noncomputable def lp306375f687r44:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp306375f687r45:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp306375f687r46:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp306375f687r47:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp306375f687r48:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp306375f687r49:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp306375f687r50:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp306375f687r51:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lp306375f687r52:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp306375f687r53:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp306375f687r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def lp306375f687r55:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def lp306375f687r56:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lp306375f687r57:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lp306375f687r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 64))
private noncomputable def lp306375f687r59:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lp306375f687r60:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp306375f687r61:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def lp306375f687r62:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (36687183897) (.sub (.v 0) (.v 1))) (.mul (35239162672) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (8714555157) (.v 3))) (.mul (23934309465) (.sub (.v 4) (.v 5)))) (.mul (-32648864222) (.v 6))) (.mul (-2674897496) (.sub (.v 7) (.v 5)))) (.mul (5736138809) (.v 8))) (.mul (722764345) (.v 9))) (.mul (1930189833) (.v 10))) (.mul (10) (.v 11))) (.mul (1168071236) (.v 12))) (.mul (564761115) (.v 13))) (.mul (334362187) (.v 14))) (.k 0)
private noncomputable def lp306375f687r63:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp306375f687r64:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp306375f687r65:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp306375f687r66:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp306375f687r67:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp306375f687r68:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp306375f687r69:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp306375f687r70:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp306375f687r71:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp306375f687r72:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp306375f687r73:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp306375f687r74:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp306375f687r75:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp306375f687r76:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp306375f687r77:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def lp306375f687r78:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def lp306375f687r79:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp306375f687r80:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp306375f687r81:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp306375f687r82:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp306375f687r83:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp306375f687r84:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp306375f687r85:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 2)))
private noncomputable def lp306375f687r86:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp306375f687r87:FQ.R:=.le (.mul (64) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp306375f687r88:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def lp306375f687r89:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp306375f687r90:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp306375f687r91:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lp306375f687r92:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp306375f687r93:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp306375f687r94:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp306375f687r95:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp306375f687r96:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp306375f687r97:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp306375f687r98:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def lp306375f687r99:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp306375f687r100:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp306375f687r101:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp306375f687r102:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp306375f687r103:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp306375f687r104:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp306375f687r105:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp306375f687r106:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp306375f687r107:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp306375f687r108:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp306375f687r109:FQ.R:=.le (.k 64) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp306375f687r110:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp306375f687r111:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lp306375f687r112:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp306375f687r113:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp306375f687r114:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp306375f687r115:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp306375f687r116:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp306375f687r117:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp306375f687r118:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp306375f687r119:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp306375f687r120:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp306375f687r121:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp306375f687r122:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp306375f687r123:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp306375f687r124:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp306375f687r125:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp306375f687r126:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp306375f687r127:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp306375f687r128:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp306375f687r129:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp306375f687r130:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp306375f687r131:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp306375f687r132:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp306375f687r133:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp306375f687r134:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp306375f687r135:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp306375f687r136:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp306375f687r137:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp306375f687r138:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp306375f687r139:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp306375f687r140:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp306375f687r141:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp306375f687r142:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp306375f687r143:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp306375f687r144:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp306375f687r145:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp306375f687r146:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp306375f687r147:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp306375f687r148:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp306375f687r149:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def lp306375f687r150:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (36687183897) (.sub (.v 0) (.v 1))) (.mul (35239162672) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (8714555157) (.v 3))) (.mul (23934309465) (.sub (.v 4) (.v 5)))) (.mul (-32648864222) (.v 6))) (.mul (-2674897496) (.sub (.v 7) (.v 5)))) (.mul (5736138809) (.v 8))) (.mul (120) (.v 6))) (.mul (722764345) (.v 9))) (.mul (1930189833) (.v 10))) (.mul (-16397433701) (.v 11))) (.mul (10) (.v 12))) (.mul (1168071236) (.v 13))) (.mul (564761115) (.v 14))) (.mul (334362187) (.v 15))) (.k 0)
private noncomputable def lp306375f687r151:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def lp306375f687r152:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def lp306375f687r153:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp306375f687r154:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lp306375f687r155:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lp306375f687r156:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 15)
private noncomputable def lp306375f687r157:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp306375f687r158:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp306375f687r159:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp306375f687r160:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def lp306375f687r161:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp306375f687r162:FQ.R:=.le (.mul (-15) (.k 64)) (.v 15)
private noncomputable def lp306375f687r163:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp306375f687r164:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lp306375f687r165:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def lp306375f687r166:FQ.R:=.le (.mul (3) (.k 64)) (.v 14)
private noncomputable def lp306375f687r167:FQ.R:=.le (.mul (30) (.k 64)) (.v 15)
private noncomputable def lp306375f687r168:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp306375f687r169:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp306375f687r170:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp306375f687r171:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp306375f687r172:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def lp306375f687r173:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp306375f687r174:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp306375f687r175:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp306375f687r176:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp306375f687r177:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def lp306375f687r178:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def lp306375f687r179:FQ.R:=.le (.mul (-10) (.k 64)) (.v 15)
private noncomputable def lp306375f687r180:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp306375f687r181:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def lp306375f687r182:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def lp306375f687r183:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def lp306375f687r184:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def lp306375f687r185:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def lp306375f687r186:FQ.R:=.le (.mul (6) (.k 64)) (.v 15)
private noncomputable def lp306375f687r187:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def lp306375f687r188:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lp306375f687r189:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def lp306375f687r190:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp306375f687r191:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def lp306375f687r192:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp306375f687r193:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp306375f687r194:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp306375f687r195:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp306375f687r196:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lp306375f687r197:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp306375f687r198:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lp306375f687r199:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp306375f687r200:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp306375f687r201:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp306375f687r202:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def lp306375f687r203:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def lp306375f687r204:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def lp306375f687r205:FQ.R:=.le (.mul (-13) (.k 64)) (.v 15)
private noncomputable def lp306375f687r206:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 28))
private noncomputable def lp306375f687r207:FQ.R:=.le (.mul (2) (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp306375f687r208:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def lp306375f687r209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def lp306375f687r210:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def lp306375f687r211:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp306375f687r212:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp306375f687r213:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp306375f687r214:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def lp306375f687r215:FQ.R:=.le (.mul (-12) (.k 64)) (.v 15)
private noncomputable def lp306375f687r216:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp306375f687r217:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp306375f687r218:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lp306375f687r219:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp306375f687r220:FQ.R:=.le (.v 9) (.k 158)
private noncomputable def lp306375f687r221:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp306375f687r222:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lp306375f687r223:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def lp306375f687r224:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def lp306375f687r225:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp306375f687r226:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp306375f687r227:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp306375f687r228:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp306375f687r229:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp306375f687r230:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp306375f687r231:FQ.R:=.le (.mul (-9) (.k 64)) (.v 15)
private noncomputable def lp306375f687r232:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp306375f687r233:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lp306375f687r234:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def lp306375f687r235:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def lp306375f687r236:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def lp306375f687r237:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp306375f687r238:FQ.R:=.le (.v 17) (.mul (2) (.k 64))
private noncomputable def lp306375f687r239:FQ.R:=.le (.v 17) (.mul (3) (.k 64))
private noncomputable def lp306375f687r240:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def lp306375f687r241:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lp306375f687r242:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp306375f687c0:List FQ.C:=[⟨[lp306375f687r0,lp306375f687r1],[1,1]⟩,⟨[lp306375f687r1,lp306375f687r0],[1,1]⟩,⟨[lp306375f687r2,lp306375f687r3],[1,1]⟩]
private theorem lp306375f687k0:FQ.allOk 1 lp306375f687c0=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c1:List FQ.C:=[⟨[lp306375f687r1,lp306375f687r4,lp306375f687r5],[1,2,1]⟩,⟨[lp306375f687r6,lp306375f687r7,lp306375f687r8],[2,1,1]⟩,⟨[lp306375f687r9,lp306375f687r10,lp306375f687r11],[2,1,1]⟩,⟨[lp306375f687r9,lp306375f687r12,lp306375f687r13],[1,1,1]⟩]
private theorem lp306375f687k1:FQ.allOk 2 lp306375f687c1=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c2:List FQ.C:=[⟨[lp306375f687r14,lp306375f687r15],[1,1]⟩,⟨[lp306375f687r9,lp306375f687r16,lp306375f687r4,lp306375f687r17],[3,1,1,2]⟩]
private theorem lp306375f687k2:FQ.allOk 3 lp306375f687c2=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c3:List FQ.C:=[⟨[lp306375f687r9,lp306375f687r18,lp306375f687r19,lp306375f687r20,lp306375f687r21],[3,2,1,1,2]⟩]
private theorem lp306375f687k3:FQ.allOk 4 lp306375f687c3=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c4:List FQ.C:=[⟨[lp306375f687r22,lp306375f687r23,lp306375f687r24,lp306375f687r25,lp306375f687r26,lp306375f687r27],[2,2,-1,1,1,4]⟩,⟨[lp306375f687r28,lp306375f687r29,lp306375f687r30,lp306375f687r31,lp306375f687r32,lp306375f687r33],[4,8,-1,4,4,8]⟩]
private theorem lp306375f687k4:FQ.allOk 5 lp306375f687c4=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c5:List FQ.C:=[⟨[lp306375f687r22,lp306375f687r34,lp306375f687r35,lp306375f687r36,lp306375f687r37],[4,4,4,1,4]⟩,⟨[lp306375f687r9,lp306375f687r38,lp306375f687r39,lp306375f687r40,lp306375f687r41,lp306375f687r42,lp306375f687r43],[5,3,3,3,4,1,6]⟩,⟨[lp306375f687r9,lp306375f687r38,lp306375f687r44,lp306375f687r45,lp306375f687r46,lp306375f687r47],[2,1,1,1,-3,1]⟩]
private theorem lp306375f687k5:FQ.allOk 6 lp306375f687c5=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c6:List FQ.C:=[⟨[lp306375f687r22,lp306375f687r48,lp306375f687r49,lp306375f687r40,lp306375f687r50,lp306375f687r51,lp306375f687r52,lp306375f687r53,lp306375f687r54],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp306375f687r22,lp306375f687r48,lp306375f687r49,lp306375f687r40,lp306375f687r50,lp306375f687r51,lp306375f687r52,lp306375f687r53,lp306375f687r55],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp306375f687r56,lp306375f687r57,lp306375f687r29,lp306375f687r58,lp306375f687r59,lp306375f687r60,lp306375f687r20,lp306375f687r61],[12,36,24,-9,4,4,28,36]⟩]
private theorem lp306375f687k6:FQ.allOk 8 lp306375f687c6=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c7:List FQ.C:=[⟨[lp306375f687r62,lp306375f687r63,lp306375f687r22,lp306375f687r64,lp306375f687r65,lp306375f687r66,lp306375f687r67,lp306375f687r68,lp306375f687r69,lp306375f687r70,lp306375f687r71,lp306375f687r72,lp306375f687r73,lp306375f687r74,lp306375f687r75,lp306375f687r76],[1,5736138809,11200844297,80,1448021225,10,722764345,1930189833,8610546407,12648865722,8610546327,11389452173,-8714554837,1168071236,564761115,334362187]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r80,lp306375f687r65,lp306375f687r66,lp306375f687r67,lp306375f687r81,lp306375f687r82,lp306375f687r83,lp306375f687r31,lp306375f687r84,lp306375f687r85],[4,22944555236,4672284944,2259044460,130595456888,10361192200,45557810612,5792084900,40,2891057380,42518823938,85037647876,1337448748,159999988000,34798064606,9222373237]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r80,lp306375f687r65,lp306375f687r66,lp306375f687r67,lp306375f687r81,lp306375f687r83,lp306375f687r31,lp306375f687r84,lp306375f687r86,lp306375f687r87,lp306375f687r88],[2,11472277618,2336142472,1129522230,47699420038,22778905306,2896042450,20,1445528690,21259411969,668724374,79999994000,17399032303,65297728444,6018519366,22778904506]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r80,lp306375f687r65,lp306375f687r66,lp306375f687r67,lp306375f687r81,lp306375f687r83,lp306375f687r31,lp306375f687r84,lp306375f687r86,lp306375f687r87,lp306375f687r60],[4,22944555236,4672284944,2259044460,140956649088,1600,5792084900,40,2891057380,42518823938,1337448748,159999988000,34798064606,130595456888,23426490985,45557809012]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r49,lp306375f687r38,lp306375f687r89,lp306375f687r66,lp306375f687r67,lp306375f687r81,lp306375f687r90,lp306375f687r91,lp306375f687r83,lp306375f687r84,lp306375f687r92],[4,22944555236,4672284944,2259044460,81451004744,150335381120,59505644344,65297729244,40,2891057380,42518823938,49144452144,9222373237,1337448748,34798064606,150335377120]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r66,lp306375f687r67,lp306375f687r82,lp306375f687r83,lp306375f687r31,lp306375f687r93,lp306375f687r94,lp306375f687r85],[12,68833665708,14016854832,6777133380,391786370664,2902020688,28181555912,45557810612,120,8673172140,300670754240,4012346244,297768721552,208788387636,23162277996,27667119711]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r66,lp306375f687r67,lp306375f687r83,lp306375f687r31,lp306375f687r93,lp306375f687r86,lp306375f687r94,lp306375f687r87],[12,68833665708,14016854832,6777133380,91115616424,303572774928,28181555912,45557810612,120,8673172140,4012346244,297768721552,208788387636,300670754240,23162277996,47500568849]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r65,lp306375f687r66,lp306375f687r67,lp306375f687r95,lp306375f687r91,lp306375f687r83,lp306375f687r31,lp306375f687r96,lp306375f687r97,lp306375f687r98],[4,22944555236,4672284944,2259044460,130595456888,10361192200,5792084900,40,2891057380,130595458488,9222373237,1337448748,159999988000,45557810612,85037647876,7720759332]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r65,lp306375f687r66,lp306375f687r67,lp306375f687r99,lp306375f687r95,lp306375f687r82,lp306375f687r83,lp306375f687r31,lp306375f687r86,lp306375f687r100],[1,5736138809,1168071236,564761115,23426490985,11812671287,1448021225,10,722764345,6009579650,11389452653,12037038732,334362187,39999997000,9222373237,1930189833]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r65,lp306375f687r66,lp306375f687r67,lp306375f687r68,lp306375f687r91,lp306375f687r83,lp306375f687r101,lp306375f687r102,lp306375f687r93,lp306375f687r103,lp306375f687r97],[4,22944555236,4672284944,2259044460,140956650688,5792084900,40,2891057380,7720759332,9222373237,1337448748,159999988000,65297729244,85037647876,130595456888,150335377120]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r65,lp306375f687r66,lp306375f687r67,lp306375f687r68,lp306375f687r104,lp306375f687r91,lp306375f687r83,lp306375f687r101,lp306375f687r93,lp306375f687r103,lp306375f687r105],[4,22944555236,4672284944,2259044460,95398840076,5792084900,40,2891057380,7720759332,45557810612,9222373237,1337448748,-16153281100,85037647876,130595456888,85037647876]⟩]
private theorem lp306375f687k7:FQ.allOk 15 lp306375f687c7=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c8:List FQ.C:=[⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r65,lp306375f687r66,lp306375f687r67,lp306375f687r81,lp306375f687r72,lp306375f687r108,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r111],[4,22944555236,4672284944,2259044460,382669417042,2514402701242,1732910589258,5792084900,40,2891057380,42518823938,470746049992,42518823938,81715164301,1337448748,34798064606,42518823938]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r68,lp306375f687r69,lp306375f687r90,lp306375f687r71,lp306375f687r109,lp306375f687r110,lp306375f687r113,lp306375f687r114],[6,34416832854,7008427416,3388566690,32856170996,15234060666,8688127350,60,133385506968,11581138998,40824750414,71618759772,84190611114,48238670867,2006173122,1445528690,155068437318]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r49,lp306375f687r65,lp306375f687r66,lp306375f687r68,lp306375f687r69,lp306375f687r71,lp306375f687r72,lp306375f687r115,lp306375f687r109,lp306375f687r110,lp306375f687r116,lp306375f687r117],[4,22944555236,4672284944,2259044460,5776061296,57825065076,5792084900,40,7720759332,27216500276,56127074076,67240739362,65048792650,11132803325,1337448748,1445528690,14455286900]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r119],[4,22944555236,4672284944,2259044460,73970509624,84347727828,8679225604,27216500276,5792084900,40,14455286900,42518823938,132289532012,11132803325,1337448748,34798064606,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r120,lp306375f687r121],[20,114722776180,23361424720,11295222300,72296021880,173433183480,28960424500,200,115672562520,61995804770,150598314920,285549666020,55664016625,6687243740,23392008110,2169806401,5057837049]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r122,lp306375f687r123],[4,22944555236,4672284944,2259044460,30604648924,26526580228,8679225604,34444143726,5792084900,40,42518823938,88923671312,11132803325,1337448748,34798064606,21682930350,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r68,lp306375f687r69,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r124],[12,68833665708,14016854832,6777133380,144552873800,329610463740,26037676812,17376254700,120,28910573800,23162277996,81649500828,168381222228,223405153236,33398409975,4012346244,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r68,lp306375f687r69,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r125],[24,137667331416,28033709664,13554266760,346926895200,774863222680,52075353624,34752509400,240,28910573800,46324555992,163299001656,336762444456,504631454072,66796819950,8024692488,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r22,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r72,lp306375f687r115,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r126,lp306375f687r117],[4,22944555236,4672284944,2259044460,36136258512,5776061296,56127074076,5792084900,40,42518823938,94455280900,37834251112,11132803325,1337448748,34798064606,1445528690,14455286900]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r72,lp306375f687r115,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r119],[4,22944555236,4672284944,2259044460,31796645710,8679225604,27216500276,5792084900,40,14455286900,42518823938,90115668098,42173863914,11132803325,1337448748,34798064606,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r127,lp306375f687r120,lp306375f687r121],[20,114722776180,23361424720,11295222300,209581194420,28960424500,200,115672562520,98143815710,114450303980,285549666020,55664016625,6687243740,59540019050,36148010940,2169806401,5057837049]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r65,lp306375f687r66,lp306375f687r68,lp306375f687r69,lp306375f687r71,lp306375f687r72,lp306375f687r115,lp306375f687r109,lp306375f687r110,lp306375f687r122,lp306375f687r128,lp306375f687r123],[20,114722776180,23361424720,11295222300,10763570015,28960424500,200,38603796660,136233837980,280711038680,119288931320,281933297220,55664016625,6687243740,43320459720,2169806401,5057837049]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r127,lp306375f687r124],[12,68833665708,14016854832,6777133380,26037676812,164805231870,17376254700,120,28910573800,123980481456,3575990358,223405153236,33398409975,4012346244,100818203460,20252358070,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r125],[24,137667331416,28033709664,13554266760,10164450744,101338333768,52075353624,336762444456,34752509400,240,28910573800,255112943628,504631454072,66796819950,8024692488,208788387636,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r127,lp306375f687r129,lp306375f687r117],[4,22944555236,4672284944,2259044460,5776061296,79506038288,5792084900,40,36987214350,5531609588,74468384412,11132803325,1337448748,29266455018,7229602188,1445528690,14455286900]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r127,lp306375f687r121],[4,22944555236,4672284944,2259044460,8679225604,54935077290,5792084900,40,14455286900,41326827152,1191996786,74468384412,11132803325,1337448748,33606067820,11569214990,1445528690]⟩]
private theorem lp306375f687k8:FQ.allOk 16 lp306375f687c8=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c9:List FQ.C:=[⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r122,lp306375f687r128,lp306375f687r123],[20,114722776180,23361424720,11295222300,11985828555,2444517080,280711038680,28960424500,200,212594119690,401222228540,55664016625,6687243740,173990323030,43320459720,2169806401,5057837049]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r130,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r128,lp306375f687r127,lp306375f687r131],[220,1261950537980,256975671920,124247445300,96418987760,3494817182520,318564669500,2200,2089612885130,165948287640,4317025526180,612304182875,73559681140,1664971121870,36986234181,554901243305,42517843769]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r127,lp306375f687r132,lp306375f687r117],[12,68833665708,14016854832,6777133380,2872896988,209607541064,17376254700,120,110961643050,16594828764,223405153236,33398409975,4012346244,87799365054,7233519664,722764345,28910573800]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r133],[24,137667331416,28033709664,13554266760,10164450744,101338333768,52075353624,336762444456,34752509400,240,28910573800,255112943628,504631454072,66796819950,8024692488,208788387636,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r22,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r134,lp306375f687r126],[4,22944555236,4672284944,2259044460,73970509624,5776061296,75668502224,27216500276,5792084900,40,42518823938,132289532012,11132803325,1337448748,34798064606,14455286900,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r134,lp306375f687r129],[4,22944555236,4672284944,2259044460,5776061296,14459204376,43365862300,5792084900,40,29757612162,12761211776,74468384412,11132803325,1337448748,22036852830,14455286900,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r49,lp306375f687r118,lp306375f687r135,lp306375f687r65,lp306375f687r66,lp306375f687r136,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r128,lp306375f687r131],[20,114722776180,23361424720,11295222300,2444517080,265621579910,21660229860,28960424500,200,36749688630,212594119690,401222228540,55664016625,6687243740,173990323030,3252817894,3974825556]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r136,lp306375f687r81,lp306375f687r70,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r134,lp306375f687r132],[12,68833665708,14016854832,6777133380,144552873800,17376254700,120,4360622676,109525194556,2872896988,16594828764,223405153236,33398409975,4012346244,86362916560,28910573800,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r136,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r122,lp306375f687r134,lp306375f687r133],[24,137667331416,28033709664,13554266760,2933420496,312179725464,34752509400,240,13000329080,255112943628,481466674248,66796819950,8024692488,208788387636,11582389912,52075353624,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r136,lp306375f687r81,lp306375f687r90,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r122,lp306375f687r137],[4,22944555236,4672284944,2259044460,26526580228,8679227204,5792084900,40,25764916522,42518823938,8679225604,88923671312,11132803325,1337448748,34798064606,21682930350,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r22,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r126,lp306375f687r117],[4,22944555236,4672284944,2259044460,73970509624,5776061296,75668502224,56127074076,5792084900,40,42518823938,132289532012,11132803325,1337448748,34798064606,1445528690,14455286900]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r136,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r31,lp306375f687r121],[4,22944555236,4672284944,2259044460,8679225604,43365862300,5792084900,40,14455286900,12761211776,42518823938,74468384412,11132803325,1337448748,34798064606,2383993572,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r138,lp306375f687r123],[44,252390107596,51395134384,24849489060,98138904314,161694800408,52105620944,617397814836,63712933900,440,467707063318,934794523732,122460836575,14711936228,382778710666,4336586070,11564229520]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r107,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r136,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r31,lp306375f687r124],[12,68833665708,14016854832,6777133380,144552873800,26037676812,17376254700,120,28910573800,168381222228,127556471814,223405153236,33398409975,4012346244,104394193818,7151980716,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r136,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r97,lp306375f687r129,lp306375f687r117],[4,22944555236,4672284944,2259044460,488903416,72276436100,5792084900,40,6985150480,42518823938,80244445708,11132803325,1337448748,34798064606,5776061296,1445528690,14455286900]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r136,lp306375f687r81,lp306375f687r90,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r31,lp306375f687r121],[4,22944555236,4672284944,2259044460,52045087904,5792084900,40,14455286900,4081986172,42518823938,8679225604,74468384412,11132803325,1337448748,34798064606,2383993572,1445528690]⟩]
private theorem lp306375f687k9:FQ.allOk 16 lp306375f687c9=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c10:List FQ.C:=[⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r90,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r31,lp306375f687r124],[12,68833665708,14016854832,6777133380,2209328384,168381222228,17376254700,120,28910573800,127556471814,23828348428,223405153236,33398409975,4012346244,104394193818,7151980716,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r138,lp306375f687r131],[44,252390107596,51395134384,24849489060,98138904314,161694800408,52105620944,617397814836,63712933900,440,467707063318,934794523732,122460836575,14711936228,382778710666,4336586070,11564229520]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r136,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r97,lp306375f687r31,lp306375f687r132,lp306375f687r117],[12,68833665708,14016854832,6777133380,202374021400,17376254700,120,20955451440,127556471814,226278050224,33398409975,4012346244,104394193818,2872896988,27443863552,722764345,28910573800]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r136,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r119],[4,22944555236,4672284944,2259044460,101187009900,84347727828,8679225604,5792084900,40,14455286900,27216500276,42518823938,132289532012,11132803325,1337448748,34798064606,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r90,lp306375f687r72,lp306375f687r115,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r31,lp306375f687r133],[24,137667331416,28033709664,13554266760,336762444456,34752509400,240,28910573800,255112943628,52075353624,442391649704,62239804368,66796819950,8024692488,208788387636,23141274968,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r65,lp306375f687r66,lp306375f687r68,lp306375f687r109,lp306375f687r110,lp306375f687r138,lp306375f687r97,lp306375f687r101,lp306375f687r139,lp306375f687r93,lp306375f687r103,lp306375f687r140],[4,22944555236,4672284944,2259044460,80244445708,5792084900,40,7720759332,11132803325,1337448748,1445528690,41173910788,159999988000,115642295200,85037647876,123367813438,246237753688]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r22,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r68,lp306375f687r69,lp306375f687r71,lp306375f687r109,lp306375f687r110,lp306375f687r141,lp306375f687r126],[4,22944555236,4672284944,2259044460,36136258512,123610306408,65050751388,5792084900,40,14455286900,7720759332,103872913924,94455280900,11132803325,1337448748,132289532012,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r68,lp306375f687r69,lp306375f687r70,lp306375f687r71,lp306375f687r109,lp306375f687r110,lp306375f687r141,lp306375f687r129],[4,22944555236,4672284944,2259044460,58559556620,43365862300,5792084900,40,14455286900,7720759332,82191942312,7229602188,79999994000,11132803325,1337448748,74468384412,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r22,lp306375f687r118,lp306375f687r135,lp306375f687r65,lp306375f687r66,lp306375f687r68,lp306375f687r69,lp306375f687r71,lp306375f687r109,lp306375f687r110,lp306375f687r141,lp306375f687r131],[4,22944555236,4672284944,2259044460,21680971612,80244445708,21684890688,43365860700,5792084900,40,7720759332,74962340124,79999994000,11132803325,1337448748,132289532012,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r22,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r68,lp306375f687r69,lp306375f687r70,lp306375f687r71,lp306375f687r109,lp306375f687r110,lp306375f687r141,lp306375f687r132],[12,68833665708,14016854832,6777133380,144552873800,45581082960,17376254700,120,28910573800,23162277996,376673413836,151786393464,239999982000,33398409975,4012346244,223405153236,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r68,lp306375f687r69,lp306375f687r70,lp306375f687r71,lp306375f687r109,lp306375f687r110,lp306375f687r141,lp306375f687r133],[24,137667331416,28033709664,13554266760,438089061120,346926895200,34752509400,240,28910573800,46324555992,464241080072,14467039328,479999964000,66796819950,8024692488,504631454072,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r90,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r119],[4,22944555236,4672284944,2259044460,82649735228,84347727828,27216500276,5792084900,40,14455286900,42518823938,8679225604,132289532012,11132803325,1337448748,34798064606,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r65,lp306375f687r66,lp306375f687r68,lp306375f687r69,lp306375f687r90,lp306375f687r71,lp306375f687r72,lp306375f687r115,lp306375f687r109,lp306375f687r110,lp306375f687r142,lp306375f687r123],[4,22944555236,4672284944,2259044460,6505947099,5792084900,40,7720759332,27216500276,8679225604,56127074076,19533307122,69390364190,11132803325,1337448748,433658607,1011870083]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r90,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r124],[12,68833665708,14016854832,6777133380,5785318742,164805231870,17376254700,120,28910573800,123980481456,26037676812,3575990358,223405153236,33398409975,4012346244,100818203460,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r68,lp306375f687r69,lp306375f687r90,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r125],[24,137667331416,28033709664,13554266760,399002248824,774863222680,34752509400,240,28910573800,46324555992,163299001656,52075353624,336762444456,504631454072,66796819950,8024692488,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r129,lp306375f687r117],[4,22944555236,4672284944,2259044460,5776061296,14459204376,72276436100,5792084900,40,29757612162,12761211776,74468384412,11132803325,1337448748,22036852830,1445528690,14455286900]⟩]
private theorem lp306375f687k10:FQ.allOk 16 lp306375f687c10=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c11:List FQ.C:=[⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r49,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r121],[4,22944555236,4672284944,2259044460,23138429980,8679225604,43365862300,5792084900,40,14455286900,29757612162,12761211776,74468384412,11132803325,1337448748,22036852830,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r142,lp306375f687r123],[4,22944555236,4672284944,2259044460,11090011609,26526580228,8679225604,56127074076,5792084900,40,42518823938,88923671312,11132803325,1337448748,34798064606,433658607,1011870083]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r49,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r112,lp306375f687r81,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r124],[12,68833665708,14016854832,6777133380,40504716140,26037676812,144552873800,17376254700,120,28910573800,103728123386,23828348428,223405153236,33398409975,4012346244,80565845390,722764345]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r107,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r142,lp306375f687r131],[4,22944555236,4672284944,2259044460,11090011609,26526580228,8679225604,56127074076,5792084900,40,42518823938,88923671312,11132803325,1337448748,34798064606,433658607,1011870083]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r81,lp306375f687r71,lp306375f687r72,lp306375f687r109,lp306375f687r110,lp306375f687r84,lp306375f687r132,lp306375f687r117],[12,68833665708,14016854832,6777133380,2872896988,14467039328,202374021400,17376254700,120,103728123386,23828348428,223405153236,33398409975,4012346244,80565845390,722764345,28910573800]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r106,lp306375f687r49,lp306375f687r118,lp306375f687r65,lp306375f687r66,lp306375f687r143,lp306375f687r144,lp306375f687r71,lp306375f687r72,lp306375f687r108,lp306375f687r109,lp306375f687r110,lp306375f687r145],[4,22944555236,4672284944,2259044460,33640954770,147249201892,30946139679,5792084900,40,960867547,30919257559,1948617214,151675977732,10611816712,17901149849,1337448748,1930189833]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r66,lp306375f687r67,lp306375f687r81,lp306375f687r91,lp306375f687r83,lp306375f687r31,lp306375f687r84,lp306375f687r146,lp306375f687r122],[12,68833665708,14016854832,6777133380,391786370664,303572774928,28181555912,45557810612,120,8673172140,127556471814,102834808271,4012346244,297768721552,104394193818,601341508480,300670754240]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r66,lp306375f687r81,lp306375f687r91,lp306375f687r83,lp306375f687r31,lp306375f687r84,lp306375f687r146,lp306375f687r122,lp306375f687r128],[6,34416832854,7008427416,3388566690,185051720157,39035149644,21318421406,30006548756,60,63778235907,53224314998,2006173122,119973786976,52197096909,380174832190,157563020570,2168293035]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r66,lp306375f687r81,lp306375f687r91,lp306375f687r83,lp306375f687r31,lp306375f687r84,lp306375f687r146,lp306375f687r122,lp306375f687r138],[4,22944555236,4672284944,2259044460,123367813438,11568146196,19030709904,24822794804,40,42518823938,43915127357,1337448748,60708808784,34798064606,277542032960,80949868880,1445528690]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r38,lp306375f687r89,lp306375f687r66,lp306375f687r81,lp306375f687r90,lp306375f687r91,lp306375f687r83,lp306375f687r31,lp306375f687r84,lp306375f687r146,lp306375f687r122,lp306375f687r142],[6,34416832854,7008427416,3388566690,180721009101,35773708306,44461835656,60,63778235907,4330711056,67679601898,2006173122,57821928320,52197096909,409085405990,128652446770,2168293035]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r65,lp306375f687r66,lp306375f687r95,lp306375f687r91,lp306375f687r83,lp306375f687r31,lp306375f687r145,lp306375f687r96,lp306375f687r147,lp306375f687r97,lp306375f687r148],[4,22944555236,4672284944,2259044460,116140169988,33489651240,5792084900,40,246237753688,9222373237,1337448748,159999988000,2891057380,190110679612,14455286900,27216500276,3843470188]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r65,lp306375f687r66,lp306375f687r99,lp306375f687r82,lp306375f687r83,lp306375f687r31,lp306375f687r145,lp306375f687r147,lp306375f687r141,lp306375f687r149,lp306375f687r85],[4,22944555236,4672284944,2259044460,116140169988,33489651240,5792084900,40,63814014452,246237753688,1337448748,159999988000,2891057380,14455286900,219021253412,3843470188,9222373237]⟩,⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r22,lp306375f687r65,lp306375f687r66,lp306375f687r99,lp306375f687r82,lp306375f687r83,lp306375f687r31,lp306375f687r145,lp306375f687r147,lp306375f687r86,lp306375f687r141,lp306375f687r149,lp306375f687r87],[1,5736138809,1168071236,564761115,37407455307,1448021225,10,15953503613,32524395925,334362187,39999997000,722764345,3613821725,29035042497,54755313353,960867547,4953167315]⟩,⟨[lp306375f687r150,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r69,lp306375f687r153,lp306375f687r154,lp306375f687r155,lp306375f687r91,lp306375f687r156,lp306375f687r157],[12,14016854832,6777133380,391786369224,2902020688,28181555912,45557810612,120,8673172140,23162277996,42655777924,297768721552,68833665708,473405969776,102834808271,4012346244,300670754240]⟩,⟨[lp306375f687r150,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r99,lp306375f687r154,lp306375f687r155,lp306375f687r91,lp306375f687r156,lp306375f687r158,lp306375f687r31,lp306375f687r157],[12,14016854832,6777133380,391786369224,2902020688,28181555912,45557810612,120,8673172140,255112943628,68833665708,473405969776,102834808271,4012346244,23162277996,297768721552,300670754240]⟩,⟨[lp306375f687r150,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r69,lp306375f687r153,lp306375f687r154,lp306375f687r159,lp306375f687r160,lp306375f687r161,lp306375f687r162],[12,14016854832,6777133380,219051153688,303572774928,28181555912,45557810612,120,8673172140,23162277996,42655777924,297768721552,68833665708,127935538704,172735215536,3364760165,4012346244]⟩]
private theorem lp306375f687k11:FQ.allOk 16 lp306375f687c11=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c12:List FQ.C:=[⟨[lp306375f687r150,lp306375f687r63,lp306375f687r22,lp306375f687r65,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r69,lp306375f687r70,lp306375f687r163,lp306375f687r164,lp306375f687r165,lp306375f687r166,lp306375f687r167,lp306375f687r31,lp306375f687r60],[1,5736138809,2590298050,1448020965,260,10,722764345,1930189833,11389452133,32648864102,-8714554637,16397433701,1168071236,564761115,334362187,39999995960,11389451873]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r79,lp306375f687r49,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r136,lp306375f687r168,lp306375f687r164,lp306375f687r165,lp306375f687r166,lp306375f687r167,lp306375f687r92,lp306375f687r93],[2,11472277618,48916244156,17832496392,5818512707,8714555157,20,1445528690,3860379666,16381484048,15743567441,32794867402,2336142472,1129522230,668724374,50595462488,42518823938]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r79,lp306375f687r22,lp306375f687r65,lp306375f687r74,lp306375f687r67,lp306375f687r95,lp306375f687r144,lp306375f687r163,lp306375f687r164,lp306375f687r165,lp306375f687r166,lp306375f687r167,lp306375f687r31,lp306375f687r96,lp306375f687r158],[1,5736138809,32648864102,2590298050,1448021225,10,722764345,11389452653,21259411969,2674897496,16397433701,1168071236,564761115,334362187,39999997000,32648864622,1930189833]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r163,lp306375f687r164,lp306375f687r165,lp306375f687r166,lp306375f687r167,lp306375f687r101,lp306375f687r93,lp306375f687r169],[3,17208416427,22778903746,75893193732,7045388978,11389452653,30,2168293035,5790569499,-3364760165,49192301103,3504213708,1694283345,1003086561,74442180388,63778235907,75167688560]⟩]
private theorem lp306375f687k12:FQ.allOk 16 lp306375f687c12=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c13:List FQ.C:=[⟨[lp306375f687r62,lp306375f687r63,lp306375f687r77,lp306375f687r78,lp306375f687r79,lp306375f687r22,lp306375f687r65,lp306375f687r66,lp306375f687r67,lp306375f687r81,lp306375f687r170,lp306375f687r83,lp306375f687r31,lp306375f687r84,lp306375f687r87,lp306375f687r114,lp306375f687r171,lp306375f687r172],[2,11472277618,2336142472,1129522230,65297728444,70478325344,2896042450,20,1445528690,21259411969,22778905306,668724374,79999994000,17399032303,17407972019,22778905306,22778905306,88076634550]⟩,⟨[lp306375f687r150,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r69,lp306375f687r153,lp306375f687r173,lp306375f687r154,lp306375f687r155,lp306375f687r156,lp306375f687r174,lp306375f687r175],[5,5840356180,2823805575,163244320510,32876221186,27575837913,34815944038,50,3613821725,9650949165,49440286701,13235639999,47500568849,28680694045,133918395608,1671810935,46111866185,47500568849]⟩,⟨[lp306375f687r150,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r176,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r81,lp306375f687r173,lp306375f687r154,lp306375f687r155,lp306375f687r91,lp306375f687r156,lp306375f687r84,lp306375f687r175],[4,4672284944,2259044460,130595456408,41056774128,41056778128,29438568920,35230653820,40,2891057380,13902764858,19077372720,22944555236,77623122128,9222373237,1337448748,6182005526,60134150848]⟩,⟨[lp306375f687r150,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r176,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r173,lp306375f687r154,lp306375f687r155,lp306375f687r156,lp306375f687r158,lp306375f687r31,lp306375f687r174,lp306375f687r175],[15,17521068540,8471416725,489732961530,98628663558,36204646702,82727513739,104447832114,150,10841465175,106297059845,86042082135,401755186824,5015432805,28952847495,75911566699,138335598555,142501706547]⟩,⟨[lp306375f687r150,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r49,lp306375f687r176,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r173,lp306375f687r154,lp306375f687r155,lp306375f687r91,lp306375f687r156,lp306375f687r158,lp306375f687r175],[12,14016854832,6777133380,391786369224,123170322384,27805529716,95364804668,88315706760,105691961460,120,8673172140,85037647876,68833665708,232869366384,27667119711,4012346244,23162277996,180402452544]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r69,lp306375f687r153,lp306375f687r155,lp306375f687r163,lp306375f687r75,lp306375f687r177,lp306375f687r178,lp306375f687r179,lp306375f687r180],[3,17208416427,97946592306,725505172,7045388978,11389452653,30,2168293035,5790569499,10663944481,74442180388,101143076017,-3364760165,3504213708,1694283345,37583844280,1003086561,37583844280]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r69,lp306375f687r153,lp306375f687r155,lp306375f687r163,lp306375f687r181,lp306375f687r182,lp306375f687r76,lp306375f687r183,lp306375f687r180],[3,17208416427,97946592306,725505172,7045388978,11389452653,30,2168293035,5790569499,10663944481,74442180388,101143076017,-3364760165,37583844280,3504213708,1694283345,1003086561,37583844280]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r69,lp306375f687r153,lp306375f687r155,lp306375f687r163,lp306375f687r184,lp306375f687r182,lp306375f687r185,lp306375f687r186,lp306375f687r180],[3,17208416427,97946592306,725505172,7045388978,11389452653,30,2168293035,5790569499,10663944481,74442180388,101143076017,-3364760165,37583844280,3504213708,1694283345,1003086561,37583844280]⟩,⟨[lp306375f687r150,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r69,lp306375f687r153,lp306375f687r154,lp306375f687r163,lp306375f687r187,lp306375f687r188,lp306375f687r189,lp306375f687r190,lp306375f687r180,lp306375f687r191],[3,97946592306,725505172,7045388978,11389452653,30,2168293035,5790569499,10663944481,74442180388,17208416427,-3364760165,3504213708,1694283345,8871834756,1003086561,37583844280,27369914422]⟩,⟨[lp306375f687r150,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r81,lp306375f687r153,lp306375f687r70,lp306375f687r163,lp306375f687r192,lp306375f687r188,lp306375f687r189,lp306375f687r190,lp306375f687r193,lp306375f687r194,lp306375f687r195],[3,55249827759,33196429185,7045388978,11389452653,30,2168293035,5790569499,9500332362,42696764547,-3364760165,32470924013,1694283345,8871834756,1003086561,3504213708,6709716150,-17208416427]⟩,⟨[lp306375f687r150,lp306375f687r22,lp306375f687r65,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r69,lp306375f687r70,lp306375f687r163,lp306375f687r188,lp306375f687r190,lp306375f687r193,lp306375f687r194,lp306375f687r196,lp306375f687r197,lp306375f687r31,lp306375f687r60],[3,7770894150,4344062895,780,30,2168293035,5790569499,34168356399,97946592306,-26143663911,1694283345,1003086561,3504213708,6709716150,-3135695947,5736138809,119999987880,34168355619]⟩,⟨[lp306375f687r150,lp306375f687r79,lp306375f687r49,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r136,lp306375f687r168,lp306375f687r188,lp306375f687r190,lp306375f687r193,lp306375f687r194,lp306375f687r196,lp306375f687r197,lp306375f687r92,lp306375f687r93],[6,146748732468,53497489176,17455538121,26143665471,60,4336586070,11581138998,49144452144,47230702323,3388566690,2006173122,7008427416,13419432300,-6271391894,11472277618,151786387464,127556471814]⟩,⟨[lp306375f687r150,lp306375f687r79,lp306375f687r22,lp306375f687r65,lp306375f687r74,lp306375f687r67,lp306375f687r95,lp306375f687r144,lp306375f687r163,lp306375f687r188,lp306375f687r190,lp306375f687r193,lp306375f687r194,lp306375f687r196,lp306375f687r197,lp306375f687r31,lp306375f687r96,lp306375f687r158],[3,97946592306,7770894150,4344063675,30,2168293035,34168357959,63778235907,8024692488,1694283345,1003086561,3504213708,6709716150,-3135695947,5736138809,119999991000,97946593866,5790569499]⟩,⟨[lp306375f687r150,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r163,lp306375f687r188,lp306375f687r190,lp306375f687r193,lp306375f687r194,lp306375f687r196,lp306375f687r197,lp306375f687r101,lp306375f687r93,lp306375f687r169],[3,22778903746,75893193732,7045388978,11389452653,30,2168293035,5790569499,-3364760165,1694283345,1003086561,3504213708,6709716150,-3135695947,5736138809,74442180388,63778235907,75167688560]⟩,⟨[lp306375f687r150,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r81,lp306375f687r153,lp306375f687r70,lp306375f687r154,lp306375f687r163,lp306375f687r192,lp306375f687r188,lp306375f687r190,lp306375f687r193,lp306375f687r194,lp306375f687r198],[3,55249827759,33196429185,7045388978,11389452653,30,2168293035,5790569499,9500332362,42696764547,8336581671,-3364760165,32470924013,1694283345,1003086561,3504213708,6709716150,8871834756]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r152,lp306375f687r79,lp306375f687r49,lp306375f687r38,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r81,lp306375f687r173,lp306375f687r155,lp306375f687r199,lp306375f687r200,lp306375f687r201,lp306375f687r202,lp306375f687r75,lp306375f687r203],[16,91778220944,9036177840,375633090044,43695918310,270329131576,160,11564229520,5859133513,25023903815,96700927958,224540387876,146748735588,14565300770,-243449663546,38516147166,18689139776,5349794992]⟩]
private theorem lp306375f687k13:FQ.allOk 17 lp306375f687c13=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c14:List FQ.C:=[⟨[lp306375f687r150,lp306375f687r63,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r49,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r173,lp306375f687r155,lp306375f687r199,lp306375f687r201,lp306375f687r204,lp306375f687r205,lp306375f687r206],[18,103250498562,21025282248,10165700070,458535105692,69513812290,303326284858,1587976330,180,13009758210,34743416994,127556471814,287761827588,163901345289,-291457817103,43529162603,6018519366,34756897145]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r81,lp306375f687r173,lp306375f687r155,lp306375f687r199,lp306375f687r201,lp306375f687r204,lp306375f687r205,lp306375f687r207],[24,137667331416,28033709664,13554266760,549596080732,61820031260,373516038080,2135287308,240,17346344280,46324555992,139192258424,290979368196,203066630086,-342258888510,50313627755,8024692488,30910027630]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r79,lp306375f687r22,lp306375f687r49,lp306375f687r38,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r81,lp306375f687r173,lp306375f687r155,lp306375f687r199,lp306375f687r201,lp306375f687r208,lp306375f687r75,lp306375f687r177,lp306375f687r183],[4,22944555236,95364802588,5826120308,5826124308,64669222740,40,2891057380,2557180936,5163578396,24903497028,54678566892,35230653820,-60134150848,8900771753,4672284944,2259044460,1337448748]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r151,lp306375f687r79,lp306375f687r22,lp306375f687r49,lp306375f687r38,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r81,lp306375f687r173,lp306375f687r155,lp306375f687r199,lp306375f687r201,lp306375f687r209,lp306375f687r76,lp306375f687r210],[4,22944555236,4672284944,95364802588,5826120308,5826124308,64669222740,40,2891057380,2557180936,5163578396,24903497028,54678566892,35230653820,-60134150848,8900771753,2259044460,1337448748]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r65,lp306375f687r74,lp306375f687r211,lp306375f687r153,lp306375f687r173,lp306375f687r212,lp306375f687r201,lp306375f687r213,lp306375f687r164,lp306375f687r214,lp306375f687r75,lp306375f687r215,lp306375f687r216],[60,344168328540,33885666900,1065897966449,381478385034,86881273500,600,14413013205,261573056097,241487729031,733856628991,2119259408622,474234758718,2286938323340,-449072828715,70084274160,20061731220,28952847495]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r176,lp306375f687r65,lp306375f687r74,lp306375f687r81,lp306375f687r201,lp306375f687r164,lp306375f687r214,lp306375f687r75,lp306375f687r215,lp306375f687r84,lp306375f687r217,lp306375f687r31,lp306375f687r218],[8,45889110472,4518088920,261190912816,160488891416,56127074076,11584169800,80,85037647876,-27216500276,76746469056,12153920061,9344569888,2674897496,69596129212,2891057380,319999976000,233974416700]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r152,lp306375f687r79,lp306375f687r49,lp306375f687r107,lp306375f687r65,lp306375f687r74,lp306375f687r81,lp306375f687r201,lp306375f687r164,lp306375f687r214,lp306375f687r75,lp306375f687r215,lp306375f687r84,lp306375f687r219,lp306375f687r217,lp306375f687r220],[20,114722776180,11295222300,2384120106300,3023512040204,3823511980204,28960424500,200,212594119690,2809308356080,5946565386180,-1121738307605,23361424720,6687243740,173990323030,1731142824260,107816553182,201177819464]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r152,lp306375f687r65,lp306375f687r74,lp306375f687r81,lp306375f687r201,lp306375f687r164,lp306375f687r214,lp306375f687r75,lp306375f687r215,lp306375f687r84,lp306375f687r219,lp306375f687r221,lp306375f687r31,lp306375f687r222,lp306375f687r223,lp306375f687r224],[8,45889110472,4518088920,11584169800,80,85037647876,-4198128252,122783213104,-34020432757,9344569888,2674897496,69596129212,20722388560,140956650688,179043325312,165877167500,5782114760,66365289772]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r152,lp306375f687r79,lp306375f687r65,lp306375f687r74,lp306375f687r81,lp306375f687r201,lp306375f687r164,lp306375f687r214,lp306375f687r75,lp306375f687r215,lp306375f687r84,lp306375f687r221,lp306375f687r217,lp306375f687r31,lp306375f687r222,lp306375f687r218],[16,91778220944,9036177840,201404042800,23168339600,160,170075295752,25811445156,313981829528,-35875494159,18689139776,5349794992,139192258424,160488891416,5782114760,479511060584,192498593860,227215496276]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r65,lp306375f687r74,lp306375f687r68,lp306375f687r201,lp306375f687r213,lp306375f687r164,lp306375f687r214,lp306375f687r75,lp306375f687r215,lp306375f687r217,lp306375f687r101,lp306375f687r225,lp306375f687r93],[12,68833665708,6777133380,391786369224,6758920424,17376254700,120,23162277996,76162457936,233974416700,349094120284,-69509526171,14016854832,4012346244,4336586070,-455897702800,32796597236,255112943628]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r176,lp306375f687r74,lp306375f687r81,lp306375f687r201,lp306375f687r164,lp306375f687r214,lp306375f687r75,lp306375f687r215,lp306375f687r84,lp306375f687r226,lp306375f687r31,lp306375f687r4,lp306375f687r218],[8,45889110472,4518088920,376833208016,287715356416,27216500276,80,85037647876,-56127074076,18925321456,33836850411,9344569888,2674897496,69596129212,2891057380,377821123600,11584169800,320706138100]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r152,lp306375f687r79,lp306375f687r49,lp306375f687r65,lp306375f687r74,lp306375f687r81,lp306375f687r227,lp306375f687r212,lp306375f687r201,lp306375f687r164,lp306375f687r214,lp306375f687r75,lp306375f687r215,lp306375f687r84,lp306375f687r228,lp306375f687r229],[4,22944555236,2259044460,89795051200,76575680956,5792084900,40,42518823938,236575668956,105606704888,275148327488,193459570228,-37625128957,4672284944,1337448748,34798064606,56127074076,2891057380]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r176,lp306375f687r65,lp306375f687r74,lp306375f687r68,lp306375f687r211,lp306375f687r173,lp306375f687r227,lp306375f687r212,lp306375f687r201,lp306375f687r213,lp306375f687r164,lp306375f687r230,lp306375f687r231],[84,481835659956,98117983824,47439933660,3241601986420,38917255788,121633782900,840,162135945972,60712204980,595263535132,1180717758484,620908151652,1289255869016,396004613596,1472263562308,304430068257,28086423708]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r176,lp306375f687r65,lp306375f687r74,lp306375f687r68,lp306375f687r211,lp306375f687r173,lp306375f687r227,lp306375f687r212,lp306375f687r201,lp306375f687r213,lp306375f687r164,lp306375f687r162,lp306375f687r232],[84,481835659956,98117983824,47439933660,3241601986420,38917255788,121633782900,840,162135945972,60712204980,595263535132,1180717758484,620908151652,1289255869016,396004613596,1472263562308,28086423708,304430068257]⟩,⟨[lp306375f687r150,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r81,lp306375f687r173,lp306375f687r212,lp306375f687r199,lp306375f687r201,lp306375f687r213,lp306375f687r233,lp306375f687r195,lp306375f687r234],[42,49058991912,23719966830,1117202045254,426267490398,305194425144,420,30356102490,39959179521,41108793465,270225905256,71044588733,183005658297,-240097797354,169437833889,-316599564176,-240917829978,14043211854]⟩,⟨[lp306375f687r150,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r81,lp306375f687r173,lp306375f687r212,lp306375f687r199,lp306375f687r201,lp306375f687r213,lp306375f687r196,lp306375f687r197,lp306375f687r234],[42,49058991912,23719966830,1117202045254,426267490398,305194425144,420,30356102490,39959179521,41108793465,270225905256,71044588733,183005658297,-240097797354,169437833889,-236293620850,80305943326,14043211854]⟩]
private theorem lp306375f687k14:FQ.allOk 17 lp306375f687c14=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c15:List FQ.C:=[⟨[lp306375f687r150,lp306375f687r151,lp306375f687r152,lp306375f687r79,lp306375f687r22,lp306375f687r38,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r81,lp306375f687r173,lp306375f687r212,lp306375f687r199,lp306375f687r201,lp306375f687r213,lp306375f687r235,lp306375f687r198,lp306375f687r234],[42,49058991912,23719966830,1117202045254,426267490398,305194425144,420,30356102490,39959179521,41108793465,270225905256,71044588733,183005658297,-240097797354,169437833889,75681734198,240917829978,14043211854]⟩]
private theorem lp306375f687k15:FQ.allOk 17 lp306375f687c15=true:=by decide +kernel
@[reducible] private noncomputable def lp306375f687c16:List FQ.C:=[⟨[lp306375f687r150,lp306375f687r63,lp306375f687r79,lp306375f687r22,lp306375f687r49,lp306375f687r176,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r173,lp306375f687r155,lp306375f687r163,lp306375f687r75,lp306375f687r177,lp306375f687r236,lp306375f687r179,lp306375f687r237],[3,17208416427,97946592306,30792580596,6951382429,23841201167,22078926690,26422990365,30,2168293035,5790569499,21259411969,41008925169,26702315259,3504213708,1694283345,11275153284,1003086561,11275153284]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r79,lp306375f687r22,lp306375f687r49,lp306375f687r176,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r173,lp306375f687r155,lp306375f687r163,lp306375f687r238,lp306375f687r182,lp306375f687r76,lp306375f687r183,lp306375f687r237],[3,17208416427,97946592306,30792580596,6951382429,23841201167,22078926690,26422990365,30,2168293035,5790569499,21259411969,41008925169,26702315259,11275153284,3504213708,1694283345,1003086561,11275153284]⟩,⟨[lp306375f687r150,lp306375f687r63,lp306375f687r79,lp306375f687r22,lp306375f687r49,lp306375f687r176,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r173,lp306375f687r155,lp306375f687r163,lp306375f687r239,lp306375f687r182,lp306375f687r185,lp306375f687r186,lp306375f687r237],[3,17208416427,97946592306,30792580596,6951382429,23841201167,22078926690,26422990365,30,2168293035,5790569499,21259411969,41008925169,26702315259,11275153284,3504213708,1694283345,1003086561,11275153284]⟩,⟨[lp306375f687r150,lp306375f687r79,lp306375f687r22,lp306375f687r176,lp306375f687r38,lp306375f687r89,lp306375f687r74,lp306375f687r67,lp306375f687r68,lp306375f687r69,lp306375f687r173,lp306375f687r70,lp306375f687r154,lp306375f687r168,lp306375f687r240,lp306375f687r241,lp306375f687r189,lp306375f687r242,lp306375f687r237],[2,60581179644,18641767640,13925221080,5818512707,8714555157,20,1445528690,3860379666,2133500246,13311925208,4716548560,11472277618,7957462041,2336142472,1129522230,33151702792,668724374,6809286572]⟩]
private theorem lp306375f687k16:FQ.allOk 18 lp306375f687c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF6463x83tr0:Rules53 .f 64 ⟨36687183897,35239162672,-39999997000,8714555157,23934309465,-32648864222,-2674897496,0,5736138809,120,722764345,1930189833,-16397433701,10,1168071236,564761115,334362187⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp306375f687k7 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut erz az t0 y0 d0x0 d1x0
    ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d1x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d1x0 d2x1
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz t0 y0 d3x0
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut av erz t0 y0 d0x0 d2x3 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x2 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.q.ha h.bi h.cz re ut erz t0 y0 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue ezr erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut erz t0 y0 d0x0 d2x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz t0 y0 d0x0 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz t0 y0 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit re ut erz t0 y0 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut erz t0 y0 d0x0 d3x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez erz t0 y0 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d5x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d6x0)
         ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut erz t0 y0 d0x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut erz t0 y0 d0x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez erz t0 y0 d0x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ez erz hz.hw t0 y0 d0x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 t0 y0 d2x3 d3x0 d4x0 d4x1 d4x5 ve vr
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr t0 y0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr t0 y0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.q.ha h.bi h.cz h.pay.pole.1 un ezr t0 y0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue ezr t0 y0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr t0 y0 d3x0 d4x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz t0 y0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp306375f687k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp306375f687k2 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d3x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp306375f687k0 1 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ur ezr erz az t0 y0 d1x1
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp306375f687k5 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp306375f687k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 lp306375f687k0 0 d1x0 d4x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (16) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp306375f687k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ay y0 d0x0 d1x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp306375f687k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp306375f687k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez tf y0 d1x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz ut ez tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp306375f687k0 1 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp306375f687k5 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp306375f687k1 0 d1x0 d3x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp306375f687k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos kwz y0 d0x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp306375f687k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y0 d0x0 d3x0 d4x0 d5x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp306375f687k5 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases step53 T (10) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz uk tf y0 d0x0 d2x1 d3x0 d3x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp306375f687k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk tf y0 d0x0 d3x0 d6x0 d7x0
         ·rcases splitGap53 h.modT (by decide) (3) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (-2) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz um kwz y0 d0x0 d2x1 d3x2 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz um kwz y0 d0x0 d2x1 d3x2 d4x0 d6x0 d7x0 d8x0
          ·exact False.elim (FQ.f2 lp306375f687k1 1 d3x0 d5x0 d7x0)
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp306375f687k1 2 um d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp306375f687k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk kwz y0 d0x0 d4x0 d6x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp306375f687k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp306375f687k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d0x0 d0x5 ve d1x1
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv av cm hg z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp306375f687k0 1 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k11 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp306375f687k16 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp306375f687k16 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp306375f687k16 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k12 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k12 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k12 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lp306375f687k1 3 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp306375f687k12 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp306375f687k16 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp306375f687k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 10 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 11 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs xmu y d1x0 d1x1 d2x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 12 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk ur hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d5x0 d5x1
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp306375f687k1 3 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 13 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 14 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hk rv xmu y d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lp306375f687k6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp306375f687k6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k13 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (28) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp306375f687k0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact False.elim (FQ.f6 lp306375f687k5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·rcases step53 r (42) with d5x0|d5x0
         ·exact False.elim (FQ.f5 lp306375f687k4 0 h.q.ha hg high.eq d0x1 d1x0 d5x0)
         ·exact False.elim (FQ.f5 lp306375f687k4 1 high.eq g0x0 wax0 d3x0 d4x0 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d2x0 d4x0
       ·rcases step53 p (158) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d4x0
        ·rcases step53 k (53) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 7 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 8 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·exact False.elim (FQ.f8 lp306375f687k6 2 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d4x0
       ·exact False.elim (FQ.f3 lp306375f687k2 1 h.q.he.2 d0x1 d1x0 d3x0)
      ·exact False.elim (FQ.f4 lp306375f687k3 0 h.q.he.2 h.bi d0x1 d1x0 d2x0)
     ·exact False.elim (FQ.f6 lp306375f687k5 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k14 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp306375f687k15 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF6463x83tr0

section ProofsLocalPay71PriceProofF6463x69p2r0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp8cc363e8e5r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp8cc363e8e5r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp8cc363e8e5r2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def lp8cc363e8e5r3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def lp8cc363e8e5r4:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp8cc363e8e5r5:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp8cc363e8e5r6:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp8cc363e8e5r7:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp8cc363e8e5r8:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp8cc363e8e5r9:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp8cc363e8e5r10:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp8cc363e8e5r11:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp8cc363e8e5r12:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp8cc363e8e5r13:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp8cc363e8e5r14:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp8cc363e8e5r15:FQ.R:=.le (.v 3) (.k 44)
private noncomputable def lp8cc363e8e5r16:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 1))
private noncomputable def lp8cc363e8e5r17:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 3) (.v 1))
private noncomputable def lp8cc363e8e5r18:FQ.R:=.le (.v 3) (.k 46)
private noncomputable def lp8cc363e8e5r19:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp8cc363e8e5r20:FQ.R:=.le (.v 2) (.add (.add (.mul (2) (.v 3)) (.v 4)) (.k 1))
private noncomputable def lp8cc363e8e5r21:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.v 1)) (.k 1)
private noncomputable def lp8cc363e8e5r22:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 2)
private noncomputable def lp8cc363e8e5r23:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 5))
private noncomputable def lp8cc363e8e5r24:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def lp8cc363e8e5r25:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp8cc363e8e5r26:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def lp8cc363e8e5r27:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp8cc363e8e5r28:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lp8cc363e8e5r29:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp8cc363e8e5r30:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp8cc363e8e5r31:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def lp8cc363e8e5r32:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lp8cc363e8e5r33:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def lp8cc363e8e5r34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lp8cc363e8e5r35:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 5)) (.mul (2) (.v 3)))
private noncomputable def lp8cc363e8e5r36:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp8cc363e8e5r37:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp8cc363e8e5r38:FQ.R:=.le (.v 1) (.k 44)
private noncomputable def lp8cc363e8e5r39:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 2)
private noncomputable def lp8cc363e8e5r40:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp8cc363e8e5r41:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp8cc363e8e5r42:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def lp8cc363e8e5r43:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 22))
private noncomputable def lp8cc363e8e5r44:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 2))) (.mul (2) (.v 3))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp8cc363e8e5r45:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def lp8cc363e8e5r46:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 2)) (.v 0))) (.mul (6) (.k 64))
private noncomputable def lp8cc363e8e5r47:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 2)
private noncomputable def lp8cc363e8e5r48:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lp8cc363e8e5r49:FQ.R:=.le (.v 5) (.k 53)
private noncomputable def lp8cc363e8e5r50:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp8cc363e8e5r51:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp8cc363e8e5r52:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp8cc363e8e5r53:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp8cc363e8e5r54:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp8cc363e8e5r55:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp8cc363e8e5r56:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def lp8cc363e8e5r57:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lp8cc363e8e5r58:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lp8cc363e8e5r59:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lp8cc363e8e5r60:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def lp8cc363e8e5r61:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp8cc363e8e5r62:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp8cc363e8e5r63:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lp8cc363e8e5r64:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp8cc363e8e5r65:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp8cc363e8e5r66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def lp8cc363e8e5r67:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def lp8cc363e8e5r68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def lp8cc363e8e5r69:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def lp8cc363e8e5r70:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lp8cc363e8e5r71:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lp8cc363e8e5r72:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 64))
private noncomputable def lp8cc363e8e5r73:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lp8cc363e8e5r74:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp8cc363e8e5r75:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def lp8cc363e8e5r76:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lp8cc363e8e5r77:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def lp8cc363e8e5r78:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp8cc363e8e5r79:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def lp8cc363e8e5r80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 2))) (.mul (6) (.k 64))
private noncomputable def lp8cc363e8e5r81:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp8cc363e8e5r82:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp8cc363e8e5r83:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def lp8cc363e8e5r84:FQ.R:=.le (.v 7) (.k 54)
private noncomputable def lp8cc363e8e5r85:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp8cc363e8e5r86:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp8cc363e8e5r87:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def lp8cc363e8e5r88:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 64))
private noncomputable def lp8cc363e8e5r89:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp8cc363e8e5r90:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp8cc363e8e5r91:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lp8cc363e8e5r92:FQ.R:=.le (.v 8) (.k 158)
private noncomputable def lp8cc363e8e5r93:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp8cc363e8e5r94:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def lp8cc363e8e5r95:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1))) (.mul (6) (.k 64))
private noncomputable def lp8cc363e8e5r96:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 5)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 7))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 7))))) (.mul (2) (.v 8))
private noncomputable def lp8cc363e8e5r97:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def lp8cc363e8e5r98:FQ.R:=.le (.v 8) (.k 154)
private noncomputable def lp8cc363e8e5r99:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def lp8cc363e8e5r100:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (6) (.k 64))
private noncomputable def lp8cc363e8e5r101:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 5)) (.mul (4) (.v 2))) (.v 0)) (.v 7))) (.mul (15) (.v 7))) (.mul (42) (.v 8))) (.k 21)) (.mul (15) (.v 0))) (.mul (20) (.sub (.add (.mul (3) (.v 7)) (.v 6)) (.mul (2) (.v 8))))) (.mul (2) (.v 9))
private noncomputable def lp8cc363e8e5r102:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp8cc363e8e5r103:FQ.R:=.le (.v 9) (.k 154)
private noncomputable def lp8cc363e8e5r104:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 7))
private noncomputable def lp8cc363e8e5r105:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def lp8cc363e8e5r106:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 3))
private noncomputable def lp8cc363e8e5r107:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000000100) (.sub (.v 0) (.v 1))) (.mul (20000000100) (.v 1))) (.mul (861288520) (.v 2))) (.mul (1251759459) (.v 3))) (.mul (10556636002) (.sub (.v 4) (.v 5)))) (.mul (-11808395062) (.v 6))) (.mul (-1333919753) (.sub (.v 7) (.v 5)))) (.mul (1099259259) (.v 8))) (.mul (630123462) (.v 9))) (.mul (3642663523) (.v 10))) (.mul (10) (.v 11))) (.mul (389151235) (.v 12))) (.mul (684537037) (.v 13))) (.mul (80084877) (.v 14))) (.k 0)
private noncomputable def lp8cc363e8e5r108:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp8cc363e8e5r109:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp8cc363e8e5r110:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp8cc363e8e5r111:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp8cc363e8e5r112:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp8cc363e8e5r113:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp8cc363e8e5r114:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp8cc363e8e5r115:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp8cc363e8e5r116:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp8cc363e8e5r117:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp8cc363e8e5r118:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp8cc363e8e5r119:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def lp8cc363e8e5r120:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def lp8cc363e8e5r121:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp8cc363e8e5r122:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp8cc363e8e5r123:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp8cc363e8e5r124:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp8cc363e8e5r125:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp8cc363e8e5r126:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 2)))
private noncomputable def lp8cc363e8e5r127:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp8cc363e8e5r128:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8cc363e8e5r129:FQ.R:=.le (.mul (64) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp8cc363e8e5r130:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp8cc363e8e5r131:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def lp8cc363e8e5r132:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lp8cc363e8e5r133:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp8cc363e8e5r134:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp8cc363e8e5r135:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp8cc363e8e5r136:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp8cc363e8e5r137:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp8cc363e8e5r138:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp8cc363e8e5r139:FQ.R:=.le (.k 64) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp8cc363e8e5r140:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp8cc363e8e5r141:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lp8cc363e8e5r142:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp8cc363e8e5r143:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp8cc363e8e5r144:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp8cc363e8e5r145:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp8cc363e8e5r146:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp8cc363e8e5r147:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp8cc363e8e5r148:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp8cc363e8e5r149:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp8cc363e8e5r150:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp8cc363e8e5r151:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp8cc363e8e5r152:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp8cc363e8e5r153:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp8cc363e8e5r154:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp8cc363e8e5r155:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp8cc363e8e5r156:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def lp8cc363e8e5r157:FQ.R:=.le (.v 15) (.k 23)
private noncomputable def lp8cc363e8e5r158:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def lp8cc363e8e5r159:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 5))
private noncomputable def lp8cc363e8e5r160:FQ.R:=.le (.mul (2) (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8cc363e8e5r161:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 15)
private noncomputable def lp8cc363e8e5r162:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp8cc363e8e5r163:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp8cc363e8e5r164:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp8cc363e8e5r165:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp8cc363e8e5r166:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp8cc363e8e5r167:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp8cc363e8e5r168:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp8cc363e8e5r169:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp8cc363e8e5r170:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp8cc363e8e5r171:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp8cc363e8e5r172:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp8cc363e8e5r173:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp8cc363e8e5r174:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp8cc363e8e5r175:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp8cc363e8e5r176:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp8cc363e8e5r177:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp8cc363e8e5r178:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp8cc363e8e5r179:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp8cc363e8e5r180:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp8cc363e8e5r181:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp8cc363e8e5r182:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000000100) (.sub (.v 0) (.v 1))) (.mul (20000000100) (.v 1))) (.mul (861288520) (.v 2))) (.mul (1251759459) (.v 3))) (.mul (10556636002) (.sub (.v 4) (.v 5)))) (.mul (-11808395062) (.v 6))) (.mul (-1333919753) (.sub (.v 7) (.v 5)))) (.mul (1099259259) (.v 8))) (.mul (20000000120) (.v 6))) (.mul (630123462) (.v 9))) (.mul (3642663523) (.v 10))) (.mul (-6012762146) (.v 11))) (.mul (10) (.v 12))) (.mul (389151235) (.v 13))) (.mul (684537037) (.v 14))) (.mul (80084877) (.v 15))) (.k 0)
private noncomputable def lp8cc363e8e5r183:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def lp8cc363e8e5r184:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def lp8cc363e8e5r185:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lp8cc363e8e5r186:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lp8cc363e8e5r187:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp8cc363e8e5r188:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp8cc363e8e5r189:FQ.R:=.le (.mul (-15) (.k 64)) (.v 15)
private noncomputable def lp8cc363e8e5r190:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp8cc363e8e5r191:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp8cc363e8e5r192:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lp8cc363e8e5r193:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def lp8cc363e8e5r194:FQ.R:=.le (.mul (3) (.k 64)) (.v 14)
private noncomputable def lp8cc363e8e5r195:FQ.R:=.le (.mul (30) (.k 64)) (.v 15)
private noncomputable def lp8cc363e8e5r196:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp8cc363e8e5r197:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def lp8cc363e8e5r198:FQ.R:=.le (.mul (-13) (.k 64)) (.v 15)
private noncomputable def lp8cc363e8e5r199:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def lp8cc363e8e5r200:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def lp8cc363e8e5r201:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def lp8cc363e8e5r202:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def lp8cc363e8e5r203:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def lp8cc363e8e5r204:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8cc363e8e5r205:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp8cc363e8e5r206:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp8cc363e8e5r207:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def lp8cc363e8e5r208:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp8cc363e8e5r209:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp8cc363e8e5r210:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 15)
private noncomputable def lp8cc363e8e5r211:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp8cc363e8e5r212:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp8cc363e8e5r213:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp8cc363e8e5r214:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def lp8cc363e8e5r215:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def lp8cc363e8e5r216:FQ.R:=.le (.mul (-10) (.k 64)) (.v 15)
private noncomputable def lp8cc363e8e5r217:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp8cc363e8e5r218:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def lp8cc363e8e5r219:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def lp8cc363e8e5r220:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def lp8cc363e8e5r221:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def lp8cc363e8e5r222:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def lp8cc363e8e5r223:FQ.R:=.le (.mul (6) (.k 64)) (.v 15)
private noncomputable def lp8cc363e8e5r224:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def lp8cc363e8e5r225:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lp8cc363e8e5r226:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def lp8cc363e8e5r227:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp8cc363e8e5r228:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def lp8cc363e8e5r229:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp8cc363e8e5r230:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp8cc363e8e5r231:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp8cc363e8e5r232:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lp8cc363e8e5r233:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp8cc363e8e5r234:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp8cc363e8e5r235:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lp8cc363e8e5r236:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp8cc363e8e5r237:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp8cc363e8e5r238:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp8cc363e8e5r239:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def lp8cc363e8e5r240:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def lp8cc363e8e5r241:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def lp8cc363e8e5r242:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp8cc363e8e5r243:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def lp8cc363e8e5r244:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def lp8cc363e8e5r245:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp8cc363e8e5r246:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp8cc363e8e5r247:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def lp8cc363e8e5r248:FQ.R:=.le (.mul (-12) (.k 64)) (.v 15)
private noncomputable def lp8cc363e8e5r249:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp8cc363e8e5r250:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp8cc363e8e5r251:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp8cc363e8e5r252:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lp8cc363e8e5r253:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lp8cc363e8e5r254:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def lp8cc363e8e5r255:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def lp8cc363e8e5r256:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp8cc363e8e5r257:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lp8cc363e8e5r258:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp8cc363e8e5r259:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp8cc363e8e5r260:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp8cc363e8e5r261:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp8cc363e8e5r262:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp8cc363e8e5r263:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp8cc363e8e5r264:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp8cc363e8e5r265:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp8cc363e8e5r266:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp8cc363e8e5r267:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp8cc363e8e5r268:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def lp8cc363e8e5r269:FQ.R:=.le (.add (.k 154) (.k 1)) (.v 9)
private noncomputable def lp8cc363e8e5r270:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp8cc363e8e5r271:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp8cc363e8e5r272:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp8cc363e8e5r273:FQ.R:=.le (.mul (-9) (.k 64)) (.v 15)
private noncomputable def lp8cc363e8e5r274:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp8cc363e8e5r275:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lp8cc363e8e5r276:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def lp8cc363e8e5r277:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def lp8cc363e8e5r278:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def lp8cc363e8e5r279:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp8cc363e8e5r280:FQ.R:=.le (.v 17) (.mul (2) (.k 64))
private noncomputable def lp8cc363e8e5r281:FQ.R:=.le (.v 17) (.mul (3) (.k 64))
private noncomputable def lp8cc363e8e5r282:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def lp8cc363e8e5r283:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lp8cc363e8e5r284:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 17))) (.v 15)
private noncomputable def lp8cc363e8e5r285:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def lp8cc363e8e5r286:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 1))
@[reducible] private noncomputable def lp8cc363e8e5c0:List FQ.C:=[⟨[lp8cc363e8e5r0,lp8cc363e8e5r1],[1,1]⟩,⟨[lp8cc363e8e5r1,lp8cc363e8e5r0],[1,1]⟩,⟨[lp8cc363e8e5r2,lp8cc363e8e5r3],[1,1]⟩]
private theorem lp8cc363e8e5k0:FQ.allOk 1 lp8cc363e8e5c0=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c1:List FQ.C:=[⟨[lp8cc363e8e5r4,lp8cc363e8e5r1,lp8cc363e8e5r5],[1,1,1]⟩]
private theorem lp8cc363e8e5k1:FQ.allOk 2 lp8cc363e8e5c1=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c2:List FQ.C:=[⟨[lp8cc363e8e5r6,lp8cc363e8e5r7],[1,1]⟩,⟨[lp8cc363e8e5r8,lp8cc363e8e5r9,lp8cc363e8e5r10,lp8cc363e8e5r11],[3,1,1,2]⟩,⟨[lp8cc363e8e5r12,lp8cc363e8e5r13,lp8cc363e8e5r14,lp8cc363e8e5r10],[2,1,1,3]⟩]
private theorem lp8cc363e8e5k2:FQ.allOk 3 lp8cc363e8e5c2=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c3:List FQ.C:=[⟨[lp8cc363e8e5r12,lp8cc363e8e5r13,lp8cc363e8e5r14,lp8cc363e8e5r15,lp8cc363e8e5r16],[2,1,1,3,3]⟩,⟨[lp8cc363e8e5r12,lp8cc363e8e5r13,lp8cc363e8e5r14,lp8cc363e8e5r17,lp8cc363e8e5r18],[2,1,1,3,3]⟩]
private theorem lp8cc363e8e5k3:FQ.allOk 4 lp8cc363e8e5c3=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c4:List FQ.C:=[⟨[lp8cc363e8e5r8,lp8cc363e8e5r19,lp8cc363e8e5r20,lp8cc363e8e5r21,lp8cc363e8e5r22,lp8cc363e8e5r23],[1,1,1,1,1,2]⟩,⟨[lp8cc363e8e5r8,lp8cc363e8e5r24,lp8cc363e8e5r25,lp8cc363e8e5r26,lp8cc363e8e5r27,lp8cc363e8e5r28],[5,4,1,3,3,6]⟩]
private theorem lp8cc363e8e5k4:FQ.allOk 5 lp8cc363e8e5c4=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c5:List FQ.C:=[⟨[lp8cc363e8e5r12,lp8cc363e8e5r29,lp8cc363e8e5r30,lp8cc363e8e5r31,lp8cc363e8e5r32],[4,4,4,1,4]⟩,⟨[lp8cc363e8e5r33,lp8cc363e8e5r34,lp8cc363e8e5r35,lp8cc363e8e5r36,lp8cc363e8e5r37,lp8cc363e8e5r38,lp8cc363e8e5r39],[12,3,1,1,7,18,9]⟩,⟨[lp8cc363e8e5r8,lp8cc363e8e5r24,lp8cc363e8e5r40,lp8cc363e8e5r41,lp8cc363e8e5r36,lp8cc363e8e5r42,lp8cc363e8e5r43],[7,6,-5,1,5,5,9]⟩,⟨[lp8cc363e8e5r44,lp8cc363e8e5r45,lp8cc363e8e5r46,lp8cc363e8e5r27,lp8cc363e8e5r47,lp8cc363e8e5r48,lp8cc363e8e5r49],[4,16,-5,20,4,8,20]⟩,⟨[lp8cc363e8e5r8,lp8cc363e8e5r19,lp8cc363e8e5r50,lp8cc363e8e5r51,lp8cc363e8e5r52,lp8cc363e8e5r53],[2,1,1,1,-3,1]⟩]
private theorem lp8cc363e8e5k5:FQ.allOk 6 lp8cc363e8e5c5=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c6:List FQ.C:=[⟨[lp8cc363e8e5r12,lp8cc363e8e5r54,lp8cc363e8e5r55,lp8cc363e8e5r56,lp8cc363e8e5r57,lp8cc363e8e5r58,lp8cc363e8e5r59,lp8cc363e8e5r60],[3,3,5,6,1,-1,1,9]⟩]
private theorem lp8cc363e8e5k6:FQ.allOk 7 lp8cc363e8e5c6=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c7:List FQ.C:=[⟨[lp8cc363e8e5r12,lp8cc363e8e5r54,lp8cc363e8e5r55,lp8cc363e8e5r61,lp8cc363e8e5r62,lp8cc363e8e5r63,lp8cc363e8e5r64,lp8cc363e8e5r65,lp8cc363e8e5r66],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp8cc363e8e5r12,lp8cc363e8e5r54,lp8cc363e8e5r55,lp8cc363e8e5r61,lp8cc363e8e5r62,lp8cc363e8e5r63,lp8cc363e8e5r64,lp8cc363e8e5r65,lp8cc363e8e5r67],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp8cc363e8e5r12,lp8cc363e8e5r54,lp8cc363e8e5r55,lp8cc363e8e5r61,lp8cc363e8e5r62,lp8cc363e8e5r63,lp8cc363e8e5r65,lp8cc363e8e5r68,lp8cc363e8e5r69],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp8cc363e8e5r70,lp8cc363e8e5r71,lp8cc363e8e5r45,lp8cc363e8e5r72,lp8cc363e8e5r73,lp8cc363e8e5r74,lp8cc363e8e5r37,lp8cc363e8e5r75],[12,36,24,-9,4,4,28,36]⟩,⟨[lp8cc363e8e5r76,lp8cc363e8e5r77,lp8cc363e8e5r78,lp8cc363e8e5r79,lp8cc363e8e5r80,lp8cc363e8e5r81,lp8cc363e8e5r82,lp8cc363e8e5r83,lp8cc363e8e5r84],[4,-4,8,24,-9,40,4,16,36]⟩]
private theorem lp8cc363e8e5k7:FQ.allOk 8 lp8cc363e8e5c7=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c8:List FQ.C:=[⟨[lp8cc363e8e5r8,lp8cc363e8e5r19,lp8cc363e8e5r85,lp8cc363e8e5r86,lp8cc363e8e5r87,lp8cc363e8e5r88,lp8cc363e8e5r89,lp8cc363e8e5r90,lp8cc363e8e5r91,lp8cc363e8e5r92],[20,42,42,25,50,-10,15,1,5,2]⟩,⟨[lp8cc363e8e5r8,lp8cc363e8e5r93,lp8cc363e8e5r94,lp8cc363e8e5r95,lp8cc363e8e5r81,lp8cc363e8e5r96,lp8cc363e8e5r74,lp8cc363e8e5r97,lp8cc363e8e5r98,lp8cc363e8e5r99],[40,60,120,-10,20,1,2,100,2,70]⟩]
private theorem lp8cc363e8e5k8:FQ.allOk 9 lp8cc363e8e5c8=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c9:List FQ.C:=[⟨[lp8cc363e8e5r4,lp8cc363e8e5r77,lp8cc363e8e5r79,lp8cc363e8e5r100,lp8cc363e8e5r81,lp8cc363e8e5r101,lp8cc363e8e5r102,lp8cc363e8e5r103,lp8cc363e8e5r104,lp8cc363e8e5r105,lp8cc363e8e5r106],[70,60,120,-10,20,1,2,2,40,60,70]⟩]
private theorem lp8cc363e8e5k9:FQ.allOk 10 lp8cc363e8e5c9=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c10:List FQ.C:=[⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r109,lp8cc363e8e5r110,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r113,lp8cc363e8e5r114,lp8cc363e8e5r115,lp8cc363e8e5r116,lp8cc363e8e5r117,lp8cc363e8e5r118],[1,1099259259,8191604639,6032646146,399,10,630123462,3642663523,9222716249,2585678813,-1251759060,389151235,684537037,80084877]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r121,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r110,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r122,lp8cc363e8e5r123,lp8cc363e8e5r124,lp8cc363e8e5r125,lp8cc363e8e5r126],[2,2198518518,778302470,1369074074,23616790124,16383209278,1722577040,20,1260246924,648290009,6637037037,5171358424,18445432498,160169754,3516450707]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r121,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r110,lp8cc363e8e5r111,lp8cc363e8e5r125,lp8cc363e8e5r128,lp8cc363e8e5r129,lp8cc363e8e5r36,lp8cc363e8e5r130],[12,13191111108,4669814820,8214444444,20685428908,208971850656,51706329632,10342716848,10342716848,120,7561481544,961018524,121015311836,9155123717,110672594988,43711962276]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r109,lp8cc363e8e5r110,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r125,lp8cc363e8e5r128,lp8cc363e8e5r129,lp8cc363e8e5r36,lp8cc363e8e5r131],[4,4397037036,1556604940,2738148148,69657283552,3445154080,10342716848,40,2520493848,14570654092,320339508,47233580248,2189814835,36890864996,10342715252]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r109,lp8cc363e8e5r110,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r125,lp8cc363e8e5r128,lp8cc363e8e5r129,lp8cc363e8e5r36,lp8cc363e8e5r74],[1,1099259259,389151235,684537037,19999999701,861288520,399,10,630123462,3642663523,80084877,11808395062,1193873412,9222716249,2585678813]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r121,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r110,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r132,lp8cc363e8e5r125,lp8cc363e8e5r36,lp8cc363e8e5r133],[2,2198518518,778302470,1369074074,23616790124,4574813817,48956158884,11808395461,11808395461,20,1260246924,7285327046,3516450707,160169754,18445432498,30253827959]⟩]
private theorem lp8cc363e8e5k10:FQ.allOk 15 lp8cc363e8e5c10=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c11:List FQ.C:=[⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r55,lp8cc363e8e5r134,lp8cc363e8e5r110,lp8cc363e8e5r111,lp8cc363e8e5r135,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r137,lp8cc363e8e5r138,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r141],[4,4397037036,1556604940,2738148148,726941467942,694708166112,40,2520493848,7749556812,14570654092,28788147750,18445432498,194797041828,35259568883,320339508,18445432498]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r55,lp8cc363e8e5r134,lp8cc363e8e5r110,lp8cc363e8e5r142,lp8cc363e8e5r143,lp8cc363e8e5r136,lp8cc363e8e5r144,lp8cc363e8e5r137,lp8cc363e8e5r138,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r145],[36,39573333324,14009444460,24643333332,960105072374,327455936906,360,15399117586,197568044160,144910190084,228366279332,51825752816,611341979792,88969840615,2883055572,7285327046]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r134,lp8cc363e8e5r110,lp8cc363e8e5r135,lp8cc363e8e5r144,lp8cc363e8e5r114,lp8cc363e8e5r137,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r147,lp8cc363e8e5r145],[108,118719999972,42028333380,73929999996,1060514782232,6178788273810,1786677203034,1080,146453511648,315520015932,1834025939376,340266669480,328505992189,8649166716,15399117586,21855981138]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r55,lp8cc363e8e5r134,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r147,lp8cc363e8e5r150,lp8cc363e8e5r151],[4,4397037036,1556604940,2738148148,49730587536,3252676288,11685926516,40,48150124568,18445432498,43032757168,21958498499,320339508,840164616,3874778406,60752593808]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r122,lp8cc363e8e5r114,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r152,lp8cc363e8e5r153,lp8cc363e8e5r154],[4,4397037036,1556604940,2738148148,36547160924,133199228704,24402965120,40,18445432498,77479506552,10971173127,320339508,3874778406,4239012868,1260246924,21080494976]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r134,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r122,lp8cc363e8e5r114,lp8cc363e8e5r138,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r155,lp8cc363e8e5r156],[4,4397037036,1556604940,2738148148,16118410664,21080494976,40,12602469240,18445432498,339644712,85617887576,10971173127,320339508,3874778406,1260246924,13519011964]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r55,lp8cc363e8e5r110,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r114,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r155,lp8cc363e8e5r157,lp8cc363e8e5r158,lp8cc363e8e5r159],[4,4397037036,1556604940,2738148148,158633305912,40,18445432498,8478025736,85957532288,10971173127,320339508,3874778406,1260246924,12602469240,121900250492,110214323976]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r134,lp8cc363e8e5r110,lp8cc363e8e5r142,lp8cc363e8e5r122,lp8cc363e8e5r137,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r155,lp8cc363e8e5r157,lp8cc363e8e5r160],[44,48367407396,17122654340,30119629628,1008572816364,172948835080,440,6640879332,202899757478,412998513596,100760266401,3523734588,42622562466,10542276498,511780399244,994387494860]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r110,lp8cc363e8e5r142,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r138,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r161,lp8cc363e8e5r160],[4,4397037036,1556604940,2738148148,20819755116,42169105992,40,2520493848,18445432498,38723951912,40588643024,3409691583,320339508,3874778406,2520493848,26808889604]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r138,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r162],[4,4397037036,1556604940,2738148148,11654322448,24525649056,11685926516,40,12602469240,18445432498,21080494976,35547655328,10971173127,320339508,3874778406,1260246924]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r110,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r137,lp8cc363e8e5r138,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r152,lp8cc363e8e5r163],[4,4397037036,1556604940,2738148148,51294815616,38961203744,40,18445432498,35516049664,14435554688,33714569880,10971173127,320339508,3874778406,11685926516,1260246924]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r164,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r138,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r165],[4,4397037036,1556604940,2738148148,27541072044,24525649056,40,8401646160,11685926516,18445432498,21080494976,35547655328,10971173127,320339508,3874778406,210041154]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r164,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r138,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r166],[4,4397037036,1556604940,2738148148,27541072044,24525649056,40,4200823080,11685926516,18445432498,21080494976,43949301488,10971173127,320339508,3874778406,105020577]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r55,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r164,lp8cc363e8e5r122,lp8cc363e8e5r113,lp8cc363e8e5r136,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r147,lp8cc363e8e5r150,lp8cc363e8e5r167],[180,197866666620,70047222300,123216666660,578409663560,1800,1255466698440,1274044561660,748488943070,163111038680,423377729960,456547236635,14415277860,7431110816,92809508930,45564445356]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r55,lp8cc363e8e5r134,lp8cc363e8e5r110,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r114,lp8cc363e8e5r137,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r152,lp8cc363e8e5r168],[4,4397037036,1556604940,2738148148,106390343504,28298273916,40,18445432498,7217775748,33714569880,14435554688,10971173127,320339508,3874778406,11685926516,1260246924]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r55,lp8cc363e8e5r134,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r114,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r169,lp8cc363e8e5r170],[20,21985185180,7783024700,13690740740,78835687830,22627192655,200,299595055570,92227162490,48977752315,24217302520,54855865635,1601697540,19373892030,3379752991,2921481629]⟩]
private theorem lp8cc363e8e5k11:FQ.allOk 16 lp8cc363e8e5c11=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c12:List FQ.C:=[⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r114,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r171,lp8cc363e8e5r172],[20,21985185180,7783024700,13690740740,84754983760,137099595540,200,141682309160,92227162490,26732511920,20398350720,54855865635,1601697540,19373892030,3933498148,2367736472]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r134,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r122,lp8cc363e8e5r114,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r169,lp8cc363e8e5r173],[44,48367407396,17122654340,30119629628,495277053260,1215662656952,194078037016,128545191676,440,202899757478,491843962528,120682904397,3523734588,42622562466,3780740772,10081975392]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r134,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r122,lp8cc363e8e5r114,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r174],[4,4397037036,1556604940,2738148148,30322305880,95620959712,21080494976,11685926516,40,8401646160,18445432498,35547655328,10971173127,320339508,3874778406,210041154]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r55,lp8cc363e8e5r134,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r138,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r175],[4,4397037036,1556604940,2738148148,24525649056,15855145528,11685926516,40,4200823080,18445432498,5225349448,43949301488,10971173127,320339508,3874778406,105020577]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r112,lp8cc363e8e5r122,lp8cc363e8e5r144,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r176,lp8cc363e8e5r170],[4,4397037036,1556604940,2738148148,26658658152,64877037312,61558628124,40,12602469240,7005113794,7565540298,10879892200,10971173127,320339508,85957532288,1260246924]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r112,lp8cc363e8e5r122,lp8cc363e8e5r113,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r176,lp8cc363e8e5r172],[4,4397037036,1556604940,2738148148,5040987824,3445154080,37807409316,40,12602469240,838307858,13732346234,9426172528,10971173127,320339508,35547655328,1260246924]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r177,lp8cc363e8e5r110,lp8cc363e8e5r122,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r176,lp8cc363e8e5r173],[4,4397037036,1556604940,2738148148,15778765952,27069629592,3445154080,22028643364,37807407720,40,18445432498,10971173127,320339508,3874778406,85957532288,1260246924]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r122,lp8cc363e8e5r113,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r176,lp8cc363e8e5r174],[4,4397037036,1556604940,2738148148,9241810904,3445154080,42008232396,40,8401646160,15832757774,5225349448,10971173127,320339508,1262103682,35547655328,210041154]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r122,lp8cc363e8e5r113,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r150,lp8cc363e8e5r176,lp8cc363e8e5r175],[4,4397037036,1556604940,2738148148,17643457064,3445154080,50409878556,40,4200823080,15832757774,5225349448,10971173127,320339508,1262103682,43949301488,105020577]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r110,lp8cc363e8e5r149,lp8cc363e8e5r164,lp8cc363e8e5r122,lp8cc363e8e5r136,lp8cc363e8e5r139,lp8cc363e8e5r140,lp8cc363e8e5r147,lp8cc363e8e5r150,lp8cc363e8e5r178],[60,65955555540,23349074100,41072222220,518136586260,15242000845,600,722251868520,160046896895,276681487470,466459275060,139525621835,4805092620,5008395014,58121676090,11391111339]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r121,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r110,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r132,lp8cc363e8e5r125,lp8cc363e8e5r36,lp8cc363e8e5r179,lp8cc363e8e5r152],[12,13191111108,4669814820,8214444444,141700740744,208971850656,51706329632,10342716848,10342716848,120,7561481544,43711962276,51352532201,961018524,110672594988,242030623672,121015311836]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r121,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r110,lp8cc363e8e5r112,lp8cc363e8e5r132,lp8cc363e8e5r125,lp8cc363e8e5r36,lp8cc363e8e5r179,lp8cc363e8e5r152,lp8cc363e8e5r167],[12,13191111108,4669814820,8214444444,122797036884,12373330512,102116206592,22945186088,22945186088,120,43711962276,54503149511,961018524,110672594988,380657785312,133617781076,3780740772]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r121,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r110,lp8cc363e8e5r112,lp8cc363e8e5r136,lp8cc363e8e5r132,lp8cc363e8e5r125,lp8cc363e8e5r36,lp8cc363e8e5r179,lp8cc363e8e5r152,lp8cc363e8e5r169],[12,13191111108,4669814820,8214444444,97362959676,177960160760,35547655328,35547655328,120,43711962276,25434077208,76557470681,961018524,110672594988,443670131512,70605434876,3780740772]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r121,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r110,lp8cc363e8e5r112,lp8cc363e8e5r136,lp8cc363e8e5r132,lp8cc363e8e5r125,lp8cc363e8e5r36,lp8cc363e8e5r179,lp8cc363e8e5r152,lp8cc363e8e5r178],[12,13191111108,4669814820,8214444444,59555551956,266177445440,48150124568,48150124568,120,43711962276,63241484928,79708087991,961018524,110672594988,431067662272,83207904116,3780740772]⟩,⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r121,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r110,lp8cc363e8e5r111,lp8cc363e8e5r123,lp8cc363e8e5r132,lp8cc363e8e5r125,lp8cc363e8e5r128,lp8cc363e8e5r180,lp8cc363e8e5r181,lp8cc363e8e5r145],[36,39573333324,14009444460,24643333332,202364342958,189795929208,31006386720,360,15399117586,530204074392,16718301715,2883055572,186311244044,271039559888,36426635230,7285327046]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r135,lp8cc363e8e5r122,lp8cc363e8e5r185,lp8cc363e8e5r186,lp8cc363e8e5r187,lp8cc363e8e5r188,lp8cc363e8e5r189],[2,778302470,1369074074,16383210116,36244721823,6729614876,1251759459,1251759459,20,1260246924,3874778406,7285327046,2198518518,9870186183,19697191957,1416080047,160169754]⟩]
private theorem lp8cc363e8e5k12:FQ.allOk 16 lp8cc363e8e5c12=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c13:List FQ.C:=[⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r109,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r190,lp8cc363e8e5r191,lp8cc363e8e5r192,lp8cc363e8e5r193,lp8cc363e8e5r194,lp8cc363e8e5r195],[6,6595555554,49149630348,76817776581,15839089144,30335988253,7510556754,60,3780740772,21855981138,27668148747,2667839506,36076572876,2334907410,4107222222,480509262]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r196,lp8cc363e8e5r192,lp8cc363e8e5r197,lp8cc363e8e5r198,lp8cc363e8e5r199,lp8cc363e8e5r36,lp8cc363e8e5r200],[12,13191111108,4669814820,8214444444,559700405464,112766420632,112766420632,120,7561481544,43711962276,98299260696,72153145752,-24189845899,961018524,223439015620,110672594988,307271111352]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r192,lp8cc363e8e5r197,lp8cc363e8e5r198,lp8cc363e8e5r199,lp8cc363e8e5r36,lp8cc363e8e5r201],[4,4397037036,1556604940,2738148148,32766420232,80000000400,3445154080,40,2520493848,14570654092,24051048584,1333919753,320339508,36890864996,36890864996,10342716848]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r192,lp8cc363e8e5r202,lp8cc363e8e5r118,lp8cc363e8e5r203,lp8cc363e8e5r204,lp8cc363e8e5r36],[12,13191111108,4669814820,219314572532,208971850656,51706329632,10342716848,10342716848,120,7561481544,43711962276,72153145752,1416080047,8214444444,961018524,121015311836,110672594988]⟩]
private theorem lp8cc363e8e5k13:FQ.allOk 16 lp8cc363e8e5c13=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c14:List FQ.C:=[⟨[lp8cc363e8e5r107,lp8cc363e8e5r108,lp8cc363e8e5r119,lp8cc363e8e5r120,lp8cc363e8e5r121,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r110,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r205,lp8cc363e8e5r125,lp8cc363e8e5r129,lp8cc363e8e5r36,lp8cc363e8e5r151,lp8cc363e8e5r206,lp8cc363e8e5r207],[4,4397037036,1556604940,2738148148,47233580248,80000000400,3445154080,40,2520493848,14570654092,10342716848,320339508,7361173259,36890864996,10342716848,10342716848,57576298692]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r55,lp8cc363e8e5r134,lp8cc363e8e5r208,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r209,lp8cc363e8e5r122,lp8cc363e8e5r123,lp8cc363e8e5r185,lp8cc363e8e5r186,lp8cc363e8e5r196,lp8cc363e8e5r210,lp8cc363e8e5r211],[4,1556604940,2738148148,56081514089,17680124942,2189814835,40,330679013,14435469028,2189814835,135185064,36620494868,4397037036,36609199764,34956235067,320339508,28131605656]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r208,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r185,lp8cc363e8e5r186,lp8cc363e8e5r132,lp8cc363e8e5r210,lp8cc363e8e5r213],[20,7783024700,13690740740,163832101160,227271105924,260446893188,108099383816,57576298692,57576298692,200,12602469240,72853270460,12915928020,21985185180,143760565932,4910679111,1601697540,121015311836]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r135,lp8cc363e8e5r122,lp8cc363e8e5r186,lp8cc363e8e5r191,lp8cc363e8e5r117,lp8cc363e8e5r214,lp8cc363e8e5r215,lp8cc363e8e5r216,lp8cc363e8e5r217],[6,6595555554,49149630348,43978269410,25853164816,3755278377,3755278377,60,3780740772,11624335218,21855981138,84938738960,1416080047,2334907410,4107222222,30253827959,480509262,30253827959]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r135,lp8cc363e8e5r122,lp8cc363e8e5r186,lp8cc363e8e5r191,lp8cc363e8e5r218,lp8cc363e8e5r219,lp8cc363e8e5r118,lp8cc363e8e5r220,lp8cc363e8e5r217],[6,6595555554,49149630348,43978269410,25853164816,3755278377,3755278377,60,3780740772,11624335218,21855981138,84938738960,1416080047,30253827959,2334907410,4107222222,480509262,30253827959]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r135,lp8cc363e8e5r122,lp8cc363e8e5r186,lp8cc363e8e5r191,lp8cc363e8e5r221,lp8cc363e8e5r219,lp8cc363e8e5r222,lp8cc363e8e5r223,lp8cc363e8e5r217],[6,6595555554,49149630348,43978269410,25853164816,3755278377,3755278377,60,3780740772,11624335218,21855981138,84938738960,1416080047,30253827959,2334907410,4107222222,480509262,30253827959]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r135,lp8cc363e8e5r122,lp8cc363e8e5r185,lp8cc363e8e5r191,lp8cc363e8e5r224,lp8cc363e8e5r225,lp8cc363e8e5r226,lp8cc363e8e5r227,lp8cc363e8e5r217,lp8cc363e8e5r228],[6,49149630348,43978269410,25853164816,3755278377,3755278377,60,3780740772,11624335218,21855981138,6595555554,1416080047,2334907410,4107222222,5897686446,480509262,30253827959,21409152017]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r109,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r190,lp8cc363e8e5r191,lp8cc363e8e5r225,lp8cc363e8e5r226,lp8cc363e8e5r227,lp8cc363e8e5r229,lp8cc363e8e5r230,lp8cc363e8e5r231],[6,49149630348,76817776581,15839089144,30335988253,7510556754,60,3780740772,21855981138,27668148747,2667839506,4107222222,5897686446,480509262,2334907410,6509768532,-6595555554]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r109,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r190,lp8cc363e8e5r191,lp8cc363e8e5r225,lp8cc363e8e5r227,lp8cc363e8e5r229,lp8cc363e8e5r230,lp8cc363e8e5r232,lp8cc363e8e5r233],[6,49149630348,76817776581,15839089144,30335988253,7510556754,60,3780740772,21855981138,27668148747,2667839506,4107222222,480509262,2334907410,6509768532,-3699167928,2198518518]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r148,lp8cc363e8e5r234,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r112,lp8cc363e8e5r190,lp8cc363e8e5r185,lp8cc363e8e5r191,lp8cc363e8e5r225,lp8cc363e8e5r227,lp8cc363e8e5r217,lp8cc363e8e5r229,lp8cc363e8e5r235],[12,98299260696,127596479034,21664102616,35884661837,3755278377,120,7561481544,43711962276,55336297494,1395738216,2832160094,8214444444,961018524,13019537064,4669814820,11795372892]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r186,lp8cc363e8e5r196,lp8cc363e8e5r236,lp8cc363e8e5r237,lp8cc363e8e5r238,lp8cc363e8e5r239,lp8cc363e8e5r117,lp8cc363e8e5r240],[12,13191111108,8214444444,671419913274,216736371630,8796469634,120,7561481544,43711962276,7749556812,151285869868,202269211694,103969950998,195551603542,-111719507810,52627931939,4669814820,961018524]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r55,lp8cc363e8e5r208,lp8cc363e8e5r19,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r186,lp8cc363e8e5r196,lp8cc363e8e5r236,lp8cc363e8e5r238,lp8cc363e8e5r197,lp8cc363e8e5r198,lp8cc363e8e5r241],[12,13191111108,4669814820,8214444444,680216382908,186755133908,225532841264,120,7561481544,43711962276,7749556812,542389076952,211065681328,112766420632,-307271111352,52627931939,961018524,391103207084]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r135,lp8cc363e8e5r186,lp8cc363e8e5r238,lp8cc363e8e5r197,lp8cc363e8e5r198,lp8cc363e8e5r130,lp8cc363e8e5r242],[20,21985185180,7783024700,13690740740,163832101160,227271105924,247530965168,57576298692,57576298692,200,12602469240,184454324980,121775380752,-121015311836,22529352051,1601697540,72853270460,121015311836]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r208,lp8cc363e8e5r19,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r186,lp8cc363e8e5r236,lp8cc363e8e5r238,lp8cc363e8e5r243,lp8cc363e8e5r117,lp8cc363e8e5r214,lp8cc363e8e5r220],[20,21985185180,221408399852,169694807232,260446893188,50523085124,115152597384,200,12602469240,72853270460,12915928020,121775380752,57576298692,-121015311836,22529352051,7783024700,13690740740,1601697540]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r236,lp8cc363e8e5r238,lp8cc363e8e5r192,lp8cc363e8e5r202,lp8cc363e8e5r118,lp8cc363e8e5r203,lp8cc363e8e5r244,lp8cc363e8e5r97],[2,2198518518,778302470,27074097748,15940072294,6462951226,20,1260246924,7285327046,1291592802,3231475613,-4523068415,2979387462,989858077,1369074074,160169754,19614685729,32245457010]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r135,lp8cc363e8e5r186,lp8cc363e8e5r238,lp8cc363e8e5r202,lp8cc363e8e5r118,lp8cc363e8e5r203,lp8cc363e8e5r130,lp8cc363e8e5r242],[20,21985185180,7783024700,163832101160,227271105924,247530965168,57576298692,57576298692,200,12602469240,184454324980,121775380752,-121015311836,22529352051,13690740740,1601697540,72853270460,121015311836]⟩]
private theorem lp8cc363e8e5k14:FQ.allOk 17 lp8cc363e8e5c14=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c15:List FQ.C:=[⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r116,lp8cc363e8e5r212,lp8cc363e8e5r245,lp8cc363e8e5r238,lp8cc363e8e5r246,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r249,lp8cc363e8e5r250],[84,92337777756,57501111108,1995535828328,687304006924,481355663740,840,81801485612,1042789149416,3311217816676,81801485612,2956351055952,-555590656719,32688703740,6727129668,6733018050,46197352758]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r55,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r238,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r150,lp8cc363e8e5r251,lp8cc363e8e5r252,lp8cc363e8e5r253,lp8cc363e8e5r254,lp8cc363e8e5r255],[4,4397037036,2738148148,43445154280,40,18445432498,40000000200,104051048984,-18666080347,1556604940,320339508,3874778406,40000000200,112766420632,189657285828,2520493848,69657283552]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r208,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r150,lp8cc363e8e5r256,lp8cc363e8e5r252,lp8cc363e8e5r253,lp8cc363e8e5r257],[4,4397037036,2738148148,27069629592,3445154080,12602469240,40,18445432498,24051048584,1333919753,1556604940,320339508,3874778406,1260246924,32766420232,19247408268,60752593808]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r238,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r150,lp8cc363e8e5r256,lp8cc363e8e5r258,lp8cc363e8e5r259],[4,4397037036,2738148148,140752595884,27069629592,3445154080,40,18445432498,60752593808,145556236200,-13854228699,1556604940,320339508,3874778406,1260246924,107986175652,48150124568]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r238,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r150,lp8cc363e8e5r260,lp8cc363e8e5r258,lp8cc363e8e5r261,lp8cc363e8e5r262],[4,4397037036,2738148148,27069629592,3445154080,40,18445432498,25564444837,75179938258,-13854228699,1556604940,320339508,3874778406,35188148971,2421728739,22226173374,1260246924]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r12,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r196,lp8cc363e8e5r238,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r150,lp8cc363e8e5r260,lp8cc363e8e5r251,lp8cc363e8e5r258,lp8cc363e8e5r263],[4,4397037036,2738148148,59547601133,40,18445432498,8529221127,36677531524,97406111632,-13854228699,1556604940,320339508,3874778406,36049437491,13230563273,35760988800,1260246924]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r121,lp8cc363e8e5r12,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r238,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r150,lp8cc363e8e5r264,lp8cc363e8e5r14,lp8cc363e8e5r259,lp8cc363e8e5r257],[8,8794074072,5476296296,35286913456,154959013104,80,36890864996,-11685926516,24730244136,18191790375,3113209880,640679016,7749556812,2520493848,43519568800,13519011964,183600991092]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r238,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r150,lp8cc363e8e5r265,lp8cc363e8e5r261,lp8cc363e8e5r251,lp8cc363e8e5r262],[4,4397037036,2738148148,24916981824,4521477964,40,18445432498,24757201924,73565452432,-13854228699,1556604940,320339508,3874778406,34919068000,23840659200,35995391884,1260246924]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r12,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r238,lp8cc363e8e5r266,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r150,lp8cc363e8e5r14,lp8cc363e8e5r263,lp8cc363e8e5r267,lp8cc363e8e5r268],[2,2198518518,1369074074,4942223366,20,9222716249,-6301234620,6759505982,26461078980,-3056496636,778302470,160169754,1937389203,10879892200,630123462,4697283600,15482470854]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r121,lp8cc363e8e5r12,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r238,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r150,lp8cc363e8e5r14,lp8cc363e8e5r263,lp8cc363e8e5r269,lp8cc363e8e5r257],[80,87940740720,54762962960,82488895280,1563109143004,800,368908649960,-184454324980,112112321720,165019138795,31132098800,6406790160,77495568120,300005568360,18445432498,13519011964,1498034611820]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r196,lp8cc363e8e5r245,lp8cc363e8e5r238,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r150,lp8cc363e8e5r270,lp8cc363e8e5r271],[4,4397037036,2738148148,57447242580,148717256008,40,18445432498,145272101928,57447243840,173258274244,140778621712,-26456697939,1556604940,320339508,3874778406,11685926516,2520493848]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r116,lp8cc363e8e5r209,lp8cc363e8e5r212,lp8cc363e8e5r196,lp8cc363e8e5r245,lp8cc363e8e5r238,lp8cc363e8e5r246,lp8cc363e8e5r192,lp8cc363e8e5r272,lp8cc363e8e5r273,lp8cc363e8e5r249],[108,118719999972,42028333380,73929999996,213350935466,2540048547642,1080,46197352758,259164514504,1520785637026,693965967780,1978210647284,166769808988,1829935735216,344752022289,8649166716,21855981138]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r238,lp8cc363e8e5r246,lp8cc363e8e5r192,lp8cc363e8e5r272,lp8cc363e8e5r273,lp8cc363e8e5r150,lp8cc363e8e5r260,lp8cc363e8e5r256],[4,4397037036,1556604940,2738148148,20611687548,3228970392,98807790880,40,18445432498,24757201924,23840659200,73565452432,13854228699,320339508,3874778406,12154732684,1260246924]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r121,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r196,lp8cc363e8e5r245,lp8cc363e8e5r238,lp8cc363e8e5r246,lp8cc363e8e5r266,lp8cc363e8e5r192,lp8cc363e8e5r272,lp8cc363e8e5r273,lp8cc363e8e5r150,lp8cc363e8e5r264],[4,4397037036,1556604940,2738148148,1364280540,40,18445432498,21080494976,9982002524,17343538332,169822356,13688834320,73565452432,13854228699,320339508,3874778406,1260246924]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r196,lp8cc363e8e5r245,lp8cc363e8e5r238,lp8cc363e8e5r192,lp8cc363e8e5r272,lp8cc363e8e5r273,lp8cc363e8e5r150,lp8cc363e8e5r270,lp8cc363e8e5r271],[4,4397037036,1556604940,2738148148,57447242580,148717256008,40,18445432498,145272101928,57447243840,173258274244,140778621712,26456697939,320339508,3874778406,11685926516,2520493848]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r55,lp8cc363e8e5r116,lp8cc363e8e5r209,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r196,lp8cc363e8e5r245,lp8cc363e8e5r238,lp8cc363e8e5r246,lp8cc363e8e5r192,lp8cc363e8e5r189,lp8cc363e8e5r274],[4,4397037036,1556604940,2738148148,1156213308,151549007720,40,2520493848,14570654092,2583185604,38786643668,4655942896,13905136932,26683506092,33237550864,320339508,6292747155]⟩]
private theorem lp8cc363e8e5k15:FQ.allOk 17 lp8cc363e8e5c15=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c16:List FQ.C:=[⟨[lp8cc363e8e5r182,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r208,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r238,lp8cc363e8e5r246,lp8cc363e8e5r275,lp8cc363e8e5r231,lp8cc363e8e5r276],[2,778302470,1369074074,16383210116,28734937806,38060343746,4802111168,1251759459,1251759459,20,1260246924,7285327046,1291592802,-6093703970,7509784017,-2360402166,-2198518518,160169754]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r208,lp8cc363e8e5r19,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r236,lp8cc363e8e5r238,lp8cc363e8e5r246,lp8cc363e8e5r232,lp8cc363e8e5r233,lp8cc363e8e5r276],[2,778302470,1369074074,17634969575,27483178347,38060343746,3550351709,2503518918,20,1260246924,7285327046,1291592802,1251759459,-6093703970,7509784017,-1627562660,732839506,160169754]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r183,lp8cc363e8e5r184,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r208,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r245,lp8cc363e8e5r246,lp8cc363e8e5r277,lp8cc363e8e5r235,lp8cc363e8e5r276],[2,778302470,1369074074,19430062101,25688085821,13685527866,7848963153,1251759459,1251759459,20,1260246924,7285327046,1291592802,3046851985,1416080047,161883648,2198518518,160169754]⟩]
private theorem lp8cc363e8e5k16:FQ.allOk 17 lp8cc363e8e5c16=true:=by decide +kernel
@[reducible] private noncomputable def lp8cc363e8e5c17:List FQ.C:=[⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r208,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r186,lp8cc363e8e5r191,lp8cc363e8e5r117,lp8cc363e8e5r214,lp8cc363e8e5r278,lp8cc363e8e5r216,lp8cc363e8e5r279],[20,21985185180,163832101160,227271105924,260446893188,108099383816,12517594590,12517594590,200,12602469240,72853270460,12915928020,121775380752,45058704102,7783024700,13690740740,30253827959,1601697540,30253827959]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r208,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r186,lp8cc363e8e5r191,lp8cc363e8e5r280,lp8cc363e8e5r219,lp8cc363e8e5r118,lp8cc363e8e5r220,lp8cc363e8e5r279],[20,21985185180,163832101160,227271105924,260446893188,108099383816,12517594590,12517594590,200,12602469240,72853270460,12915928020,121775380752,45058704102,30253827959,7783024700,13690740740,1601697540,30253827959]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r208,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r186,lp8cc363e8e5r191,lp8cc363e8e5r281,lp8cc363e8e5r219,lp8cc363e8e5r222,lp8cc363e8e5r223,lp8cc363e8e5r279],[20,21985185180,163832101160,227271105924,260446893188,108099383816,12517594590,12517594590,200,12602469240,72853270460,12915928020,121775380752,45058704102,30253827959,7783024700,13690740740,1601697540,30253827959]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r146,lp8cc363e8e5r12,lp8cc363e8e5r55,lp8cc363e8e5r208,lp8cc363e8e5r19,lp8cc363e8e5r127,lp8cc363e8e5r116,lp8cc363e8e5r111,lp8cc363e8e5r122,lp8cc363e8e5r212,lp8cc363e8e5r123,lp8cc363e8e5r185,lp8cc363e8e5r191,lp8cc363e8e5r282,lp8cc363e8e5r283,lp8cc363e8e5r226,lp8cc363e8e5r284,lp8cc363e8e5r279],[3,24574815174,34553610780,34591900028,16523537500,720276960,720276960,30,1890370386,10927990569,1165814384,2314724457,3297777777,6990278061,1167453705,2053611111,20638195107,240254631,4422337971]⟩,⟨[lp8cc363e8e5r182,lp8cc363e8e5r108,lp8cc363e8e5r184,lp8cc363e8e5r121,lp8cc363e8e5r12,lp8cc363e8e5r116,lp8cc363e8e5r122,lp8cc363e8e5r285,lp8cc363e8e5r238,lp8cc363e8e5r192,lp8cc363e8e5r247,lp8cc363e8e5r117,lp8cc363e8e5r248,lp8cc363e8e5r150,lp8cc363e8e5r14,lp8cc363e8e5r263,lp8cc363e8e5r97,lp8cc363e8e5r286],[4,4397037036,2738148148,17643456728,77479506552,40,18445432498,98560001528,85957532288,195966113160,-13854228699,1556604940,320339508,3874778406,21759784400,1260246924,183600991092,98560001528]⟩]
private theorem lp8cc363e8e5k17:FQ.allOk 18 lp8cc363e8e5c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF6463x69p2r0:Rules53 .f 64 ⟨20000000100,20000000100,861288520,1251759459,10556636002,-11808395062,-1333919753,0,1099259259,20000000120,630123462,3642663523,-6012762146,10,389151235,684537037,80084877⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp8cc363e8e5k10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hK h.cz h.pay.pos h.pay.pole.1 ue erz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.pos um ut ez az hz.hw t0 y0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor un ez ezr az hz.hw t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz um ezr erz az t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez t0 y0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp8cc363e8e5k0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp8cc363e8e5k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d2x0
     ·rcases step53 a (23) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (5) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz ut ez erz t0 y0 d1x0 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.pay.floor ut az t0 y0 d1x0 d2x0 d3x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lp8cc363e8e5k4 0 h.q.he.2 h.q.hv.1 h.limit ez d3x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor ut ez hz.hw t0 y0 d1x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez hz.hw t0 y0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ez az hz.hw t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit re ut ez hz.hw t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit re ut ez hz.hw t0 y0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz h.limit re ut ue ez t0 y0 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ez erz az t0 y0 d1x0 d1x2 d1x3
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp8cc363e8e5k0 0 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp8cc363e8e5k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut ez erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ez hz.hw t0 y0 d1x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp8cc363e8e5k0 0 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp8cc363e8e5k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.cz h.limit h.pay.pole.1 ut ezr t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz h.limit h.pay.pole.1 ut ue t0 y0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.cz ut t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue t0 y0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit re ut ez t0 y0 d0x0 d1x0 d1x3
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact False.elim (FQ.f6 lp8cc363e8e5k5 0 h.q.hv.1 ez kwz tf d0x0)
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp8cc363e8e5k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.cz h.pay.pos h.pay.pole.1 ut uk kwz y0 d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp8cc363e8e5k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos y0 d0x0 d1x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp8cc363e8e5k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hK h.cz h.pay.pos h.pay.pole.1 y0 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.cz h.pay.pos h.pay.pole.1 ay y0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp8cc363e8e5k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hK h.cz h.pay.pos h.pay.pole.1 y0 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp8cc363e8e5k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 tf y0 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 tf y0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 tf y0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 tf y0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ez tf y0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ez tf y0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact False.elim (FQ.f1 lp8cc363e8e5k0 1 d2x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.cz h.pay.pos uk tf y0 d0x0 d2x0 d2x2 d3x2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 1 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k12 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut cm hg gr hw z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp8cc363e8e5k17 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp8cc363e8e5k17 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp8cc363e8e5k17 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut hg hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k13 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.hK h.cz h.pay.pos h.pay.pole.1 ur hs g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp8cc363e8e5k17 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av uk cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 6 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut cm hs lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp8cc363e8e5k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 7 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.hK h.cz h.pay.pos h.pay.pole.1 ur hs xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 8 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.hK h.cz h.pay.pos h.pay.pole.1 ur hs xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 9 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 ur cm hs xmu y d0x0 d1x0 d2x1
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
   ·exact False.elim (FQ.f8 lp8cc363e8e5k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp8cc363e8e5k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 10 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av hg ie la high.eq wax0 wax1 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 k (35) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k13 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k13 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp8cc363e8e5k7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av la high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp8cc363e8e5k13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k14 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp8cc363e8e5k0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lp8cc363e8e5k6 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
      ·rcases step53 p (158) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp8cc363e8e5k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d3x0)
       ·rcases step53 k (53) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 1 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 2 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.q.ha h.cz ut g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d4x0
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact False.elim (FQ.f1 lp8cc363e8e5k0 0 d0x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 4 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x1 d2x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 5 ζ h.q.hc h.q.hX h.q.hi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d1x0 d2x3
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact False.elim (FQ.f1 lp8cc363e8e5k0 0 d0x0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·exact False.elim (FQ.f8 lp8cc363e8e5k7 3 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d4x0
       ·exact False.elim (FQ.f3 lp8cc363e8e5k2 1 h.q.he.2 d0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 7 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x1 d2x2 d2x3
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 r (44) with d4x0|d4x0
        ·rcases step53 a (2) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
          ·exact False.elim (FQ.f2 lp8cc363e8e5k1 0 ay d2x1 d6x0)
          ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
           ·exact False.elim (FQ.f5 lp8cc363e8e5k4 1 h.q.he.2 hg lm d2x1 d3x0 d7x0)
           ·exact False.elim (FQ.f4 lp8cc363e8e5k3 0 h.q.hi d0x1 d1x0 d4x0 d7x0)
         ·exact False.elim (FQ.f6 lp8cc363e8e5k5 1 hg lm d0x1 d1x0 d3x0 d4x0 d5x0)
        ·rcases step53 p (154) with d5x0|d5x0
         ·rcases step53 a (4) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lp8cc363e8e5k8 1 h.q.he.2 high.eq g0x0 wax0 d1x0 d2x3 d3x0 d4x0 d5x0 d6x0)
          ·rcases splitGap53 h.q.hp (by decide) (22) with d7x0|d7x0
           ·exact False.elim (FQ.f6 lp8cc363e8e5k5 2 h.q.he.2 hg high.eq high.w5 d3x0 d6x0 d7x0)
           ·rcases step53 r (46) with d8x0|d8x0
            ·exact False.elim (FQ.f4 lp8cc363e8e5k3 1 h.q.hi d0x1 d1x0 d7x0 d8x0)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d9x0|d9x0
             ·exact False.elim (FQ.f10 lp8cc363e8e5k9 0 ay high.eq g0x0 wax0 d1x0 d2x3 d3x0 d5x0 d7x0 d8x0 d9x0)
             ·rcases step53 e (0) with d10x0|d10x0
              ·exact False.elim (FQ.f3 lp8cc363e8e5k2 2 h.q.hi d0x1 d1x0 d10x0)
              ·rcases step53 k (54) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lp8cc363e8e5k7 4 ya high.eq high.w5 g0x0 wax0 d3x0 d9x0 d10x0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 8 ζ h.q.hc h.q.hX h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x3 d10x0 d11x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp8cc363e8e5k17 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x3 d4x0 d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact False.elim (FQ.f3 lp8cc363e8e5k2 2 h.q.hi d0x1 d1x0 d7x0)
           ·rcases step53 k (53) with d8x0|d8x0
            ·exact False.elim (FQ.f6 lp8cc363e8e5k5 3 high.w5 g0x0 wax0 d3x0 d4x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x3 d5x0 d8x0
       ·exact False.elim (FQ.f3 lp8cc363e8e5k2 1 h.q.he.2 d0x1 d1x0 d3x0)
     ·exact False.elim (FQ.f6 lp8cc363e8e5k5 4 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k15 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k16 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k16 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp8cc363e8e5k16 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av lm high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF6463x69p2r0

section ProofsLocalPay72PriceProofF6463x73tr10
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp57da838d24r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp57da838d24r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp57da838d24r2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def lp57da838d24r3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def lp57da838d24r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp57da838d24r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp57da838d24r6:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp57da838d24r7:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp57da838d24r8:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp57da838d24r9:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp57da838d24r10:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp57da838d24r11:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp57da838d24r12:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp57da838d24r13:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp57da838d24r14:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp57da838d24r15:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp57da838d24r16:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def lp57da838d24r17:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp57da838d24r18:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lp57da838d24r19:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp57da838d24r20:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def lp57da838d24r21:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp57da838d24r22:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp57da838d24r23:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def lp57da838d24r24:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lp57da838d24r25:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp57da838d24r26:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp57da838d24r27:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp57da838d24r28:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def lp57da838d24r29:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp57da838d24r30:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 20))
private noncomputable def lp57da838d24r31:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp57da838d24r32:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp57da838d24r33:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp57da838d24r34:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp57da838d24r35:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp57da838d24r36:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp57da838d24r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp57da838d24r38:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def lp57da838d24r39:FQ.R:=.eq (.v 3) (.sub (.v 6) (.v 4))
private noncomputable def lp57da838d24r40:FQ.R:=.le (.v 7) (.mul (3) (.k 64))
private noncomputable def lp57da838d24r41:FQ.R:=.le (.sub (.mul (4) (.v 5)) (.mul (2) (.add (.v 6) (.v 1)))) (.v 7)
private noncomputable def lp57da838d24r42:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def lp57da838d24r43:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp57da838d24r44:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lp57da838d24r45:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp57da838d24r46:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp57da838d24r47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def lp57da838d24r48:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def lp57da838d24r49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def lp57da838d24r50:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def lp57da838d24r51:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lp57da838d24r52:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lp57da838d24r53:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def lp57da838d24r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 64))
private noncomputable def lp57da838d24r55:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lp57da838d24r56:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp57da838d24r57:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def lp57da838d24r58:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp57da838d24r59:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def lp57da838d24r60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 64))
private noncomputable def lp57da838d24r61:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp57da838d24r62:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp57da838d24r63:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lp57da838d24r64:FQ.R:=.le (.v 8) (.k 158)
private noncomputable def lp57da838d24r65:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp57da838d24r66:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def lp57da838d24r67:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 1))) (.mul (6) (.k 64))
private noncomputable def lp57da838d24r68:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 5)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 6))) (.k 31)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 6))))) (.mul (2) (.v 8))
private noncomputable def lp57da838d24r69:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp57da838d24r70:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 5)
private noncomputable def lp57da838d24r71:FQ.R:=.le (.v 8) (.k 194)
private noncomputable def lp57da838d24r72:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (38717187836) (.sub (.v 0) (.v 1))) (.mul (36038145641) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (8026177800) (.v 3))) (.mul (24730493703) (.sub (.v 4) (.v 5)))) (.mul (-32756671103) (.v 6))) (.mul (-1650618020) (.sub (.v 7) (.v 5)))) (.mul (8087457806) (.v 8))) (.mul (732259644) (.v 9))) (.mul (3265364244) (.v 10))) (.mul (10) (.v 11))) (.mul (1132126749) (.v 12))) (.mul (449303211) (.v 13))) (.k 0)
private noncomputable def lp57da838d24r73:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp57da838d24r74:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp57da838d24r75:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp57da838d24r76:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp57da838d24r77:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp57da838d24r78:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp57da838d24r79:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp57da838d24r80:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp57da838d24r81:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp57da838d24r82:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp57da838d24r83:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp57da838d24r84:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp57da838d24r85:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp57da838d24r86:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def lp57da838d24r87:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp57da838d24r88:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp57da838d24r89:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp57da838d24r90:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp57da838d24r91:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp57da838d24r92:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp57da838d24r93:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 2)))
private noncomputable def lp57da838d24r94:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp57da838d24r95:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp57da838d24r96:FQ.R:=.le (.mul (64) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp57da838d24r97:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp57da838d24r98:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp57da838d24r99:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp57da838d24r100:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lp57da838d24r101:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp57da838d24r102:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp57da838d24r103:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp57da838d24r104:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp57da838d24r105:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp57da838d24r106:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp57da838d24r107:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp57da838d24r108:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp57da838d24r109:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp57da838d24r110:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def lp57da838d24r111:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp57da838d24r112:FQ.R:=.le (.k 64) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp57da838d24r113:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp57da838d24r114:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lp57da838d24r115:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp57da838d24r116:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp57da838d24r117:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lp57da838d24r118:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp57da838d24r119:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp57da838d24r120:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp57da838d24r121:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp57da838d24r122:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp57da838d24r123:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lp57da838d24r124:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp57da838d24r125:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp57da838d24r126:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp57da838d24r127:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp57da838d24r128:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp57da838d24r129:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp57da838d24r130:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp57da838d24r131:FQ.R:=.le (.v 14) (.mul (2) (.v 4))
private noncomputable def lp57da838d24r132:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp57da838d24r133:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp57da838d24r134:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lp57da838d24r135:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp57da838d24r136:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp57da838d24r137:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def lp57da838d24r138:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp57da838d24r139:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp57da838d24r140:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp57da838d24r141:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp57da838d24r142:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp57da838d24r143:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp57da838d24r144:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def lp57da838d24r145:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (38717187836) (.sub (.v 0) (.v 1))) (.mul (36038145641) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (8026177800) (.v 3))) (.mul (24730493703) (.sub (.v 4) (.v 5)))) (.mul (-32756671103) (.v 6))) (.mul (-1650618020) (.sub (.v 7) (.v 5)))) (.mul (8087457806) (.v 8))) (.mul (30995242319) (.v 6))) (.mul (732259644) (.v 9))) (.mul (3265364244) (.v 10))) (.mul (-18007603139) (.v 11))) (.mul (10) (.v 12))) (.mul (1132126749) (.v 13))) (.mul (449303211) (.v 14))) (.k 0)
private noncomputable def lp57da838d24r146:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def lp57da838d24r147:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp57da838d24r148:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lp57da838d24r149:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lp57da838d24r150:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 14)
private noncomputable def lp57da838d24r151:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp57da838d24r152:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp57da838d24r153:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp57da838d24r154:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def lp57da838d24r155:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp57da838d24r156:FQ.R:=.le (.mul (-15) (.k 64)) (.v 14)
private noncomputable def lp57da838d24r157:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp57da838d24r158:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lp57da838d24r159:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def lp57da838d24r160:FQ.R:=.le (.mul (6) (.k 64)) (.v 14)
private noncomputable def lp57da838d24r161:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp57da838d24r162:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def lp57da838d24r163:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def lp57da838d24r164:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp57da838d24r165:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def lp57da838d24r166:FQ.R:=.le (.mul (30) (.k 64)) (.v 14)
private noncomputable def lp57da838d24r167:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp57da838d24r168:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp57da838d24r169:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp57da838d24r170:FQ.R:=.le (.add (.v 15) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp57da838d24r171:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def lp57da838d24r172:FQ.R:=.le (.mul (-10) (.k 64)) (.v 14)
private noncomputable def lp57da838d24r173:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lp57da838d24r174:FQ.R:=.le (.v 15) (.mul (2) (.k 64))
private noncomputable def lp57da838d24r175:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def lp57da838d24r176:FQ.R:=.le (.v 15) (.mul (3) (.k 64))
private noncomputable def lp57da838d24r177:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 15))
private noncomputable def lp57da838d24r178:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def lp57da838d24r179:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp57da838d24r180:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp57da838d24r181:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 13)
private noncomputable def lp57da838d24r182:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def lp57da838d24r183:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 15))) (.v 14)
private noncomputable def lp57da838d24r184:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def lp57da838d24r185:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp57da838d24r186:FQ.R:=.le (.mul (4) (.v 11)) (.v 15)
private noncomputable def lp57da838d24r187:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp57da838d24r188:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lp57da838d24r189:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp57da838d24r190:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lp57da838d24r191:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lp57da838d24r192:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp57da838d24r193:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lp57da838d24r194:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def lp57da838d24r195:FQ.R:=.le (.mul (0) (.k 64)) (.v 14)
private noncomputable def lp57da838d24r196:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def lp57da838d24r197:FQ.R:=.le (.mul (-13) (.k 64)) (.v 14)
private noncomputable def lp57da838d24r198:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def lp57da838d24r199:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def lp57da838d24r200:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp57da838d24r201:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp57da838d24r202:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def lp57da838d24r203:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def lp57da838d24r204:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def lp57da838d24r205:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def lp57da838d24r206:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def lp57da838d24r207:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp57da838d24r208:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lp57da838d24r209:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp57da838d24r210:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def lp57da838d24r211:FQ.R:=.le (.mul (-12) (.k 64)) (.v 14)
private noncomputable def lp57da838d24r212:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lp57da838d24r213:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lp57da838d24r214:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lp57da838d24r215:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def lp57da838d24r216:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def lp57da838d24r217:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lp57da838d24r218:FQ.R:=.le (.v 9) (.k 185)
private noncomputable def lp57da838d24r219:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lp57da838d24r220:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lp57da838d24r221:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp57da838d24r222:FQ.R:=.le (.add (.k 185) (.k 1)) (.v 9)
private noncomputable def lp57da838d24r223:FQ.R:=.le (.v 9) (.k 194)
private noncomputable def lp57da838d24r224:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 9)
private noncomputable def lp57da838d24r225:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp57da838d24r226:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def lp57da838d24r227:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lp57da838d24r228:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp57da838d24r229:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp57da838d24r230:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp57da838d24r231:FQ.R:=.le (.mul (-9) (.k 64)) (.v 14)
private noncomputable def lp57da838d24r232:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp57da838d24r233:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lp57da838d24r234:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def lp57da838d24r235:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def lp57da838d24r236:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def lp57da838d24r237:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp57da838d24r238:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def lp57da838d24r239:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def lp57da838d24r240:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp57da838d24r241:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp57da838d24r242:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def lp57da838d24r243:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 16))) (.v 14)
@[reducible] private noncomputable def lp57da838d24c0:List FQ.C:=[⟨[lp57da838d24r0,lp57da838d24r1],[1,1]⟩,⟨[lp57da838d24r1,lp57da838d24r0],[1,1]⟩,⟨[lp57da838d24r2,lp57da838d24r3],[1,1]⟩]
private theorem lp57da838d24k0:FQ.allOk 1 lp57da838d24c0=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c1:List FQ.C:=[⟨[lp57da838d24r0,lp57da838d24r4,lp57da838d24r5],[1,2,1]⟩]
private theorem lp57da838d24k1:FQ.allOk 2 lp57da838d24c1=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c2:List FQ.C:=[⟨[lp57da838d24r6,lp57da838d24r7],[1,1]⟩,⟨[lp57da838d24r8,lp57da838d24r9,lp57da838d24r4,lp57da838d24r10],[3,1,1,2]⟩]
private theorem lp57da838d24k2:FQ.allOk 3 lp57da838d24c2=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c3:List FQ.C:=[⟨[lp57da838d24r8,lp57da838d24r11,lp57da838d24r12,lp57da838d24r13,lp57da838d24r14],[3,2,1,1,2]⟩]
private theorem lp57da838d24k3:FQ.allOk 4 lp57da838d24c3=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c4:List FQ.C:=[⟨[lp57da838d24r15,lp57da838d24r16,lp57da838d24r17,lp57da838d24r18,lp57da838d24r19,lp57da838d24r20],[2,2,-1,1,1,4]⟩]
private theorem lp57da838d24k4:FQ.allOk 5 lp57da838d24c4=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c5:List FQ.C:=[⟨[lp57da838d24r15,lp57da838d24r21,lp57da838d24r22,lp57da838d24r23,lp57da838d24r24],[4,4,4,1,4]⟩,⟨[lp57da838d24r8,lp57da838d24r25,lp57da838d24r26,lp57da838d24r27,lp57da838d24r28,lp57da838d24r29,lp57da838d24r30],[5,3,3,3,4,1,6]⟩,⟨[lp57da838d24r8,lp57da838d24r25,lp57da838d24r31,lp57da838d24r32,lp57da838d24r33,lp57da838d24r34],[2,1,1,1,-3,1]⟩]
private theorem lp57da838d24k5:FQ.allOk 6 lp57da838d24c5=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c6:List FQ.C:=[⟨[lp57da838d24r15,lp57da838d24r35,lp57da838d24r36,lp57da838d24r37,lp57da838d24r38,lp57da838d24r39,lp57da838d24r40,lp57da838d24r41,lp57da838d24r42],[16,8,2,2,4,-2,1,1,6]⟩,⟨[lp57da838d24r15,lp57da838d24r35,lp57da838d24r36,lp57da838d24r27,lp57da838d24r43,lp57da838d24r44,lp57da838d24r45,lp57da838d24r46,lp57da838d24r47],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp57da838d24r15,lp57da838d24r35,lp57da838d24r36,lp57da838d24r27,lp57da838d24r43,lp57da838d24r44,lp57da838d24r45,lp57da838d24r46,lp57da838d24r48],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp57da838d24r15,lp57da838d24r35,lp57da838d24r36,lp57da838d24r27,lp57da838d24r43,lp57da838d24r44,lp57da838d24r46,lp57da838d24r49,lp57da838d24r50],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp57da838d24r51,lp57da838d24r52,lp57da838d24r53,lp57da838d24r54,lp57da838d24r55,lp57da838d24r56,lp57da838d24r13,lp57da838d24r57],[12,36,24,-9,4,4,28,36]⟩]
private theorem lp57da838d24k6:FQ.allOk 8 lp57da838d24c6=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c7:List FQ.C:=[⟨[lp57da838d24r8,lp57da838d24r25,lp57da838d24r26,lp57da838d24r58,lp57da838d24r59,lp57da838d24r60,lp57da838d24r61,lp57da838d24r62,lp57da838d24r63,lp57da838d24r64],[20,42,42,25,50,-10,15,1,5,2]⟩,⟨[lp57da838d24r8,lp57da838d24r65,lp57da838d24r66,lp57da838d24r67,lp57da838d24r68,lp57da838d24r56,lp57da838d24r69,lp57da838d24r70,lp57da838d24r71,lp57da838d24r13],[80,20,40,5,2,40,4,100,4,40]⟩]
private theorem lp57da838d24k7:FQ.allOk 9 lp57da838d24c7=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c8:List FQ.C:=[⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r15,lp57da838d24r74,lp57da838d24r75,lp57da838d24r76,lp57da838d24r77,lp57da838d24r78,lp57da838d24r79,lp57da838d24r80,lp57da838d24r81,lp57da838d24r82,lp57da838d24r83,lp57da838d24r84,lp57da838d24r85],[1,8087457806,13604677218,80,2679042195,10,732259644,16853931728,3265364244,12756672603,10323203160,9676795340,-8026177480,1132126749,449303211]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r87,lp57da838d24r15,lp57da838d24r88,lp57da838d24r75,lp57da838d24r76,lp57da838d24r77,lp57da838d24r79,lp57da838d24r89,lp57da838d24r90,lp57da838d24r91,lp57da838d24r92,lp57da838d24r93],[4,32349831224,4528506996,131026684412,13125896552,38707183280,10716168780,40,2929038576,46159751366,92319502732,1797212844,159999988000,33098294390,4961152419]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r87,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r76,lp57da838d24r77,lp57da838d24r79,lp57da838d24r90,lp57da838d24r91,lp57da838d24r92,lp57da838d24r95,lp57da838d24r96],[6,48524746836,6792760494,38707180880,174242352096,3279338470,19353591640,60,4393557864,69239627049,2695819266,162585615440,49647441585,157832845738,32016482806]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r87,lp57da838d24r15,lp57da838d24r88,lp57da838d24r75,lp57da838d24r76,lp57da838d24r77,lp57da838d24r89,lp57da838d24r90,lp57da838d24r91,lp57da838d24r97,lp57da838d24r98,lp57da838d24r93],[4,32349831224,4528506996,131026684412,13125896552,38707183280,10716168780,40,2929038576,92319502732,1797212844,159999988000,66196588780,13061456976,4961152419]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r87,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r76,lp57da838d24r77,lp57da838d24r90,lp57da838d24r91,lp57da838d24r97,lp57da838d24r95,lp57da838d24r98,lp57da838d24r96],[3,24262373418,3396380247,19353590440,87121176048,1639669235,9676795820,30,2196778932,1347909633,81292807720,49647441585,78916422869,9796092732,16008241403]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r75,lp57da838d24r76,lp57da838d24r77,lp57da838d24r99,lp57da838d24r100,lp57da838d24r90,lp57da838d24r101,lp57da838d24r102,lp57da838d24r97,lp57da838d24r103,lp57da838d24r104],[4,32349831224,4528506996,144152582564,10716168780,40,2929038576,13061456976,4961152419,1797212844,159999988000,65513343006,92319502732,131026684412,157832845738]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r75,lp57da838d24r76,lp57da838d24r77,lp57da838d24r99,lp57da838d24r105,lp57da838d24r100,lp57da838d24r90,lp57da838d24r101,lp57da838d24r97,lp57da838d24r103,lp57da838d24r106],[4,32349831224,4528506996,105445399284,10716168780,40,2929038576,13061456976,38707183280,4961152419,1797212844,-9733881292,92319502732,131026684412,92319502732]⟩]
private theorem lp57da838d24k8:FQ.allOk 14 lp57da838d24c8=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c9:List FQ.C:=[⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r36,lp57da838d24r107,lp57da838d24r75,lp57da838d24r76,lp57da838d24r77,lp57da838d24r108,lp57da838d24r79,lp57da838d24r109,lp57da838d24r110,lp57da838d24r111,lp57da838d24r112,lp57da838d24r113,lp57da838d24r114],[2,16174915612,2264253498,859711960727,897278488204,5358084390,20,1464519288,33098294390,6530728488,42433466523,23079875683,250152348470,42085382468,898606422,23079875683]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r115,lp57da838d24r15,lp57da838d24r36,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r117,lp57da838d24r118,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r119,lp57da838d24r120],[2,16174915612,2264253498,49034003154,28068850451,141772100280,12095981023,5358084390,20,7322596440,4773384583,107224748920,10570823982,898606422,48046524,1416472764]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r87,lp57da838d24r15,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r99,lp57da838d24r78,lp57da838d24r109,lp57da838d24r81,lp57da838d24r112,lp57da838d24r113,lp57da838d24r122,lp57da838d24r123],[1,8087457806,1132126749,7293520606,1162844711,2679042195,10,20660690480,3265364244,8434682803,8485438514,15757279243,6484178206,449303211,244086548,24321988700]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r36,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r99,lp57da838d24r79,lp57da838d24r81,lp57da838d24r82,lp57da838d24r111,lp57da838d24r112,lp57da838d24r113,lp57da838d24r124],[2,16174915612,2264253498,5274,29058901092,5358084390,20,7322596440,320218411,6210510077,16869365606,44982678380,18306491900,3248227542,898606422,732259644]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r115,lp57da838d24r15,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r79,lp57da838d24r82,lp57da838d24r111,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r125],[2,16174915612,2264253498,18422233434,5274,16869365606,5358084390,20,7322596440,23079875683,47322593440,15966576840,3248227542,898606422,16549147195,732259644]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r79,lp57da838d24r81,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r69,lp57da838d24r126],[2,16174915612,2264253498,5274,25513346006,5358084390,20,7322596440,17078663203,6001212480,33998784520,3248227542,898606422,10547934715,3545555886,732259644]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r79,lp57da838d24r117,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r127,lp57da838d24r69,lp57da838d24r128],[22,177924071732,24906788478,32538919014,343191729466,58938928290,220,199867720193,36007274880,421996329560,35730502962,9884670642,128029706825,3427306794,50136436236,4627549290]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r79,lp57da838d24r81,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r69,lp57da838d24r129],[2,16174915612,2264253498,5274,25513346006,5358084390,20,4881730960,17078663203,6001212480,33998784520,3248227542,898606422,10547934715,1104690406,122043274]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r79,lp57da838d24r81,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r69,lp57da838d24r130],[2,16174915612,2264253498,5274,30395076966,5358084390,20,2440865480,21960394163,1119481520,38880515480,3248227542,898606422,15429665675,1104690406,61021637]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r36,lp57da838d24r75,lp57da838d24r76,lp57da838d24r99,lp57da838d24r78,lp57da838d24r81,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r127,lp57da838d24r131,lp57da838d24r125],[17,137486782702,19246154733,267274818089,250661966302,45543717315,170,55511192148,304486735731,348422311171,127892540340,27609934107,7638154587,5125817588,164758421500,1098389386]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r115,lp57da838d24r15,lp57da838d24r36,lp57da838d24r75,lp57da838d24r76,lp57da838d24r99,lp57da838d24r78,lp57da838d24r81,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r131,lp57da838d24r126],[1,8087457806,1132126749,10983895060,3661300857,25513346006,2679042195,10,3265364244,8434682803,15757279243,16999392260,1624113771,449303211,3661298220,366129822]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r36,lp57da838d24r75,lp57da838d24r76,lp57da838d24r99,lp57da838d24r78,lp57da838d24r81,lp57da838d24r82,lp57da838d24r111,lp57da838d24r112,lp57da838d24r113,lp57da838d24r127,lp57da838d24r128],[1,8087457806,1132126749,3661300857,5376204996,2679042195,10,3265364244,15757279243,19418577463,3269523535,13729868725,1624113771,449303211,183064911,183064911]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r36,lp57da838d24r75,lp57da838d24r76,lp57da838d24r99,lp57da838d24r78,lp57da838d24r81,lp57da838d24r82,lp57da838d24r111,lp57da838d24r112,lp57da838d24r113,lp57da838d24r131,lp57da838d24r129],[1,8087457806,1132126749,2440868117,1104690406,2679042195,10,3265364244,8434682803,15757279243,4795064460,12204327800,1624113771,449303211,2440865480,61021637]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r36,lp57da838d24r75,lp57da838d24r76,lp57da838d24r99,lp57da838d24r78,lp57da838d24r81,lp57da838d24r82,lp57da838d24r111,lp57da838d24r112,lp57da838d24r113,lp57da838d24r131,lp57da838d24r130],[2,16174915612,2264253498,2440870754,2209380812,5358084390,20,6530728488,16869365606,31514558486,9590128920,29290386560,3248227542,898606422,2440865480,61021637]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r36,lp57da838d24r132,lp57da838d24r75,lp57da838d24r76,lp57da838d24r133,lp57da838d24r79,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r134,lp57da838d24r135],[2,16174915612,2264253498,3674,2642771120,1600,5358084390,20,20530661426,23079875683,41321382560,3248227542,898606422,16549147195,10983893860,732259644]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r115,lp57da838d24r15,lp57da838d24r36,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r79,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r125],[2,16174915612,2264253498,34388810274,5274,31933153680,16869365606,5358084390,20,7322596440,23079875683,63289170280,3248227542,898606422,16549147195,732259644]⟩]
private theorem lp57da838d24k9:FQ.allOk 15 lp57da838d24c9=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c10:List FQ.C:=[⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r133,lp57da838d24r79,lp57da838d24r80,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r91,lp57da838d24r126],[1,8087457806,1132126749,10983895060,2679042195,10,3661298220,4773381546,11539936523,2637,16999392260,1624113771,449303211,8274572279,6001212480,366129822]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r79,lp57da838d24r80,lp57da838d24r82,lp57da838d24r111,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r136,lp57da838d24r91,lp57da838d24r128],[11,88962035866,12453394239,162346148006,29469464145,110,121447354423,10983923667,197395582336,18888118284,17865251481,4942335321,85528347739,1098389466,45208802328,2929038576]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r133,lp57da838d24r79,lp57da838d24r80,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r91,lp57da838d24r129],[1,8087457806,1132126749,12204327800,2679042195,10,2440865480,3552948806,11539936523,2637,16999392260,1624113771,449303211,8274572279,6001212480,61021637]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r133,lp57da838d24r79,lp57da838d24r80,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r91,lp57da838d24r130],[2,16174915612,2264253498,29290386560,5358084390,20,2440865480,2224166652,23079873046,5274,38880515480,3248227542,898606422,16549144558,2238963040,61021637]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r75,lp57da838d24r76,lp57da838d24r99,lp57da838d24r112,lp57da838d24r113,lp57da838d24r136,lp57da838d24r104,lp57da838d24r101,lp57da838d24r137,lp57da838d24r97,lp57da838d24r103,lp57da838d24r138],[1,8087457806,1132126749,20660693117,2679042195,10,3265364244,1624113771,449303211,366129822,12290993500,39999997000,29290385760,23079875683,30926021993,62047057263]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r115,lp57da838d24r15,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r99,lp57da838d24r78,lp57da838d24r81,lp57da838d24r112,lp57da838d24r113,lp57da838d24r139,lp57da838d24r125],[1,8087457806,1132126749,9211116717,31644587777,16417971223,2679042195,10,3661298220,3265364244,24242717757,23661296720,1624113771,449303211,31644585140,366129822]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r36,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r99,lp57da838d24r78,lp57da838d24r81,lp57da838d24r112,lp57da838d24r113,lp57da838d24r139,lp57da838d24r126],[1,8087457806,1132126749,16999394897,3545555886,10983895060,2679042195,10,3661298220,3265364244,20465677203,21772776443,1624113771,449303211,16999392260,366129822]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r115,lp57da838d24r15,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r99,lp57da838d24r78,lp57da838d24r117,lp57da838d24r81,lp57da838d24r112,lp57da838d24r113,lp57da838d24r139,lp57da838d24r128],[1,8087457806,1132126749,57871167,20660693117,10926023893,2679042195,10,3265364244,38887910637,10983894660,14508051170,1624113771,449303211,31644585140,366129822]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r99,lp57da838d24r78,lp57da838d24r80,lp57da838d24r81,lp57da838d24r112,lp57da838d24r113,lp57da838d24r139,lp57da838d24r129],[1,8087457806,1132126749,16447049694,12204327800,2679042195,10,2440865480,3265364244,17472466520,552345203,19999998500,1624113771,449303211,16999392260,61021637]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r99,lp57da838d24r78,lp57da838d24r80,lp57da838d24r81,lp57da838d24r112,lp57da838d24r113,lp57da838d24r139,lp57da838d24r130],[2,16174915612,2264253498,37775830348,29290386560,5358084390,20,2440865480,6530728488,34944933040,1104690406,39999997000,3248227542,898606422,38880515480,61021637]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r36,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r79,lp57da838d24r81,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r126],[2,16174915612,2264253498,5274,7091111772,21967790120,5358084390,20,7322596440,13533107317,9546768366,33998784520,3248227542,898606422,7002378829,732259644]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r115,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r79,lp57da838d24r80,lp57da838d24r82,lp57da838d24r111,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r140,lp57da838d24r128],[5,40437289030,5660633745,3035342685,78786383030,13395210975,50,57699682615,13185,99999992500,3303459900,8120568855,2246516055,41372861395,549194733,1281454377]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r36,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r79,lp57da838d24r81,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r129],[2,16174915612,2264253498,5274,2209380812,24408655600,5358084390,20,4881730960,15973972797,7105902886,33998784520,3248227542,898606422,9443244309,122043274]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r15,lp57da838d24r36,lp57da838d24r116,lp57da838d24r75,lp57da838d24r76,lp57da838d24r121,lp57da838d24r79,lp57da838d24r81,lp57da838d24r82,lp57da838d24r112,lp57da838d24r113,lp57da838d24r92,lp57da838d24r130],[2,16174915612,2264253498,5274,2209380812,29290386560,5358084390,20,2440865480,20855703757,2224171926,38880515480,3248227542,898606422,14324975269,61021637]⟩,⟨[lp57da838d24r72,lp57da838d24r73,lp57da838d24r86,lp57da838d24r87,lp57da838d24r15,lp57da838d24r75,lp57da838d24r76,lp57da838d24r141,lp57da838d24r89,lp57da838d24r100,lp57da838d24r90,lp57da838d24r91,lp57da838d24r142,lp57da838d24r143,lp57da838d24r144,lp57da838d24r120],[4,32349831224,4528506996,116381491532,36558205160,10716168780,40,214449497840,33738731212,4961152419,1797212844,159999988000,1345302672,151420380868,14645192880,2929038576]⟩,⟨[lp57da838d24r145,lp57da838d24r146,lp57da838d24r87,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r78,lp57da838d24r147,lp57da838d24r148,lp57da838d24r149,lp57da838d24r100,lp57da838d24r150,lp57da838d24r151],[6,6792760494,10568572704,16409506358,3279338470,19353591640,60,4393557864,19592185464,24106361342,162585615440,48524746836,256144819478,46899940063,2695819266,157832845738]⟩]
private theorem lp57da838d24k10:FQ.allOk 15 lp57da838d24c10=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c11:List FQ.C:=[⟨[lp57da838d24r145,lp57da838d24r146,lp57da838d24r87,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r108,lp57da838d24r148,lp57da838d24r149,lp57da838d24r100,lp57da838d24r150,lp57da838d24r142,lp57da838d24r91,lp57da838d24r151],[6,6792760494,10568572704,16409506358,3279338470,19353591640,60,4393557864,138479254098,48524746836,256144819478,46899940063,2695819266,19592185464,162585615440,157832845738]⟩,⟨[lp57da838d24r145,lp57da838d24r146,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r79,lp57da838d24r147,lp57da838d24r148,lp57da838d24r149,lp57da838d24r152,lp57da838d24r153,lp57da838d24r154,lp57da838d24r155,lp57da838d24r156],[3,3396380247,118766542183,1639669235,9676795820,30,2196778932,9796092732,49647441585,24262373418,12226334383,31645366135,41986770382,36929652487,1181235440,1347909633]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r36,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r108,lp57da838d24r79,lp57da838d24r152,lp57da838d24r157,lp57da838d24r158,lp57da838d24r159,lp57da838d24r160,lp57da838d24r161,lp57da838d24r162],[2,16174915612,262815073473,54677550345,60035634735,20,1464519288,33098294390,6530728488,102672528533,-56734398695,36015206278,2264253498,898606422,106195386101,160753312565]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r115,lp57da838d24r15,lp57da838d24r75,lp57da838d24r84,lp57da838d24r77,lp57da838d24r79,lp57da838d24r157,lp57da838d24r158,lp57da838d24r159,lp57da838d24r160,lp57da838d24r161,lp57da838d24r163,lp57da838d24r91,lp57da838d24r92],[2,16174915612,42636893798,72076291282,5358084390,20,1464519288,23079875683,3301236040,36015206278,2264253498,898606422,46159751366,19353591640,79999994000,16549147195]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r152,lp57da838d24r157,lp57da838d24r158,lp57da838d24r159,lp57da838d24r160,lp57da838d24r161,lp57da838d24r101,lp57da838d24r97],[3,24262373418,160753312565,1639669235,9676795820,30,2196778932,9796092732,73632136517,-4724941760,54022809417,3396380247,1347909633,78916422869,7660671203,69239627049]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r15,lp57da838d24r75,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r79,lp57da838d24r141,lp57da838d24r118,lp57da838d24r80,lp57da838d24r157,lp57da838d24r164,lp57da838d24r158,lp57da838d24r165,lp57da838d24r166],[3,24262373418,64896366328,5563100792,2474025793,30,2196778932,9796092732,21608310081,11377422576,5284286352,2477828267,55051943914,54022809417,3396380247,1347909633]⟩]
private theorem lp57da838d24k11:FQ.allOk 15 lp57da838d24c11=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c12:List FQ.C:=[⟨[lp57da838d24r145,lp57da838d24r146,lp57da838d24r87,lp57da838d24r15,lp57da838d24r167,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r78,lp57da838d24r168,lp57da838d24r148,lp57da838d24r149,lp57da838d24r150,lp57da838d24r169,lp57da838d24r170],[5,5660633745,8807143920,56363232373,13922240228,24077103929,37472314904,50,3661298220,16326821220,34932797737,50110725384,40437289030,128076728749,2246516055,24805762095,64032965612]⟩,⟨[lp57da838d24r145,lp57da838d24r146,lp57da838d24r87,lp57da838d24r15,lp57da838d24r167,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r79,lp57da838d24r168,lp57da838d24r148,lp57da838d24r149,lp57da838d24r100,lp57da838d24r150,lp57da838d24r170],[20,22642534980,35228575680,265142148844,194601228644,116153025392,169733869292,200,14645192880,16105222298,49202062582,121064462832,161749156120,432928476292,24805762095,8986064220,315665691476]⟩,⟨[lp57da838d24r145,lp57da838d24r146,lp57da838d24r87,lp57da838d24r15,lp57da838d24r167,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r168,lp57da838d24r148,lp57da838d24r149,lp57da838d24r150,lp57da838d24r142,lp57da838d24r91,lp57da838d24r169,lp57da838d24r170],[15,16981901235,26421431760,169089697119,76699518421,72231311787,112416944712,150,10983894660,115399378415,121311867090,384230186247,6739548165,48980463660,34932797737,74417286285,192098896836]⟩,⟨[lp57da838d24r145,lp57da838d24r146,lp57da838d24r87,lp57da838d24r15,lp57da838d24r36,lp57da838d24r167,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r168,lp57da838d24r148,lp57da838d24r149,lp57da838d24r100,lp57da838d24r150,lp57da838d24r142,lp57da838d24r170],[60,67927604940,105685727040,795426446532,98404125164,485399560768,348459076176,509201607876,600,43935578640,461597513660,485247468360,1298785428876,74417286285,26958192660,195921854640,946997074428]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r78,lp57da838d24r147,lp57da838d24r149,lp57da838d24r157,lp57da838d24r85,lp57da838d24r171,lp57da838d24r172,lp57da838d24r173],[6,48524746836,10568572704,16409506358,3279338470,19353591640,60,4393557864,19592185464,24106361342,162585615440,207620072642,-9449883520,6792760494,78916422869,2695819266,78916422869]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r78,lp57da838d24r147,lp57da838d24r149,lp57da838d24r157,lp57da838d24r174,lp57da838d24r159,lp57da838d24r175,lp57da838d24r173],[6,48524746836,10568572704,16409506358,3279338470,19353591640,60,4393557864,19592185464,24106361342,162585615440,207620072642,-9449883520,78916422869,6792760494,2695819266,78916422869]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r107,lp57da838d24r75,lp57da838d24r84,lp57da838d24r77,lp57da838d24r79,lp57da838d24r149,lp57da838d24r157,lp57da838d24r176,lp57da838d24r159,lp57da838d24r160,lp57da838d24r173,lp57da838d24r177,lp57da838d24r178,lp57da838d24r92],[2,16174915612,109439391484,79999994000,5358084390,20,1464519288,23079875683,268137364286,3301236040,76038142641,2264253498,898606422,76038142641,105916533916,19353591640,16549147195]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r115,lp57da838d24r15,lp57da838d24r75,lp57da838d24r84,lp57da838d24r108,lp57da838d24r168,lp57da838d24r157,lp57da838d24r158,lp57da838d24r159,lp57da838d24r160,lp57da838d24r161,lp57da838d24r163,lp57da838d24r91,lp57da838d24r179,lp57da838d24r180],[1,8087457806,10334552239,70033491977,2679042195,10,4773384583,3661298220,16295810900,18007603139,1132126749,449303211,8434682803,53612374460,36338698780,24023262,708236382]⟩,⟨[lp57da838d24r145,lp57da838d24r87,lp57da838d24r15,lp57da838d24r107,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r79,lp57da838d24r147,lp57da838d24r148,lp57da838d24r157,lp57da838d24r181,lp57da838d24r182,lp57da838d24r183,lp57da838d24r173,lp57da838d24r184],[6,10568572704,79700238628,63290732270,3279338470,19353591640,60,4393557864,19592185464,99294883170,48524746836,-9449883520,6792760494,21566555298,2695819266,78916422869,58644566045]⟩,⟨[lp57da838d24r145,lp57da838d24r15,lp57da838d24r75,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r79,lp57da838d24r141,lp57da838d24r118,lp57da838d24r80,lp57da838d24r157,lp57da838d24r164,lp57da838d24r182,lp57da838d24r183,lp57da838d24r185,lp57da838d24r186,lp57da838d24r187],[3,64896366328,5563100792,2474025793,30,2196778932,9796092732,21608310081,11377422576,5284286352,2477828267,55051943914,10783277649,1347909633,3396380247,6739548165,-24262373418]⟩,⟨[lp57da838d24r145,lp57da838d24r15,lp57da838d24r75,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r79,lp57da838d24r141,lp57da838d24r118,lp57da838d24r80,lp57da838d24r157,lp57da838d24r164,lp57da838d24r183,lp57da838d24r185,lp57da838d24r186,lp57da838d24r188,lp57da838d24r189],[3,64896366328,5563100792,2474025793,30,2196778932,9796092732,21608310081,11377422576,5284286352,2477828267,55051943914,1347909633,3396380247,6739548165,-2695819843,8087457806]⟩,⟨[lp57da838d24r145,lp57da838d24r15,lp57da838d24r75,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r79,lp57da838d24r141,lp57da838d24r118,lp57da838d24r80,lp57da838d24r148,lp57da838d24r157,lp57da838d24r164,lp57da838d24r183,lp57da838d24r185,lp57da838d24r186,lp57da838d24r190],[3,64896366328,5563100792,2474025793,30,2196778932,9796092732,21608310081,11377422576,5284286352,13479095769,2477828267,55051943914,1347909633,3396380247,6739548165,10783277649]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r36,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r79,lp57da838d24r168,lp57da838d24r149,lp57da838d24r152,lp57da838d24r191,lp57da838d24r192,lp57da838d24r193,lp57da838d24r194,lp57da838d24r85,lp57da838d24r195],[6,48524746836,151272903813,130934356645,814426393,60,4393557864,19592185464,33098294390,104345153368,62528519007,73097091711,57478393291,-106195386101,24916492352,6792760494,2695819266]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r146,lp57da838d24r36,lp57da838d24r25,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r78,lp57da838d24r168,lp57da838d24r149,lp57da838d24r152,lp57da838d24r191,lp57da838d24r193,lp57da838d24r196,lp57da838d24r197,lp57da838d24r198],[3,24262373418,3396380247,104375648552,65874391519,30,2196778932,9796092732,65403764883,44881130644,109650969975,31671472700,36955759052,-81836889696,12458246176,1347909633,57478393291]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r146,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r191,lp57da838d24r193,lp57da838d24r158,lp57da838d24r196,lp57da838d24r197,lp57da838d24r199,lp57da838d24r91,lp57da838d24r97],[3,24262373418,3396380247,76552603344,8685384371,6153938252,30,2196778932,9796092732,5284286352,-5284286352,43454236713,-300521048,1347909633,70109278949,74247092584,69239627049]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r146,lp57da838d24r87,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r108,lp57da838d24r149,lp57da838d24r193,lp57da838d24r196,lp57da838d24r197,lp57da838d24r91,lp57da838d24r142,lp57da838d24r200],[10,80874578060,11321267490,17614287840,132571074422,58076512696,84866934646,100,7322596440,230798756830,135589660086,-157832845738,22368022823,4493032110,60532231416,32653642440,157832845738]⟩]
private theorem lp57da838d24k12:FQ.allOk 16 lp57da838d24c12=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c13:List FQ.C:=[⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r146,lp57da838d24r87,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r149,lp57da838d24r193,lp57da838d24r196,lp57da838d24r197,lp57da838d24r101,lp57da838d24r201,lp57da838d24r97],[10,80874578060,11321267490,17614287840,132571074422,58076512696,84866934646,100,7322596440,32653642440,135589660086,-157832845738,22368022823,4493032110,60532231416,-157832845738,230798756830]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r115,lp57da838d24r15,lp57da838d24r36,lp57da838d24r25,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r79,lp57da838d24r168,lp57da838d24r149,lp57da838d24r191,lp57da838d24r193,lp57da838d24r202,lp57da838d24r85,lp57da838d24r175],[10,80874578060,67252646806,47704139776,12433679676,142943447342,100,7322596440,26703130663,5950511777,72965911092,135589660086,84866934646,-157832845738,22368022823,11321267490,4493032110]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r146,lp57da838d24r36,lp57da838d24r167,lp57da838d24r25,lp57da838d24r84,lp57da838d24r77,lp57da838d24r79,lp57da838d24r168,lp57da838d24r149,lp57da838d24r191,lp57da838d24r193,lp57da838d24r203,lp57da838d24r204,lp57da838d24r205,lp57da838d24r206],[6,48524746836,6792760494,25401439406,24992494198,100077310338,60,4393557864,19592185464,33098294390,124287521850,58075781754,-116166570342,16998624177,2695819266,47507209050,11729104218]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r146,lp57da838d24r115,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r79,lp57da838d24r168,lp57da838d24r152,lp57da838d24r193,lp57da838d24r158,lp57da838d24r203,lp57da838d24r204,lp57da838d24r207],[18,145574240508,20378281482,20232561562,679500958708,42936309800,91159069310,180,13180673592,58776556392,99294883170,256068785590,-99294883170,125547090162,9461734555,8087457798,308007065264]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r115,lp57da838d24r15,lp57da838d24r75,lp57da838d24r84,lp57da838d24r168,lp57da838d24r152,lp57da838d24r208,lp57da838d24r193,lp57da838d24r209,lp57da838d24r158,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r179,lp57da838d24r180],[3,24262373418,14437089763,85703562753,8037126585,30,15757279243,41213594785,49951076240,145079844137,15757279243,144378192731,-27987422670,3396380247,1347909633,72069786,2124709146]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r75,lp57da838d24r84,lp57da838d24r79,lp57da838d24r193,lp57da838d24r158,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r92,lp57da838d24r212,lp57da838d24r213,lp57da838d24r91,lp57da838d24r214,lp57da838d24r215,lp57da838d24r216],[4,32349831224,10716168780,40,46159751366,72076291282,216182995120,-34387527621,4528506996,1797212844,33098294390,72076291282,301502661442,87923696718,137106867428,105445399284,2929038576]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r167,lp57da838d24r75,lp57da838d24r84,lp57da838d24r79,lp57da838d24r158,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r92,lp57da838d24r217,lp57da838d24r91,lp57da838d24r218,lp57da838d24r214,lp57da838d24r219],[42,339673227852,546151055882,360381456410,112519772190,420,484677389343,756319331838,17331489210,47549323458,18870734862,347532091095,36038145641,1679999874000,41321386234,472171046954,1847951250080]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r115,lp57da838d24r15,lp57da838d24r75,lp57da838d24r84,lp57da838d24r79,lp57da838d24r193,lp57da838d24r158,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r92,lp57da838d24r220,lp57da838d24r217,lp57da838d24r91,lp57da838d24r221],[2,16174915612,27991700918,41321386234,5358084390,20,23079875683,27983286920,91981780118,-11335685340,2264253498,898606422,16549147195,20660690480,732259644,79999994000,52175248966]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r75,lp57da838d24r84,lp57da838d24r79,lp57da838d24r193,lp57da838d24r158,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r92,lp57da838d24r212,lp57da838d24r213,lp57da838d24r91,lp57da838d24r222,lp57da838d24r214,lp57da838d24r215],[4,32349831224,10716168780,40,46159751366,72076291282,216182995120,-34387527621,4528506996,1797212844,33098294390,72076291282,301502661442,87923696718,2929038576,137106867428,105445399284]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r167,lp57da838d24r75,lp57da838d24r84,lp57da838d24r79,lp57da838d24r158,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r92,lp57da838d24r217,lp57da838d24r91,lp57da838d24r214,lp57da838d24r223,lp57da838d24r219],[42,339673227852,546151055882,360381456410,112519772190,420,484677389343,756319331838,17331489210,47549323458,18870734862,347532091095,36038145641,1679999874000,472171046954,41321386234,1847951250080]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r15,lp57da838d24r167,lp57da838d24r75,lp57da838d24r84,lp57da838d24r79,lp57da838d24r158,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r92,lp57da838d24r212,lp57da838d24r213,lp57da838d24r91,lp57da838d24r214,lp57da838d24r224],[2,16174915612,33369108002,19353591640,5358084390,20,23079875683,36015206278,-4013088900,2264253498,898606422,16549147195,19353591640,61990485438,60646402360,35184325712,1464519288]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r115,lp57da838d24r15,lp57da838d24r75,lp57da838d24r84,lp57da838d24r79,lp57da838d24r193,lp57da838d24r158,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r92,lp57da838d24r220,lp57da838d24r91,lp57da838d24r222,lp57da838d24r221],[2,16174915612,42636893798,72076291282,5358084390,20,23079875683,9676795820,55368797918,-4013088900,2264253498,898606422,16549147195,9676795820,79999994000,1464519288,55836547186]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r15,lp57da838d24r75,lp57da838d24r84,lp57da838d24r99,lp57da838d24r193,lp57da838d24r209,lp57da838d24r158,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r217,lp57da838d24r101,lp57da838d24r201,lp57da838d24r97],[3,24262373418,5284286352,4903419148,8037126585,30,9796092732,15887305897,57078660203,85797421211,-17003528010,3396380247,1347909633,1098389466,-108314649812,4903411237,69239627049]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r15,lp57da838d24r84,lp57da838d24r79,lp57da838d24r193,lp57da838d24r158,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r92,lp57da838d24r225,lp57da838d24r91,lp57da838d24r4,lp57da838d24r219,lp57da838d24r226],[8,64699662448,131252973312,303879425536,80,92319502732,-63029116972,18002591168,33703708163,9057013992,3594425688,66196588780,2929038576,378580747520,21432337560,316185798092,33738731212]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r15,lp57da838d24r167,lp57da838d24r84,lp57da838d24r79,lp57da838d24r149,lp57da838d24r193,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r92,lp57da838d24r91,lp57da838d24r4,lp57da838d24r219,lp57da838d24r224],[8,64699662448,14091430272,309737502688,92319502732,80,92319502732,40578180352,-92319502732,26381111723,9057013992,3594425688,66196588780,319999976000,21432337560,169733869292,5858077152]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r115,lp57da838d24r36,lp57da838d24r75,lp57da838d24r84,lp57da838d24r79,lp57da838d24r152,lp57da838d24r208,lp57da838d24r193,lp57da838d24r158,lp57da838d24r210,lp57da838d24r85,lp57da838d24r211,lp57da838d24r92,lp57da838d24r227,lp57da838d24r228],[6,48524746836,57819037112,124829667654,16074253170,60,69239627049,364829649654,162931269452,416217922218,288756385462,-55974845340,6792760494,2695819266,49647441585,94543675458,4393557864]⟩]
private theorem lp57da838d24k13:FQ.allOk 16 lp57da838d24c13=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c14:List FQ.C:=[⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r146,lp57da838d24r36,lp57da838d24r107,lp57da838d24r75,lp57da838d24r84,lp57da838d24r229,lp57da838d24r79,lp57da838d24r168,lp57da838d24r152,lp57da838d24r208,lp57da838d24r193,lp57da838d24r209,lp57da838d24r158,lp57da838d24r230,lp57da838d24r231],[3,24262373418,3396380247,53270068251,20151877592,8037126585,30,2196778932,9796092732,16549147195,9577935284,12665442704,23643959849,31747774795,50648958299,10413191214,1347909633]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r146,lp57da838d24r36,lp57da838d24r107,lp57da838d24r75,lp57da838d24r84,lp57da838d24r229,lp57da838d24r79,lp57da838d24r168,lp57da838d24r152,lp57da838d24r208,lp57da838d24r193,lp57da838d24r209,lp57da838d24r158,lp57da838d24r156,lp57da838d24r232],[3,24262373418,3396380247,53270068251,20151877592,8037126585,30,2196778932,9796092732,16549147195,9577935284,12665442704,23643959849,31747774795,50648958299,1347909633,10413191214]⟩,⟨[lp57da838d24r145,lp57da838d24r146,lp57da838d24r115,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r168,lp57da838d24r208,lp57da838d24r191,lp57da838d24r193,lp57da838d24r209,lp57da838d24r233,lp57da838d24r187,lp57da838d24r234],[24,27171041976,90148272974,328903360890,123730641935,4600612585,240,17574231456,78368741856,184639005464,40709042775,91713521015,-154225398154,97526097034,-233203479416,-194098987344,10783277064]⟩,⟨[lp57da838d24r145,lp57da838d24r146,lp57da838d24r115,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r168,lp57da838d24r208,lp57da838d24r191,lp57da838d24r193,lp57da838d24r209,lp57da838d24r188,lp57da838d24r189,lp57da838d24r234],[24,27171041976,90148272974,328903360890,123730641935,4600612585,240,17574231456,78368741856,184639005464,40709042775,91713521015,-154225398154,97526097034,-168503816968,64699662448,10783277064]⟩,⟨[lp57da838d24r145,lp57da838d24r146,lp57da838d24r115,lp57da838d24r15,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r168,lp57da838d24r208,lp57da838d24r191,lp57da838d24r193,lp57da838d24r209,lp57da838d24r235,lp57da838d24r190,lp57da838d24r234],[24,27171041976,90148272974,328903360890,123730641935,4600612585,240,17574231456,78368741856,184639005464,40709042775,91713521015,-154225398154,97526097034,39104492072,194098987344,10783277064]⟩]
private theorem lp57da838d24k14:FQ.allOk 16 lp57da838d24c14=true:=by decide +kernel
@[reducible] private noncomputable def lp57da838d24c15:List FQ.C:=[⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r15,lp57da838d24r36,lp57da838d24r167,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r168,lp57da838d24r149,lp57da838d24r157,lp57da838d24r85,lp57da838d24r236,lp57da838d24r172,lp57da838d24r237],[60,485247468360,105685727040,795426446532,98404125164,485399560768,348459076176,509201607876,600,43935578640,195921854640,461597513660,813537960516,536832547752,67927604940,236749268607,26958192660,236749268607]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r15,lp57da838d24r36,lp57da838d24r167,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r168,lp57da838d24r149,lp57da838d24r157,lp57da838d24r238,lp57da838d24r159,lp57da838d24r175,lp57da838d24r237],[60,485247468360,105685727040,795426446532,98404125164,485399560768,348459076176,509201607876,600,43935578640,195921854640,461597513660,813537960516,536832547752,236749268607,67927604940,26958192660,236749268607]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r15,lp57da838d24r36,lp57da838d24r167,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r168,lp57da838d24r149,lp57da838d24r157,lp57da838d24r239,lp57da838d24r159,lp57da838d24r160,lp57da838d24r237],[60,485247468360,105685727040,795426446532,98404125164,485399560768,348459076176,509201607876,600,43935578640,195921854640,461597513660,813537960516,536832547752,236749268607,67927604940,26958192660,236749268607]⟩,⟨[lp57da838d24r145,lp57da838d24r73,lp57da838d24r87,lp57da838d24r107,lp57da838d24r75,lp57da838d24r84,lp57da838d24r147,lp57da838d24r168,lp57da838d24r149,lp57da838d24r157,lp57da838d24r239,lp57da838d24r159,lp57da838d24r160,lp57da838d24r240,lp57da838d24r177,lp57da838d24r178,lp57da838d24r142,lp57da838d24r180],[1,8087457806,92417370511,31565314197,2679042195,10,4773384583,3661298220,187496242361,16295810900,51375961375,1132126749,449303211,51375961375,94317239947,53612374460,336325668,732259644]⟩,⟨[lp57da838d24r145,lp57da838d24r15,lp57da838d24r167,lp57da838d24r25,lp57da838d24r94,lp57da838d24r84,lp57da838d24r77,lp57da838d24r99,lp57da838d24r168,lp57da838d24r118,lp57da838d24r80,lp57da838d24r148,lp57da838d24r241,lp57da838d24r164,lp57da838d24r242,lp57da838d24r182,lp57da838d24r243,lp57da838d24r237],[24,311737953633,166207103826,32017120920,96314133600,240,17574231456,78368741856,158142605358,18607454751,42274290816,194098987344,89216802688,29866788745,27171041976,410615930376,10783277064,81087427296]⟩]
private theorem lp57da838d24k15:FQ.allOk 17 lp57da838d24c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF6463x73tr10:Rules53 .f 64 ⟨38717187836,36038145641,-39999997000,8026177800,24730493703,-32756671103,-1650618020,0,8087457806,30995242319,732259644,3265364244,-18007603139,10,1132126749,0,449303211⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp57da838d24k8 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos un ut ue ezr erz t0 l0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos um ut ez az hz.hw t0 y0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp57da838d24k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz av ur erz t0 y0 d0x1 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp57da838d24k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz av ur erz t0 y0 d1x1 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 3 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw t0 y0 d1x3
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp57da838d24k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp57da838d24k2 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp57da838d24k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp57da838d24k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 5 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 6 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz ut av erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 7 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 8 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp57da838d24k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp57da838d24k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 9 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz t0 y0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 11 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 12 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp57da838d24k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp57da838d24k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 0 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit re ut ue erz t0 y0 d1x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 1 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ue erz hz.hw t0 y0 d1x0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 2 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit re ut ue erz t0 y0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 3 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit re ut ue erz t0 y0 d1x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 t0 y0 d1x3 d2x0 d3x0 d3x1 d3x5 ve vr
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp57da838d24k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp57da838d24k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 6 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr t0 y0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 un av ezr t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 8 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 9 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ue ezr t0 y0 d2x0 d3x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp57da838d24k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp57da838d24k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k9 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 10 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut ue erz hz.hw t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 12 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp57da838d24k5 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp57da838d24k8 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp57da838d24k8 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp57da838d24k5 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp57da838d24k1 0 d1x0 d2x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp57da838d24k8 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos kwz y0 d0x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp57da838d24k8 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y0 d0x0 d2x0 d3x0 d4x0 d5x0
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lp57da838d24k0 0 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk kwz tf y0 d0x0 d1x0 d2x0 d2x2 d3x1
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp57da838d24k8 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp57da838d24k8 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d0x0 d0x5 ve d1x1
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 15 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x0 z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k10 15 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp57da838d24k0 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k11 0 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k11 0 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k11 1 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp57da838d24k15 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp57da838d24k15 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp57da838d24k15 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·rcases step53 k (9) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp57da838d24k6 0 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hk wax0 d0x0 d2x0)
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos ut hg hk wax0 wax1 wax3 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp57da838d24k15 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz uv av hg hk wax0 wax1 wax3 d0x0 d1x0 d2x0 d3x0 d3x1
     ·rcases step53 k (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k11 2 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut ie hk g0x0 wax1 wax3 d1x0 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k11 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut hk g0x0 wax1 wax3 d1x0 d2x0 d3x0 d4x0
        ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
         ·exact False.elim (FQ.f1 lp57da838d24k0 0 d4x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz um av hk g0x0 wax1 wax3 d1x0 d2x0 d3x0 d4x2 d5x1
       ·have vr:=hv d3x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k11 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie hk g0x0 wax1 wax3 d1x0 d3x0 d3x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp57da838d24k11 5 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos ut uk ur ue hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp57da838d24k15 4 ζ h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur ue cm hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 8 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp57da838d24k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 9 ζ h.q.hi h.bi h.so h.cz h.pay.pos ut uk ur ue hk rv g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 10 ζ h.q.hi h.bi h.so h.cz h.pay.pos ut uk ur ue hk rv y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 11 ζ h.q.hi h.bi h.so h.cz h.pay.pos ut uk ur ue cm hk rv y d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lp57da838d24k6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp57da838d24k6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 12 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp57da838d24k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp57da838d24k0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact False.elim (FQ.f6 lp57da838d24k5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact False.elim (FQ.f5 lp57da838d24k4 0 h.q.ha hg high.eq d0x1 d1x0 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (185) with d4x0|d4x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
         ·rcases step53 k (53) with d6x0|d6x0
          ·rcases step53 p (158) with d7x0|d7x0
           ·exact False.elim (FQ.f9 lp57da838d24k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d5x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 5 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d2x0 d3x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 6 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz ut g0x0 wax0 wax1 wax2 d0x0 d0x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d3x0 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
         ·rcases step53 p (194) with d6x0|d6x0
          ·rcases step53 k (53) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 8 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d2x0 d3x0 d4x0 d5x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 9 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz ut g0x0 wax0 wax1 wax2 d0x0 d0x3 d3x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 10 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz ut g0x0 wax0 wax1 wax2 d0x0 d0x2 d2x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·exact False.elim (FQ.f8 lp57da838d24k6 4 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0 d4x0)
        ·rcases step53 p (194) with d5x0|d5x0
         ·rcases step53 a (0) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lp57da838d24k7 1 h.q.he.2 high.eq g0x0 wax0 d0x3 d1x0 d3x0 d4x0 d5x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 13 ζ h.q.hc h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d4x0 d5x0
       ·exact False.elim (FQ.f3 lp57da838d24k2 1 h.q.he.2 d0x1 d1x0 d3x0)
      ·exact False.elim (FQ.f4 lp57da838d24k3 0 h.q.he.2 h.bi d0x1 d1x0 d2x0)
     ·exact False.elim (FQ.f6 lp57da838d24k5 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 15 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k13 15 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k14 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k14 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k14 2 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k14 3 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp57da838d24k14 4 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF6463x73tr10

section ProofsLocalPay71PriceProofF6463x69p3r0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpffaa43fa32r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpffaa43fa32r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpffaa43fa32r2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def lpffaa43fa32r3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def lpffaa43fa32r4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpffaa43fa32r5:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpffaa43fa32r6:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lpffaa43fa32r7:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpffaa43fa32r8:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpffaa43fa32r9:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpffaa43fa32r10:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpffaa43fa32r11:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpffaa43fa32r12:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpffaa43fa32r13:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 64))
private noncomputable def lpffaa43fa32r14:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lpffaa43fa32r15:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 7))
private noncomputable def lpffaa43fa32r16:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 64))
private noncomputable def lpffaa43fa32r17:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lpffaa43fa32r18:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpffaa43fa32r19:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lpffaa43fa32r20:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 8))
private noncomputable def lpffaa43fa32r21:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpffaa43fa32r22:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lpffaa43fa32r23:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lpffaa43fa32r24:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def lpffaa43fa32r25:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lpffaa43fa32r26:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpffaa43fa32r27:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpffaa43fa32r28:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def lpffaa43fa32r29:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpffaa43fa32r30:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 20))
private noncomputable def lpffaa43fa32r31:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpffaa43fa32r32:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpffaa43fa32r33:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpffaa43fa32r34:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpffaa43fa32r35:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpffaa43fa32r36:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpffaa43fa32r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpffaa43fa32r38:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lpffaa43fa32r39:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpffaa43fa32r40:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpffaa43fa32r41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def lpffaa43fa32r42:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def lpffaa43fa32r43:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000000100) (.sub (.v 0) (.v 1))) (.mul (20000000100) (.v 1))) (.mul (-19999999900) (.v 2))) (.mul (837679205) (.v 3))) (.mul (16486618872) (.sub (.v 4) (.v 5)))) (.mul (-17324297676) (.v 6))) (.mul (-382635574) (.sub (.v 7) (.v 5)))) (.mul (2861044976) (.v 8))) (.mul (1033445502) (.v 9))) (.mul (6020340415) (.v 10))) (.mul (10) (.v 11))) (.mul (635544644) (.v 12))) (.mul (753698451) (.v 13))) (.mul (179883011) (.v 14))) (.k 0)
private noncomputable def lpffaa43fa32r44:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpffaa43fa32r45:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def lpffaa43fa32r46:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def lpffaa43fa32r47:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpffaa43fa32r48:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpffaa43fa32r49:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpffaa43fa32r50:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpffaa43fa32r51:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpffaa43fa32r52:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpffaa43fa32r53:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpffaa43fa32r54:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpffaa43fa32r55:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpffaa43fa32r56:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lpffaa43fa32r57:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 2)))
private noncomputable def lpffaa43fa32r58:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lpffaa43fa32r59:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpffaa43fa32r60:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpffaa43fa32r61:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def lpffaa43fa32r62:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpffaa43fa32r63:FQ.R:=.le (.mul (64) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpffaa43fa32r64:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpffaa43fa32r65:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpffaa43fa32r66:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpffaa43fa32r67:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpffaa43fa32r68:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpffaa43fa32r69:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpffaa43fa32r70:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpffaa43fa32r71:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpffaa43fa32r72:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lpffaa43fa32r73:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpffaa43fa32r74:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpffaa43fa32r75:FQ.R:=.le (.mul (2) (.add (.k 8) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpffaa43fa32r76:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpffaa43fa32r77:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpffaa43fa32r78:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpffaa43fa32r79:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpffaa43fa32r80:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpffaa43fa32r81:FQ.R:=.le (.k 64) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpffaa43fa32r82:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lpffaa43fa32r83:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lpffaa43fa32r84:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpffaa43fa32r85:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpffaa43fa32r86:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpffaa43fa32r87:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpffaa43fa32r88:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpffaa43fa32r89:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpffaa43fa32r90:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpffaa43fa32r91:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpffaa43fa32r92:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpffaa43fa32r93:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpffaa43fa32r94:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpffaa43fa32r95:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpffaa43fa32r96:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpffaa43fa32r97:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def lpffaa43fa32r98:FQ.R:=.le (.v 15) (.k 23)
private noncomputable def lpffaa43fa32r99:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def lpffaa43fa32r100:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 15)
private noncomputable def lpffaa43fa32r101:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpffaa43fa32r102:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpffaa43fa32r103:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpffaa43fa32r104:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpffaa43fa32r105:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpffaa43fa32r106:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpffaa43fa32r107:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpffaa43fa32r108:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpffaa43fa32r109:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpffaa43fa32r110:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpffaa43fa32r111:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpffaa43fa32r112:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpffaa43fa32r113:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpffaa43fa32r114:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpffaa43fa32r115:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpffaa43fa32r116:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpffaa43fa32r117:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpffaa43fa32r118:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpffaa43fa32r119:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpffaa43fa32r120:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpffaa43fa32r121:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpffaa43fa32r122:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpffaa43fa32r123:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpffaa43fa32r124:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000000100) (.sub (.v 0) (.v 1))) (.mul (20000000100) (.v 1))) (.mul (-19999999900) (.v 2))) (.mul (837679205) (.v 3))) (.mul (16486618872) (.sub (.v 4) (.v 5)))) (.mul (-17324297676) (.v 6))) (.mul (-382635574) (.sub (.v 7) (.v 5)))) (.mul (2861044976) (.v 8))) (.mul (120) (.v 6))) (.mul (1033445502) (.v 9))) (.mul (6020340415) (.v 10))) (.mul (-10199764062) (.v 11))) (.mul (10) (.v 12))) (.mul (635544644) (.v 13))) (.mul (753698451) (.v 14))) (.mul (179883011) (.v 15))) (.k 0)
private noncomputable def lpffaa43fa32r125:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def lpffaa43fa32r126:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def lpffaa43fa32r127:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpffaa43fa32r128:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpffaa43fa32r129:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lpffaa43fa32r130:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lpffaa43fa32r131:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 15)
private noncomputable def lpffaa43fa32r132:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lpffaa43fa32r133:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpffaa43fa32r134:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def lpffaa43fa32r135:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpffaa43fa32r136:FQ.R:=.le (.mul (-15) (.k 64)) (.v 15)
private noncomputable def lpffaa43fa32r137:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpffaa43fa32r138:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpffaa43fa32r139:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lpffaa43fa32r140:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def lpffaa43fa32r141:FQ.R:=.le (.mul (3) (.k 64)) (.v 14)
private noncomputable def lpffaa43fa32r142:FQ.R:=.le (.mul (30) (.k 64)) (.v 15)
private noncomputable def lpffaa43fa32r143:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpffaa43fa32r144:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpffaa43fa32r145:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def lpffaa43fa32r146:FQ.R:=.le (.mul (-13) (.k 64)) (.v 15)
private noncomputable def lpffaa43fa32r147:FQ.R:=.le (.mul (2) (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpffaa43fa32r148:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpffaa43fa32r149:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def lpffaa43fa32r150:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpffaa43fa32r151:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpffaa43fa32r152:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpffaa43fa32r153:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpffaa43fa32r154:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lpffaa43fa32r155:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def lpffaa43fa32r156:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpffaa43fa32r157:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpffaa43fa32r158:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lpffaa43fa32r159:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lpffaa43fa32r160:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def lpffaa43fa32r161:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def lpffaa43fa32r162:FQ.R:=.le (.mul (-10) (.k 64)) (.v 15)
private noncomputable def lpffaa43fa32r163:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpffaa43fa32r164:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def lpffaa43fa32r165:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def lpffaa43fa32r166:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def lpffaa43fa32r167:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def lpffaa43fa32r168:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def lpffaa43fa32r169:FQ.R:=.le (.mul (6) (.k 64)) (.v 15)
private noncomputable def lpffaa43fa32r170:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def lpffaa43fa32r171:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lpffaa43fa32r172:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def lpffaa43fa32r173:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lpffaa43fa32r174:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def lpffaa43fa32r175:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpffaa43fa32r176:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpffaa43fa32r177:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lpffaa43fa32r178:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpffaa43fa32r179:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lpffaa43fa32r180:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpffaa43fa32r181:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lpffaa43fa32r182:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpffaa43fa32r183:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpffaa43fa32r184:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpffaa43fa32r185:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpffaa43fa32r186:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def lpffaa43fa32r187:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def lpffaa43fa32r188:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 28))
private noncomputable def lpffaa43fa32r189:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def lpffaa43fa32r190:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def lpffaa43fa32r191:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def lpffaa43fa32r192:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpffaa43fa32r193:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpffaa43fa32r194:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpffaa43fa32r195:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def lpffaa43fa32r196:FQ.R:=.le (.mul (-12) (.k 64)) (.v 15)
private noncomputable def lpffaa43fa32r197:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpffaa43fa32r198:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpffaa43fa32r199:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpffaa43fa32r200:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpffaa43fa32r201:FQ.R:=.le (.v 9) (.k 158)
private noncomputable def lpffaa43fa32r202:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpffaa43fa32r203:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lpffaa43fa32r204:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpffaa43fa32r205:FQ.R:=.le (.add (.k 158) (.k 1)) (.v 9)
private noncomputable def lpffaa43fa32r206:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lpffaa43fa32r207:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def lpffaa43fa32r208:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lpffaa43fa32r209:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpffaa43fa32r210:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpffaa43fa32r211:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lpffaa43fa32r212:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpffaa43fa32r213:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lpffaa43fa32r214:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpffaa43fa32r215:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpffaa43fa32r216:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpffaa43fa32r217:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpffaa43fa32r218:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpffaa43fa32r219:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpffaa43fa32r220:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpffaa43fa32r221:FQ.R:=.le (.mul (-9) (.k 64)) (.v 15)
private noncomputable def lpffaa43fa32r222:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpffaa43fa32r223:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lpffaa43fa32r224:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def lpffaa43fa32r225:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def lpffaa43fa32r226:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def lpffaa43fa32r227:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpffaa43fa32r228:FQ.R:=.le (.v 17) (.mul (2) (.k 64))
private noncomputable def lpffaa43fa32r229:FQ.R:=.le (.v 17) (.mul (3) (.k 64))
private noncomputable def lpffaa43fa32r230:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def lpffaa43fa32r231:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lpffaa43fa32r232:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lpffaa43fa32c0:List FQ.C:=[⟨[lpffaa43fa32r0,lpffaa43fa32r1],[1,1]⟩,⟨[lpffaa43fa32r1,lpffaa43fa32r0],[1,1]⟩,⟨[lpffaa43fa32r2,lpffaa43fa32r3],[1,1]⟩]
private theorem lpffaa43fa32k0:FQ.allOk 1 lpffaa43fa32c0=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c1:List FQ.C:=[⟨[lpffaa43fa32r4,lpffaa43fa32r5,lpffaa43fa32r6],[1,1,1]⟩]
private theorem lpffaa43fa32k1:FQ.allOk 2 lpffaa43fa32c1=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c2:List FQ.C:=[⟨[lpffaa43fa32r7,lpffaa43fa32r8],[1,1]⟩,⟨[lpffaa43fa32r4,lpffaa43fa32r9,lpffaa43fa32r10,lpffaa43fa32r11],[3,1,1,2]⟩]
private theorem lpffaa43fa32k2:FQ.allOk 3 lpffaa43fa32c2=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c3:List FQ.C:=[⟨[lpffaa43fa32r4,lpffaa43fa32r12,lpffaa43fa32r13,lpffaa43fa32r14,lpffaa43fa32r15],[4,4,1,4,4]⟩,⟨[lpffaa43fa32r16,lpffaa43fa32r17,lpffaa43fa32r18,lpffaa43fa32r19,lpffaa43fa32r20],[1,4,-4,4,4]⟩]
private theorem lpffaa43fa32k3:FQ.allOk 5 lpffaa43fa32c3=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c4:List FQ.C:=[⟨[lpffaa43fa32r21,lpffaa43fa32r22,lpffaa43fa32r23,lpffaa43fa32r24,lpffaa43fa32r25],[4,4,4,1,4]⟩,⟨[lpffaa43fa32r4,lpffaa43fa32r12,lpffaa43fa32r26,lpffaa43fa32r27,lpffaa43fa32r28,lpffaa43fa32r29,lpffaa43fa32r30],[5,3,3,3,4,1,6]⟩,⟨[lpffaa43fa32r4,lpffaa43fa32r12,lpffaa43fa32r31,lpffaa43fa32r32,lpffaa43fa32r33,lpffaa43fa32r34],[2,1,1,1,-3,1]⟩]
private theorem lpffaa43fa32k4:FQ.allOk 6 lpffaa43fa32c4=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c5:List FQ.C:=[⟨[lpffaa43fa32r21,lpffaa43fa32r35,lpffaa43fa32r36,lpffaa43fa32r27,lpffaa43fa32r37,lpffaa43fa32r38,lpffaa43fa32r39,lpffaa43fa32r40,lpffaa43fa32r41],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpffaa43fa32r21,lpffaa43fa32r35,lpffaa43fa32r36,lpffaa43fa32r27,lpffaa43fa32r37,lpffaa43fa32r38,lpffaa43fa32r39,lpffaa43fa32r40,lpffaa43fa32r42],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lpffaa43fa32k5:FQ.allOk 8 lpffaa43fa32c5=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c6:List FQ.C:=[⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r47,lpffaa43fa32r48,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r52,lpffaa43fa32r53,lpffaa43fa32r54,lpffaa43fa32r55,lpffaa43fa32r56,lpffaa43fa32r57],[5,14305224880,3177723220,3768492255,77324296572,41270086539,22675701923,22675701923,50,5167227510,40259958245,9297191808,899415055,10158256170,103195618413,10714707985]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r48,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r52,lpffaa43fa32r58,lpffaa43fa32r54,lpffaa43fa32r55,lpffaa43fa32r56,lpffaa43fa32r59,lpffaa43fa32r60,lpffaa43fa32r61],[4,11444179904,2542178576,3014793804,80000000400,40,4133782008,32207966596,11247468411,719532044,8126604936,75118741284,69297190704,79999999600,79999998796]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r21,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r52,lpffaa43fa32r54,lpffaa43fa32r55,lpffaa43fa32r59,lpffaa43fa32r63,lpffaa43fa32r60,lpffaa43fa32r64],[4,11444179904,2542178576,3014793804,1604,80000000400,40,4133782008,32207966596,719532044,8126604936,69297192308,8752531689,79999999600,4881259116]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r52,lpffaa43fa32r53,lpffaa43fa32r58,lpffaa43fa32r54,lpffaa43fa32r55,lpffaa43fa32r65],[2,5722089952,1271089288,1507396902,22675701321,41270086539,17324298077,17324298077,20,2066891004,16103983298,11972894031,4285883194,359766022,4063302468,49532264673]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r21,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r58,lpffaa43fa32r54,lpffaa43fa32r56,lpffaa43fa32r67,lpffaa43fa32r68,lpffaa43fa32r69,lpffaa43fa32r70],[2,5722089952,1271089288,1507396902,40000000200,20,2066891004,12040680830,4285883194,359766022,49532264673,39999999800,17324298077,32207966596,34648595352]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r52,lpffaa43fa32r54,lpffaa43fa32r55,lpffaa43fa32r71,lpffaa43fa32r72,lpffaa43fa32r60,lpffaa43fa32r57],[1,2861044976,635544644,753698451,17324297676,20000000100,10,1033445502,8051991649,179883011,2031651234,1220314779,17324298077,2675701823,2142941597]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r21,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r52,lpffaa43fa32r73,lpffaa43fa32r54,lpffaa43fa32r55,lpffaa43fa32r71,lpffaa43fa32r59,lpffaa43fa32r60,lpffaa43fa32r63],[1,2861044976,635544644,753698451,19999999699,10,1033445502,8051991649,401,179883011,2031651234,1220314779,17324297676,19999999900,2188132822]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r21,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r74,lpffaa43fa32r54,lpffaa43fa32r72,lpffaa43fa32r67,lpffaa43fa32r69,lpffaa43fa32r70,lpffaa43fa32r75],[1,2861044976,635544644,753698451,18779685321,10,1033445502,6020340415,1220314779,179883011,7532216910,10027153432,16103983298,8752531288,8571766388]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r73,lpffaa43fa32r54,lpffaa43fa32r76,lpffaa43fa32r60,lpffaa43fa32r69,lpffaa43fa32r59],[1,2861044976,635544644,753698451,8752531288,10840696818,406771593,406771593,10,1033445502,7938988503,179883011,6020340415,18372913528,16103983298,8571766388]⟩]
private theorem lpffaa43fa32k6:FQ.allOk 15 lpffaa43fa32c6=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c7:List FQ.C:=[⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r78,lpffaa43fa32r52,lpffaa43fa32r79,lpffaa43fa32r80,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r83],[4,11444179904,2542178576,3014793804,289871700968,1883745672896,1309823822344,40,4133782008,16253209872,24081361660,326960925076,32207966596,58777824001,719532044,32207966596]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r85,lpffaa43fa32r86,lpffaa43fa32r87,lpffaa43fa32r79,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r88],[36,102997619136,22879607184,27133144236,631642666930,2833664548390,1128396539650,136658200034,360,25163357242,85366761392,101618153126,1068332468748,119990540065,6475788396,12040680830]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r50,lpffaa43fa32r78,lpffaa43fa32r87,lpffaa43fa32r79,lpffaa43fa32r80,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r89,lpffaa43fa32r88],[108,308992857408,68638821552,81399432708,1751308741568,8460921987390,3989110192758,1080,131791663236,623109054024,2692796837892,558060571080,460625049163,19427365188,25163357242,36122042490]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r91,lpffaa43fa32r52,lpffaa43fa32r53,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r89,lpffaa43fa32r55,lpffaa43fa32r92],[1,2861044976,635544644,753698451,8758807871,18926447543,10,16721997309,5769528278,8051991649,9832360228,7507597247,179883011,344481834,2031651234,21889224819]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r36,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r52,lpffaa43fa32r79,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r93,lpffaa43fa32r94,lpffaa43fa32r95],[4,11444179904,2542178576,3014793804,16903482708,30394617104,102620864558,40,32207966596,75866218392,15030800849,719532044,8126604936,26514250482,2066891004,73697411004]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r52,lpffaa43fa32r79,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r96,lpffaa43fa32r97],[4,11444179904,2542178576,3014793804,162942078852,210149030036,73697411004,40,20668910040,32207966596,128894719356,15030800849,719532044,8126604936,2066891004,18259706968]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r36,lpffaa43fa32r50,lpffaa43fa32r52,lpffaa43fa32r53,lpffaa43fa32r79,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r96,lpffaa43fa32r98,lpffaa43fa32r99],[4,11444179904,2542178576,3014793804,215970579816,189480119996,40,32207966596,53028500964,128894719356,15030800849,719532044,8126604936,2066891004,20668910040,23078113112]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r36,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r85,lpffaa43fa32r52,lpffaa43fa32r53,lpffaa43fa32r79,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r100],[4,11444179904,2542178576,3014793804,115897522156,155547574464,40,23940402580,4133782008,32207966596,126574287640,54486643212,2629454825,719532044,8126604936,28074184588]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r66,lpffaa43fa32r52,lpffaa43fa32r87,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r101,lpffaa43fa32r102],[40,114441799040,25421785760,30147938040,74156035130,505878714060,314815886130,400,437784496380,65794591610,175019024990,147060640970,150308008490,7195320440,11554769799,9114140241]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r50,lpffaa43fa32r52,lpffaa43fa32r80,lpffaa43fa32r103,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r93,lpffaa43fa32r104],[4,11444179904,2542178576,3014793804,34047359496,9547915300,89547914900,40,32207966596,15850503896,51037485340,15030800849,719532044,8126604936,23078113112,2066891004]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r66,lpffaa43fa32r52,lpffaa43fa32r87,lpffaa43fa32r103,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r105],[4,11444179904,2542178576,3014793804,22677289208,39853637628,73697411004,40,13779273360,14951508176,9129853484,23078113112,46219079196,15030800849,719532044,344481834]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r52,lpffaa43fa32r87,lpffaa43fa32r103,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r106],[4,11444179904,2542178576,3014793804,2750470394,73697411004,19926818814,40,6889636680,29056672298,3151294298,59998352556,15030800849,719532044,4975310638,172240917]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r53,lpffaa43fa32r87,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r89,lpffaa43fa32r108],[20,57220899520,12710892880,15073969020,405957288540,244761465855,200,188511780720,120406808300,200557796080,38558358645,261318731020,65027181755,3597660220,2025364498,7296408273]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r50,lpffaa43fa32r52,lpffaa43fa32r53,lpffaa43fa32r80,lpffaa43fa32r103,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r93,lpffaa43fa32r109],[4,11444179904,2542178576,3014793804,9547915300,30585179216,40,32207966596,58962735684,15850503896,51037485340,15030800849,719532044,8126604936,23078113112,2066891004]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r52,lpffaa43fa32r79,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r110,lpffaa43fa32r111],[20,57220899520,12710892880,15073969020,61497481830,811999520,322837787600,200,422889422140,161039832980,96682387740,75154004245,3597660220,40633024680,4564926742,5769528278]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r52,lpffaa43fa32r87,lpffaa43fa32r103,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r112],[4,11444179904,2542178576,3014793804,8278332572,73697411004,15787652528,40,20668910040,24917506012,7290460584,46219079196,15030800849,719532044,836144352,2066891004]⟩]
private theorem lpffaa43fa32k7:FQ.allOk 16 lpffaa43fa32c7=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c8:List FQ.C:=[⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r52,lpffaa43fa32r87,lpffaa43fa32r103,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r110,lpffaa43fa32r113],[44,125885978944,27963964336,33162731844,161158271254,748664790924,188191641894,440,288620030218,65667602338,673761151476,165338809339,7914852484,23725051958,6200673012,16535128032]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r52,lpffaa43fa32r87,lpffaa43fa32r103,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r114],[4,11444179904,2542178576,3014793804,2750470394,73697411004,19926818814,40,13779273360,29056672298,3151294298,46219079196,15030800849,719532044,4975310638,344481834]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r52,lpffaa43fa32r87,lpffaa43fa32r103,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r115],[4,11444179904,2542178576,3014793804,2750470394,73697411004,19926818814,40,6889636680,29056672298,3151294298,59998352556,15030800849,719532044,4975310638,172240917]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r21,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r87,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r71,lpffaa43fa32r111],[4,11444179904,2542178576,3014793804,94716269336,55197308352,49966102548,40,20668910040,24081361660,56921886488,60668909840,15030800849,719532044,128894719356,2066891004]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r66,lpffaa43fa32r52,lpffaa43fa32r87,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r71,lpffaa43fa32r112],[4,11444179904,2542178576,3014793804,18970373312,27478331808,43036358412,40,20668910040,18134228960,5947132700,26260833896,15030800849,719532044,46219079196,2066891004]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r77,lpffaa43fa32r116,lpffaa43fa32r50,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r86,lpffaa43fa32r87,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r71,lpffaa43fa32r113],[4,11444179904,2542178576,3014793804,62006731724,6809421768,44734896744,40,24081361660,43318311392,17271833376,27959372228,15030800849,719532044,128894719356,2066891004]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r66,lpffaa43fa32r52,lpffaa43fa32r87,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r71,lpffaa43fa32r114],[4,11444179904,2542178576,3014793804,25860009992,27478331808,43036358412,40,13779273360,18134228960,5947132700,26260833896,15030800849,719532044,46219079196,344481834]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r87,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r71,lpffaa43fa32r115],[4,11444179904,2542178576,3014793804,32749646672,13699058448,49925995092,40,6889636680,24081361660,1885007960,33150470576,15030800849,719532044,59998352556,172240917]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r52,lpffaa43fa32r79,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r117,lpffaa43fa32r111],[20,57220899520,12710892880,15073969020,152796016670,229058336620,368487055020,200,377240154720,161039832980,187980922580,75154004245,3597660220,40633024680,4564926742,5769528278]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r90,lpffaa43fa32r66,lpffaa43fa32r52,lpffaa43fa32r87,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r118,lpffaa43fa32r112],[40,114441799040,25421785760,30147938040,74156035130,505878714060,314815886130,400,437784496380,65794591610,175019024990,147060640970,150308008490,7195320440,11554769799,9114140241]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r62,lpffaa43fa32r77,lpffaa43fa32r84,lpffaa43fa32r50,lpffaa43fa32r52,lpffaa43fa32r87,lpffaa43fa32r103,lpffaa43fa32r81,lpffaa43fa32r82,lpffaa43fa32r55,lpffaa43fa32r117,lpffaa43fa32r113],[20,57220899520,12710892880,15073969020,46478126200,368487055020,99634094070,200,145283361490,15756471490,334439946180,75154004245,3597660220,24876553190,3100336506,7234118514]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r52,lpffaa43fa32r58,lpffaa43fa32r54,lpffaa43fa32r55,lpffaa43fa32r60,lpffaa43fa32r119,lpffaa43fa32r93],[4,11444179904,2542178576,3014793804,69297190704,75118741284,1627086372,1627086372,40,4133782008,32207966596,25082521279,719532044,8126604936,73491654112,132086039128,66043019564]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r47,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r50,lpffaa43fa32r52,lpffaa43fa32r53,lpffaa43fa32r58,lpffaa43fa32r54,lpffaa43fa32r55,lpffaa43fa32r60,lpffaa43fa32r119,lpffaa43fa32r93,lpffaa43fa32r108],[4,11444179904,2542178576,3014793804,26603144760,8516723052,8516723052,40,32207966596,32359590924,26804930449,719532044,8126604936,13573516468,207872042608,72932656244,2066891004]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r50,lpffaa43fa32r52,lpffaa43fa32r53,lpffaa43fa32r58,lpffaa43fa32r54,lpffaa43fa32r55,lpffaa43fa32r119,lpffaa43fa32r93,lpffaa43fa32r110],[4,11444179904,2542178576,3014793804,5934234720,34653940292,15406359732,15406359732,40,32207966596,53028500964,38861794639,719532044,8126604936,242320226008,38484472844,2066891004]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r50,lpffaa43fa32r52,lpffaa43fa32r53,lpffaa43fa32r58,lpffaa43fa32r54,lpffaa43fa32r55,lpffaa43fa32r119,lpffaa43fa32r93,lpffaa43fa32r117],[4,11444179904,2542178576,3014793804,82881397052,14734675320,22295996412,22295996412,40,32207966596,58962735684,40584203809,719532044,8126604936,235430589328,45374109524,2066891004]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r50,lpffaa43fa32r120,lpffaa43fa32r80,lpffaa43fa32r58,lpffaa43fa32r54,lpffaa43fa32r76,lpffaa43fa32r60,lpffaa43fa32r121,lpffaa43fa32r122,lpffaa43fa32r123],[1,2861044976,635544644,753698451,12157070166,6378339297,10,58662118157,2282463371,2142941597,179883011,1886558407,19999999900,52892589879,2884764139,1033445502]⟩]
private theorem lpffaa43fa32k8:FQ.allOk 16 lpffaa43fa32c8=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c9:List FQ.C:=[⟨[lpffaa43fa32r124,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r77,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r52,lpffaa43fa32r128,lpffaa43fa32r129,lpffaa43fa32r130,lpffaa43fa32r58,lpffaa43fa32r131,lpffaa43fa32r132],[4,2542178576,3014793804,69297190224,66314165960,57238444240,1627086372,1627086372,40,4133782008,24081361660,16253209872,11444179904,102731162784,25082521279,719532044,66043019564]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r107,lpffaa43fa32r52,lpffaa43fa32r128,lpffaa43fa32r129,lpffaa43fa32r133,lpffaa43fa32r134,lpffaa43fa32r135,lpffaa43fa32r136],[4,2542178576,3014793804,32609047004,75118741284,1627086372,1627086372,40,4133782008,57238444240,24081361660,73491654112,11444179904,29354876344,36688143220,24136019,719532044]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r21,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r120,lpffaa43fa32r137,lpffaa43fa32r138,lpffaa43fa32r139,lpffaa43fa32r140,lpffaa43fa32r141,lpffaa43fa32r142,lpffaa43fa32r60,lpffaa43fa32r64],[1,2861044976,2675702023,10,1033445502,6020340415,1220314779,521,17324297556,-837678684,10199764062,635544644,753698451,179883011,19999999900,1220314258]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r91,lpffaa43fa32r52,lpffaa43fa32r137,lpffaa43fa32r143,lpffaa43fa32r139,lpffaa43fa32r140,lpffaa43fa32r141,lpffaa43fa32r142,lpffaa43fa32r65],[2,5722089952,21248929134,2497860552,837679205,837679205,20,2066891004,5273061042,12040680830,8126604936,9786785883,20399528124,1271089288,1507396902,359766022,29432765706]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r138,lpffaa43fa32r139,lpffaa43fa32r140,lpffaa43fa32r141,lpffaa43fa32r142,lpffaa43fa32r67,lpffaa43fa32r69,lpffaa43fa32r144],[1,2861044976,813542665,18779685321,406771593,406771593,10,1033445502,6020340415,-24136019,10199764062,635544644,753698451,179883011,18372913528,16103983298,16510754891]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r107,lpffaa43fa32r52,lpffaa43fa32r128,lpffaa43fa32r139,lpffaa43fa32r145,lpffaa43fa32r146,lpffaa43fa32r147],[4,11444179904,2542178576,3014793804,3254170660,75118741284,1627086372,1627086372,40,4133782008,57238444240,24081361660,73491654112,40799056248,-24136019,719532044,66043019564]⟩]
private theorem lpffaa43fa32k9:FQ.allOk 16 lpffaa43fa32c9=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c10:List FQ.C:=[⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r21,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r148,lpffaa43fa32r107,lpffaa43fa32r137,lpffaa43fa32r149,lpffaa43fa32r87,lpffaa43fa32r79,lpffaa43fa32r150,lpffaa43fa32r127,lpffaa43fa32r151,lpffaa43fa32r152],[2,5722089952,22910774388,20,2066891004,12040680830,401,17559369540,14648595452,401,17559370342,2440629558,-1675358410,1271089288,1507396902,359766022]⟩,⟨[lpffaa43fa32r43,lpffaa43fa32r44,lpffaa43fa32r45,lpffaa43fa32r46,lpffaa43fa32r21,lpffaa43fa32r50,lpffaa43fa32r51,lpffaa43fa32r52,lpffaa43fa32r153,lpffaa43fa32r53,lpffaa43fa32r54,lpffaa43fa32r55,lpffaa43fa32r63,lpffaa43fa32r60,lpffaa43fa32r92,lpffaa43fa32r154,lpffaa43fa32r155],[1,2861044976,635544644,753698451,37324297776,10,1033445502,8051991649,1220314779,17324297676,179883011,2031651234,2493211617,2675702224,1220314779,1220314779,18544612856]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r77,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r52,lpffaa43fa32r156,lpffaa43fa32r129,lpffaa43fa32r130,lpffaa43fa32r131,lpffaa43fa32r157,lpffaa43fa32r158],[10,6355446440,7536984510,173242975560,127028554550,72583296238,19945692936,19945692936,100,10334455020,51134384187,9069019963,47633931018,28610449760,193315998936,1798830110,85717663880,47633931018]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r77,lpffaa43fa32r48,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r156,lpffaa43fa32r129,lpffaa43fa32r130,lpffaa43fa32r131,lpffaa43fa32r159],[1,635544644,753698451,17324297556,17477954533,7270035600,6673432733,1039549478,1039549478,10,1033445502,6020340415,9611315866,8571766388,2861044976,9804813690,179883011,8571766388]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r107,lpffaa43fa32r52,lpffaa43fa32r128,lpffaa43fa32r130,lpffaa43fa32r138,lpffaa43fa32r151,lpffaa43fa32r160,lpffaa43fa32r161,lpffaa43fa32r162,lpffaa43fa32r163],[2,5722089952,34648595112,4537860860,813543186,813543186,20,2066891004,28619222120,12040680830,36745827056,45643491440,-48272038,1271089288,1507396902,16510754891,359766022,16510754891]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r107,lpffaa43fa32r52,lpffaa43fa32r128,lpffaa43fa32r130,lpffaa43fa32r138,lpffaa43fa32r164,lpffaa43fa32r165,lpffaa43fa32r152,lpffaa43fa32r166,lpffaa43fa32r163],[2,5722089952,34648595112,4537860860,813543186,813543186,20,2066891004,28619222120,12040680830,36745827056,45643491440,-48272038,16510754891,1271089288,1507396902,359766022,16510754891]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r107,lpffaa43fa32r52,lpffaa43fa32r128,lpffaa43fa32r130,lpffaa43fa32r138,lpffaa43fa32r167,lpffaa43fa32r165,lpffaa43fa32r168,lpffaa43fa32r169,lpffaa43fa32r163],[2,5722089952,34648595112,4537860860,813543186,813543186,20,2066891004,28619222120,12040680830,36745827056,45643491440,-48272038,16510754891,1271089288,1507396902,359766022,16510754891]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r107,lpffaa43fa32r52,lpffaa43fa32r128,lpffaa43fa32r129,lpffaa43fa32r138,lpffaa43fa32r170,lpffaa43fa32r171,lpffaa43fa32r172,lpffaa43fa32r173,lpffaa43fa32r163,lpffaa43fa32r174],[2,34648595112,4537860860,813543186,813543186,20,2066891004,28619222120,12040680830,36745827056,5722089952,-48272038,1271089288,1507396902,3631827028,359766022,16510754891,11933438591]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r52,lpffaa43fa32r137,lpffaa43fa32r138,lpffaa43fa32r175,lpffaa43fa32r171,lpffaa43fa32r172,lpffaa43fa32r173,lpffaa43fa32r176,lpffaa43fa32r177,lpffaa43fa32r178],[2,19999998858,22910774388,813543186,813543186,20,2066891004,3260995659,8779685171,14648596254,-48272038,18372913528,1507396902,3631827028,359766022,1271089288,3306227012,-5722089952]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r21,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r120,lpffaa43fa32r137,lpffaa43fa32r138,lpffaa43fa32r171,lpffaa43fa32r173,lpffaa43fa32r176,lpffaa43fa32r177,lpffaa43fa32r179,lpffaa43fa32r180,lpffaa43fa32r60,lpffaa43fa32r64],[3,8027106069,30,3100336506,18061021245,3660944337,1563,51972892668,-2513036052,2261095353,539649033,1906633932,4959340518,-2586695566,2861044976,59999999700,3660942774]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r91,lpffaa43fa32r52,lpffaa43fa32r137,lpffaa43fa32r143,lpffaa43fa32r171,lpffaa43fa32r173,lpffaa43fa32r176,lpffaa43fa32r177,lpffaa43fa32r179,lpffaa43fa32r180,lpffaa43fa32r65],[6,63746787402,7493581656,2513037615,2513037615,60,6200673012,15819183126,36122042490,24379814808,29360357649,4522190706,1079298066,3813267864,9918681036,-5173391132,5722089952,88298297118]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r138,lpffaa43fa32r171,lpffaa43fa32r173,lpffaa43fa32r176,lpffaa43fa32r177,lpffaa43fa32r179,lpffaa43fa32r180,lpffaa43fa32r67,lpffaa43fa32r69,lpffaa43fa32r144],[3,2440627995,56339055963,1220314779,1220314779,30,3100336506,18061021245,-72408057,2261095353,539649033,1906633932,4959340518,-2586695566,2861044976,55118740584,48311949894,49532264673]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r52,lpffaa43fa32r137,lpffaa43fa32r129,lpffaa43fa32r138,lpffaa43fa32r175,lpffaa43fa32r171,lpffaa43fa32r173,lpffaa43fa32r176,lpffaa43fa32r177,lpffaa43fa32r181],[2,19999998858,22910774388,813543186,813543186,20,2066891004,3260995659,8779685171,14648596254,2090262924,-48272038,18372913528,1507396902,359766022,1271089288,3306227012,3631827028]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r182,lpffaa43fa32r12,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r156,lpffaa43fa32r130,lpffaa43fa32r183,lpffaa43fa32r184,lpffaa43fa32r185,lpffaa43fa32r186,lpffaa43fa32r151,lpffaa43fa32r187],[12,34332539712,9044381412,147891570372,64415935592,2207966446,120000000600,120,12401346024,72244084980,64415933192,130850631132,60000000300,38732323614,-126623899938,27486962535,7626535728,2158596132]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r182,lpffaa43fa32r12,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r156,lpffaa43fa32r130,lpffaa43fa32r183,lpffaa43fa32r185,lpffaa43fa32r145,lpffaa43fa32r146,lpffaa43fa32r188],[12,34332539712,7626535728,9044381412,225356217600,64415935592,40940290060,120000000600,120,12401346024,72244084980,64415933192,208315278360,60000000300,-165356223552,27486962535,2158596132,77464647228]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r36,lpffaa43fa32r182,lpffaa43fa32r12,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r156,lpffaa43fa32r130,lpffaa43fa32r183,lpffaa43fa32r185,lpffaa43fa32r189,lpffaa43fa32r151,lpffaa43fa32r160,lpffaa43fa32r166],[60,171662698560,816922499088,309858588912,12221089048,49772155844,445070708544,600,62006730120,361220424900,322079665960,576788508432,222535354272,-594387176076,98702489061,38132678640,45221907060,10792980660]⟩]
private theorem lpffaa43fa32k10:FQ.allOk 17 lpffaa43fa32c10=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c11:List FQ.C:=[⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r125,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r36,lpffaa43fa32r12,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r156,lpffaa43fa32r130,lpffaa43fa32r183,lpffaa43fa32r185,lpffaa43fa32r190,lpffaa43fa32r152,lpffaa43fa32r191],[20,57220899520,12710892880,272307499696,103286196304,20664414964,148356902848,200,20668910040,120406808300,49772155844,123950607268,192262836144,74178451424,-198129058692,32900829687,15073969020,3597660220]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r126,lpffaa43fa32r21,lpffaa43fa32r127,lpffaa43fa32r128,lpffaa43fa32r156,lpffaa43fa32r192,lpffaa43fa32r193,lpffaa43fa32r185,lpffaa43fa32r194,lpffaa43fa32r139,lpffaa43fa32r195,lpffaa43fa32r151,lpffaa43fa32r196,lpffaa43fa32r197,lpffaa43fa32r198],[756,2162950001856,569796028956,7824897016344,7560,803355088956,1186136096404,5172543997600,14363288952376,45810154758284,1989491185360,41878175337936,-7971169364865,480471750864,135991556316,101874153978,679410645534]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r185,lpffaa43fa32r139,lpffaa43fa32r195,lpffaa43fa32r151,lpffaa43fa32r196,lpffaa43fa32r55,lpffaa43fa32r199,lpffaa43fa32r200,lpffaa43fa32r201],[4,11444179904,3014793804,272307508032,401595127100,481595126700,40,32207966596,336723443308,714245942864,-134550804705,2542178576,719532044,8126604936,203010317808,13371312550,22608843092]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r126,lpffaa43fa32r36,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r192,lpffaa43fa32r185,lpffaa43fa32r194,lpffaa43fa32r139,lpffaa43fa32r195,lpffaa43fa32r151,lpffaa43fa32r196,lpffaa43fa32r55,lpffaa43fa32r200,lpffaa43fa32r202,lpffaa43fa32r203],[4,11444179904,3014793804,27743771658,40,32207966596,26996291666,67370029378,20186869898,175539115004,-21506589245,2542178576,719532044,8126604936,2066891004,96293481890,46701119338]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r126,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r185,lpffaa43fa32r139,lpffaa43fa32r195,lpffaa43fa32r151,lpffaa43fa32r196,lpffaa43fa32r55,lpffaa43fa32r199,lpffaa43fa32r204,lpffaa43fa32r205,lpffaa43fa32r60,lpffaa43fa32r206,lpffaa43fa32r207],[1,2861044976,753698451,10,8051991649,-1714140352,6771483358,-2644731667,635544644,179883011,2031651234,2675702544,10000000050,1033445502,9999999850,14389842946,9741247463]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r77,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r185,lpffaa43fa32r139,lpffaa43fa32r195,lpffaa43fa32r151,lpffaa43fa32r196,lpffaa43fa32r55,lpffaa43fa32r200,lpffaa43fa32r60,lpffaa43fa32r206,lpffaa43fa32r208],[4,11444179904,3014793804,69297190224,6809421768,40,32207966596,9129853484,59058763216,-1899827797,2542178576,719532044,8126604936,2066891004,73190577832,11539056556,78427045792]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r77,lpffaa43fa32r127,lpffaa43fa32r66,lpffaa43fa32r185,lpffaa43fa32r194,lpffaa43fa32r139,lpffaa43fa32r195,lpffaa43fa32r151,lpffaa43fa32r196,lpffaa43fa32r200,lpffaa43fa32r67,lpffaa43fa32r209,lpffaa43fa32r69],[12,34332539712,9044381412,207891570672,177282356888,120,72244084980,105816606244,156854091584,334030381232,-64519767735,7626535728,2158596132,6200673012,-564698724424,43809876124,193247799576]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r193,lpffaa43fa32r185,lpffaa43fa32r139,lpffaa43fa32r195,lpffaa43fa32r151,lpffaa43fa32r196,lpffaa43fa32r55,lpffaa43fa32r210,lpffaa43fa32r60,lpffaa43fa32r211,lpffaa43fa32r0],[12,34332539712,9044381412,315484715240,120,96623899788,140433775912,386684158068,334030381232,-64519767735,7626535728,2158596132,24379814808,6200673012,364013459040,27389560452,193702672560]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r185,lpffaa43fa32r139,lpffaa43fa32r195,lpffaa43fa32r151,lpffaa43fa32r196,lpffaa43fa32r55,lpffaa43fa32r212,lpffaa43fa32r60,lpffaa43fa32r213,lpffaa43fa32r204,lpffaa43fa32r214],[12,34332539712,9044381412,395388060212,120,96623899788,105816606244,334030381232,-64519767735,7626535728,2158596132,24379814808,167068224236,250214131452,113044215460,156854091584,6200673012]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r193,lpffaa43fa32r185,lpffaa43fa32r215,lpffaa43fa32r139,lpffaa43fa32r195,lpffaa43fa32r151,lpffaa43fa32r196,lpffaa43fa32r55,lpffaa43fa32r60,lpffaa43fa32r216,lpffaa43fa32r0],[12,34332539712,9044381412,288095154788,120,96623899788,58265094556,112788553548,54779120904,334030381232,-64519767735,7626535728,2158596132,24379814808,364013459040,6200673012,221092233012]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r192,lpffaa43fa32r193,lpffaa43fa32r185,lpffaa43fa32r139,lpffaa43fa32r195,lpffaa43fa32r151,lpffaa43fa32r196,lpffaa43fa32r55,lpffaa43fa32r217,lpffaa43fa32r218],[12,34332539712,9044381412,219822647240,615614753844,120,96623899788,855614752644,278395495780,827958878124,664732941872,-126526497855,7626535728,2158596132,24379814808,69234339336,12401346024]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r127,lpffaa43fa32r219,lpffaa43fa32r156,lpffaa43fa32r193,lpffaa43fa32r185,lpffaa43fa32r194,lpffaa43fa32r139,lpffaa43fa32r220,lpffaa43fa32r221,lpffaa43fa32r197],[108,308992857408,68638821552,81399432708,581631430032,3121188314334,3588425925202,1080,75490071726,459336590428,1033292421840,2896640959268,308356446976,2761686749872,534817906887,19427365188,36122042490]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r192,lpffaa43fa32r185,lpffaa43fa32r194,lpffaa43fa32r139,lpffaa43fa32r220,lpffaa43fa32r221,lpffaa43fa32r55,lpffaa43fa32r204,lpffaa43fa32r200],[12,34332539712,7626535728,9044381412,341364051436,477078972176,120,96623899788,221092233012,105816606244,113044215460,334030381232,64519767735,2158596132,24379814808,43809876124,6200673012]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r128,lpffaa43fa32r192,lpffaa43fa32r185,lpffaa43fa32r194,lpffaa43fa32r215,lpffaa43fa32r139,lpffaa43fa32r220,lpffaa43fa32r221,lpffaa43fa32r55,lpffaa43fa32r210],[12,34332539712,7626535728,9044381412,509187387800,120,83428381330,26391036916,221092233012,-62006730120,29132547278,83911668182,334030381232,64519767735,2158596132,11184296350,6200673012]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r36,lpffaa43fa32r77,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r192,lpffaa43fa32r193,lpffaa43fa32r185,lpffaa43fa32r139,lpffaa43fa32r220,lpffaa43fa32r221,lpffaa43fa32r55,lpffaa43fa32r217,lpffaa43fa32r218],[12,34332539712,7626535728,9044381412,615614753844,219822647240,120,96623899788,635792105404,278395495780,827958878124,664732941872,126526497855,2158596132,24379814808,69234339336,12401346024]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r127,lpffaa43fa32r52,lpffaa43fa32r192,lpffaa43fa32r193,lpffaa43fa32r185,lpffaa43fa32r139,lpffaa43fa32r220,lpffaa43fa32r221,lpffaa43fa32r55,lpffaa43fa32r217,lpffaa43fa32r218],[12,34332539712,7626535728,9044381412,219822647240,615614753844,120,96623899788,855614752644,278395495780,827958878124,664732941872,126526497855,2158596132,24379814808,69234339336,12401346024]⟩]
private theorem lpffaa43fa32k11:FQ.allOk 17 lpffaa43fa32c11=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c12:List FQ.C:=[⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r36,lpffaa43fa32r127,lpffaa43fa32r219,lpffaa43fa32r52,lpffaa43fa32r156,lpffaa43fa32r192,lpffaa43fa32r193,lpffaa43fa32r185,lpffaa43fa32r194,lpffaa43fa32r139,lpffaa43fa32r136,lpffaa43fa32r222],[12,34332539712,7626535728,9044381412,496786041776,631761481236,120,12401346024,72244084980,16253209872,311753519028,10457701900,27521241852,135938687784,135608844848,2158596132,27315729663]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r156,lpffaa43fa32r193,lpffaa43fa32r183,lpffaa43fa32r185,lpffaa43fa32r194,lpffaa43fa32r223,lpffaa43fa32r178,lpffaa43fa32r224],[14,8897625016,10551778314,219256249332,162356219040,11727508870,140,14468237028,84284765810,41039833580,88831866584,17420162017,5863754435,-42435134968,41928278569,-51808850800,-40054629664,2518362154]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r156,lpffaa43fa32r193,lpffaa43fa32r183,lpffaa43fa32r185,lpffaa43fa32r194,lpffaa43fa32r179,lpffaa43fa32r180,lpffaa43fa32r224],[42,26692875048,31655334942,657768747996,487068657120,35182526610,420,43404711084,252854297430,123119500740,266495599752,52260486051,17591263305,-127305404904,125784835707,-115371922736,40054629664,7555086462]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r125,lpffaa43fa32r126,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r12,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r156,lpffaa43fa32r193,lpffaa43fa32r183,lpffaa43fa32r185,lpffaa43fa32r194,lpffaa43fa32r225,lpffaa43fa32r181,lpffaa43fa32r224],[14,8897625016,10551778314,219256249332,162356219040,11727508870,140,14468237028,84284765810,41039833580,88831866584,17420162017,5863754435,-42435134968,41928278569,11754221136,40054629664,2518362154]⟩]
private theorem lpffaa43fa32k12:FQ.allOk 17 lpffaa43fa32c12=true:=by decide +kernel
@[reducible] private noncomputable def lpffaa43fa32c13:List FQ.C:=[⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r36,lpffaa43fa32r182,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r156,lpffaa43fa32r130,lpffaa43fa32r138,lpffaa43fa32r151,lpffaa43fa32r160,lpffaa43fa32r226,lpffaa43fa32r162,lpffaa43fa32r227],[60,171662698560,1039457853360,532393943184,12221089048,272307510116,222535354272,222535354272,600,62006730120,361220424900,322079665960,576788508432,394809956244,38132678640,45221907060,148596794019,10792980660,148596794019]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r36,lpffaa43fa32r182,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r156,lpffaa43fa32r130,lpffaa43fa32r138,lpffaa43fa32r228,lpffaa43fa32r165,lpffaa43fa32r152,lpffaa43fa32r166,lpffaa43fa32r227],[60,171662698560,1039457853360,532393943184,12221089048,272307510116,222535354272,222535354272,600,62006730120,361220424900,322079665960,576788508432,394809956244,148596794019,38132678640,45221907060,10792980660,148596794019]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r44,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r36,lpffaa43fa32r182,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r156,lpffaa43fa32r130,lpffaa43fa32r138,lpffaa43fa32r229,lpffaa43fa32r165,lpffaa43fa32r168,lpffaa43fa32r169,lpffaa43fa32r227],[60,171662698560,1039457853360,532393943184,12221089048,272307510116,222535354272,222535354272,600,62006730120,361220424900,322079665960,576788508432,394809956244,148596794019,38132678640,45221907060,10792980660,148596794019]⟩,⟨[lpffaa43fa32r124,lpffaa43fa32r47,lpffaa43fa32r21,lpffaa43fa32r182,lpffaa43fa32r12,lpffaa43fa32r49,lpffaa43fa32r127,lpffaa43fa32r51,lpffaa43fa32r66,lpffaa43fa32r107,lpffaa43fa32r156,lpffaa43fa32r137,lpffaa43fa32r129,lpffaa43fa32r143,lpffaa43fa32r230,lpffaa43fa32r231,lpffaa43fa32r172,lpffaa43fa32r232,lpffaa43fa32r227],[2,32142527330,16744037660,5975791744,837679205,837679205,20,2066891004,12040680830,7298521554,12333473456,2506067782,5722089952,6078952381,1271089288,1507396902,21941092228,359766022,4577316300]⟩]
private theorem lpffaa43fa32k13:FQ.allOk 18 lpffaa43fa32c13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF6463x69p3r0:Rules53 .f 64 ⟨20000000100,20000000100,-19999999900,837679205,16486618872,-17324297676,-382635574,0,2861044976,120,1033445502,6020340415,-10199764062,10,635544644,753698451,179883011⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 0 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pos um ut erz az t0 y0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz um ezr erz az t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit re ut ez t0 y0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpffaa43fa32k0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpffaa43fa32k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d2x0
     ·rcases step53 a (23) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ez erz t0 y0 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.floor ut ez erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr t0 y0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz ut az hz.hw t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr hz.hw t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ez az hz.hw t0 y0 d1x0 d1x2 d1x3
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpffaa43fa32k0 0 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpffaa43fa32k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut ezr hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpffaa43fa32k0 0 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpffaa43fa32k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.cz h.limit h.pay.pole.1 un ezr t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr t0 y0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.ha h.cz h.pay.pole.1 un av ezr t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 un ezr t0 y0 d2x0 d3x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpffaa43fa32k0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpffaa43fa32k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit h.pay.pole.1 ut ezr t0 y0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut ezr hz.hw t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lpffaa43fa32k4 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpffaa43fa32k6 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hK h.b0 h.so h.cz h.pay.pos ut ez y0 d0x0 d1x0 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact False.elim (FQ.f1 lpffaa43fa32k0 0 d0x0 d5x0)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (16) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpffaa43fa32k6 1 ζ h.q.hc h.q.hL h.q.hX h.q.hK h.cz h.pay.pos ut tf y0 d0x0 d1x0 d2x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut ay ez y0 d0x0 d3x0 d4x0 d5x1 d6x0 d7x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpffaa43fa32k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz h.pay.pos ut y0 d0x0 d2x0 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpffaa43fa32k6 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez tf y0 d0x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut tf y0 d0x0 d4x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz ut ez tf y0 d0x0 d4x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut tf y0 d0x0 d4x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut ez tf y0 d0x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz ut ez tf y0 d0x0 d5x1 d5x2 d5x3
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 lpffaa43fa32k6 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 tf y0 d1x0 d4x0 d4x3 d4x5 ve
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lpffaa43fa32k3 0 h.q.he.2 h.q.hv.1 tf d1x1 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpffaa43fa32k6 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos ut y0 d0x0 d1x0 d1x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpffaa43fa32k6 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (8) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lpffaa43fa32k3 1 tf d1x1 d3x0 ve d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpffaa43fa32k6 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos h.pay.pole.1 kz y0 d1x1 d3x0 d3x5 ve d4x0
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lpffaa43fa32k4 0 h.q.hv.1 ez kwz tf d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpffaa43fa32k6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos kwz y0 d0x0 d0x1 d1x0 d2x0
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpffaa43fa32k0 1 d0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz uk az tf y0 d0x0 d0x1 d1x0 d1x2 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k9 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k9 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv cm gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpffaa43fa32k13 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpffaa43fa32k13 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpffaa43fa32k13 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k9 2 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 un uk ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k9 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos re ut ue hs g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lpffaa43fa32k1 0 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k9 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpffaa43fa32k13 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpffaa43fa32k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 9 ζ h.q.hi h.cz h.pay.pos h.pay.pole.1 un uk ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 10 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos re ut ue hs xmu y d1x0 d1x1 d2x0 d2x1 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lpffaa43fa32k1 0 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv xmu y d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f8 lpffaa43fa32k5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpffaa43fa32k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (28) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpffaa43fa32k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv g0x0 wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k10 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpffaa43fa32k0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 1 ζ h.q.hc h.q.hX h.q.hi h.cz uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (20) with d1x0|d1x0
     ·exact False.elim (FQ.f6 lpffaa43fa32k4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
     ·rcases step53 p (158) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 3 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ut ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d4x0
        ·rcases step53 k (53) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 4 ζ h.q.hc h.q.hX h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact False.elim (FQ.f1 lpffaa43fa32k0 0 d0x0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 7 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f3 lpffaa43fa32k2 1 h.q.he.2 d0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 8 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x1 d2x2 d2x3
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 9 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x3 d3x0
       ·exact False.elim (FQ.f3 lpffaa43fa32k2 1 h.q.he.2 d0x1 d1x0 d3x0)
     ·exact False.elim (FQ.f6 lpffaa43fa32k4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz ut uv ie high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k12 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpffaa43fa32k12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF6463x69p3r0

section ProofsLocalPay71PriceProofF6463x69p1r1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp408f541a07r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp408f541a07r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp408f541a07r2:FQ.R:=.le (.mul (2) (.k 64)) (.v 0)
private noncomputable def lp408f541a07r3:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def lp408f541a07r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp408f541a07r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp408f541a07r6:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp408f541a07r7:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp408f541a07r8:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp408f541a07r9:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp408f541a07r10:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp408f541a07r11:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def lp408f541a07r12:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 7))
private noncomputable def lp408f541a07r13:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp408f541a07r14:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def lp408f541a07r15:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp408f541a07r16:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 64))
private noncomputable def lp408f541a07r17:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 22))
private noncomputable def lp408f541a07r18:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp408f541a07r19:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp408f541a07r20:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp408f541a07r21:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp408f541a07r22:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp408f541a07r23:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp408f541a07r24:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp408f541a07r25:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp408f541a07r26:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp408f541a07r27:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def lp408f541a07r28:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lp408f541a07r29:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lp408f541a07r30:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lp408f541a07r31:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def lp408f541a07r32:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp408f541a07r33:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lp408f541a07r34:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lp408f541a07r35:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lp408f541a07r36:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp408f541a07r37:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp408f541a07r38:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp408f541a07r39:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lp408f541a07r40:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp408f541a07r41:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp408f541a07r42:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 64))
private noncomputable def lp408f541a07r43:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 64))
private noncomputable def lp408f541a07r44:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 64))
private noncomputable def lp408f541a07r45:FQ.R:=.le (.v 7) (.k 44)
private noncomputable def lp408f541a07r46:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp408f541a07r47:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lp408f541a07r48:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def lp408f541a07r49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 64))
private noncomputable def lp408f541a07r50:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lp408f541a07r51:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp408f541a07r52:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def lp408f541a07r53:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3478357827) (.sub (.v 0) (.v 1))) (.mul (2970412758) (.v 1))) (.mul (-4395489036) (.v 2))) (.mul (754966188) (.v 3))) (.mul (1959427733) (.sub (.v 4) (.v 5)))) (.mul (-2714393521) (.v 6))) (.mul (-278331918) (.sub (.v 7) (.v 5)))) (.mul (623850613) (.v 8))) (.mul (60847223) (.v 9))) (.mul (323454181) (.v 10))) (.mul (10) (.v 11))) (.mul (75195590) (.v 12))) (.mul (4792405) (.v 13))) (.mul (34791490) (.v 14))) (.k 0)
private noncomputable def lp408f541a07r54:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp408f541a07r55:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp408f541a07r56:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp408f541a07r57:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp408f541a07r58:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp408f541a07r59:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp408f541a07r60:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp408f541a07r61:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp408f541a07r62:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp408f541a07r63:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp408f541a07r64:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp408f541a07r65:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp408f541a07r66:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp408f541a07r67:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp408f541a07r68:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def lp408f541a07r69:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def lp408f541a07r70:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp408f541a07r71:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp408f541a07r72:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp408f541a07r73:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp408f541a07r74:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp408f541a07r75:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp408f541a07r76:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp408f541a07r77:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.neg (.k 2)))
private noncomputable def lp408f541a07r78:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp408f541a07r79:FQ.R:=.le (.mul (64) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp408f541a07r80:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp408f541a07r81:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp408f541a07r82:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lp408f541a07r83:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp408f541a07r84:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp408f541a07r85:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp408f541a07r86:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp408f541a07r87:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp408f541a07r88:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp408f541a07r89:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp408f541a07r90:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp408f541a07r91:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp408f541a07r92:FQ.R:=.le (.k 64) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp408f541a07r93:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp408f541a07r94:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lp408f541a07r95:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp408f541a07r96:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp408f541a07r97:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp408f541a07r98:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp408f541a07r99:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp408f541a07r100:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp408f541a07r101:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp408f541a07r102:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp408f541a07r103:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp408f541a07r104:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp408f541a07r105:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp408f541a07r106:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp408f541a07r107:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp408f541a07r108:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp408f541a07r109:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp408f541a07r110:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp408f541a07r111:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp408f541a07r112:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp408f541a07r113:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp408f541a07r114:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp408f541a07r115:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp408f541a07r116:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp408f541a07r117:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp408f541a07r118:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp408f541a07r119:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp408f541a07r120:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp408f541a07r121:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp408f541a07r122:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp408f541a07r123:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp408f541a07r124:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp408f541a07r125:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3478357827) (.sub (.v 0) (.v 1))) (.mul (2970412758) (.v 1))) (.mul (-4395489036) (.v 2))) (.mul (754966188) (.v 3))) (.mul (1959427733) (.sub (.v 4) (.v 5)))) (.mul (-2714393521) (.v 6))) (.mul (-278331918) (.sub (.v 7) (.v 5)))) (.mul (623850613) (.v 8))) (.mul (4395489256) (.v 6))) (.mul (60847223) (.v 9))) (.mul (323454181) (.v 10))) (.mul (-1358904068) (.v 11))) (.mul (10) (.v 12))) (.mul (75195590) (.v 13))) (.mul (4792405) (.v 14))) (.mul (34791490) (.v 15))) (.k 0)
private noncomputable def lp408f541a07r126:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def lp408f541a07r127:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def lp408f541a07r128:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lp408f541a07r129:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lp408f541a07r130:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp408f541a07r131:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 64))) (.v 15)
private noncomputable def lp408f541a07r132:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp408f541a07r133:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp408f541a07r134:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp408f541a07r135:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def lp408f541a07r136:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp408f541a07r137:FQ.R:=.le (.mul (-15) (.k 64)) (.v 15)
private noncomputable def lp408f541a07r138:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp408f541a07r139:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lp408f541a07r140:FQ.R:=.le (.mul (2) (.k 64)) (.v 13)
private noncomputable def lp408f541a07r141:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def lp408f541a07r142:FQ.R:=.le (.mul (6) (.k 64)) (.v 15)
private noncomputable def lp408f541a07r143:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp408f541a07r144:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp408f541a07r145:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp408f541a07r146:FQ.R:=.le (.mul (4) (.k 64)) (.v 13)
private noncomputable def lp408f541a07r147:FQ.R:=.le (.mul (3) (.k 64)) (.v 14)
private noncomputable def lp408f541a07r148:FQ.R:=.le (.mul (30) (.k 64)) (.v 15)
private noncomputable def lp408f541a07r149:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 64))
private noncomputable def lp408f541a07r150:FQ.R:=.le (.mul (-13) (.k 64)) (.v 15)
private noncomputable def lp408f541a07r151:FQ.R:=.le (.add (.k 57) (.k 1)) (.v 4)
private noncomputable def lp408f541a07r152:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def lp408f541a07r153:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def lp408f541a07r154:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 64))
private noncomputable def lp408f541a07r155:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def lp408f541a07r156:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp408f541a07r157:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp408f541a07r158:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp408f541a07r159:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp408f541a07r160:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp408f541a07r161:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def lp408f541a07r162:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def lp408f541a07r163:FQ.R:=.le (.mul (-10) (.k 64)) (.v 15)
private noncomputable def lp408f541a07r164:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp408f541a07r165:FQ.R:=.le (.v 16) (.mul (2) (.k 64))
private noncomputable def lp408f541a07r166:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def lp408f541a07r167:FQ.R:=.le (.v 16) (.mul (3) (.k 64))
private noncomputable def lp408f541a07r168:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 15))
private noncomputable def lp408f541a07r169:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def lp408f541a07r170:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lp408f541a07r171:FQ.R:=.le (.mul (2) (.k 64)) (.v 11)
private noncomputable def lp408f541a07r172:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp408f541a07r173:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 64))
private noncomputable def lp408f541a07r174:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp408f541a07r175:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp408f541a07r176:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp408f541a07r177:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lp408f541a07r178:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp408f541a07r179:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lp408f541a07r180:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp408f541a07r181:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp408f541a07r182:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 64))
private noncomputable def lp408f541a07r183:FQ.R:=.le (.mul (0) (.k 64)) (.v 15)
private noncomputable def lp408f541a07r184:FQ.R:=.le (.v 4) (.k 57)
private noncomputable def lp408f541a07r185:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp408f541a07r186:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp408f541a07r187:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 64))
private noncomputable def lp408f541a07r188:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp408f541a07r189:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def lp408f541a07r190:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def lp408f541a07r191:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp408f541a07r192:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp408f541a07r193:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 64))
private noncomputable def lp408f541a07r194:FQ.R:=.le (.mul (-12) (.k 64)) (.v 15)
private noncomputable def lp408f541a07r195:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp408f541a07r196:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp408f541a07r197:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp408f541a07r198:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp408f541a07r199:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lp408f541a07r200:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lp408f541a07r201:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp408f541a07r202:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp408f541a07r203:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp408f541a07r204:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp408f541a07r205:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp408f541a07r206:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp408f541a07r207:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp408f541a07r208:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lp408f541a07r209:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp408f541a07r210:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp408f541a07r211:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp408f541a07r212:FQ.R:=.le (.mul (7) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp408f541a07r213:FQ.R:=.le (.mul (-9) (.k 64)) (.v 15)
private noncomputable def lp408f541a07r214:FQ.R:=.le (.mul (8) (.k 64)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp408f541a07r215:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lp408f541a07r216:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def lp408f541a07r217:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def lp408f541a07r218:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def lp408f541a07r219:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp408f541a07r220:FQ.R:=.le (.v 17) (.mul (2) (.k 64))
private noncomputable def lp408f541a07r221:FQ.R:=.le (.v 17) (.mul (3) (.k 64))
private noncomputable def lp408f541a07r222:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp408f541a07r223:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def lp408f541a07r224:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 64))) (.v 14)
private noncomputable def lp408f541a07r225:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp408f541a07c0:List FQ.C:=[⟨[lp408f541a07r0,lp408f541a07r1],[1,1]⟩,⟨[lp408f541a07r1,lp408f541a07r0],[1,1]⟩,⟨[lp408f541a07r2,lp408f541a07r3],[1,1]⟩]
private theorem lp408f541a07k0:FQ.allOk 1 lp408f541a07c0=true:=by decide +kernel
@[reducible] private noncomputable def lp408f541a07c1:List FQ.C:=[⟨[lp408f541a07r1,lp408f541a07r4,lp408f541a07r5],[1,2,1]⟩]
private theorem lp408f541a07k1:FQ.allOk 2 lp408f541a07c1=true:=by decide +kernel
@[reducible] private noncomputable def lp408f541a07c2:List FQ.C:=[⟨[lp408f541a07r6,lp408f541a07r7],[1,1]⟩]
private theorem lp408f541a07k2:FQ.allOk 3 lp408f541a07c2=true:=by decide +kernel
@[reducible] private noncomputable def lp408f541a07c3:List FQ.C:=[⟨[lp408f541a07r8,lp408f541a07r9,lp408f541a07r10,lp408f541a07r11,lp408f541a07r12],[4,4,4,1,4]⟩,⟨[lp408f541a07r13,lp408f541a07r14,lp408f541a07r15,lp408f541a07r16,lp408f541a07r17,lp408f541a07r18,lp408f541a07r19],[10,12,-6,1,10,-6,2]⟩,⟨[lp408f541a07r13,lp408f541a07r20,lp408f541a07r21,lp408f541a07r22,lp408f541a07r23,lp408f541a07r24],[2,1,1,1,-3,1]⟩]
private theorem lp408f541a07k3:FQ.allOk 6 lp408f541a07c3=true:=by decide +kernel
@[reducible] private noncomputable def lp408f541a07c4:List FQ.C:=[⟨[lp408f541a07r8,lp408f541a07r25,lp408f541a07r26,lp408f541a07r27,lp408f541a07r28,lp408f541a07r29,lp408f541a07r30,lp408f541a07r31],[3,3,5,6,1,-1,1,9]⟩,⟨[lp408f541a07r13,lp408f541a07r32,lp408f541a07r27,lp408f541a07r33,lp408f541a07r34,lp408f541a07r35,lp408f541a07r36,lp408f541a07r24],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lp408f541a07k4:FQ.allOk 7 lp408f541a07c4=true:=by decide +kernel
@[reducible] private noncomputable def lp408f541a07c5:List FQ.C:=[⟨[lp408f541a07r8,lp408f541a07r25,lp408f541a07r26,lp408f541a07r37,lp408f541a07r38,lp408f541a07r39,lp408f541a07r40,lp408f541a07r41,lp408f541a07r42],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp408f541a07r8,lp408f541a07r25,lp408f541a07r26,lp408f541a07r37,lp408f541a07r38,lp408f541a07r39,lp408f541a07r40,lp408f541a07r41,lp408f541a07r43],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp408f541a07r8,lp408f541a07r25,lp408f541a07r26,lp408f541a07r37,lp408f541a07r38,lp408f541a07r39,lp408f541a07r41,lp408f541a07r44,lp408f541a07r45],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp408f541a07r13,lp408f541a07r46,lp408f541a07r47,lp408f541a07r48,lp408f541a07r49,lp408f541a07r50,lp408f541a07r51,lp408f541a07r52],[14,4,12,8,-3,6,6,12]⟩]
private theorem lp408f541a07k5:FQ.allOk 8 lp408f541a07c5=true:=by decide +kernel
@[reducible] private noncomputable def lp408f541a07c6:List FQ.C:=[⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r8,lp408f541a07r55,lp408f541a07r56,lp408f541a07r57,lp408f541a07r58,lp408f541a07r59,lp408f541a07r60,lp408f541a07r61,lp408f541a07r62,lp408f541a07r63,lp408f541a07r64,lp408f541a07r65,lp408f541a07r66,lp408f541a07r67],[1,623850613,1420465649,80,507945069,10,60847223,323454181,1164446972,516649003,1164446892,1033297626,-754965868,75195590,4792405,34791490]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r70,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r57,lp408f541a07r58,lp408f541a07r72,lp408f541a07r73,lp408f541a07r74,lp408f541a07r75,lp408f541a07r76,lp408f541a07r77],[4,2495402452,300782360,19169620,10857574084,1024075348,654049468,1377730808,40,243388892,3362191630,8102114068,139165960,12071032912,2068374906,428602173]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r70,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r57,lp408f541a07r58,lp408f541a07r72,lp408f541a07r74,lp408f541a07r75,lp408f541a07r76,lp408f541a07r78,lp408f541a07r79],[2,1247701226,150391180,9584810,1377730008,4563094708,327024734,688865404,20,121694446,1681095815,69582980,6035516456,1034187453,4051057034,798463172]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r70,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r57,lp408f541a07r58,lp408f541a07r73,lp408f541a07r74,lp408f541a07r75,lp408f541a07r80,lp408f541a07r78,lp408f541a07r81],[1,623850613,75195590,4792405,2285791348,684621010,163512367,344432702,10,60847223,1596926344,34791490,3017758228,1034187453,428602173,323454181]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r8,lp408f541a07r56,lp408f541a07r57,lp408f541a07r58,lp408f541a07r59,lp408f541a07r82,lp408f541a07r74,lp408f541a07r36,lp408f541a07r83,lp408f541a07r80,lp408f541a07r84,lp408f541a07r85],[4,2495402452,300782360,19169620,11881651032,2031780276,40,243388892,1293816724,428602173,139165960,17581956144,5428787842,6724383260,10857574084,12153171102]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r8,lp408f541a07r56,lp408f541a07r57,lp408f541a07r58,lp408f541a07r59,lp408f541a07r86,lp408f541a07r82,lp408f541a07r74,lp408f541a07r36,lp408f541a07r80,lp408f541a07r84,lp408f541a07r87],[4,2495402452,300782360,19169620,7748458608,2031780276,40,243388892,1293816724,4133192424,428602173,139165960,2591188036,6724383260,10857574084,6724383260]⟩]
private theorem lp408f541a07k6:FQ.allOk 15 lp408f541a07c6=true:=by decide +kernel
@[reducible] private noncomputable def lp408f541a07c7:List FQ.C:=[⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r88,lp408f541a07r26,lp408f541a07r56,lp408f541a07r57,lp408f541a07r58,lp408f541a07r89,lp408f541a07r72,lp408f541a07r90,lp408f541a07r63,lp408f541a07r91,lp408f541a07r92,lp408f541a07r93,lp408f541a07r94],[2,1247701226,150391180,9584810,83542753876,97377021393,1015890138,20,121694446,2068374906,646908362,68412890741,18877554362,1681095815,3113427904,69582980,1681095815]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r88,lp408f541a07r26,lp408f541a07r95,lp408f541a07r56,lp408f541a07r57,lp408f541a07r96,lp408f541a07r97,lp408f541a07r90,lp408f541a07r62,lp408f541a07r63,lp408f541a07r92,lp408f541a07r93,lp408f541a07r98],[18,11229311034,1353520620,86263290,28453549390,55390988207,10774466395,9143011242,180,771795833,2389066738,17726407943,9928991323,47268166764,2539259942,626246820,323454181]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r88,lp408f541a07r26,lp408f541a07r95,lp408f541a07r56,lp408f541a07r57,lp408f541a07r97,lp408f541a07r90,lp408f541a07r62,lp408f541a07r63,lp408f541a07r92,lp408f541a07r93,lp408f541a07r99,lp408f541a07r98],[54,33687933102,4060561860,258789870,110058114826,203219164605,9169524195,27429033726,540,16428750210,71702323821,15894648975,160327600284,10704963158,1878740460,771795833,970362543]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r8,lp408f541a07r56,lp408f541a07r57,lp408f541a07r100,lp408f541a07r59,lp408f541a07r60,lp408f541a07r101,lp408f541a07r90,lp408f541a07r62,lp408f541a07r92,lp408f541a07r93,lp408f541a07r99,lp408f541a07r102],[6,3743103678,451173540,28754430,4071001750,3047670414,60,11676038706,1940725086,7044211940,4259303810,9242147386,6435741510,3846017131,208748940,121694446,13501455396]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r88,lp408f541a07r26,lp408f541a07r103,lp408f541a07r56,lp408f541a07r57,lp408f541a07r100,lp408f541a07r72,lp408f541a07r62,lp408f541a07r63,lp408f541a07r92,lp408f541a07r93,lp408f541a07r76,lp408f541a07r104],[2,1247701226,150391180,9584810,1521181375,3790312824,506770752,1015890138,20,608472230,752793105,928302710,5717429592,359708504,69582980,105884743,60847223]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r70,lp408f541a07r20,lp408f541a07r56,lp408f541a07r57,lp408f541a07r100,lp408f541a07r59,lp408f541a07r60,lp408f541a07r90,lp408f541a07r62,lp408f541a07r63,lp408f541a07r92,lp408f541a07r93,lp408f541a07r105],[2,1247701226,150391180,9584810,545416237,1077465016,2093355154,20,1825416690,646908362,3362191630,367291308,3362191630,849651752,359708504,69582980,60847223]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r26,lp408f541a07r95,lp408f541a07r56,lp408f541a07r57,lp408f541a07r72,lp408f541a07r90,lp408f541a07r62,lp408f541a07r63,lp408f541a07r92,lp408f541a07r93,lp408f541a07r76,lp408f541a07r106,lp408f541a07r107],[2,1247701226,150391180,9584810,951353030,506771552,1015890138,20,955328542,506770752,725767273,3892012902,359708504,69582980,308420180,912708345,60847223]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r88,lp408f541a07r26,lp408f541a07r103,lp408f541a07r95,lp408f541a07r56,lp408f541a07r57,lp408f541a07r100,lp408f541a07r72,lp408f541a07r63,lp408f541a07r92,lp408f541a07r93,lp408f541a07r76,lp408f541a07r108],[2,1247701226,150391180,9584810,3331003700,1933707404,506770752,928302710,1015890138,20,608472230,1681095815,5717429592,359708504,69582980,1034187453,60847223]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r95,lp408f541a07r56,lp408f541a07r57,lp408f541a07r100,lp408f541a07r72,lp408f541a07r90,lp408f541a07r63,lp408f541a07r92,lp408f541a07r93,lp408f541a07r76,lp408f541a07r75,lp408f541a07r109,lp408f541a07r110],[30,18715518390,2255867700,143772150,33113412910,15238352070,300,10061788810,25216437225,6666855920,47383699360,5395627560,1043744700,15512811795,30430416440,46735268,865973077]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r88,lp408f541a07r103,lp408f541a07r95,lp408f541a07r56,lp408f541a07r57,lp408f541a07r72,lp408f541a07r63,lp408f541a07r92,lp408f541a07r93,lp408f541a07r76,lp408f541a07r111,lp408f541a07r75,lp408f541a07r112],[22,13724713486,1654302980,105432910,6521665315,3749061582,23597718870,11174791518,220,18492053965,40986725232,3956793544,765412780,11376061983,182541669,10978246746,486777784]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r103,lp408f541a07r95,lp408f541a07r56,lp408f541a07r57,lp408f541a07r100,lp408f541a07r72,lp408f541a07r90,lp408f541a07r63,lp408f541a07r92,lp408f541a07r93,lp408f541a07r76,lp408f541a07r75,lp408f541a07r113],[12,7486207356,902347080,57508860,2338590892,12871483020,6095340828,120,2433888920,10086574890,702033620,19701244032,2158251024,417497880,6205124718,10302755856,60847223]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r95,lp408f541a07r56,lp408f541a07r57,lp408f541a07r100,lp408f541a07r72,lp408f541a07r90,lp408f541a07r63,lp408f541a07r114,lp408f541a07r92,lp408f541a07r93,lp408f541a07r76,lp408f541a07r75,lp408f541a07r115],[24,14972414712,1804694160,115017720,25742966040,12190681656,240,2433888920,20173149780,6081249024,34725306280,9544959624,4316502048,834995760,12410249436,29959875280,60847223]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r56,lp408f541a07r57,lp408f541a07r100,lp408f541a07r116,lp408f541a07r72,lp408f541a07r61,lp408f541a07r92,lp408f541a07r93,lp408f541a07r99,lp408f541a07r76,lp408f541a07r111,lp408f541a07r75,lp408f541a07r117],[118,73614372334,8873079620,565503790,59937518142,1180,40767682610,202712932478,47085096515,104199113140,12095719886,4105395820,1825416370,8917503157,851861602,518667706248,180342462588]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r8,lp408f541a07r56,lp408f541a07r57,lp408f541a07r59,lp408f541a07r92,lp408f541a07r93,lp408f541a07r99,lp408f541a07r111,lp408f541a07r36,lp408f541a07r118,lp408f541a07r80,lp408f541a07r84,lp408f541a07r119],[50,31192530650,3759779500,239620250,76709867910,25397253450,500,16172709050,7672514960,1739574500,264039528,1125121283,219774451800,86049109720,84054790750,128773871995,225729398690]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r8,lp408f541a07r56,lp408f541a07r57,lp408f541a07r100,lp408f541a07r59,lp408f541a07r60,lp408f541a07r101,lp408f541a07r90,lp408f541a07r62,lp408f541a07r92,lp408f541a07r93,lp408f541a07r99,lp408f541a07r120],[120,74862073560,9023470800,575088600,143301705565,60953408280,1200,233520774120,38814501720,146509845215,90811682615,179217341305,128714830200,20664278470,4174978800,183646354,3375363849]⟩,⟨[lp408f541a07r53,lp408f541a07r54,lp408f541a07r68,lp408f541a07r69,lp408f541a07r70,lp408f541a07r8,lp408f541a07r56,lp408f541a07r57,lp408f541a07r121,lp408f541a07r73,lp408f541a07r82,lp408f541a07r74,lp408f541a07r75,lp408f541a07r98,lp408f541a07r122,lp408f541a07r123,lp408f541a07r124],[28,17467817164,2105476520,134187340,67484407368,13112037644,14222461932,280,131155681608,12996237940,3000215211,974161720,123073693008,160130578,101122221228,8518611220,1543591666]⟩]
private theorem lp408f541a07k7:FQ.allOk 16 lp408f541a07c7=true:=by decide +kernel
@[reducible] private noncomputable def lp408f541a07c8:List FQ.C:=[⟨[lp408f541a07r125,lp408f541a07r126,lp408f541a07r127,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r72,lp408f541a07r101,lp408f541a07r128,lp408f541a07r129,lp408f541a07r130,lp408f541a07r82,lp408f541a07r131,lp408f541a07r132],[2,150391180,9584810,3874229144,327024734,688865404,20,121694446,302475040,344433322,2673324986,1247701226,6632007158,3362191470,1227065345,69582980,4051057034]⟩,⟨[lp408f541a07r125,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r89,lp408f541a07r128,lp408f541a07r129,lp408f541a07r82,lp408f541a07r131,lp408f541a07r133,lp408f541a07r75,lp408f541a07r132],[2,150391180,9584810,3362191470,512037674,327024734,688865404,20,121694446,3362191630,1247701226,6632007158,1227065345,69582980,646908362,6035516456,4051057034]⟩,⟨[lp408f541a07r125,lp408f541a07r126,lp408f541a07r127,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r72,lp408f541a07r101,lp408f541a07r128,lp408f541a07r129,lp408f541a07r130,lp408f541a07r134,lp408f541a07r135,lp408f541a07r136,lp408f541a07r137],[1,75195590,4792405,4265118129,163512367,344432702,10,60847223,323454181,1034187453,623850613,988000022,1983570775,1723053477,302475040,16525196,34791490]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r88,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r89,lp408f541a07r72,lp408f541a07r130,lp408f541a07r138,lp408f541a07r139,lp408f541a07r140,lp408f541a07r141,lp408f541a07r142,lp408f541a07r143],[1,623850613,688866024,5299305582,163512367,344432702,10,60847223,1034187453,323454181,3017758228,-66100784,1358904068,75195590,4792405,34791490,2025528517]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r60,lp408f541a07r144,lp408f541a07r130,lp408f541a07r138,lp408f541a07r145,lp408f541a07r139,lp408f541a07r146,lp408f541a07r147,lp408f541a07r148],[2,1247701226,5210891637,327024734,688865404,20,121694446,646908362,2066597452,2714394541,3362191470,-132201568,1336662493,2717808136,150391180,9584810,69582980]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r126,lp408f541a07r127,lp408f541a07r26,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r130,lp408f541a07r139,lp408f541a07r149,lp408f541a07r150,lp408f541a07r151,lp408f541a07r80,lp408f541a07r152],[1,623850613,75195590,4792405,4164878115,1211872785,1719817854,10,60847223,323454181,1681095735,1358904068,-360371484,34791490,3400913669,1681095815,4126155456]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r56,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r139,lp408f541a07r149,lp408f541a07r150,lp408f541a07r151,lp408f541a07r75,lp408f541a07r80,lp408f541a07r153],[2,1247701226,150391180,9584810,3362191470,5940825516,1015890138,20,121694446,646908362,2717808136,139165959,69582980,3362191630,8790978072,3362191630,2066596212]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r126,lp408f541a07r88,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r130,lp408f541a07r139,lp408f541a07r154,lp408f541a07r67,lp408f541a07r155,lp408f541a07r156,lp408f541a07r80],[1,623850613,75195590,688866024,5299305582,163512367,344432702,10,60847223,323454181,3017758228,1358904068,-16525196,4792405,34791490,2025528517,1681095815]⟩]
private theorem lp408f541a07k8:FQ.allOk 16 lp408f541a07c8=true:=by decide +kernel
@[reducible] private noncomputable def lp408f541a07c9:List FQ.C:=[⟨[lp408f541a07r125,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r60,lp408f541a07r157,lp408f541a07r128,lp408f541a07r129,lp408f541a07r130,lp408f541a07r131,lp408f541a07r158,lp408f541a07r159],[5,375977950,23962025,4495171943,9201815440,779364509,3319089854,50,304236115,1617270905,5966858021,4790779032,3119253065,10192312519,3910306732,173957450,2143010865,4790779032]⟩,⟨[lp408f541a07r125,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r60,lp408f541a07r157,lp408f541a07r128,lp408f541a07r129,lp408f541a07r130,lp408f541a07r82,lp408f541a07r131,lp408f541a07r159],[20,1503911800,95848100,29981548616,28235218300,4831866728,14990768108,200,1216944460,6469083620,39297110312,24306342204,12477012260,33911615308,3640366084,2143010865,695829800,24306342204]⟩,⟨[lp408f541a07r125,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r160,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r157,lp408f541a07r128,lp408f541a07r129,lp408f541a07r131,lp408f541a07r133,lp408f541a07r75,lp408f541a07r158,lp408f541a07r159],[15,1127933850,71886075,25216436025,15874526124,5966858021,2338093527,9957269562,150,912708345,8405479075,9357759195,30576937557,521872350,4851812715,17697778217,6429032595,14372337096]⟩,⟨[lp408f541a07r125,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r160,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r157,lp408f541a07r128,lp408f541a07r129,lp408f541a07r82,lp408f541a07r131,lp408f541a07r133,lp408f541a07r75,lp408f541a07r159],[60,4511735400,287544300,100865744100,73784556648,39297110312,14495600184,44972304324,600,3650833380,33621916300,37431036780,101734845924,6429032595,2087489400,19407250860,50218208564,72919026612]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r72,lp408f541a07r101,lp408f541a07r129,lp408f541a07r130,lp408f541a07r138,lp408f541a07r66,lp408f541a07r161,lp408f541a07r162,lp408f541a07r163,lp408f541a07r164],[2,1247701226,3874229144,327024734,688865404,20,121694446,302475040,344433322,2673324986,5384305932,3362191470,-132201568,150391180,9584810,2025528517,69582980,2025528517]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r72,lp408f541a07r101,lp408f541a07r129,lp408f541a07r130,lp408f541a07r138,lp408f541a07r165,lp408f541a07r140,lp408f541a07r67,lp408f541a07r166,lp408f541a07r164],[2,1247701226,3874229144,327024734,688865404,20,121694446,302475040,344433322,2673324986,5384305932,3362191470,-132201568,2025528517,150391180,9584810,69582980,2025528517]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r70,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r72,lp408f541a07r101,lp408f541a07r129,lp408f541a07r130,lp408f541a07r138,lp408f541a07r167,lp408f541a07r140,lp408f541a07r141,lp408f541a07r142,lp408f541a07r164,lp408f541a07r168],[2,1247701226,5084129304,327024734,688865404,20,121694446,646908362,2068374906,14342664380,3967141550,-132201568,4265118129,150391180,9584810,69582980,4265118129,4479179224]⟩,⟨[lp408f541a07r125,lp408f541a07r70,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r72,lp408f541a07r101,lp408f541a07r128,lp408f541a07r130,lp408f541a07r138,lp408f541a07r169,lp408f541a07r170,lp408f541a07r171,lp408f541a07r172,lp408f541a07r164,lp408f541a07r173],[2,604950080,4479179224,327024734,688865404,20,121694446,646908362,2068374906,1247701226,3967141550,-132201568,150391180,9584810,561456650,69582980,2025528517,1517637627]⟩,⟨[lp408f541a07r125,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r60,lp408f541a07r144,lp408f541a07r130,lp408f541a07r138,lp408f541a07r145,lp408f541a07r170,lp408f541a07r171,lp408f541a07r172,lp408f541a07r174,lp408f541a07r175,lp408f541a07r176],[2,5210891637,327024734,688865404,20,121694446,646908362,2066597452,2714394541,3362191470,-132201568,1336662493,9584810,561456650,69582980,150391180,357499710,-1247701226]⟩,⟨[lp408f541a07r125,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r60,lp408f541a07r144,lp408f541a07r130,lp408f541a07r138,lp408f541a07r145,lp408f541a07r170,lp408f541a07r172,lp408f541a07r174,lp408f541a07r175,lp408f541a07r177,lp408f541a07r178],[6,15632674911,981074202,2066596212,60,365083338,1940725086,6199792356,8143183623,10086574410,-396604704,4009987479,28754430,208748940,451173540,1072499130,-436668724,1247701226]⟩,⟨[lp408f541a07r125,lp408f541a07r88,lp408f541a07r8,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r72,lp408f541a07r144,lp408f541a07r128,lp408f541a07r130,lp408f541a07r138,lp408f541a07r145,lp408f541a07r170,lp408f541a07r172,lp408f541a07r164,lp408f541a07r174,lp408f541a07r179],[2,1930415336,4245683969,327024734,688865404,20,121694446,646908362,1034187453,686244576,1431776134,-132201568,2301870161,9584810,69582980,357499710,150391180,561456650]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r127,lp408f541a07r26,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r60,lp408f541a07r157,lp408f541a07r129,lp408f541a07r130,lp408f541a07r180,lp408f541a07r181,lp408f541a07r182,lp408f541a07r66,lp408f541a07r183],[2,1247701226,9584810,11730669899,2423745570,3439635708,20,121694446,646908362,6840549377,3400913669,4084019202,3362191470,4851397243,-3400913669,1342334760,150391180,69582980]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r126,lp408f541a07r127,lp408f541a07r26,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r60,lp408f541a07r157,lp408f541a07r129,lp408f541a07r130,lp408f541a07r181,lp408f541a07r149,lp408f541a07r150,lp408f541a07r184],[1,623850613,75195590,4792405,8291033571,1211872785,1719817854,10,60847223,323454181,10697370553,4126155456,6893406844,1681095735,-4126155456,671167380,34791490,4851397243]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r89,lp408f541a07r129,lp408f541a07r181,lp408f541a07r149,lp408f541a07r150,lp408f541a07r75,lp408f541a07r133,lp408f541a07r185],[10,6238506130,751955900,47924050,16810957350,12297426108,2415933364,7495384054,100,608472230,16810958150,10717301524,-12153171102,1860276557,347914900,13973354144,3234541810,12153171102]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r126,lp408f541a07r127,lp408f541a07r8,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r129,lp408f541a07r130,lp408f541a07r181,lp408f541a07r149,lp408f541a07r150,lp408f541a07r36,lp408f541a07r186,lp408f541a07r80],[10,6238506130,751955900,47924050,29108383458,2415933364,7495384054,100,608472230,3234541810,10717301524,16810957350,-12153171102,1860276557,347914900,-2837603206,-12153171102,16810958150]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r88,lp408f541a07r8,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r60,lp408f541a07r157,lp408f541a07r129,lp408f541a07r130,lp408f541a07r181,lp408f541a07r187,lp408f541a07r66,lp408f541a07r161,lp408f541a07r166],[10,6238506130,14990774308,14117609150,2415933364,7495384054,100,608472230,3234541810,19648555156,12153171102,10717301524,1820183042,-12153171102,1860276557,751955900,47924050,347914900]⟩]
private theorem lp408f541a07k9:FQ.allOk 17 lp408f541a07c9=true:=by decide +kernel
@[reducible] private noncomputable def lp408f541a07c10:List FQ.C:=[⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r126,lp408f541a07r8,lp408f541a07r20,lp408f541a07r65,lp408f541a07r58,lp408f541a07r72,lp408f541a07r157,lp408f541a07r129,lp408f541a07r188,lp408f541a07r181,lp408f541a07r154,lp408f541a07r67,lp408f541a07r155,lp408f541a07r189,lp408f541a07r190,lp408f541a07r75],[4,2495402452,300782360,2889213252,3480328752,40,243388892,1293816724,1378916604,2834325964,2756054514,-4134971118,623061069,19169620,139165960,9480437454,10690932992,5178821484]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r126,lp408f541a07r88,lp408f541a07r8,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r89,lp408f541a07r101,lp408f541a07r129,lp408f541a07r181,lp408f541a07r154,lp408f541a07r67,lp408f541a07r155,lp408f541a07r133,lp408f541a07r185],[10,6238506130,751955900,16810957350,12297426108,2415933364,7495384054,100,608472230,2837604006,13973354144,10717301524,-12153171102,1860276557,47924050,347914900,3234541810,12153171102]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r56,lp408f541a07r65,lp408f541a07r157,lp408f541a07r130,lp408f541a07r191,lp408f541a07r181,lp408f541a07r192,lp408f541a07r139,lp408f541a07r193,lp408f541a07r66,lp408f541a07r194,lp408f541a07r133,lp408f541a07r195],[3,1871551839,14377215,2512541738,11284277871,1523835207,30,1072623585,7823349183,4379895371,12979770873,1072623585,12516672466,-2391641331,225586770,104374470,240195867,182541669]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r127,lp408f541a07r56,lp408f541a07r65,lp408f541a07r72,lp408f541a07r181,lp408f541a07r139,lp408f541a07r193,lp408f541a07r66,lp408f541a07r194,lp408f541a07r76,lp408f541a07r196,lp408f541a07r197,lp408f541a07r198,lp408f541a07r199,lp408f541a07r200,lp408f541a07r75],[2,1247701226,9584810,1015890138,20,1681095815,2554478681,7826765498,-985955324,150391180,69582980,1034187453,253385376,1692621075,60847223,6494048244,10585301865,7098356997]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r56,lp408f541a07r65,lp408f541a07r72,lp408f541a07r181,lp408f541a07r139,lp408f541a07r193,lp408f541a07r66,lp408f541a07r194,lp408f541a07r76,lp408f541a07r198,lp408f541a07r201,lp408f541a07r75,lp408f541a07r202],[2,1247701226,9584810,13291464444,3385242150,1015890138,20,1681095815,4500485132,11718778400,-985955324,150391180,69582980,1034187453,60847223,9929272974,8790978072,3892012902]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r56,lp408f541a07r65,lp408f541a07r72,lp408f541a07r181,lp408f541a07r139,lp408f541a07r193,lp408f541a07r66,lp408f541a07r194,lp408f541a07r76,lp408f541a07r196,lp408f541a07r75,lp408f541a07r203,lp408f541a07r204],[2,1247701226,9584810,52433812,3385242150,1015890138,20,1681095815,1190727474,5099263084,-985955324,150391180,69582980,1034187453,3309757658,8790978072,2727502414,60847223]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r127,lp408f541a07r8,lp408f541a07r56,lp408f541a07r65,lp408f541a07r72,lp408f541a07r181,lp408f541a07r139,lp408f541a07r193,lp408f541a07r66,lp408f541a07r194,lp408f541a07r76,lp408f541a07r196,lp408f541a07r201,lp408f541a07r75,lp408f541a07r205,lp408f541a07r206],[2,1247701226,9584810,7056867910,1015890138,20,1681095815,2554478681,7826765498,-985955324,150391180,69582980,1034187453,3781819331,4091253621,10626790952,618868420,60847223]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r127,lp408f541a07r8,lp408f541a07r56,lp408f541a07r65,lp408f541a07r59,lp408f541a07r130,lp408f541a07r181,lp408f541a07r139,lp408f541a07r193,lp408f541a07r66,lp408f541a07r194,lp408f541a07r198,lp408f541a07r201,lp408f541a07r36,lp408f541a07r186,lp408f541a07r80],[2,1247701226,9584810,16676706594,1015890138,20,646908362,13291464444,4500485132,11718778400,-985955324,150391180,69582980,60847223,9929272974,-4500486372,3892012902,3362191630]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r127,lp408f541a07r8,lp408f541a07r160,lp408f541a07r56,lp408f541a07r65,lp408f541a07r72,lp408f541a07r181,lp408f541a07r139,lp408f541a07r193,lp408f541a07r66,lp408f541a07r194,lp408f541a07r76,lp408f541a07r205,lp408f541a07r207,lp408f541a07r75,lp408f541a07r208],[16,9981609808,76678480,53979468960,1856605740,8127121104,160,13448766520,-10437593780,867277528,7084917587,1203129440,556663840,8273499624,3713210200,486777784,83776590456,59890240716]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r127,lp408f541a07r88,lp408f541a07r26,lp408f541a07r56,lp408f541a07r65,lp408f541a07r72,lp408f541a07r130,lp408f541a07r191,lp408f541a07r181,lp408f541a07r139,lp408f541a07r193,lp408f541a07r66,lp408f541a07r194,lp408f541a07r76,lp408f541a07r209,lp408f541a07r210],[6,3743103678,28754430,15180805726,2622194580,3047670414,60,5043287445,28995128796,13050285082,34540530426,25033344932,-4783282662,451173540,208748940,3102562359,6435741510,365083338]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r56,lp408f541a07r65,lp408f541a07r59,lp408f541a07r211,lp408f541a07r72,lp408f541a07r157,lp408f541a07r130,lp408f541a07r191,lp408f541a07r181,lp408f541a07r192,lp408f541a07r139,lp408f541a07r212,lp408f541a07r213],[3,1871551839,225586770,14377215,3513638922,1523835207,30,294157686,182541669,676204857,1230292577,3085698719,1373508767,3072775393,2217618953,4728227922,931307979,104374470]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r56,lp408f541a07r65,lp408f541a07r59,lp408f541a07r211,lp408f541a07r72,lp408f541a07r157,lp408f541a07r130,lp408f541a07r191,lp408f541a07r181,lp408f541a07r192,lp408f541a07r139,lp408f541a07r137,lp408f541a07r214],[3,1871551839,225586770,14377215,3513638922,1523835207,30,294157686,182541669,676204857,1230292577,3085698719,1373508767,3072775393,2217618953,4728227922,104374470,931307979]⟩,⟨[lp408f541a07r125,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r160,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r157,lp408f541a07r191,lp408f541a07r181,lp408f541a07r192,lp408f541a07r215,lp408f541a07r176,lp408f541a07r216],[24,1804694160,115017720,40811829703,37822973161,4278606223,3131087400,9059594256,240,1460333352,7762900344,13448766520,465532063,-16330776554,13951148330,-16882398440,-14972414712,834995760]⟩,⟨[lp408f541a07r125,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r160,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r157,lp408f541a07r191,lp408f541a07r181,lp408f541a07r192,lp408f541a07r177,lp408f541a07r178,lp408f541a07r216],[24,1804694160,115017720,40811829703,37822973161,4278606223,3131087400,9059594256,240,1460333352,7762900344,13448766520,465532063,-16330776554,13951148330,-11891593536,4990804904,834995760]⟩,⟨[lp408f541a07r125,lp408f541a07r126,lp408f541a07r127,lp408f541a07r88,lp408f541a07r8,lp408f541a07r26,lp408f541a07r160,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r157,lp408f541a07r181,lp408f541a07r192,lp408f541a07r217,lp408f541a07r179,lp408f541a07r216],[3,225586770,14377215,5043287205,4786063153,465532063,476634270,391385925,1132449282,30,182541669,970362543,1681095815,-2157730085,1860276557,238747966,1871551839,104374470]⟩]
private theorem lp408f541a07k10:FQ.allOk 17 lp408f541a07c10=true:=by decide +kernel
@[reducible] private noncomputable def lp408f541a07c11:List FQ.C:=[⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r88,lp408f541a07r8,lp408f541a07r160,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r157,lp408f541a07r129,lp408f541a07r130,lp408f541a07r138,lp408f541a07r66,lp408f541a07r161,lp408f541a07r218,lp408f541a07r163,lp408f541a07r219],[60,37431036780,50647535536,124002765212,39297110312,14495600184,44972304324,600,3650833380,19407250860,33621916300,64303809144,50218208564,44646637368,4511735400,287544300,18229756653,2087489400,18229756653]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r88,lp408f541a07r8,lp408f541a07r160,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r157,lp408f541a07r129,lp408f541a07r130,lp408f541a07r138,lp408f541a07r220,lp408f541a07r140,lp408f541a07r67,lp408f541a07r166,lp408f541a07r219],[60,37431036780,50647535536,124002765212,39297110312,14495600184,44972304324,600,3650833380,19407250860,33621916300,64303809144,50218208564,44646637368,18229756653,4511735400,287544300,2087489400,18229756653]⟩,⟨[lp408f541a07r125,lp408f541a07r54,lp408f541a07r88,lp408f541a07r8,lp408f541a07r160,lp408f541a07r20,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r157,lp408f541a07r129,lp408f541a07r130,lp408f541a07r138,lp408f541a07r221,lp408f541a07r140,lp408f541a07r141,lp408f541a07r142,lp408f541a07r219],[60,37431036780,50647535536,124002765212,39297110312,14495600184,44972304324,600,3650833380,19407250860,33621916300,64303809144,50218208564,44646637368,18229756653,4511735400,287544300,2087489400,18229756653]⟩,⟨[lp408f541a07r125,lp408f541a07r88,lp408f541a07r8,lp408f541a07r160,lp408f541a07r56,lp408f541a07r71,lp408f541a07r65,lp408f541a07r58,lp408f541a07r59,lp408f541a07r157,lp408f541a07r144,lp408f541a07r128,lp408f541a07r130,lp408f541a07r222,lp408f541a07r223,lp408f541a07r224,lp408f541a07r171,lp408f541a07r225,lp408f541a07r219],[9,3207353066,20618822290,6094101877,1174157775,3397347846,90,547625007,2911087629,3047934143,2993029953,5614655517,11922508549,2749891812,676760310,43131645,11668590945,313123410,2285509005]⟩]
private theorem lp408f541a07k11:FQ.allOk 18 lp408f541a07c11=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF6463x69p1r1:Rules53 .f 64 ⟨3478357827,2970412758,-4395489036,754966188,1959427733,-2714393521,-278331918,0,623850613,4395489256,60847223,323454181,-1358904068,10,75195590,4792405,34791490⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp408f541a07k6 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos um ut ez erz az t0 y0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz av ez ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ezr erz t0 y0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ez ezr erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp408f541a07k0 0 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp408f541a07k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 12 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit re ut ue t0 y0 d0x0 d1x0 d1x3 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 t0 y0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr t0 y0 d0x0 d1x3
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp408f541a07k3 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp408f541a07k6 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp408f541a07k6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp408f541a07k3 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp408f541a07k1 0 d1x0 d2x0 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp408f541a07k6 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos kwz y0 d0x0 d2x0 d3x0 d4x0
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lp408f541a07k0 1 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz uk kwz tf y0 d0x0 d1x2 d2x0 d2x2 d3x1
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp408f541a07k6 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp408f541a07k6 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d0x0 d0x5 ve d1x1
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k8 0 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k8 0 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp408f541a07k0 1 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k8 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k8 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k8 2 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp408f541a07k11 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 4 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp408f541a07k11 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 5 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp408f541a07k11 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 6 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k8 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um ut ie hk g0x0 wax1 wax2 wax3 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k8 4 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp408f541a07k11 3 ζ h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 7 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp408f541a07k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 8 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 9 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 10 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut ur cm ie hk rv xmu y d0x0 d1x0 d2x1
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
   ·exact False.elim (FQ.f8 lp408f541a07k5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp408f541a07k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 11 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hw high.eq wax0 wax1 wax2
   ·rcases step53 r (57) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (35) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k9 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp408f541a07k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 0 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact False.elim (FQ.f6 lp408f541a07k3 1 h.q.he.2 hg high.eq wax0 d0x0 d2x1 d2x3)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp408f541a07k8 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp408f541a07k0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lp408f541a07k4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 3 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f7 lp408f541a07k4 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact False.elim (FQ.f1 lp408f541a07k0 0 d0x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x1 d3x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 6 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 7 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp408f541a07k5 3 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 8 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact False.elim (FQ.f6 lp408f541a07k3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp408f541a07k10 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF6463x69p1r1
