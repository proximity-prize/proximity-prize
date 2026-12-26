import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1482289952 (.sub (.v 0) (.v 1))) (.mul 1461990943 (.v 1))) (.mul (-1628392799) (.v 2))) (.mul 458434939 (.v 3))) (.mul 870105245 (.sub (.v 4) (.v 5)))) (.mul (-1328524184) (.v 6))) (.mul 349534699 (.v 7))) (.mul 29599750 (.v 8))) (.mul 44318579 (.v 9))) (.mul 178383529 (.v 10))) (.mul 54047985 (.v 11))) (.mul 44194888 (.v 12))) (.mul 29730571 (.v 13))) (.k 0)
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def _fqr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def _fqr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def _fqr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def _fqr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def _fqr16:FQ.R:=.le (.k 1024) (.v 10)
private noncomputable def _fqr17:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 13)
private noncomputable def _fqr18:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr19:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def _fqr20:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr21:FQ.R:=.le (.add (.sub (.mul 4 (.v 1)) (.mul 3 (.v 2))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr22:FQ.R:=.le (.sub (.mul 2 (.v 5)) (.mul 2 (.v 2))) (.v 6)
private noncomputable def _fqr23:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def _fqr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 1024)
private noncomputable def _fqr25:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 4)) (.mul 4 (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul 31 (.v 2))) (.k 1))
private noncomputable def _fqr26:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr27:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def _fqr28:FQ.R:=.le (.neg (.k 1024)) (.v 11)
private noncomputable def _fqr29:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 12)
private noncomputable def _fqr30:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr31:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr32:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def _fqr33:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def _fqr34:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def _fqr35:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 1024)
private noncomputable def _fqr36:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 13)
private noncomputable def _fqr37:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def _fqr38:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def _fqr39:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def _fqr40:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def _fqr41:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def _fqr42:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 1024)
private noncomputable def _fqr43:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def _fqr44:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 15)))
private noncomputable def _fqr45:FQ.R:=.le (.add (.sub (.v 0) (.mul 2 (.v 1))) (.k 1)) (.v 2)
private noncomputable def _fqr46:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def _fqr47:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr48:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def _fqr49:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def _fqr50:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def _fqr51:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def _fqr52:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def _fqr53:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def _fqr54:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr55:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.v 14) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 15)))))
private noncomputable def _fqr56:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 15)))))
private noncomputable def _fqr57:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 14))) (.mul 2 (.v 15))
private noncomputable def _fqr58:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr59:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 15))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr60:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 15))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr61:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr62:FQ.R:=.le (.v 15) (.add (.v 4) (.v 0))
private noncomputable def _fqr63:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def _fqr64:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 14))))) (.mul 2 (.v 8))
private noncomputable def _fqr65:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 14)))))
private noncomputable def _fqr66:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr67:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 14))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr68:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 15))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr69:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def _fqr70:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def _fqr71:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def _fqr72:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 15))))) (.mul 2 (.v 8))
private noncomputable def _fqr73:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr74:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 14))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr75:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def _fqr76:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 14))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def _fqr77:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 14))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def _fqr78:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def _fqr79:FQ.R:=.le (.mul 2 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def _fqr80:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def _fqr81:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def _fqr82:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 1024))
private noncomputable def _fqr83:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul 2 (.k 127))
private noncomputable def _fqr84:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.neg (.k 1024))
private noncomputable def _fqr85:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def _fqr86:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr87:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def _fqr88:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def _fqr89:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def _fqr90:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def _fqr91:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def _fqr92:FQ.R:=.le (.v 14) (.neg (.k 1))
private noncomputable def _fqr93:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def _fqr94:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def _fqr95:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def _fqr96:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def _fqr97:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def _fqr98:FQ.R:=.le (.v 9) (.k 10)
private noncomputable def _fqr99:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def _fqr100:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def _fqr101:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 2))
private noncomputable def _fqr102:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def _fqr103:FQ.R:=.le (.mul 4 (.add (.k 2) (.k 1))) (.sub (.v 9) (.mul 2 (.v 5)))
private noncomputable def _fqr104:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def _fqr105:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def _fqr106:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 1024))
private noncomputable def _fqr107:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def _fqr108:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1482289952 (.sub (.v 0) (.v 1))) (.mul 1461990943 (.v 1))) (.mul (-1628392799) (.v 2))) (.mul 458434939 (.v 3))) (.mul 870105245 (.sub (.v 4) (.v 5)))) (.mul (-1328524184) (.v 6))) (.mul 349534699 (.v 7))) (.mul 2198626429 (.v 6))) (.mul 29599750 (.v 8))) (.mul 44318579 (.v 9))) (.mul (-794729173) (.v 10))) (.mul 178383529 (.v 11))) (.mul 54047985 (.v 12))) (.mul 44194888 (.v 13))) (.mul 29730571 (.v 14))) (.k 0)
private noncomputable def _fqr109:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def _fqr110:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def _fqr111:FQ.R:=.le (.sub (.v 10) (.k 1024)) (.v 7)
private noncomputable def _fqr112:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def _fqr113:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def _fqr114:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def _fqr115:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def _fqr116:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 16))
private noncomputable def _fqr117:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def _fqr118:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def _fqr119:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def _fqr120:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def _fqr121:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 15))
private noncomputable def _fqr122:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def _fqr123:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 14)
private noncomputable def _fqr124:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 1024)
private noncomputable def _fqr125:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def _fqr126:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 1024))
private noncomputable def _fqr127:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def _fqr128:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def _fqr129:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def _fqr130:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def _fqr131:FQ.R:=.le (.mul 3 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def _fqr132:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def _fqr133:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def _fqr134:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def _fqr135:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def _fqr136:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def _fqr137:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def _fqr138:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def _fqr139:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def _fqr140:FQ.R:=.le (.v 17) (.mul 2 (.k 1024))
private noncomputable def _fqr141:FQ.R:=.le (.mul 2 (.k 1024)) (.v 12)
private noncomputable def _fqr142:FQ.R:=.le (.mul 0 (.k 1024)) (.v 14)
private noncomputable def _fqr143:FQ.R:=.le (.v 16) (.mul 2 (.k 1024))
private noncomputable def _fqr144:FQ.R:=.le (.v 17) (.mul 3 (.k 1024))
private noncomputable def _fqr145:FQ.R:=.le (.k 1024) (.v 13)
private noncomputable def _fqr146:FQ.R:=.le (.mul 7 (.k 1024)) (.v 14)
private noncomputable def _fqr147:FQ.R:=.le (.v 16) (.mul 3 (.k 1024))
private noncomputable def _fqr148:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr149:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def _fqr150:FQ.R:=.eq (.v 10) (.k 1024)
private noncomputable def _fqr151:FQ.R:=.le (.mul 4 (.k 1024)) (.v 12)
private noncomputable def _fqr152:FQ.R:=.le (.mul 3 (.k 1024)) (.v 13)
private noncomputable def _fqr153:FQ.R:=.le (.mul 15 (.k 1024)) (.v 14)
private noncomputable def _fqr154:FQ.R:=.le (.mul 3 (.v 16)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def _fqr155:FQ.R:=.le (.sub (.v 17) (.k 1024)) (.v 12)
private noncomputable def _fqr156:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 1024))) (.v 13)
private noncomputable def _fqr157:FQ.R:=.le (.mul 2 (.k 1024)) (.v 10)
private noncomputable def _fqr158:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def _fqr159:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 12)
private noncomputable def _fqr160:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 1024))) (.v 13)
private noncomputable def _fqr161:FQ.R:=.le (.add (.mul (-4) (.k 1024)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def _fqr162:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 1024))
private noncomputable def _fqr163:FQ.R:=.le (.mul 2 (.k 1024)) (.v 0)
private noncomputable def _fqr164:FQ.R:=.eq (.v 0) (.k 1024)
private noncomputable def _fqr165:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def _fqr166:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def _fqr167:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def _fqr168:FQ.R:=.eq (.v 10) (.mul 3 (.k 1024))
private noncomputable def _fqr169:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 7))
private noncomputable def _fqr170:FQ.R:=.le (.mul 4 (.k 1024)) (.v 7)
private noncomputable def _fqr171:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def _fqr172:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr173:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def _fqr174:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def _fqr175:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 2)) (.v 7))
private noncomputable def _fqr176:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 1024))
private noncomputable def _fqr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 1024))
private noncomputable def _fqr178:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 15)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def _fqr179:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 15)
private noncomputable def _fqr180:FQ.R:=.eq (.v 15) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def _fqr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 3 (.k 1024))
private noncomputable def _fqr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 4 (.k 1024))
private noncomputable def _fqr183:FQ.R:=.le (.mul 3 (.k 1024)) (.v 14)
private noncomputable def _fqr184:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 5 (.k 1024))
private noncomputable def _fqr185:FQ.R:=.le (.v 7) (.k 716)
private noncomputable def _fqr186:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 16)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def _fqr187:FQ.R:=.eq (.v 16) (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.v 4))
private noncomputable def _fqr188:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 5 (.k 1024))
private noncomputable def _fqr189:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 358))
private noncomputable def _fqr190:FQ.R:=.le (.add (.k 716) (.k 1)) (.v 4)
private noncomputable def _fqr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 5 (.k 1024))
private noncomputable def _fqr192:FQ.R:=.le (.mul 2 (.add (.k 358) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr193:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 2))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr194:FQ.R:=.le (.k 1024) (.v 5)
private noncomputable def _fqr195:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def _fqr196:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 7)) (.v 8))
private noncomputable def _fqr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul 5 (.k 1024))
private noncomputable def _fqr198:FQ.R:=.le (.mul 2 (.add (.k 358) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def _fqr199:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def _fqr200:FQ.R:=.le (.v 8) (.k 718)
private noncomputable def _fqr201:FQ.R:=.le (.add (.k 718) (.k 1)) (.v 4)
private noncomputable def _fqr202:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def _fqr203:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def _fqr204:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 5)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def _fqr205:FQ.R:=.le (.v 5) (.k 682)
private noncomputable def _fqr206:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def _fqr207:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 1024))
private noncomputable def _fqr208:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def _fqr209:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 341))
private noncomputable def _fqr210:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 4)
private noncomputable def _fqr211:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 5))) (.mul 4 (.k 342))
private noncomputable def _fqr212:FQ.R:=.le (.sub (.v 9) (.mul 2 (.v 5))) (.mul 4 (.k 343))
private noncomputable def _fqr213:FQ.R:=.le (.v 3) (.k 853)
private noncomputable def _fqr214:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def _fqr215:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def _fqr216:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul 2 (.k 341))
private noncomputable def _fqr217:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def _fqr218:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 0)) (.mul 4 (.v 1))) (.k 34)) (.mul 31 (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def _fqr219:FQ.R:=.eq (.v 1) (.sub (.add (.mul 2 (.v 6)) (.v 3)) (.v 7))
private noncomputable def _fqr220:FQ.R:=.le (.mul 5 (.v 1)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 7))) (.mul 2 (.v 4))) (.mul 5 (.v 2))) (.k 2))
private noncomputable def _fqr221:FQ.R:=.eq (.v 6) (.k 1024)
private noncomputable def _fqr222:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul 6 (.k 1024))
private noncomputable def _fqr223:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul 2 (.k 341))
private noncomputable def _fqr224:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 7)
private noncomputable def _fqr225:FQ.R:=.le (.v 5) (.k 1310)
private noncomputable def _fqr226:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def _fqr227:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def _fqr228:FQ.R:=.le (.v 9) (.k 1379)
private noncomputable def _fqr229:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def _fqr230:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def _fqr231:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 3))
private noncomputable def _fqr232:FQ.R:=.eq (.v 4) (.k 1024)
private noncomputable def _fqr233:FQ.R:=.eq (.mul 4 (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul 6 (.k 1024))
private noncomputable def _fqr234:FQ.R:=.le (.v 7) (.k 852)
private noncomputable def _fqr235:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 1024))
private noncomputable def _fqr236:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def _fqr237:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 3)
private noncomputable def _fqr238:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def _fqr239:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def _fqr240:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def _fqr241:FQ.R:=.eq (.v 5) (.k 1024)
private noncomputable def _fqr242:FQ.R:=.eq (.mul 4 (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul 6 (.k 1024))
private noncomputable def _fqr243:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 8)) (.mul 4 (.v 7))) (.v 6)) (.v 3))) (.mul 4 (.v 9))) (.mul 10 (.v 1))) (.mul 48 (.v 2))) (.k 28)) (.v 10)
private noncomputable def _fqr244:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul 2 (.k 341))
private noncomputable def _fqr245:FQ.R:=.le (.v 10) (.k 1295)
private noncomputable def _fqr246:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def _fqr247:FQ.R:=.le (.add (.k 1295) (.k 1)) (.v 8)
private noncomputable def _fqr248:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def _fqr249:FQ.R:=.le (.mul 4 (.add (.k 343) (.k 1))) (.sub (.v 9) (.mul 2 (.v 5)))
private noncomputable def _fqr250:FQ.R:=.le (.add (.k 1310) (.k 1)) (.v 8)
private noncomputable def _fqr251:FQ.R:=.le (.mul 4 (.add (.k 343) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def _fqr252:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 4))) (.mul 2 (.v 3))) (.mul 5 (.v 2))) (.k 2))
private noncomputable def _fqr253:FQ.R:=.le (.v 10) (.k 1328)
private noncomputable def _fqr254:FQ.R:=.le (.v 9) (.k 1364)
private noncomputable def _fqr255:FQ.R:=.le (.v 8) (.k 853)
private noncomputable def _fqr256:FQ.R:=.le (.mul 5 (.v 15)) (.add (.add (.sub (.add (.mul 4 (.v 10)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def _fqr257:FQ.R:=.le (.v 8) (.k 1328)
private noncomputable def _fqr258:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr259:FQ.R:=.le (.add (.k 1328) (.k 1)) (.v 8)
private noncomputable def _fqr260:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def _fqr261:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def _fqr262:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 5)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def _fqr263:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 6)) (.v 1)) (.v 5))
private noncomputable def _fqr264:FQ.R:=.eq (.mul 4 (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul 6 (.k 1024))
private noncomputable def _fqr265:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def _fqr266:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 1))
private noncomputable def _fqr267:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def _fqr268:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def _fqr269:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 6)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def _fqr270:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def _fqr271:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def _fqr272:FQ.R:=.le (.v 6) (.k 684)
private noncomputable def _fqr273:FQ.R:=.le (.add (.k 684) (.k 1)) (.v 4)
private noncomputable def _fqr274:FQ.R:=.le (.k 1024) (.v 0)
private noncomputable def _fqr275:FQ.R:=.eq (.v 1) (.sub (.add (.mul 2 (.v 0)) (.v 2)) (.v 3))
private noncomputable def _fqr276:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul 6 (.k 1024))
private noncomputable def _fqr277:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def _fqr278:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 4)
private noncomputable def _fqr279:FQ.R:=.le (.v 3) (.k 684)
private noncomputable def _fqr280:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 342))
private noncomputable def _fqr281:FQ.R:=.le (.mul 2 (.add (.k 342) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr282:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def _fqr283:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 4))
private noncomputable def _fqr284:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def _fqr285:FQ.R:=.le (.v 4) (.k 682)
private noncomputable def _fqr286:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def _fqr287:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def _fqr288:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def _fqr289:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def _fqr290:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 3)) (.v 5)) (.v 6))
private noncomputable def _fqr291:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 1)) (.mul 4 (.v 2)))
private noncomputable def _fqr292:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul 2 (.k 341))
private noncomputable def _fqr293:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def _fqr294:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def _fqr295:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def _fqr296:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def _fqr297:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr298:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def _fqr299:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def _fqr300:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 2)))) (.add (.mul 3 (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def _fqr301:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.v 1))
private noncomputable def _fqr302:FQ.R:=.eq (.v 2) (.k 1024)
private noncomputable def _fqr303:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul 6 (.k 1024))
private noncomputable def _fqr304:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 7)) (.mul 2 (.v 4)))
private noncomputable def _fqr305:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def _fqr306:FQ.R:=.le (.v 6) (.k 853)
private noncomputable def _fqr307:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr308:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def _fqr309:FQ.R:=.le (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 1)) (.mul 4 (.v 4)))
private noncomputable def _fqr310:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul 3 (.v 0)) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def _fqr311:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def _fqr312:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def _fqr313:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def _fqr314:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def _fqr315:FQ.R:=.le (.v 16) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr316:FQ.R:=.le (.mul 7 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def _fqr317:FQ.R:=.le (.mul 8 (.k 1024)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def _fqr318:FQ.R:=.eq (.v 10) (.mul 2 (.k 1024))
private noncomputable def _fqr319:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 14)
private noncomputable def _fqr320:FQ.R:=.le (.mul 4 (.k 1024)) (.v 10)
private noncomputable def _fqr321:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1531285918 (.sub (.v 0) (.v 1))) (.mul 1445650281 (.v 1))) (.mul (-1612933931) (.v 2))) (.mul 461783318 (.v 3))) (.mul 854035897 (.sub (.v 4) (.v 5)))) (.mul (-1315803215) (.v 6))) (.mul 358992334 (.v 7))) (.mul 29368459 (.v 8))) (.mul 79535198 (.v 9))) (.mul 181655025 (.v 10))) (.mul 53492838 (.v 11))) (.mul 38910853 (.v 12))) (.mul 30275821 (.v 13))) (.k 0)
private noncomputable def _fqr322:FQ.R:=.le (.k 128) (.v 10)
private noncomputable def _fqr323:FQ.R:=.le (.mul (-6) (.k 128)) (.v 13)
private noncomputable def _fqr324:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def _fqr325:FQ.R:=.le (.mul (-2) (.k 128)) (.v 12)
private noncomputable def _fqr326:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def _fqr327:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 128)
private noncomputable def _fqr328:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def _fqr329:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 128)
private noncomputable def _fqr330:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def _fqr331:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 14)))))
private noncomputable def _fqr332:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 128)
private noncomputable def _fqr333:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 8)
private noncomputable def _fqr334:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 4 (.v 9))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 8)
private noncomputable def _fqr335:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def _fqr336:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def _fqr337:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul 2 (.k 15))
private noncomputable def _fqr338:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.neg (.k 128))
private noncomputable def _fqr339:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def _fqr340:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr341:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def _fqr342:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def _fqr343:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 14)))
private noncomputable def _fqr344:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def _fqr345:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def _fqr346:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 14))) (.k 1)) (.v 3)
private noncomputable def _fqr347:FQ.R:=.le (.sub (.v 0) (.mul 2 (.v 1))) (.mul 4 (.k 0))
private noncomputable def _fqr348:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul 2 (.v 5)))
private noncomputable def _fqr349:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 9)
private noncomputable def _fqr350:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def _fqr351:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 128))
private noncomputable def _fqr352:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def _fqr353:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1531285918 (.sub (.v 0) (.v 1))) (.mul 1445650281 (.v 1))) (.mul (-1612933931) (.v 2))) (.mul 461783318 (.v 3))) (.mul 854035897 (.sub (.v 4) (.v 5)))) (.mul (-1315803215) (.v 6))) (.mul 358992334 (.v 7))) (.mul 1018674500 (.v 6))) (.mul 29368459 (.v 8))) (.mul 79535198 (.v 9))) (.mul (-784835224) (.v 10))) (.mul 181655025 (.v 11))) (.mul 53492838 (.v 12))) (.mul 38910853 (.v 13))) (.mul 30275821 (.v 14))) (.k 0)
private noncomputable def _fqr354:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def _fqr355:FQ.R:=.le (.sub (.v 10) (.k 128)) (.v 7)
private noncomputable def _fqr356:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def _fqr357:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def _fqr358:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def _fqr359:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 128)
private noncomputable def _fqr360:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def _fqr361:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 128))
private noncomputable def _fqr362:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def _fqr363:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def _fqr364:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def _fqr365:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def _fqr366:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def _fqr367:FQ.R:=.le (.v 17) (.mul 2 (.k 128))
private noncomputable def _fqr368:FQ.R:=.le (.mul 2 (.k 128)) (.v 12)
private noncomputable def _fqr369:FQ.R:=.le (.mul 0 (.k 128)) (.v 14)
private noncomputable def _fqr370:FQ.R:=.le (.v 16) (.mul 2 (.k 128))
private noncomputable def _fqr371:FQ.R:=.le (.v 17) (.mul 3 (.k 128))
private noncomputable def _fqr372:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def _fqr373:FQ.R:=.le (.mul 7 (.k 128)) (.v 14)
private noncomputable def _fqr374:FQ.R:=.le (.v 16) (.mul 3 (.k 128))
private noncomputable def _fqr375:FQ.R:=.eq (.v 10) (.k 128)
private noncomputable def _fqr376:FQ.R:=.le (.mul 4 (.k 128)) (.v 12)
private noncomputable def _fqr377:FQ.R:=.le (.mul 3 (.k 128)) (.v 13)
private noncomputable def _fqr378:FQ.R:=.le (.mul 15 (.k 128)) (.v 14)
private noncomputable def _fqr379:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 12)
private noncomputable def _fqr380:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 128))) (.v 13)
private noncomputable def _fqr381:FQ.R:=.le (.mul 2 (.k 128)) (.v 10)
private noncomputable def _fqr382:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def _fqr383:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 12)
private noncomputable def _fqr384:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 128))) (.v 13)
private noncomputable def _fqr385:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def _fqr386:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 128))
private noncomputable def _fqr387:FQ.R:=.le (.mul 2 (.k 128)) (.v 0)
private noncomputable def _fqr388:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def _fqr389:FQ.R:=.eq (.v 10) (.mul 3 (.k 128))
private noncomputable def _fqr390:FQ.R:=.le (.mul 4 (.k 128)) (.v 7)
private noncomputable def _fqr391:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def _fqr392:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 128))
private noncomputable def _fqr393:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 128))
private noncomputable def _fqr394:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 3 (.k 128))
private noncomputable def _fqr395:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 4 (.k 128))
private noncomputable def _fqr396:FQ.R:=.le (.mul 3 (.k 128)) (.v 14)
private noncomputable def _fqr397:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 5 (.k 128))
private noncomputable def _fqr398:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def _fqr399:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def _fqr400:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 5 (.k 128))
private noncomputable def _fqr401:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def _fqr402:FQ.R:=.le (.v 15) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr403:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 128))
private noncomputable def _fqr404:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def _fqr405:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 128))
private noncomputable def _fqr406:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 8))
private noncomputable def _fqr407:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 8)
private noncomputable def _fqr408:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr409:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def _fqr410:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def _fqr411:FQ.R:=.eq (.v 10) (.mul 2 (.k 128))
private noncomputable def _fqr412:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def _fqr413:FQ.R:=.le (.mul 4 (.k 128)) (.v 10)
private noncomputable def _fqr414:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 325684818 (.sub (.v 0) (.v 1))) (.mul 318866636 (.v 1))) (.mul (-306076545) (.v 2))) (.mul 91834520 (.v 3))) (.mul 158181480 (.sub (.v 4) (.v 5)))) (.mul (-250000000) (.v 6))) (.mul 86501948 (.v 7))) (.mul 4545955 (.v 8))) (.mul 20000006000 (.v 9))) (.mul 42261808 (.v 10))) (.mul 8282343 (.v 11))) (.mul 3086555 (.v 12))) (.mul 7043618 (.v 13))) (.k 0)
private noncomputable def _fqr415:FQ.R:=.le (.k 64) (.v 10)
private noncomputable def _fqr416:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def _fqr417:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def _fqr418:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def _fqr419:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 64)
private noncomputable def _fqr420:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def _fqr421:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def _fqr422:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def _fqr423:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 64)
private noncomputable def _fqr424:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def _fqr425:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr426:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 15)))))
private noncomputable def _fqr427:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 8)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 15))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr428:FQ.R:=.le (.v 15) (.neg (.k 1))
private noncomputable def _fqr429:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def _fqr430:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 64))
private noncomputable def _fqr431:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul 2 (.k 7))
private noncomputable def _fqr432:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.neg (.k 64))
private noncomputable def _fqr433:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def _fqr434:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr435:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def _fqr436:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def _fqr437:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def _fqr438:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.neg (.k 64))
private noncomputable def _fqr439:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 16)))
private noncomputable def _fqr440:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def _fqr441:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def _fqr442:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.neg (.k 64))
private noncomputable def _fqr443:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 64))
private noncomputable def _fqr444:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def _fqr445:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 325684818 (.sub (.v 0) (.v 1))) (.mul 318866636 (.v 1))) (.mul (-306076545) (.v 2))) (.mul 91834520 (.v 3))) (.mul 158181480 (.sub (.v 4) (.v 5)))) (.mul (-250000000) (.v 6))) (.mul 86501948 (.v 7))) (.mul 232919401 (.v 6))) (.mul 4545955 (.v 8))) (.mul 20000006000 (.v 9))) (.mul (-148037307) (.v 10))) (.mul 42261808 (.v 11))) (.mul 8282343 (.v 12))) (.mul 3086555 (.v 13))) (.mul 7043618 (.v 14))) (.k 0)
private noncomputable def _fqr446:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def _fqr447:FQ.R:=.le (.sub (.v 10) (.k 64)) (.v 7)
private noncomputable def _fqr448:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def _fqr449:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def _fqr450:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def _fqr451:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 64)
private noncomputable def _fqr452:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def _fqr453:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 64))
private noncomputable def _fqr454:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def _fqr455:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def _fqr456:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def _fqr457:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def _fqr458:FQ.R:=.le (.mul 3 (.v 15)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def _fqr459:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def _fqr460:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def _fqr461:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def _fqr462:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def _fqr463:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def _fqr464:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def _fqr465:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def _fqr466:FQ.R:=.le (.mul 7 (.k 64)) (.v 14)
private noncomputable def _fqr467:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def _fqr468:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def _fqr469:FQ.R:=.le (.mul 4 (.k 64)) (.v 12)
private noncomputable def _fqr470:FQ.R:=.le (.mul 3 (.k 64)) (.v 13)
private noncomputable def _fqr471:FQ.R:=.le (.mul 15 (.k 64)) (.v 14)
private noncomputable def _fqr472:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 12)
private noncomputable def _fqr473:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 13)
private noncomputable def _fqr474:FQ.R:=.le (.mul 2 (.k 64)) (.v 10)
private noncomputable def _fqr475:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def _fqr476:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 12)
private noncomputable def _fqr477:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 13)
private noncomputable def _fqr478:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def _fqr479:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 64))
private noncomputable def _fqr480:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def _fqr481:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def _fqr482:FQ.R:=.eq (.v 10) (.mul 3 (.k 64))
private noncomputable def _fqr483:FQ.R:=.le (.mul 4 (.k 64)) (.v 7)
private noncomputable def _fqr484:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def _fqr485:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def _fqr486:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def _fqr487:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 16)
private noncomputable def _fqr488:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 2 (.k 64))
private noncomputable def _fqr489:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 3 (.k 64))
private noncomputable def _fqr490:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 4 (.k 64))
private noncomputable def _fqr491:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def _fqr492:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 5 (.k 64))
private noncomputable def _fqr493:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 64))
private noncomputable def _fqr494:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def _fqr495:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def _fqr496:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def _fqr497:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def _fqr498:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def _fqr499:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def _fqr500:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul 2 (.k 21))
private noncomputable def _fqr501:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 64))
private noncomputable def _fqr502:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr503:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def _fqr504:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def _fqr505:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def _fqr506:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def _fqr507:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def _fqr508:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def _fqr509:FQ.R:=.eq (.v 10) (.mul 2 (.k 64))
private noncomputable def _fqr510:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def _fqr511:FQ.R:=.le (.mul 4 (.k 64)) (.v 10)
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr26,_fqr27],[1,1]⟩,⟨[_fqr27,_fqr26],[1,1]⟩,⟨[_fqr163,_fqr164],[1,1]⟩,⟨[_fqr387,_fqr388],[1,1]⟩,⟨[_fqr480,_fqr481],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr99,_fqr100,_fqr101],[2,1,1]⟩,⟨[_fqr2,_fqr251,_fqr226],[2,1,1]⟩,⟨[_fqr26,_fqr226,_fqr347],[1,2,1]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr45,_fqr46],[1,1]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr274,_fqr275,_fqr276,_fqr277,_fqr278,_fqr279],[8,(-4),1,4,4,8]⟩]
private theorem _fqk3:FQ.allOk 5 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr2,_fqr80,_fqr81,_fqr82,_fqr83],[4,4,4,1,4]⟩,⟨[_fqr2,_fqr171,_fqr30,_fqr202,_fqr203,_fqr204,_fqr205],[3,2,3,4,1,1,6]⟩,⟨[_fqr99,_fqr18,_fqr19,_fqr202,_fqr215,_fqr216,_fqr217],[5,3,3,4,1,6,3]⟩,⟨[_fqr99,_fqr18,_fqr309,_fqr310,_fqr311,_fqr293],[2,1,1,1,(-3),1]⟩,⟨[_fqr2,_fqr80,_fqr81,_fqr336,_fqr337],[4,4,4,1,4]⟩,⟨[_fqr2,_fqr80,_fqr81,_fqr430,_fqr431],[4,4,4,1,4]⟩]
private theorem _fqk4:FQ.allOk 6 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr2,_fqr267,_fqr202,_fqr268,_fqr269,_fqr270,_fqr271,_fqr272],[3,3,4,3,1,2,3,8]⟩,⟨[_fqr2,_fqr171,_fqr30,_fqr202,_fqr282,_fqr283,_fqr284,_fqr285],[3,3,5,6,1,(-1),1,9]⟩,⟨[_fqr99,_fqr289,_fqr202,_fqr290,_fqr291,_fqr292,_fqr88,_fqr293],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[_fqr2,_fqr171,_fqr30,_fqr495,_fqr282,_fqr283,_fqr284,_fqr496],[3,3,5,6,1,(-1),1,9]⟩,⟨[_fqr99,_fqr289,_fqr495,_fqr290,_fqr291,_fqr500,_fqr88,_fqr293],[3,1,2,(-1),1,3,(-5),(-1)]⟩]
private theorem _fqk5:FQ.allOk 7 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr2,_fqr18,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr25],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[_fqr2,_fqr171,_fqr30,_fqr20,_fqr172,_fqr173,_fqr174,_fqr175,_fqr176],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr171,_fqr30,_fqr20,_fqr172,_fqr173,_fqr174,_fqr175,_fqr177],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr171,_fqr30,_fqr20,_fqr172,_fqr173,_fqr175,_fqr184,_fqr185],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr218,_fqr219,_fqr220,_fqr221,_fqr222,_fqr223,_fqr224,_fqr225,_fqr87],[5,5,11,54,(-10),27,28,5,210]⟩,⟨[_fqr2,_fqr171,_fqr229,_fqr230,_fqr231,_fqr232,_fqr233,_fqr234],[12,8,4,4,12,8,(-3),12]⟩,⟨[_fqr99,_fqr300,_fqr301,_fqr302,_fqr303,_fqr304,_fqr305,_fqr306],[14,4,12,8,(-3),6,6,12]⟩,⟨[_fqr2,_fqr18,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr332,_fqr25],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[_fqr2,_fqr171,_fqr30,_fqr20,_fqr172,_fqr391,_fqr174,_fqr175,_fqr392],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr171,_fqr30,_fqr20,_fqr172,_fqr391,_fqr174,_fqr175,_fqr393],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr171,_fqr30,_fqr20,_fqr172,_fqr484,_fqr174,_fqr175,_fqr485],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr171,_fqr30,_fqr20,_fqr172,_fqr484,_fqr174,_fqr175,_fqr486],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr99,_fqr300,_fqr301,_fqr503,_fqr504,_fqr304,_fqr305,_fqr505],[14,4,12,8,(-3),6,6,12]⟩]
private theorem _fqk6:FQ.allOk 8 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr2,_fqr18,_fqr193,_fqr194,_fqr195,_fqr196,_fqr197,_fqr198,_fqr199,_fqr200],[14,2,2,12,6,(-6),1,6,6,16]⟩,⟨[_fqr2,_fqr260,_fqr261,_fqr262,_fqr263,_fqr221,_fqr264,_fqr265,_fqr255,_fqr266],[3,1,3,1,4,4,(-1),2,4,1]⟩]
private theorem _fqk7:FQ.allOk 9 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr2,_fqr18,_fqr238,_fqr239,_fqr240,_fqr241,_fqr242,_fqr243,_fqr244,_fqr210,_fqr228,_fqr245],[21,30,21,55,180,140,(-30),3,49,19,12,3]⟩,⟨[_fqr2,_fqr18,_fqr238,_fqr239,_fqr240,_fqr252,_fqr241,_fqr242,_fqr243,_fqr253,_fqr254,_fqr255],[292,80,292,92,316,80,584,(-139),8,8,32,236]⟩]
private theorem _fqk8:FQ.allOk 11 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr28,_fqr40,_fqr2,_fqr3,_fqr5,_fqr6,_fqr102,_fqr95,_fqr85,_fqr36,_fqr87,_fqr86,_fqr103],[1,349534699,54047985,458418939,1003556004,20299009,178383529,29599750,323033148,458434939,44194888,29730571,1628392799,870105245,44318579]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr40,_fqr2,_fqr3,_fqr5,_fqr6,_fqr102,_fqr95,_fqr339,_fqr328,_fqr87,_fqr340,_fqr349],[1,358992334,53492838,461767318,983866963,85635637,181655025,29368459,392252579,461783318,38910853,30275821,1612933931,854035897,79535198]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr2,_fqr110,_fqr3,_fqr5,_fqr6,_fqr7,_fqr48,_fqr433,_fqr420,_fqr434,_fqr87,_fqr436],[1,86501948,8282343,227032116,91834520,6818182,42261808,4545955,19920915260,79090740,3086555,7043618,250000000,306076545,91818520]⟩]
private theorem _fqk9:FQ.allOk 14 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[2,699069398,978440439,40582018,16000,356767058,59199500,88637158,711554921,1028687569,711538921,916821878,(-916837878),108095970,88389776,59461142]⟩,⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr16,_fqr17],[2,699069398,978440439,40582018,16000,59199500,88637158,711554921,1028687569,711538921,916821878,(-916837878),108095970,88389776,356767058,59461142]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr40,_fqr2,_fqr18,_fqr4,_fqr5,_fqr6,_fqr48,_fqr84,_fqr85,_fqr36,_fqr49,_fqr86,_fqr87],[12,4194416388,648575820,3667287512,12286260156,1590151648,1833739756,2140602348,355197000,5220631470,(-458434939),530338656,356766852,4688808522,12275002696,12205754564]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr84,_fqr85,_fqr36,_fqr70,_fqr88,_fqr89,_fqr90,_fqr91],[4,1398138796,216191940,5847963772,81196036,713534116,118399000,177274316,870105245,176779552,118922284,6137501348,6513571196,2657080368,3480420980,5314096736]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr2,_fqr3,_fqr5,_fqr6,_fqr48,_fqr38,_fqr84,_fqr85,_fqr36,_fqr49,_fqr86,_fqr92,_fqr93],[8,2796277592,432383880,18209434740,162392072,1427068232,236798000,3480420980,6513507196,711538921,353559104,237844568,3125872348,4114686276,3667479512,6513635196]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr40,_fqr2,_fqr18,_fqr4,_fqr5,_fqr6,_fqr84,_fqr85,_fqr36,_fqr94,_fqr87,_fqr90,_fqr86],[12,4194416388,648575820,3667287512,12286260156,1590151648,1833739756,2140602348,355197000,(-458434939),530338656,356766852,531822948,12205754564,10441262940,12275002696]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr2,_fqr3,_fqr6,_fqr102,_fqr48,_fqr104,_fqr95,_fqr38,_fqr105,_fqr84,_fqr16,_fqr17],[4,1398138796,216191940,176779552,5847899772,81196036,118399000,92658132,177274316,1199474460,1833739756,5314096736,3480420980,870105245,713534116,118922284]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr2,_fqr3,_fqr5,_fqr6,_fqr102,_fqr48,_fqr104,_fqr95,_fqr38,_fqr105,_fqr106,_fqr107],[4,1398138796,216191940,176779552,5847899772,81196036,713534116,118399000,92658132,177274316,1199474460,1833739756,5314096736,3480420980,870105245,118922284]⟩,⟨[_fqr321,_fqr1,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr71,_fqr148,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[2,717984668,1638428722,171271274,363310050,58736918,159070396,689399295,32000,329273204,689367295,923566636,(-923566636),106985676,77821706,60551642]⟩,⟨[_fqr321,_fqr1,_fqr2,_fqr3,_fqr6,_fqr7,_fqr71,_fqr148,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr322,_fqr323],[2,717984668,1638428722,171271274,58736918,159070396,689399295,32000,329273204,689367295,923566636,(-923566636),106985676,77821706,363310050,60551642]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr2,_fqr3,_fqr5,_fqr6,_fqr48,_fqr105,_fqr338,_fqr339,_fqr328,_fqr87,_fqr49,_fqr340,_fqr341],[2,717984668,106985676,2891268562,171271274,363310050,58736918,854035897,32000,(-230883659),77821706,60551642,3225867862,694965501,2631606430,923566636]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr40,_fqr30,_fqr18,_fqr4,_fqr5,_fqr6,_fqr48,_fqr38,_fqr338,_fqr339,_fqr328,_fqr49,_fqr345],[4,1435969336,213971352,3493441242,5844589614,2289095882,2631638430,726620100,117473836,1708071794,1769771618,854035897,155643412,121103284,1389931002,6047782018]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr40,_fqr2,_fqr18,_fqr4,_fqr5,_fqr6,_fqr338,_fqr339,_fqr328,_fqr87,_fqr90,_fqr340,_fqr348],[6,2153954004,320957028,1847037272,6417015600,409752814,923566636,1089930150,176210754,(-230891659),233465118,181654926,5983337042,4169793006,6047782018,477211188]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr338,_fqr339,_fqr328,_fqr88,_fqr89,_fqr90,_fqr91,_fqr70],[4,1435969336,213971352,5782601124,342542548,726620100,117473836,318140792,854035897,155643412,121103284,6451735724,2631638430,3416143588,5263212860,6047782018]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr350,_fqr338,_fqr339,_fqr328,_fqr88,_fqr90,_fqr91,_fqr93],[4,1435969336,213971352,3935467852,342542548,726620100,117473836,318140792,1847133272,854035897,155643412,121103284,(-658674408),3416143588,5263212860,3416143588]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr2,_fqr3,_fqr6,_fqr48,_fqr104,_fqr95,_fqr38,_fqr350,_fqr105,_fqr338,_fqr322,_fqr323],[12,4307908008,641914056,466930236,17347611372,1027627644,352421508,954422376,3053980328,5285605684,15789638580,255794132,10248430764,2562107691,2179860300,363309852]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr2,_fqr3,_fqr5,_fqr6,_fqr48,_fqr104,_fqr95,_fqr38,_fqr350,_fqr105,_fqr351,_fqr352],[12,4307908008,641914056,466930236,17347611372,1027627644,2179860300,352421508,954422376,3053980328,5285605684,15789638580,255794132,10248430764,2562107691,363309852]⟩,⟨[_fqr414,_fqr1,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr350,_fqr12,_fqr13,_fqr14,_fqr15],[2,173003896,260108777,13636364,84523616,9091910,40000012000,122407505,193955455,122407505,183637040,32000,(-183637040),16564686,6173110,14087236]⟩,⟨[_fqr414,_fqr1,_fqr2,_fqr3,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr350,_fqr12,_fqr13,_fqr14,_fqr415,_fqr416],[2,173003896,260108777,13636364,9091910,40000012000,122407505,193955455,122407505,183637040,32000,(-183637040),16564686,6173110,84523616,14087236]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr47,_fqr30,_fqr31,_fqr3,_fqr7,_fqr48,_fqr78,_fqr38,_fqr11,_fqr419,_fqr415,_fqr416],[3,259505844,24847029,9259665,94544837,474576062,201787140,20454546,59626367130,264547950,4545955,296283977,548260860,(-114335440),126785424,21130854]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr7,_fqr48,_fqr78,_fqr38,_fqr11,_fqr429,_fqr416],[3,259505844,24847029,9259665,474576062,94544837,201787140,20454546,126785424,59626367130,264547950,4545955,201739140,548260860,114335440,21130854]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr47,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr48,_fqr442,_fqr433,_fqr420,_fqr434,_fqr87,_fqr341],[1,86501948,8282343,16000,318866636,6818182,42261808,4545955,19920915260,79090740,(-22958630),3086555,7043618,250016000,306076545,91834520]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr40,_fqr30,_fqr18,_fqr4,_fqr5,_fqr6,_fqr7,_fqr48,_fqr38,_fqr442,_fqr433,_fqr420,_fqr345],[1,86501948,8282343,200660818,243294637,118189818,125008000,42261808,4545955,19920915260,79090740,49339182,39545370,3086555,7043618,283189480]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr442,_fqr433,_fqr420,_fqr70,_fqr88,_fqr89,_fqr90,_fqr91],[1,86501948,8282343,318866636,6818182,42261808,4545955,20000006000,39545370,3086555,7043618,283189480,306076545,125008000,158181480,250000000]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr48,_fqr105,_fqr442,_fqr433,_fqr420,_fqr434,_fqr92,_fqr87],[1,86501948,8282343,318850636,6818182,42261808,4545955,19920915260,79090740,16000,(-22954630),3086555,7043618,250000000,91834520,306076545]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr350,_fqr442,_fqr433,_fqr420,_fqr93,_fqr88,_fqr90,_fqr91],[1,86501948,8282343,227032116,6818182,42261808,4545955,20000006000,91834520,39545370,3086555,7043618,158181480,(-35773975),158181480,250000000]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr40,_fqr2,_fqr3,_fqr6,_fqr7,_fqr48,_fqr38,_fqr350,_fqr105,_fqr442,_fqr415,_fqr416],[1,86501948,8282343,3086555,127592495,191258141,6818182,4545955,19920915260,79090740,122407505,91834520,158181480,39545370,42261808,7043618]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr40,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr48,_fqr38,_fqr350,_fqr105,_fqr443,_fqr444],[1,86501948,8282343,3086555,127592495,191258141,6818182,42261808,4545955,19920915260,79090740,122407505,91834520,158181480,39545370,7043618]⟩]
private theorem _fqk10:FQ.allOk 15 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr30,_fqr31,_fqr3,_fqr5,_fqr32,_fqr9,_fqr10,_fqr11,_fqr33,_fqr34,_fqr35,_fqr36,_fqr37],[8,2796277592,432383880,353559104,5858779428,2443970541,162392072,1427068232,148160842,593885930,2740292225,6702668685,591346632,2878277147,(-2099563142),237844568,88637158]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr30,_fqr31,_fqr3,_fqr5,_fqr38,_fqr10,_fqr11,_fqr33,_fqr34,_fqr35,_fqr36,_fqr39,_fqr37],[12,4194416388,648575820,530338656,9386404039,2333440155,243588108,2140602348,887101209,4555852785,9464155424,1775985000,4907263324,(-3445666397),356766852,74080421,132955737]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr40,_fqr2,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr38,_fqr10,_fqr42,_fqr36,_fqr43,_fqr44],[6,2097208194,324287910,265169328,1349437280,732868878,121794054,1070301174,5414587134,265911474,1668661470,2881063854,3444646470,(-2855292317),178383426,59199500,6302579634]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr35,_fqr36,_fqr49,_fqr50,_fqr51],[4,1398138796,216191940,176779552,367610520,343855016,3073858316,2296430980,81196036,713534116,1740210490,5385709756,(-1050429939),118922284,1562936174,59199500,591995000]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr53,_fqr42,_fqr36,_fqr49,_fqr54],[4,1398138796,216191940,176779552,3031588020,3321998300,248139984,1112440980,81196036,713534116,591995000,1740210490,5385709756,(-1050429939),118922284,1562936174,59199500]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr10,_fqr53,_fqr42,_fqr36,_fqr55,_fqr56],[20,6990693980,1080959700,883897760,7639545080,18092351540,405980180,3567670580,4200674920,886371580,8043604740,12722854820,12607248940,(-5252149695),594611420,62034996,233962504]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr52,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr35,_fqr36,_fqr49,_fqr57,_fqr58],[4,1398138796,216191940,176779552,2664041500,3770895260,248139984,81196036,713534116,331772010,1408438480,3609724756,(-1050429939),118922284,154497694,887992500,59199500]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr52,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr10,_fqr53,_fqr42,_fqr36,_fqr59],[12,4194416388,648575820,530338656,5920142000,13088670780,744419952,243588108,2140602348,1183990000,531822948,3337322940,6889292940,9053189268,(-3151289817),356766852,29599750]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr52,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr10,_fqr53,_fqr42,_fqr36,_fqr60],[12,4194416388,648575820,530338656,7104132000,15456650780,744419952,243588108,2140602348,591995000,531822948,3337322940,6889292940,10237179268,(-3151289817),356766852,14799875]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr2,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr34,_fqr35,_fqr36,_fqr49,_fqr61,_fqr51],[4,1398138796,216191940,176779552,1494658862,343855016,2296430980,81196036,713534116,1740210490,3848780598,1536929158,(-1050429939),118922284,1562936174,59199500,591995000]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr53,_fqr62,_fqr42,_fqr36,_fqr49,_fqr54],[4,1398138796,216191940,176779552,1370588870,248139984,1112440980,81196036,713534116,591995000,1740210490,3724710606,1660999150,(-1050429939),118922284,1562936174,59199500]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr10,_fqr53,_fqr42,_fqr36,_fqr49,_fqr63,_fqr55,_fqr56],[20,6990693980,1080959700,883897760,9046175770,405980180,3567670580,4200674920,5024373400,3676679050,12607248940,(-5252149695),594611420,4138001820,1406630690,62034996,233962504]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr35,_fqr36,_fqr49,_fqr57,_fqr64,_fqr58],[20,6990693980,1080959700,883897760,2245740360,1047991740,10143942200,405980180,3567670580,8701052450,16807923860,(-5252149695),594611420,7814680870,2578912620,62034996,233962504]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr10,_fqr53,_fqr42,_fqr36,_fqr49,_fqr63,_fqr59],[12,4194416388,648575820,530338656,744419952,6544335390,243588108,2140602348,1183990000,4875673920,344957550,9053189268,(-3151289817),356766852,4343850972,624193390,29599750]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr53,_fqr42,_fqr36,_fqr49,_fqr60],[12,4194416388,648575820,530338656,214839060,1678064900,744419952,6889292940,243588108,2140602348,591995000,5220631470,10237179268,(-3151289817),356766852,4688808522,14799875]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr2,_fqr31,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr35,_fqr36,_fqr49,_fqr63,_fqr65,_fqr51],[4,1398138796,216191940,176779552,343855016,3241365138,81196036,713534116,1501154648,239055842,3017729756,(-1050429939),118922284,1323880332,281326138,59199500,591995000]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr34,_fqr35,_fqr36,_fqr49,_fqr57,_fqr64,_fqr58],[20,6990693980,1080959700,883897760,1721744490,10143942200,405980180,3567670580,8701052450,16283927990,523995870,(-5252149695),594611420,7814680870,2578912620,62034996,233962504]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr2,_fqr31,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr35,_fqr36,_fqr49,_fqr64,_fqr63,_fqr66],[4,1398138796,216191940,176779552,343855016,2649370138,81196036,713534116,1501154648,239055842,3017729756,(-1050429939),118922284,1323880332,29599750,429324888,29599750]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr2,_fqr31,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr35,_fqr36,_fqr49,_fqr63,_fqr67,_fqr51],[12,4194416388,648575820,530338656,439570048,8540105414,243588108,2140602348,4503463944,717167526,9053189268,(-3151289817),356766852,3971640996,251983414,29599750,1183990000]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr53,_fqr42,_fqr36,_fqr49,_fqr68],[12,4194416388,648575820,530338656,214839060,1678064900,744419952,6889292940,243588108,2140602348,591995000,5220631470,10237179268,(-3151289817),356766852,4688808522,14799875]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr2,_fqr30,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr35,_fqr36,_fqr64,_fqr69,_fqr61],[68,23768359532,3675262980,3005252384,38997767272,40350236692,1380332612,12130079972,3013663372,44960300660,52063728660,25252601852,(-17857308963),2021678828,828805800,26640031000,177585700]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr35,_fqr36,_fqr49,_fqr69,_fqr65],[4,1398138796,216191940,176779552,343855016,562652276,1776049000,81196036,713534116,1219828510,520381980,3017729756,(-1050429939),118922284,1042554194,591995000,59199500]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr30,_fqr31,_fqr70,_fqr3,_fqr5,_fqr71,_fqr48,_fqr53,_fqr42,_fqr36,_fqr49,_fqr72,_fqr73],[40,13981387960,2161919400,1767795520,2095983480,21555724345,2578912620,811960360,7135341160,1311072675,17402104900,33615847720,(-10504299390),1189222840,15629361740,253015623,338979377]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr35,_fqr36,_fqr49,_fqr69,_fqr67],[12,4194416388,648575820,530338656,439570048,503966828,5920142000,243588108,2140602348,4251480530,969150940,9053189268,(-3151289817),356766852,3719657582,1183990000,29599750]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr35,_fqr36,_fqr49,_fqr57,_fqr69,_fqr74],[12,4194416388,648575820,530338656,62414108,628795044,6813080464,243588108,2140602348,5220631470,10084754316,(-3151289817),356766852,4688808522,76212476,744419952,14799875]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr30,_fqr31,_fqr3,_fqr5,_fqr71,_fqr48,_fqr38,_fqr11,_fqr35,_fqr36,_fqr49,_fqr57,_fqr75],[4,1398138796,216191940,176779552,954018300,248203984,81196036,713534116,1160234496,1740210490,248139984,3609724756,(-1050429939),118922284,1562936174,887992500,59199500]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr35,_fqr36,_fqr49,_fqr61,_fqr51],[4,1398138796,216191940,176779552,3031588020,343855016,3073858316,2296430980,81196036,713534116,1740210490,5385709756,(-1050429939),118922284,1562936174,59199500,591995000]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr38,_fqr53,_fqr42,_fqr36,_fqr49,_fqr54],[4,1398138796,216191940,176779552,3279728004,3321998300,1112440980,81196036,713534116,591995000,1740210490,248139984,5385709756,(-1050429939),118922284,1562936174,59199500]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr10,_fqr53,_fqr42,_fqr36,_fqr49,_fqr55,_fqr56],[20,6990693980,1080959700,883897760,2813261380,7639545080,405980180,3567670580,4200674920,3617742710,5083309740,12607248940,(-5252149695),594611420,2731371130,62034996,233962504]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr38,_fqr11,_fqr35,_fqr36,_fqr49,_fqr76,_fqr58],[44,15379526756,2378111340,1944575072,4997270544,5166246300,25260740780,893156396,7848875276,19142315390,953554824,37930987316,(-11554729329),1308145124,17192297914,177598500,473596000]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr38,_fqr10,_fqr53,_fqr42,_fqr36,_fqr49,_fqr59],[12,4194416388,648575820,530338656,120226562,6544335390,243588108,2140602348,1183990000,4875673920,744419952,344957550,9053189268,(-3151289817),356766852,4343850972,29599750]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr38,_fqr53,_fqr42,_fqr36,_fqr49,_fqr60],[12,4194416388,648575820,530338656,959259012,1678064900,6889292940,243588108,2140602348,591995000,5220631470,744419952,10237179268,(-3151289817),356766852,4688808522,14799875]⟩]
private theorem _fqk11:FQ.allOk 16 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr35,_fqr36,_fqr49,_fqr65,_fqr51],[4,1398138796,216191940,176779552,343855016,562652276,2960039000,81196036,713534116,1219828510,520381980,3017729756,(-1050429939),118922284,1042554194,59199500,591995000]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr38,_fqr10,_fqr53,_fqr42,_fqr36,_fqr49,_fqr56],[4,1398138796,216191940,176779552,314512292,2024188984,81196036,713534116,591995000,1467968494,248139984,272241996,3017729756,(-1050429939),118922284,1290694178,59199500]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr38,_fqr11,_fqr35,_fqr36,_fqr49,_fqr76,_fqr66],[44,15379526756,2378111340,1944575072,4997270544,5166246300,25260740780,893156396,7848875276,19142315390,953554824,37930987316,(-11554729329),1308145124,17192297914,177598500,473596000]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr35,_fqr36,_fqr49,_fqr67,_fqr51],[12,4194416388,648575820,530338656,439570048,503966828,8288122000,243588108,2140602348,4251480530,969150940,9053189268,(-3151289817),356766852,3719657582,29599750,1183990000]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr38,_fqr53,_fqr62,_fqr42,_fqr36,_fqr49,_fqr54],[4,1398138796,216191940,176779552,1618728854,1112440980,81196036,713534116,591995000,1740210490,248139984,3724710606,1660999150,(-1050429939),118922284,1562936174,59199500]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr31,_fqr3,_fqr5,_fqr41,_fqr71,_fqr48,_fqr38,_fqr10,_fqr53,_fqr42,_fqr36,_fqr49,_fqr56],[4,1398138796,216191940,176779552,2024188984,81196036,713534116,591995000,157256146,1625224640,248139984,114985850,3017729756,(-1050429939),118922284,1447950324,59199500]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr38,_fqr53,_fqr42,_fqr36,_fqr49,_fqr68],[12,4194416388,648575820,530338656,959259012,1678064900,6889292940,243588108,2140602348,591995000,5220631470,744419952,10237179268,(-3151289817),356766852,4688808522,14799875]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr38,_fqr11,_fqr35,_fqr36,_fqr49,_fqr77,_fqr58],[4,1398138796,216191940,176779552,704549754,954018300,2296430980,81196036,713534116,1740210490,248139984,3609724756,(-1050429939),118922284,1562936174,17759850,41439650]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr38,_fqr11,_fqr35,_fqr36,_fqr49,_fqr77,_fqr66],[4,1398138796,216191940,176779552,704549754,954018300,2296430980,81196036,713534116,1740210490,248139984,3609724756,(-1050429939),118922284,1562936174,17759850,41439650]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr30,_fqr3,_fqr32,_fqr71,_fqr78,_fqr38,_fqr10,_fqr11,_fqr33,_fqr34,_fqr35,_fqr16,_fqr17],[24,8388832776,1297151640,1060677312,537141032,487176216,577438263,6361360200,44318579,10272995698,10707174414,3965611841,577438263,15470324065,(-4348671950),4281204696,713533704]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr29,_fqr30,_fqr3,_fqr5,_fqr32,_fqr71,_fqr78,_fqr38,_fqr10,_fqr11,_fqr33,_fqr34,_fqr79,_fqr17],[24,8388832776,1297151640,1060677312,537141032,487176216,4281204696,577438263,6361360200,44318579,10272995698,10707174414,3965611841,577438263,15470324065,4348671950,713533704]⟩,⟨[_fqr0,_fqr1,_fqr28,_fqr40,_fqr2,_fqr3,_fqr5,_fqr95,_fqr84,_fqr85,_fqr36,_fqr87,_fqr37,_fqr96,_fqr97,_fqr86,_fqr98],[1,349534699,54047985,902415189,648359004,20299009,178383529,2234419939,147998750,44194888,29730571,1628392799,29599750,1660312194,147998750,278110245,74080421]⟩,⟨[_fqr108,_fqr85,_fqr109,_fqr2,_fqr110,_fqr3,_fqr13,_fqr6,_fqr48,_fqr104,_fqr95,_fqr111,_fqr16,_fqr112,_fqr113,_fqr114],[1,54047985,44194888,1003553004,435257406,20299009,178383529,29599750,44318579,758290554,23177533,349534699,1295016016,870102245,29730571,870105245]⟩,⟨[_fqr108,_fqr85,_fqr109,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr48,_fqr104,_fqr111,_fqr16,_fqr112,_fqr122,_fqr123,_fqr114],[12,648575820,530338656,7613089420,2839394980,1590151648,1833739756,2140602348,355197000,531822948,9377617044,4194416388,19207671704,2828137520,458434939,356766852,12275002696]⟩,⟨[_fqr108,_fqr109,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr48,_fqr104,_fqr111,_fqr16,_fqr112,_fqr125,_fqr126,_fqr14,_fqr123],[12,530338656,7613089420,15114397676,1590151648,1833739756,2140602348,355197000,531822948,9377617044,4194416388,6932669008,2828137520,12275002696,(-458434939),648575820,356766852]⟩,⟨[_fqr108,_fqr1,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr8,_fqr148,_fqr137,_fqr149,_fqr150,_fqr151,_fqr152,_fqr153],[6,2097208194,5220613470,3057067371,795075824,916869878,1070301174,177598500,265911474,951493944,3086062707,(-916869878),3051438641,4768375038,324287910,265169328,178383426]⟩,⟨[_fqr108,_fqr1,_fqr85,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr112,_fqr150,_fqr191,_fqr15,_fqr135,_fqr192,_fqr90],[12,4194416388,648575820,10510475072,24492014720,1590151648,1833739756,2140602348,355197000,531822948,12205754564,9536750076,(-458434939),530338656,356766852,12275002696,10441262940]⟩,⟨[_fqr108,_fqr1,_fqr85,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr104,_fqr150,_fqr191,_fqr15,_fqr135,_fqr96,_fqr94,_fqr201],[12,4194416388,648575820,10441226940,12286260156,1590151648,1833739756,2140602348,355197000,12205754564,9536750076,(-458434939),530338656,356766852,1764491624,531822948,12275002696]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr30,_fqr52,_fqr3,_fqr5,_fqr41,_fqr48,_fqr326,_fqr38,_fqr10,_fqr327,_fqr328,_fqr49,_fqr44],[6,2153954004,320957028,233465118,247632610,430416604,513813822,1089930150,6294914988,1314528897,58736918,6294818988,1600000302,(-2853772904),181654926,2247003741,6294914988]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr329,_fqr328,_fqr49,_fqr50,_fqr51],[2,717984668,106985676,77821706,200910041,146889468,1558111310,1120702614,171271274,363310050,854035897,2685674176,(-524576249),60551642,694965501,29368459,293684590]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr53,_fqr327,_fqr328,_fqr49,_fqr54],[2,717984668,106985676,77821706,1522490696,1704906432,146795122,533333434,171271274,363310050,293684590,854035897,2685674176,(-524576249),60551642,694965501,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr10,_fqr53,_fqr327,_fqr328,_fqr55,_fqr56],[20,7179846680,1069856760,778217060,7342906480,17438187540,1712712740,3633100500,4404797120,1590703960,8269236780,12674977360,12173455720,(-5245762490),605516420,73397561,220287029]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr52,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr34,_fqr329,_fqr328,_fqr49,_fqr57,_fqr58],[2,717984668,106985676,77821706,376352890,146795122,680175729,171271274,363310050,854035897,1539536370,265084036,(-524576249),60551642,694965501,440526885,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr52,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr10,_fqr53,_fqr327,_fqr328,_fqr59],[12,4307908008,641914056,466930236,5873883800,13105224720,880770732,1027627644,2179860300,1174738360,954422376,3200000604,6724215684,9065614896,(-3147457494),363309852,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr52,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr10,_fqr53,_fqr327,_fqr328,_fqr60],[24,8615816016,1283828112,933860472,14097244320,30909402880,1761541464,2055255288,4359720600,1174738360,1908844752,6400001208,13448431368,20480706512,(-6294914988),726619704,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr2,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr34,_fqr329,_fqr328,_fqr49,_fqr61,_fqr51],[2,717984668,106985676,77821706,743435041,146889468,1120702614,171271274,363310050,854035897,1906618521,779055655,(-524576249),60551642,694965501,29368459,293684590]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr53,_fqr62,_fqr327,_fqr328,_fqr49,_fqr54],[2,717984668,106985676,77821706,670037480,146795122,533333434,171271274,363310050,293684590,854035897,1833220960,852453216,(-524576249),60551642,694965501,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr10,_fqr53,_fqr327,_fqr328,_fqr49,_fqr63,_fqr55,_fqr56],[20,7179846680,1069856760,778217060,8719093770,1712712740,3633100500,4404797120,4584475380,3955883590,12173455720,(-5245762490),605516420,2993771420,1376187290,73397561,220287029]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr329,_fqr328,_fqr49,_fqr57,_fqr64,_fqr58],[20,7179846680,1069856760,778217060,1643527795,897827060,10471635340,1712712740,3633100500,8540358970,16578252840,(-5245762490),605516420,6949655010,2203342020,73397561,220287029]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr10,_fqr53,_fqr327,_fqr328,_fqr49,_fqr63,_fqr59],[12,4307908008,641914056,466930236,880770732,6552612360,1027627644,2179860300,1174738360,4952612058,171603324,9065614896,(-3147457494),363309852,3998189682,678728560,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr53,_fqr327,_fqr328,_fqr49,_fqr60],[24,8615816016,1283828112,933860472,648812952,4012540144,1761541464,13448431368,2055255288,4359720600,1174738360,10248430764,20480706512,(-6294914988),726619704,8339586012,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr2,_fqr31,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr329,_fqr328,_fqr49,_fqr63,_fqr65,_fqr51],[2,717984668,106985676,77821706,146889468,1606073679,171271274,363310050,752037782,101998115,1510935816,(-524576249),60551642,592967386,137618729,29368459,293684590]⟩]
private theorem _fqk12:FQ.allOk 16 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr10,_fqr53,_fqr327,_fqr328,_fqr49,_fqr63,_fqr56],[2,717984668,106985676,77821706,146795122,1092102060,171271274,363310050,293684590,825435343,28600554,1510935816,(-524576249),60551642,666364947,211016290,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr2,_fqr31,_fqr3,_fqr5,_fqr48,_fqr330,_fqr53,_fqr327,_fqr328,_fqr49,_fqr72,_fqr63,_fqr73],[22,7897831348,1176842436,856038766,799799228,14130285634,1883984014,3996410550,8476411832,611988690,17436278896,(-5770338739),666068062,6726637476,151326713,2168441469,171726336]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr2,_fqr31,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr329,_fqr328,_fqr49,_fqr63,_fqr67,_fqr51],[12,4307908008,641914056,466930236,293967628,8461703714,1027627644,2179860300,4512226692,611988690,9065614896,(-3147457494),363309852,3557804316,238343194,29368459,1174738360]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr53,_fqr62,_fqr327,_fqr328,_fqr49,_fqr63,_fqr60],[24,8615816016,1283828112,933860472,1761541464,13448431368,2055255288,4359720600,1174738360,10248430764,18474436440,2006270072,(-6294914988),726619704,8339586012,1357457120,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr53,_fqr327,_fqr328,_fqr49,_fqr68],[24,8615816016,1283828112,933860472,648812952,4012540144,1761541464,13448431368,2055255288,4359720600,1174738360,10248430764,20480706512,(-6294914988),726619704,8339586012,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr2,_fqr30,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr329,_fqr328,_fqr64,_fqr69,_fqr61],[34,12205739356,1818756492,1322969002,18943713996,19951339466,2911611658,6176270850,2704196732,21989302338,25513261418,12763274912,(-8917796233),1029377914,411164826,13215934550,88098977]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr2,_fqr30,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr329,_fqr328,_fqr69,_fqr331],[2,717984668,106985676,77821706,293716590,1321627828,862670638,171271274,363310050,159070396,1708071794,1708071794,336197456,(-524576249),60551642,881053770,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr2,_fqr30,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr329,_fqr328,_fqr64,_fqr66],[4,1435969336,213971352,155643412,2202698425,293778936,5249556356,342542548,726620100,318140792,2241405228,2828774408,3021871632,(-1049152498),121103284,29368459,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr2,_fqr30,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr329,_fqr328,_fqr69,_fqr67],[12,4307908008,641914056,466930236,5873883800,293967628,12224453988,1027627644,2179860300,954422376,3200000604,6724215684,9065614896,(-3147457494),363309852,1174738360,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr329,_fqr328,_fqr49,_fqr57,_fqr69,_fqr74],[24,8615816016,1283828112,933860472,62009848,1077392472,13155029816,2055255288,4359720600,10248430764,19893903408,(-6294914988),726619704,8339586012,293401552,1761541464,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr30,_fqr31,_fqr3,_fqr5,_fqr71,_fqr48,_fqr38,_fqr11,_fqr329,_fqr328,_fqr49,_fqr57,_fqr75],[2,717984668,106985676,77821706,530168072,146827122,171271274,363310050,533348607,854035897,146795122,1804620406,(-524576249),60551642,694965501,440526885,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr329,_fqr328,_fqr49,_fqr61,_fqr51],[2,717984668,106985676,77821706,1522490696,146889468,1558111310,1120702614,171271274,363310050,854035897,2685674176,(-524576249),60551642,694965501,29368459,293684590]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr10,_fqr53,_fqr327,_fqr328,_fqr49,_fqr55,_fqr56],[20,7179846680,1069856760,778217060,2752374580,7342906480,1712712740,3633100500,4404797120,3208288090,5332070880,12173455720,(-5245762490),605516420,1617584130,73397561,220287029]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr329,_fqr328,_fqr49,_fqr76,_fqr58],[22,7897831348,1176842436,856038766,2210010451,3188687482,733692572,12327728754,1883984014,3996410550,9394394867,18969770696,(-5770338739),666068062,7644620511,88105377,234947672]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr38,_fqr10,_fqr53,_fqr327,_fqr328,_fqr49,_fqr59],[12,4307908008,641914056,466930236,202042172,6552612360,1027627644,2179860300,1174738360,4952612058,880770732,171603324,9065614896,(-3147457494),363309852,3998189682,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr38,_fqr53,_fqr327,_fqr328,_fqr49,_fqr60],[24,8615816016,1283828112,933860472,2410354416,4012540144,13448431368,2055255288,4359720600,1174738360,10248430764,1761541464,20480706512,(-6294914988),726619704,8339586012,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr329,_fqr328,_fqr49,_fqr65,_fqr51],[2,717984668,106985676,77821706,146889468,275237458,1468454950,171271274,363310050,614419053,239616844,1510935816,(-524576249),60551642,455348657,29368459,293684590]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr38,_fqr10,_fqr53,_fqr327,_fqr328,_fqr49,_fqr56],[2,717984668,106985676,77821706,128442336,1027880892,171271274,363310050,293684590,761214175,146795122,92821722,1510935816,(-524576249),60551642,602143779,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr10,_fqr53,_fqr327,_fqr328,_fqr49,_fqr59],[12,4307908008,641914056,466930236,1357457120,880770732,5873883800,1027627644,2179860300,1174738360,4273883498,850331884,9065614896,(-3147457494),363309852,3319461122,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr52,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr34,_fqr329,_fqr328,_fqr49,_fqr76,_fqr66],[22,7897831348,1176842436,856038766,615666710,733692572,12327728754,1883984014,3996410550,9394394867,17375426955,1594343741,(-5770338739),666068062,7644620511,88105377,234947672]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr10,_fqr11,_fqr329,_fqr328,_fqr49,_fqr67,_fqr51],[12,4307908008,641914056,466930236,293967628,476686388,8223360520,1027627644,2179860300,4273883498,850331884,9065614896,(-3147457494),363309852,3319461122,29368459,1174738360]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr38,_fqr53,_fqr62,_fqr327,_fqr328,_fqr49,_fqr54],[2,717984668,106985676,77821706,816832602,533333434,171271274,363310050,293684590,854035897,146795122,1833220960,852453216,(-524576249),60551642,694965501,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr41,_fqr48,_fqr10,_fqr53,_fqr327,_fqr328,_fqr49,_fqr56],[2,717984668,106985676,77821706,422032580,146795122,881085770,171271274,363310050,293684590,614419053,239616844,1510935816,(-524576249),60551642,455348657,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr52,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr34,_fqr329,_fqr328,_fqr49,_fqr76,_fqr58],[22,7897831348,1176842436,856038766,615666710,733692572,12327728754,1883984014,3996410550,9394394867,17375426955,1594343741,(-5770338739),666068062,7644620511,88105377,234947672]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr48,_fqr38,_fqr11,_fqr329,_fqr328,_fqr49,_fqr77,_fqr58],[20,7179846680,1069856760,778217060,3917578515,5301680720,11207026140,1712712740,3633100500,8540358970,1467951220,18046204060,(-5245762490),605516420,6949655010,88105377,205579213]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr329,_fqr328,_fqr49,_fqr77,_fqr58],[20,7179846680,1069856760,778217060,2449627295,5301680720,1467951220,11207026140,1712712740,3633100500,8540358970,18046204060,(-5245762490),605516420,6949655010,88105377,205579213]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr52,_fqr31,_fqr3,_fqr5,_fqr48,_fqr11,_fqr329,_fqr328,_fqr49,_fqr77,_fqr66],[20,7179846680,1069856760,778217060,2449627295,5301680720,1467951220,11207026140,1712712740,3633100500,8540358970,18046204060,(-5245762490),605516420,6949655010,88105377,205579213]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr2,_fqr30,_fqr31,_fqr70,_fqr3,_fqr5,_fqr333,_fqr148,_fqr53,_fqr327,_fqr328,_fqr334],[2,717984668,106985676,77821706,1123455288,19644119,3848640946,181644636,217807314,171271274,363310050,18969319,655197902,3537254404,(-666506287),60551642,39767599]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr31,_fqr70,_fqr3,_fqr333,_fqr326,_fqr38,_fqr10,_fqr53,_fqr327,_fqr322,_fqr323],[12,4307908008,641914056,466930236,7298916197,19587930158,1567079004,233118711,1027627644,233118711,39767599,6767734802,5362820976,10724880288,(-2249263366),2179860300,363309852]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr325,_fqr47,_fqr30,_fqr31,_fqr3,_fqr5,_fqr32,_fqr117,_fqr78,_fqr38,_fqr10,_fqr11,_fqr335,_fqr323],[24,8615816016,1283828112,933860472,13898476261,38243385472,3833514141,2055255288,4359720600,466237422,466237422,79535198,13535469604,10026285819,21449760576,4498526732,726619704]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr40,_fqr18,_fqr4,_fqr5,_fqr32,_fqr48,_fqr38,_fqr338,_fqr339,_fqr328,_fqr87,_fqr49,_fqr346,_fqr57],[12,4307908008,641914056,13469544936,2111717824,3139345468,2179860300,352421508,5124215382,1967672136,5732840995,466930236,363309852,4830153164,4169793006,25013444924,12682933216]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr40,_fqr2,_fqr18,_fqr4,_fqr5,_fqr48,_fqr338,_fqr339,_fqr328,_fqr87,_fqr49,_fqr346,_fqr57,_fqr64],[12,4307908008,641914056,14908584810,3671071992,1406874808,2434502452,2179860300,5124215382,5732840995,466930236,363309852,9617197364,4169793006,30652189052,12682933216,176210754]⟩]
private theorem _fqk13:FQ.allOk 16 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr321,_fqr1,_fqr324,_fqr40,_fqr2,_fqr18,_fqr4,_fqr5,_fqr48,_fqr338,_fqr339,_fqr328,_fqr87,_fqr49,_fqr346,_fqr57,_fqr76],[2,717984668,106985676,2484764135,318160742,332373998,503645272,363310050,854035897,1126789510,77821706,60551642,1211286774,694965501,5598172492,1624347886,29368459]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr40,_fqr2,_fqr18,_fqr4,_fqr5,_fqr48,_fqr338,_fqr339,_fqr328,_fqr87,_fqr49,_fqr346,_fqr57,_fqr77],[12,4307908008,641914056,14908584810,146856912,2581613168,3609240812,2179860300,5124215382,6907579355,466930236,363309852,4918243924,4169793006,33001665772,10333456496,176210754]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr40,_fqr2,_fqr3,_fqr5,_fqr95,_fqr338,_fqr339,_fqr328,_fqr87,_fqr37,_fqr96,_fqr97,_fqr340,_fqr98],[1,358992334,53492838,902294203,631445455,85635637,181655025,2223890858,146842295,38910853,30275821,1612933931,29368459,1663539551,146842295,266666717,37938638]⟩,⟨[_fqr353,_fqr339,_fqr354,_fqr40,_fqr2,_fqr110,_fqr3,_fqr13,_fqr6,_fqr7,_fqr8,_fqr104,_fqr355,_fqr322,_fqr356,_fqr114],[1,53492838,38910853,297128715,129831066,461783318,85635637,181655025,29368459,79535198,758898034,1612933931,358992334,1282228904,30275821,854035897]⟩,⟨[_fqr353,_fqr339,_fqr354,_fqr40,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr8,_fqr104,_fqr355,_fqr322,_fqr122,_fqr358,_fqr114],[6,320957028,233465118,1782772290,369233582,409752814,923566636,1089930150,176210754,477211188,859121660,5983337042,2153954004,9540506696,230891659,181654926,6047782018]⟩,⟨[_fqr353,_fqr354,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr48,_fqr104,_fqr355,_fqr112,_fqr125,_fqr360,_fqr361,_fqr14,_fqr358],[6,233465118,8126967988,409752814,923566636,1089930150,176210754,51795824,425415364,4273384654,2153954004,1709952388,2555057340,3492724678,(-230891659),320957028,181654926]⟩,⟨[_fqr353,_fqr1,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr48,_fqr148,_fqr9,_fqr137,_fqr149,_fqr375,_fqr376,_fqr377,_fqr378],[6,2153954004,3360902103,409752814,923566636,1089930150,176210754,79830849,397380339,1273341207,1782772290,(-923566636),2991668521,4709011344,320957028,233465118,181654926]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr47,_fqr30,_fqr3,_fqr5,_fqr6,_fqr7,_fqr48,_fqr38,_fqr11,_fqr33,_fqr419,_fqr420,_fqr421],[1,86501948,8282343,3086555,3885702364,4633276999,6818182,42261808,4545955,19920915260,79090740,3173869704,882741920,79090740,(-181140110),7043618,79090740]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr30,_fqr3,_fqr5,_fqr8,_fqr38,_fqr10,_fqr11,_fqr33,_fqr34,_fqr419,_fqr420,_fqr94,_fqr422],[1,86501948,8282343,3086555,102738721,6818182,42261808,112721930,45725184,112721930,68823111,22729775,250309159,(-68418180),7043618,19918178810,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr40,_fqr2,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr38,_fqr10,_fqr423,_fqr420,_fqr43,_fqr44],[3,259505844,24847029,9259665,147206380,295652613,20454546,126785424,480071535,60000018000,201787140,241898055,338165790,(-251400655),21130854,4545955,548260860]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr10,_fqr53,_fqr62,_fqr423,_fqr420,_fqr424],[2,173003896,16564686,6173110,126755472,251468260,13636364,84523616,45459550,39976355280,23656720,134524760,342745465,113680875,(-91376810),14087236,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr47,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr53,_fqr423,_fqr420,_fqr425],[2,173003896,16564686,6173110,183724090,126755472,209780490,134524760,13636364,84523616,45459550,39841830520,158181480,456426340,(-91376810),14087236,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr10,_fqr53,_fqr423,_fqr420,_fqr63,_fqr426],[2,173003896,16564686,6173110,126755472,193955455,13636364,84523616,45459550,39873318925,126693075,31488405,274588140,(-91376810),14087236,57544805,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr47,_fqr2,_fqr30,_fqr70,_fqr3,_fqr5,_fqr7,_fqr48,_fqr53,_fqr423,_fqr420,_fqr72,_fqr73],[14,1211027272,115952802,43211770,990359630,121891514,1726389610,812710230,95454548,591665312,278892813640,1107270360,3005730620,(-639637670),98610652,2365672,29456013]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr10,_fqr53,_fqr423,_fqr420,_fqr63,_fqr427],[12,1038023376,99388116,37038660,760532832,1163732730,81818184,507141696,181838200,239239913550,760158450,188930430,1647528840,(-548260860),84523416,254349730,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr10,_fqr53,_fqr423,_fqr420,_fqr63,_fqr68],[24,2076046752,198776232,74077320,1521065664,2691141860,163636368,1014283392,181838200,478116150700,1883993300,14184460,3658734080,(-1096521720),169046832,508699460,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr47,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr7,_fqr48,_fqr11,_fqr419,_fqr420,_fqr69,_fqr61],[2,173003896,16564686,6173110,183724090,172215022,209780490,134524760,13636364,84523616,39841830520,158181480,456426340,(-91376810),14087236,45459550,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr34,_fqr419,_fqr420,_fqr69,_fqr65],[2,173003896,16564686,6173110,172215022,115089610,13636364,84523616,40000012000,134524760,225443860,138177490,136410650,(-91376810),14087236,45459550,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr419,_fqr420,_fqr64,_fqr69,_fqr66],[42,3633081816,347858406,129635310,6344600462,5963302710,286363644,1774995936,840000252000,6098363560,6370992860,3038265940,(-1918913010),295831956,81833590,2046063750,13631465]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr11,_fqr419,_fqr420,_fqr64,_fqr69,_fqr67],[116,10034225968,960751788,358040380,16990905976,15223768780,790909112,4902369728,2320000696000,15077500080,16713275880,8651048120,(-5299854980),817059688,181876600,6001556600,13631465]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr7,_fqr48,_fqr10,_fqr11,_fqr419,_fqr420,_fqr69,_fqr74],[24,2076046752,198776232,74077320,1702903864,1017398920,2182442400,163636368,1014283392,478624850160,1375293840,522883920,3658734080,(-1096521720),169046832,181838200,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr3,_fqr5,_fqr7,_fqr48,_fqr10,_fqr11,_fqr33,_fqr419,_fqr420,_fqr57,_fqr75],[2,173003896,16564686,6173110,126691472,342387360,13636364,84523616,39999117055,894945,157286535,319983690,64000,(-91376810),14087236,68157325,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr47,_fqr2,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr53,_fqr62,_fqr423,_fqr420,_fqr425],[2,173003896,16564686,6173110,78833845,126755472,134524760,13636364,84523616,45459550,39841830520,158181480,351536095,104890245,(-91376810),14087236,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr53,_fqr423,_fqr420,_fqr115,_fqr426],[2,173003896,16564686,6173110,37722262,115089610,136410650,13636364,84523616,45459550,39841830520,158181480,363621350,(-91376810),14087236,89033210,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr7,_fqr48,_fqr11,_fqr419,_fqr420,_fqr76,_fqr70,_fqr66],[22,1903042856,182211546,67904210,1301406107,493173360,2250599725,150000004,929759776,438260135720,1739996280,3613428675,(-1005144910),154959596,13637865,229282735,36367640]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr53,_fqr423,_fqr420,_fqr115,_fqr427],[12,1038023376,99388116,37038660,317252672,508699460,909383000,81818184,507141696,181838200,239050983120,949088880,2090809000,(-548260860),84523416,443280160,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr53,_fqr423,_fqr420,_fqr115,_fqr68],[24,2076046752,198776232,74077320,998181744,1017398920,2182442400,163636368,1014283392,181838200,478101966240,1898177760,4181618000,(-1096521720),169046832,522883920,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr47,_fqr2,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr10,_fqr423,_fqr420,_fqr428,_fqr425],[2,173003896,16564686,6173110,78833845,583181812,239415005,13636364,84523616,45459550,40000012000,386709230,351536095,(-91376810),14087236,456426340,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr10,_fqr423,_fqr420,_fqr428,_fqr426],[2,173003896,16564686,6173110,401343612,115089610,136410650,13636364,84523616,45459550,40000012000,410879740,363621350,(-91376810),14087236,274588140,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr47,_fqr2,_fqr31,_fqr70,_fqr3,_fqr5,_fqr7,_fqr8,_fqr10,_fqr423,_fqr420,_fqr428,_fqr73],[2,173003896,16564686,6173110,33374295,446803162,103036355,136378650,13636364,84523616,40000012000,295790130,306076545,(-91376810),14087236,456426340,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr10,_fqr423,_fqr420,_fqr428,_fqr427],[12,1038023376,99388116,37038660,2408061672,508699460,909383000,81818184,507141696,181838200,240000072000,2283440240,2090809000,(-548260860),84523416,1647528840,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr8,_fqr10,_fqr423,_fqr420,_fqr428,_fqr68],[24,2076046752,198776232,74077320,5179799744,1017398920,2182442400,163636368,1014283392,181838200,480000144000,4566880480,4181618000,(-1096521720),169046832,3658734080,4545955]⟩]
private theorem _fqk14:FQ.allOk 16 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr10,_fqr53,_fqr423,_fqr420,_fqr426],[2,173003896,16564686,6173110,126755472,115089610,136410650,13636364,84523616,45459550,39930863730,69148270,89033210,274588140,(-91376810),14087236,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr7,_fqr48,_fqr9,_fqr11,_fqr419,_fqr420,_fqr77,_fqr66],[8,692015584,66258744,24692440,450922078,111769160,845675630,54545456,338094464,159395371985,604676015,56099810,1280190760,(-365507240),56348944,5455146,12728674]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr10,_fqr53,_fqr423,_fqr420,_fqr427],[12,1038023376,99388116,37038660,760532832,508699460,909383000,81818184,507141696,181838200,239494263280,505808720,443280160,1647528840,(-548260860),84523416,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr418,_fqr2,_fqr30,_fqr31,_fqr3,_fqr5,_fqr41,_fqr7,_fqr48,_fqr10,_fqr53,_fqr423,_fqr420,_fqr68],[24,2076046752,198776232,74077320,1521065664,1017398920,2182442400,163636368,1014283392,181838200,478624850160,1375293840,522883920,3658734080,(-1096521720),169046832,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr40,_fqr2,_fqr3,_fqr5,_fqr6,_fqr330,_fqr95,_fqr432,_fqr433,_fqr420,_fqr434,_fqr87,_fqr94,_fqr435],[17,1470533116,140799831,1759955720,3063382452,115909094,718450736,64011843,66346960,2357350360,66346960,52471435,119741506,2423697320,5136954305,339761252944,13269392]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr40,_fqr2,_fqr18,_fqr4,_fqr5,_fqr6,_fqr7,_fqr48,_fqr442,_fqr433,_fqr420,_fqr87,_fqr346,_fqr57],[3,259505844,24847029,750000000,701550894,71379974,91834520,126785424,13637865,59762745780,237272220,260230850,9259665,21130854,550891555,1132757920,566378960]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr40,_fqr2,_fqr18,_fqr4,_fqr5,_fqr7,_fqr48,_fqr442,_fqr433,_fqr420,_fqr87,_fqr346,_fqr57,_fqr64],[12,1038023376,99388116,2863621350,1387865616,376438996,458257180,507141696,239050983120,949088880,1063653175,37038660,84523416,1839889820,5531141780,2356434940,27275730]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr40,_fqr2,_fqr18,_fqr4,_fqr5,_fqr7,_fqr48,_fqr442,_fqr433,_fqr420,_fqr87,_fqr346,_fqr57,_fqr76],[2,173003896,16564686,477270225,185851386,77893016,91529380,84523616,39841830520,158181480,203793600,6173110,14087236,246035570,997622880,316973240,4545955]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr40,_fqr2,_fqr18,_fqr4,_fqr5,_fqr7,_fqr48,_fqr442,_fqr433,_fqr420,_fqr87,_fqr346,_fqr57,_fqr77],[12,1038023376,99388116,2863621350,842351016,558277196,640095380,507141696,239050983120,949088880,1245491375,37038660,84523416,1112537020,5894818180,1992758540,27275730]⟩,⟨[_fqr445,_fqr433,_fqr446,_fqr40,_fqr2,_fqr52,_fqr110,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr447,_fqr415,_fqr448,_fqr114],[1,8282343,3086555,17080599,374927181,306076545,91834520,6818182,42261808,4545955,19920915260,79090740,86501948,254827601,7043618,158181480]⟩,⟨[_fqr445,_fqr433,_fqr446,_fqr40,_fqr2,_fqr52,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr48,_fqr447,_fqr415,_fqr122,_fqr450,_fqr114],[3,24847029,9259665,51241797,686063489,550891555,71379974,91834520,126785424,13637865,59762745780,237272220,259505844,948151843,22958630,21130854,566378960]⟩,⟨[_fqr445,_fqr446,_fqr2,_fqr52,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr48,_fqr447,_fqr112,_fqr125,_fqr452,_fqr453,_fqr14,_fqr450],[3,9259665,1252442449,220360469,71379974,91834520,126785424,13637865,59762745780,237272220,259505844,330531086,184606077,381772883,(-22958630),24847029,21130854]⟩,⟨[_fqr445,_fqr1,_fqr2,_fqr31,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr9,_fqr137,_fqr458,_fqr149,_fqr468,_fqr469,_fqr470,_fqr471],[6,519011688,1259709102,479382771,40909092,253570848,27275730,119576733357,423302643,102483594,(-551007120),183669040,550891555,888223842,49694058,18519330,42261708]⟩]
private theorem _fqk15:FQ.allOk 16 _fqc15=true:=by decide +kernel
@[reducible] private noncomputable def _fqc16:List FQ.C:=[⟨[_fqr108,_fqr85,_fqr109,_fqr47,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr111,_fqr16,_fqr118,_fqr119,_fqr120],[60,3242879100,2651693280,52206134700,24606292692,5473342864,19422903188,20225760936,21443701476,10703011740,1775985000,2659114740,17402104900,20972081940,46938347736,3845326653,1783834260,36825008088]⟩,⟨[_fqr108,_fqr85,_fqr109,_fqr47,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr111,_fqr16,_fqr124,_fqr123,_fqr120],[60,3242879100,2651693280,52206134700,24606292692,5473342864,19422903188,20225760936,21443701476,10703011740,1775985000,2659114740,17402104900,20972081940,46938347736,3845326653,1783834260,36825008088]⟩,⟨[_fqr108,_fqr85,_fqr109,_fqr2,_fqr3,_fqr13,_fqr127,_fqr48,_fqr104,_fqr128,_fqr111,_fqr16,_fqr112,_fqr125,_fqr129,_fqr130,_fqr131,_fqr123],[4,216191940,176779552,5802091620,81196036,713534116,118399000,177274316,2770675348,118399000,1398138796,1200358216,3624496848,2981136112,25688868,3254527756,695232939,118922284]⟩,⟨[_fqr108,_fqr1,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr48,_fqr104,_fqr16,_fqr112,_fqr137,_fqr14,_fqr133,_fqr138,_fqr135,_fqr139],[3,1048604097,1903272355,709848745,397537912,458434939,535150587,88799250,132955737,2344404261,3753313829,707034380,(-458434939),162143955,132584664,1534375337,89191713,1534375337]⟩,⟨[_fqr108,_fqr1,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr48,_fqr104,_fqr16,_fqr112,_fqr137,_fqr143,_fqr141,_fqr15,_fqr142,_fqr139],[3,1048604097,1903272355,709848745,397537912,458434939,535150587,88799250,132955737,2344404261,3753313829,707034380,(-458434939),1534375337,162143955,132584664,89191713,1534375337]⟩,⟨[_fqr108,_fqr1,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr48,_fqr104,_fqr16,_fqr112,_fqr137,_fqr147,_fqr141,_fqr145,_fqr146,_fqr139],[3,1048604097,1903272355,709848745,397537912,458434939,535150587,88799250,132955737,2344404261,3753313829,707034380,(-458434939),1534375337,162143955,132584664,89191713,1534375337]⟩,⟨[_fqr108,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr48,_fqr104,_fqr111,_fqr112,_fqr137,_fqr159,_fqr160,_fqr157,_fqr161,_fqr139,_fqr162],[3,1903272355,709848745,397537912,458434939,535150587,88799250,132955737,2344404261,1048604097,707034380,(-458434939),162143955,132584664,556864758,89191713,1534375337,1061263292]⟩,⟨[_fqr108,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr8,_fqr148,_fqr137,_fqr149,_fqr160,_fqr157,_fqr161,_fqr165,_fqr166,_fqr167],[6,5220613470,3057067371,795075824,916869878,1070301174,177598500,265911474,951493944,3086062707,(-916869878),3051438641,265169328,1113729516,178383426,324287910,621936180,(-2097208194)]⟩,⟨[_fqr108,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr8,_fqr148,_fqr137,_fqr149,_fqr160,_fqr161,_fqr165,_fqr166,_fqr168,_fqr169],[6,5220613470,3057067371,795075824,916869878,1070301174,177598500,265911474,951493944,3086062707,(-916869878),3051438641,265169328,178383426,324287910,621936180,(-414660118),699069398]⟩,⟨[_fqr108,_fqr47,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr48,_fqr148,_fqr111,_fqr112,_fqr137,_fqr149,_fqr160,_fqr161,_fqr139,_fqr165,_fqr170],[6,4216185642,3559281285,795075824,916869878,1070301174,177598500,265911474,2344404261,983478678,1004427828,(-916869878),2549224727,265169328,178383426,621936180,324287910,1113729516]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr30,_fqr18,_fqr121,_fqr13,_fqr6,_fqr48,_fqr128,_fqr16,_fqr112,_fqr178,_fqr179,_fqr180,_fqr126,_fqr14,_fqr123],[12,4194416388,530338656,38464204368,15965524196,2610025272,2140602348,355197000,531822948,3125872348,10314081652,17240770456,6799543516,12802071232,(-9925415864),3329479577,648575820,356766852]⟩,⟨[_fqr108,_fqr1,_fqr85,_fqr109,_fqr47,_fqr2,_fqr30,_fqr18,_fqr121,_fqr13,_fqr6,_fqr48,_fqr128,_fqr16,_fqr178,_fqr180,_fqr181,_fqr142],[60,20972081940,3242879100,2651693280,73401781048,3410646344,3700599704,41421407284,248055128,10703011740,1775985000,2659114740,15629361740,25966265796,21195646348,(-36825008088),3845326653,1783834260]⟩,⟨[_fqr108,_fqr1,_fqr47,_fqr2,_fqr30,_fqr18,_fqr121,_fqr13,_fqr6,_fqr48,_fqr128,_fqr16,_fqr178,_fqr180,_fqr182,_fqr14,_fqr133,_fqr183],[60,20972081940,73401781048,3410646344,3700599704,41421407284,248055128,10703011740,1775985000,2659114740,15629361740,25966265796,21195646348,(-36825008088),3845326653,3242879100,2651693280,1783834260]⟩,⟨[_fqr108,_fqr1,_fqr85,_fqr30,_fqr115,_fqr18,_fqr13,_fqr6,_fqr48,_fqr117,_fqr16,_fqr186,_fqr187,_fqr188,_fqr15,_fqr135,_fqr189,_fqr190],[12,4194416388,648575820,1372638184,266648096,8650151604,2140602348,355197000,531822948,3125872348,6142030524,4446869856,(-7839390300),848130111,530338656,356766852,14888096796,14097448992]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr2,_fqr3,_fqr13,_fqr206,_fqr187,_fqr150,_fqr207,_fqr14,_fqr123,_fqr208,_fqr209,_fqr210,_fqr87,_fqr90,_fqr211],[12,4194416388,530338656,9556293048,243588108,2140602348,8345684756,26813039268,29780089588,(-4927274817),648575820,356766852,355197000,20562896696,27452189636,19540713588,8667223044,888965052]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr3,_fqr13,_fqr206,_fqr187,_fqr150,_fqr207,_fqr14,_fqr123,_fqr208,_fqr209,_fqr212,_fqr210,_fqr87,_fqr90,_fqr213],[12,4194416388,530338656,243588108,2140602348,11531115772,36369332316,36150951620,(-7316348079),648575820,356766852,355197000,23748327712,888965052,30637620652,19540713588,8667223044,9556293048]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr2,_fqr115,_fqr3,_fqr13,_fqr150,_fqr207,_fqr14,_fqr123,_fqr208,_fqr209,_fqr212,_fqr210,_fqr87,_fqr90,_fqr214],[1,349534699,44194888,2882778943,147998750,20299009,178383529,794729173,147998750,54047985,29730571,29599750,1018100995,74080421,1296211240,1628392799,722268587,2234419939]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr30,_fqr13,_fqr112,_fqr206,_fqr187,_fqr150,_fqr207,_fqr14,_fqr123,_fqr208,_fqr210,_fqr90,_fqr226,_fqr227,_fqr228],[12,4194416388,530338656,1022183108,2140602348,20562896696,8345684756,26813039268,29780089588,(-4927274817),648575820,356766852,355197000,6889292940,6889292940,243588108,30362777852,888965052]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr13,_fqr127,_fqr112,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr236,_fqr210,_fqr87,_fqr90,_fqr226,_fqr227,_fqr237],[4,1398138796,176779552,713534116,74080421,3776082296,295673316,3770263324,221754987,216191940,118922284,44318579,2889074348,2737488900,3037235190,81196036,9536040845,5086146232]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr3,_fqr13,_fqr206,_fqr187,_fqr150,_fqr207,_fqr14,_fqr123,_fqr208,_fqr209,_fqr210,_fqr87,_fqr90,_fqr246,_fqr247],[4,1398138796,176779552,3785189999,713534116,1423753867,4492854496,6469610216,(-901620729),216191940,118922284,44318579,5125755742,8162990932,6513571196,3037235190,3703993963,74080421]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr3,_fqr13,_fqr127,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr236,_fqr209,_fqr210,_fqr87,_fqr90,_fqr246,_fqr237],[4,1398138796,176779552,5759958549,713534116,74080421,295673316,3770263324,221754987,216191940,118922284,44318579,3776082296,6665156644,6513571196,3037235190,5678762513,5086146232]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr13,_fqr127,_fqr248,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr209,_fqr249,_fqr210,_fqr87,_fqr90,_fqr226,_fqr27],[4,1398138796,176779552,713534116,118399000,1045376252,3254527756,5506467196,(-695232939),216191940,118922284,4644184232,177274316,7887807212,6513571196,3125872348,81196036,877337948]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr13,_fqr112,_fqr206,_fqr187,_fqr150,_fqr207,_fqr14,_fqr123,_fqr249,_fqr210,_fqr87,_fqr90,_fqr250,_fqr226,_fqr227],[12,4194416388,530338656,2140602348,12274966696,1833739756,5501219268,13204229588,(-1375304817),648575820,356766852,531822948,10441262940,7265746892,9377617044,355197000,243588108,24561226852]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr3,_fqr13,_fqr206,_fqr187,_fqr150,_fqr207,_fqr14,_fqr123,_fqr209,_fqr249,_fqr210,_fqr87,_fqr90,_fqr250,_fqr246],[12,4194416388,530338656,12286260156,2140602348,1833739756,5501219268,13204229588,(-1375304817),648575820,356766852,12274966696,531822948,22716229636,19540713588,9377617044,355197000,12042672048]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr30,_fqr3,_fqr13,_fqr127,_fqr112,_fqr180,_fqr256,_fqr150,_fqr235,_fqr14,_fqr123,_fqr236,_fqr258,_fqr90,_fqr213],[32,11185110368,1414236416,149339713468,649568288,5708272928,592643368,201448283036,2365386528,49375676628,227664813104,(-59945555889),1729535520,951378272,354548632,72488271412,24297881520,206189213284]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr52,_fqr3,_fqr13,_fqr127,_fqr112,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr236,_fqr258,_fqr90,_fqr257,_fqr214],[496,173369210704,21920664448,29972739284,10068308464,88478230384,57955307040,777710089020,85432826020,565051321848,64074619515,26807800560,14746363216,5495503796,260706549480,376617163560,48769334836,1167144815964]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr30,_fqr3,_fqr13,_fqr112,_fqr180,_fqr256,_fqr150,_fqr235,_fqr14,_fqr123,_fqr236,_fqr258,_fqr90,_fqr259,_fqr213],[32,11185110368,1414236416,178379238500,649568288,5708272928,230487808068,1772743160,58857970516,264408701920,(-72242905775),1729535520,951378272,354548632,83155852036,24297881520,592643368,260119759772]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr47,_fqr2,_fqr3,_fqr13,_fqr127,_fqr112,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr236,_fqr258,_fqr90,_fqr214],[4,1398138796,176779552,151585448,12192333709,81196036,713534116,74080421,6513571196,295673316,3770263324,221754987,216191940,118922284,44318579,2889074348,3037235190,5086146232]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr30,_fqr3,_fqr13,_fqr127,_fqr102,_fqr112,_fqr180,_fqr256,_fqr150,_fqr235,_fqr14,_fqr123,_fqr236,_fqr213,_fqr273],[48,16777665552,2121354624,42788891672,974352432,8562409392,888965052,36446822280,120951746024,3548079792,37819379236,196520676832,(-44613164201),2594303280,1427067408,531822948,128063141396,72488271412]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr2,_fqr3,_fqr13,_fqr127,_fqr104,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr236,_fqr96,_fqr214,_fqr273,_fqr280],[4,1398138796,176779552,5678762513,81196036,713534116,74080421,6513571196,295673316,3770263324,221754987,216191940,118922284,44318579,3476336006,5086146232,6665156644,3776082296]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr47,_fqr2,_fqr3,_fqr13,_fqr127,_fqr104,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr236,_fqr96,_fqr214,_fqr281],[4,1398138796,176779552,6665156644,5678762513,81196036,713534116,74080421,6513571196,295673316,3770263324,221754987,216191940,118922284,44318579,3476336006,5086146232,2889074348]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr3,_fqr13,_fqr48,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr49,_fqr286,_fqr287,_fqr288,_fqr209,_fqr210,_fqr87],[4,1398138796,176779552,81196036,713534116,1740210490,2396857378,7972631448,(-1050429939),216191940,118922284,1562936174,124069992,1680792386,59199500,6717923760,10819217118,4832778810]⟩]
private theorem _fqk16:FQ.allOk 17 _fqc16=true:=by decide +kernel
@[reducible] private noncomputable def _fqc17:List FQ.C:=[⟨[_fqr108,_fqr1,_fqr109,_fqr47,_fqr2,_fqr3,_fqr13,_fqr48,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr49,_fqr288,_fqr258,_fqr87,_fqr294],[4,1398138796,176779552,12996289472,3361584772,81196036,713534116,1740210490,4201719756,11582356204,(-1050429939),216191940,118922284,1562936174,59199500,9515880492,6513571196,3609724756]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr47,_fqr2,_fqr3,_fqr13,_fqr48,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr49,_fqr286,_fqr87,_fqr295,_fqr296],[4,1398138796,176779552,308448816,3361584772,81196036,713534116,1740210490,1029759592,5238435876,(-1050429939),216191940,118922284,1562936174,3171960164,6513571196,2734195572,59199500]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr2,_fqr3,_fqr13,_fqr48,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr49,_fqr286,_fqr258,_fqr87,_fqr297,_fqr298],[4,1398138796,176779552,7212811412,81196036,713534116,1740210490,2396857378,7972631448,(-1050429939),216191940,118922284,1562936174,3730475698,4101293358,8439184516,741623320,59199500]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr2,_fqr3,_fqr13,_fqr7,_fqr112,_fqr180,_fqr150,_fqr235,_fqr14,_fqr123,_fqr288,_fqr258,_fqr88,_fqr299,_fqr90],[4,1398138796,176779552,16357874244,81196036,713534116,177274316,12996289472,4201719756,11582356204,(-1050429939),216191940,118922284,59199500,9515880492,(-6482718276),3609724756,3480420980]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr2,_fqr115,_fqr3,_fqr13,_fqr48,_fqr187,_fqr150,_fqr207,_fqr14,_fqr123,_fqr49,_fqr307,_fqr308,_fqr87,_fqr214],[16,5592555184,707118208,27367975008,1112452980,324784144,2854136464,6960841960,(-5705290940),1305084888,3166527225,864767760,475689136,6251744696,2224857960,236798000,33015102744,29472987924]⟩,⟨[_fqr108,_fqr1,_fqr109,_fqr47,_fqr30,_fqr3,_fqr13,_fqr48,_fqr112,_fqr206,_fqr187,_fqr150,_fqr207,_fqr14,_fqr123,_fqr49,_fqr312,_fqr313],[12,4194416388,530338656,15746060764,9190172244,243588108,2140602348,5220631470,28730885832,12938546716,33702332208,25187227628,(-4927274817),648575820,356766852,4688808522,6889292940,355197000]⟩,⟨[_fqr108,_fqr1,_fqr85,_fqr109,_fqr47,_fqr115,_fqr3,_fqr13,_fqr7,_fqr314,_fqr117,_fqr112,_fqr206,_fqr187,_fqr315,_fqr150,_fqr316,_fqr123],[84,29360914716,4540030740,3712370592,54693294348,1375838244,1705116756,14984216436,3722760636,2486379000,24362946860,45867998768,24986325536,51706570504,16638512372,70225089396,14599891719,2497367964]⟩,⟨[_fqr108,_fqr1,_fqr85,_fqr109,_fqr47,_fqr115,_fqr3,_fqr13,_fqr7,_fqr314,_fqr117,_fqr112,_fqr206,_fqr187,_fqr315,_fqr150,_fqr123,_fqr317],[84,29360914716,4540030740,3712370592,54693294348,1375838244,1705116756,14984216436,3722760636,2486379000,24362946860,45867998768,24986325536,51706570504,16638512372,70225089396,2497367964,14599891719]⟩,⟨[_fqr108,_fqr85,_fqr109,_fqr47,_fqr2,_fqr30,_fqr18,_fqr13,_fqr6,_fqr48,_fqr117,_fqr206,_fqr186,_fqr187,_fqr315,_fqr318,_fqr167,_fqr319],[6,324287910,265169328,6877078910,1829584270,171615868,2628815580,1070301174,177598500,265911474,1562936174,281160623,1375304817,(-2094759122),719454305,(-2642993892),(-2097208194),178383426]⟩,⟨[_fqr108,_fqr85,_fqr109,_fqr47,_fqr2,_fqr30,_fqr18,_fqr13,_fqr6,_fqr48,_fqr117,_fqr206,_fqr186,_fqr187,_fqr315,_fqr168,_fqr169,_fqr319],[6,324287910,265169328,6877078910,1829584270,171615868,2628815580,1070301174,177598500,265911474,1562936174,281160623,1375304817,(-2094759122),719454305,(-1943924494),699069398,178383426]⟩,⟨[_fqr108,_fqr85,_fqr109,_fqr47,_fqr2,_fqr18,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr206,_fqr186,_fqr187,_fqr315,_fqr320,_fqr170,_fqr319],[14,756671790,618728432,16103722746,4211824674,6133903020,2497369406,414396500,85807934,534652172,3704056362,713246743,3209044573,(-4773360706),1564316133,1273499962,4893485786,416227994]⟩,⟨[_fqr321,_fqr1,_fqr324,_fqr110,_fqr4,_fqr5,_fqr6,_fqr48,_fqr342,_fqr38,_fqr339,_fqr328,_fqr87,_fqr49,_fqr340,_fqr343,_fqr344,_fqr345],[2,717984668,106985676,3472292650,171271274,363310050,58736918,854035897,2891268562,923534636,77821706,60551642,1617248130,694965501,1708071794,2891268562,2891268562,5953808398]⟩,⟨[_fqr353,_fqr339,_fqr354,_fqr40,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr355,_fqr322,_fqr118,_fqr357,_fqr120],[15,802392570,583662795,4456930725,6970865973,1407400916,4801493542,4048273044,5332807599,2724825375,440526885,1193027970,4270179485,5384885010,11755702704,934716357,454137315,9071673027]⟩,⟨[_fqr353,_fqr339,_fqr354,_fqr40,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr355,_fqr322,_fqr359,_fqr358,_fqr120],[15,802392570,583662795,4456930725,6970865973,1407400916,4801493542,4048273044,5332807599,2724825375,440526885,1193027970,4270179485,5384885010,11755702704,934716357,454137315,9071673027]⟩,⟨[_fqr353,_fqr339,_fqr354,_fqr2,_fqr52,_fqr3,_fqr13,_fqr7,_fqr127,_fqr104,_fqr128,_fqr355,_fqr112,_fqr125,_fqr360,_fqr130,_fqr362,_fqr358],[2,106985676,77821706,2705726008,1549352074,171271274,363310050,159070396,58736918,1531861040,58736918,717984668,85917830,851685780,621438342,1628409652,348365495,60551642]⟩,⟨[_fqr353,_fqr1,_fqr40,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr8,_fqr104,_fqr322,_fqr137,_fqr14,_fqr363,_fqr366,_fqr365,_fqr139],[6,2153954004,1782772290,369233582,409752814,923566636,1089930150,176210754,477211188,859121660,5983337042,7386552692,(-923566636),320957028,233465118,3023891009,181654926,3023891009]⟩,⟨[_fqr353,_fqr1,_fqr40,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr8,_fqr104,_fqr322,_fqr137,_fqr370,_fqr368,_fqr15,_fqr369,_fqr139],[6,2153954004,1782772290,369233582,409752814,923566636,1089930150,176210754,477211188,859121660,5983337042,7386552692,(-923566636),3023891009,320957028,233465118,181654926,3023891009]⟩,⟨[_fqr353,_fqr1,_fqr40,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr8,_fqr104,_fqr322,_fqr137,_fqr374,_fqr368,_fqr372,_fqr373,_fqr139],[6,2153954004,1782772290,369233582,409752814,923566636,1089930150,176210754,477211188,859121660,5983337042,7386552692,(-923566636),3023891009,320957028,233465118,181654926,3023891009]⟩,⟨[_fqr353,_fqr40,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr8,_fqr104,_fqr355,_fqr137,_fqr383,_fqr384,_fqr381,_fqr385,_fqr139,_fqr386],[6,1782772290,369233582,409752814,923566636,1089930150,176210754,477211188,859121660,5983337042,2153954004,(-923566636),320957028,233465118,1115870652,181654926,3023891009,2106159011]⟩,⟨[_fqr353,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr48,_fqr148,_fqr9,_fqr137,_fqr149,_fqr384,_fqr381,_fqr385,_fqr165,_fqr166,_fqr167],[6,3360902103,409752814,923566636,1089930150,176210754,79830849,397380339,1273341207,1782772290,(-923566636),2991668521,233465118,1115870652,181654926,320957028,596774970,(-2153954004)]⟩,⟨[_fqr353,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr48,_fqr148,_fqr9,_fqr137,_fqr149,_fqr384,_fqr385,_fqr165,_fqr166,_fqr389,_fqr169],[6,3360902103,409752814,923566636,1089930150,176210754,79830849,397380339,1273341207,1782772290,(-923566636),2991668521,233465118,181654926,320957028,596774970,(-397885984),717984668]⟩,⟨[_fqr353,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr48,_fqr148,_fqr9,_fqr355,_fqr137,_fqr149,_fqr384,_fqr385,_fqr165,_fqr166,_fqr390],[6,3360902103,409752814,923566636,1089930150,176210754,79830849,397380339,1273341207,1782772290,1038083352,(-923566636),2991668521,233465118,181654926,320957028,596774970,1115870652]⟩,⟨[_fqr353,_fqr1,_fqr354,_fqr30,_fqr18,_fqr121,_fqr13,_fqr6,_fqr48,_fqr128,_fqr322,_fqr112,_fqr178,_fqr179,_fqr180,_fqr361,_fqr14,_fqr358],[3,1076977002,116732559,1104573321,2180417238,30990257,544965075,88105377,238605594,694965501,1441759222,311780801,1203166946,418989208,(-1898132447),270741113,160478514,90827463]⟩,⟨[_fqr353,_fqr1,_fqr339,_fqr354,_fqr47,_fqr2,_fqr30,_fqr18,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr322,_fqr186,_fqr187,_fqr394,_fqr369],[10,3589923340,534928380,389108530,583917916,1092038916,584057906,6254053762,1816550250,293684590,264037923,531314057,2492576952,4247211796,3555205066,(-6047782018),623144238,302758210]⟩,⟨[_fqr353,_fqr1,_fqr47,_fqr2,_fqr30,_fqr18,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr322,_fqr186,_fqr187,_fqr395,_fqr14,_fqr363,_fqr396],[10,3589923340,583917916,1092038916,584057906,6254053762,1816550250,293684590,264037923,531314057,2492576952,4247211796,3555205066,(-6047782018),623144238,534928380,389108530,302758210]⟩,⟨[_fqr353,_fqr1,_fqr339,_fqr30,_fqr18,_fqr13,_fqr6,_fqr7,_fqr8,_fqr117,_fqr322,_fqr112,_fqr186,_fqr187,_fqr397,_fqr15,_fqr365,_fqr398],[3,1076977002,160478514,1523562529,2211407495,544965075,88105377,238605594,686785665,1082964452,2279737638,342771058,1234157203,(-2317121655),270741113,116732559,90827463,837978416]⟩,⟨[_fqr353,_fqr1,_fqr339,_fqr40,_fqr2,_fqr18,_fqr13,_fqr6,_fqr7,_fqr178,_fqr180,_fqr375,_fqr15,_fqr365,_fqr399,_fqr87,_fqr90],[1,358992334,53492838,66237056,607719282,376147681,181655025,29368459,79535198,230891659,(-230891659),323051906,38910853,30275821,623144238,689367295,854035897]⟩,⟨[_fqr353,_fqr1,_fqr339,_fqr40,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr102,_fqr322,_fqr180,_fqr400,_fqr15,_fqr365,_fqr87,_fqr94,_fqr401],[5,1794961670,267464190,1485643575,2323621991,1349424348,1777602533,908275125,146842295,4270179485,2123605898,(-3023891009),311572119,194554265,151379105,954259523,397675990,3023891009]⟩,⟨[_fqr353,_fqr1,_fqr339,_fqr40,_fqr2,_fqr18,_fqr121,_fqr13,_fqr6,_fqr7,_fqr322,_fqr180,_fqr400,_fqr15,_fqr365,_fqr88,_fqr299,_fqr90],[5,1794961670,267464190,1485643575,2323621991,1349424348,1777602533,908275125,146842295,397675990,2123605898,(-3023891009),311572119,194554265,151379105,954259523,(-3023891009),4270179485]⟩,⟨[_fqr353,_fqr1,_fqr354,_fqr2,_fqr3,_fqr13,_fqr127,_fqr104,_fqr128,_fqr112,_fqr248,_fqr180,_fqr402,_fqr375,_fqr403,_fqr14,_fqr358,_fqr236],[54,19385586036,2101186062,32360288229,4624324398,9809371350,512171613,4058558526,10440709394,18699465578,28863618710,82030944214,13474924694,90988515684,(-17995669749),2888613252,1634894334,1073725173]⟩,⟨[_fqr353,_fqr1,_fqr354,_fqr30,_fqr52,_fqr3,_fqr13,_fqr48,_fqr112,_fqr180,_fqr375,_fqr403,_fqr14,_fqr358,_fqr49,_fqr287,_fqr288,_fqr404],[10,3589923340,389108530,165118302394,79648699044,856356370,1816550250,4270179485,66742199390,56555294390,120958941020,(-22853009415),534928380,302758210,3474827505,34856743270,2169855112,4046025634]⟩,⟨[_fqr353,_fqr1,_fqr354,_fqr115,_fqr13,_fqr48,_fqr206,_fqr187,_fqr315,_fqr375,_fqr405,_fqr14,_fqr358,_fqr49,_fqr406,_fqr407,_fqr87,_fqr226],[166,59592727444,6459201598,38946858128,30154734150,70884979451,49323366690,128271932702,25378861126,189533045828,(-38412698457),8879811108,5025786286,57682136583,1924869076,1025426042,166231588042,14215515742]⟩]
private theorem _fqk17:FQ.allOk 17 _fqc17=true:=by decide +kernel
@[reducible] private noncomputable def _fqc18:List FQ.C:=[⟨[_fqr353,_fqr1,_fqr354,_fqr40,_fqr115,_fqr3,_fqr13,_fqr48,_fqr206,_fqr187,_fqr375,_fqr405,_fqr14,_fqr358,_fqr49,_fqr407,_fqr87,_fqr246],[6,2153954004,233465118,5169757,2562107691,3854907909,1089930150,2562107691,1777602533,2770699908,3140001028,(-692674977),320957028,181654926,2084896503,176210754,9677603586,3341094087]⟩,⟨[_fqr353,_fqr1,_fqr354,_fqr40,_fqr2,_fqr3,_fqr13,_fqr7,_fqr180,_fqr402,_fqr375,_fqr403,_fqr14,_fqr358,_fqr288,_fqr88,_fqr299,_fqr90],[6,2153954004,233465118,1782772290,243532426,513813822,1089930150,477211188,1564971562,4729943426,7838954468,(-1573728747),320957028,181654926,88105377,(-9242170118),683917792,5124215382]⟩,⟨[_fqr353,_fqr1,_fqr354,_fqr40,_fqr115,_fqr3,_fqr13,_fqr48,_fqr206,_fqr187,_fqr375,_fqr405,_fqr14,_fqr358,_fqr49,_fqr408,_fqr308,_fqr87],[12,4307908008,466930236,7843080325,1600000302,1027627644,2179860300,5124215382,6492050966,16114045056,15677908936,(-3147457494),641914056,363309852,4169793006,1240385517,176210754,24119807769]⟩,⟨[_fqr353,_fqr1,_fqr354,_fqr47,_fqr30,_fqr3,_fqr13,_fqr48,_fqr112,_fqr206,_fqr187,_fqr375,_fqr405,_fqr14,_fqr358,_fqr49,_fqr312,_fqr313],[2,717984668,77821706,270078952,1511809208,171271274,363310050,854035897,4737677070,2131834118,5568484330,4179302636,(-818260839),106985676,60551642,694965501,1120702614,58736918]⟩,⟨[_fqr353,_fqr1,_fqr339,_fqr354,_fqr40,_fqr30,_fqr52,_fqr3,_fqr13,_fqr127,_fqr48,_fqr128,_fqr248,_fqr180,_fqr402,_fqr375,_fqr409,_fqr358],[6,2153954004,320957028,233465118,237555758,2567635788,2887580892,513813822,1089930150,176210754,477211188,1389931002,1369005778,2893297086,1991931870,5019582404,1045096485,181654926]⟩,⟨[_fqr353,_fqr1,_fqr339,_fqr354,_fqr40,_fqr30,_fqr52,_fqr3,_fqr13,_fqr127,_fqr48,_fqr128,_fqr248,_fqr180,_fqr402,_fqr375,_fqr358,_fqr410],[6,2153954004,320957028,233465118,237555758,2567635788,2887580892,513813822,1089930150,176210754,477211188,1389931002,1369005778,2893297086,1991931870,5019582404,181654926,1045096485]⟩,⟨[_fqr353,_fqr339,_fqr354,_fqr40,_fqr2,_fqr18,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr206,_fqr186,_fqr187,_fqr315,_fqr411,_fqr167,_fqr412],[7,374449866,272375971,114452957,2450825317,2633033767,1271585175,205579213,272435232,284311154,1803209657,349206435,1616241613,(-2371831965),755590352,(-3159589440),(-2512946338),211930747]⟩,⟨[_fqr353,_fqr339,_fqr354,_fqr40,_fqr2,_fqr18,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr206,_fqr186,_fqr187,_fqr315,_fqr389,_fqr169,_fqr412],[21,1123349598,817127913,343358871,7352475951,7899101301,3814755525,616737639,817305696,852933462,5409628971,1047619305,4848724839,(-7115495895),2266771056,(-6965821982),2512946338,635792241]⟩,⟨[_fqr353,_fqr339,_fqr354,_fqr40,_fqr2,_fqr18,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr206,_fqr186,_fqr187,_fqr315,_fqr413,_fqr390,_fqr412],[7,374449866,272375971,114452957,2450825317,2633033767,1271585175,205579213,272435232,284311154,1803209657,349206435,1616241613,(-2371831965),755590352,646643102,2512946338,211930747]⟩,⟨[_fqr414,_fqr1,_fqr417,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr48,_fqr437,_fqr38,_fqr438,_fqr433,_fqr420,_fqr87,_fqr439,_fqr440,_fqr441],[1,86501948,8282343,568866636,6818182,42261808,4545955,19920915260,79090740,91834520,250000000,(-45917260),3086555,7043618,56076545,91834520,91834520,341850520]⟩,⟨[_fqr445,_fqr433,_fqr446,_fqr40,_fqr2,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr447,_fqr415,_fqr118,_fqr449,_fqr120],[2,16564686,6173110,34161198,241149012,161359326,123103844,136740208,84523616,9091910,39939618907,60393093,65192258,173003896,330032450,22452844,14087236,226551584]⟩,⟨[_fqr445,_fqr433,_fqr446,_fqr40,_fqr2,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr447,_fqr415,_fqr451,_fqr450,_fqr120],[2,16564686,6173110,34161198,241149012,161359326,123103844,136740208,84523616,9091910,39939618907,60393093,65192258,173003896,330032450,22452844,14087236,226551584]⟩,⟨[_fqr445,_fqr433,_fqr446,_fqr2,_fqr52,_fqr3,_fqr13,_fqr7,_fqr127,_fqr48,_fqr128,_fqr447,_fqr112,_fqr125,_fqr452,_fqr130,_fqr454,_fqr450],[2,16564686,6173110,958945242,471205866,13636364,84523616,39855468385,9091910,144543615,9091910,173003896,131855314,123070718,156924602,292771960,64101080,14087236]⟩,⟨[_fqr445,_fqr1,_fqr40,_fqr2,_fqr52,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr415,_fqr137,_fqr458,_fqr14,_fqr455,_fqr459,_fqr457,_fqr139],[3,259505844,51241797,665608943,550891555,20454546,126785424,13637865,59762745780,237272220,688645999,(-275503560),91834520,24847029,9259665,283189480,21130854,283189480]⟩,⟨[_fqr445,_fqr1,_fqr40,_fqr2,_fqr52,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr415,_fqr137,_fqr458,_fqr463,_fqr461,_fqr15,_fqr462,_fqr139],[3,259505844,51241797,665608943,550891555,20454546,126785424,13637865,59762745780,237272220,688645999,(-275503560),91834520,283189480,24847029,9259665,21130854,283189480]⟩,⟨[_fqr445,_fqr1,_fqr40,_fqr2,_fqr52,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr415,_fqr137,_fqr458,_fqr467,_fqr461,_fqr465,_fqr466,_fqr139],[3,259505844,51241797,665608943,550891555,20454546,126785424,13637865,59762745780,237272220,688645999,(-275503560),91834520,283189480,24847029,9259665,21130854,283189480]⟩,⟨[_fqr445,_fqr40,_fqr2,_fqr52,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr447,_fqr137,_fqr458,_fqr476,_fqr477,_fqr474,_fqr478,_fqr139,_fqr479],[3,51241797,665608943,550891555,20454546,126785424,13637865,59762745780,237272220,259505844,(-275503560),91834520,24847029,9259665,120867531,21130854,283189480,206821078]⟩,⟨[_fqr445,_fqr2,_fqr31,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr9,_fqr137,_fqr458,_fqr149,_fqr477,_fqr474,_fqr478,_fqr165,_fqr166,_fqr167],[6,1259709102,479382771,40909092,253570848,27275730,119576733357,423302643,102483594,(-551007120),183669040,550891555,18519330,241735062,42261708,49694058,103042746,(-519011688)]⟩,⟨[_fqr445,_fqr2,_fqr31,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr9,_fqr137,_fqr458,_fqr149,_fqr477,_fqr478,_fqr165,_fqr166,_fqr482,_fqr169],[6,1259709102,479382771,40909092,253570848,27275730,119576733357,423302643,102483594,(-551007120),183669040,550891555,18519330,42261708,49694058,103042746,(-68731166),173003896]⟩,⟨[_fqr445,_fqr2,_fqr31,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr9,_fqr447,_fqr137,_fqr458,_fqr149,_fqr477,_fqr478,_fqr139,_fqr165,_fqr483],[6,1053623610,273297279,40909092,253570848,27275730,119576733357,423302643,102483594,277276626,(-551007120),183669040,550891555,18519330,42261708,103042746,49694058,241735062]⟩,⟨[_fqr445,_fqr1,_fqr446,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr48,_fqr415,_fqr186,_fqr487,_fqr187,_fqr488,_fqr14,_fqr450],[2,173003896,6173110,210791494,226888355,226260980,171574948,84523616,9091910,39841830520,158181480,226024492,34161198,172489845,(-261049553),56950813,16564686,14087236]⟩,⟨[_fqr445,_fqr1,_fqr433,_fqr446,_fqr2,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr415,_fqr186,_fqr187,_fqr489,_fqr462],[2,173003896,16564686,6173110,206987814,127198128,157265042,102579010,84523616,9091910,39939618907,60393093,65192258,157028554,34161198,(-226551584),22452844,14087236]⟩,⟨[_fqr445,_fqr1,_fqr2,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr415,_fqr186,_fqr187,_fqr490,_fqr14,_fqr455,_fqr491],[2,173003896,206987814,127198128,157265042,102579010,84523616,9091910,39939618907,60393093,65192258,157028554,34161198,(-226551584),22452844,16564686,6173110,14087236]⟩,⟨[_fqr445,_fqr1,_fqr433,_fqr2,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr415,_fqr186,_fqr187,_fqr492,_fqr15,_fqr457],[2,173003896,16564686,206987814,127198128,157265042,102579010,84523616,9091910,39939618907,60393093,65192258,157028554,34161198,(-226551584),22452844,6173110,14087236]⟩,⟨[_fqr445,_fqr1,_fqr446,_fqr47,_fqr2,_fqr3,_fqr13,_fqr117,_fqr112,_fqr206,_fqr187,_fqr315,_fqr468,_fqr493,_fqr14,_fqr450,_fqr94,_fqr494],[3,259505844,9259665,4189588,172911828,20454546,126785424,112721930,354619985,341862045,981053530,112721930,1038770801,(-205254540),24847029,21130854,59754536430,13637865]⟩,⟨[_fqr445,_fqr1,_fqr446,_fqr115,_fqr3,_fqr13,_fqr7,_fqr48,_fqr187,_fqr468,_fqr493,_fqr14,_fqr450,_fqr497,_fqr406,_fqr498,_fqr87,_fqr499],[2,173003896,6173110,126755472,13636364,84523616,39841830520,158181480,142105659,580285932,(-91376810),16564686,14087236,223401581,4545955,412641964,388751509,607976461]⟩,⟨[_fqr445,_fqr1,_fqr446,_fqr2,_fqr3,_fqr13,_fqr7,_fqr48,_fqr112,_fqr180,_fqr468,_fqr501,_fqr14,_fqr450,_fqr286,_fqr287,_fqr288,_fqr502],[2,173003896,6173110,743303431,13636364,84523616,39841830520,158181480,506935483,205483395,707041404,(-91376810),16564686,14087236,54806238,105217607,4545955,385467705]⟩,⟨[_fqr445,_fqr1,_fqr446,_fqr40,_fqr2,_fqr115,_fqr3,_fqr13,_fqr7,_fqr48,_fqr187,_fqr468,_fqr493,_fqr14,_fqr450,_fqr308,_fqr87,_fqr506],[4,346007792,12346220,431998796,1257282724,134524760,27272728,169047232,79683661040,316362960,(-225443860),141261508,101820515,33129372,28174472,9091910,1406144380,1138296540]⟩,⟨[_fqr445,_fqr1,_fqr446,_fqr47,_fqr30,_fqr3,_fqr13,_fqr7,_fqr48,_fqr112,_fqr206,_fqr187,_fqr468,_fqr493,_fqr14,_fqr450,_fqr312,_fqr313],[3,259505844,9259665,368031526,113483337,20454546,126785424,59762745780,237272220,1031712972,567305905,1431941250,1038770801,(-205254540),24847029,21130854,338165790,13637865]⟩,⟨[_fqr445,_fqr1,_fqr433,_fqr446,_fqr2,_fqr30,_fqr115,_fqr3,_fqr13,_fqr7,_fqr314,_fqr48,_fqr206,_fqr187,_fqr315,_fqr468,_fqr507,_fqr450],[1,86501948,8282343,3086555,21150847,170672463,14951159,6818182,42261808,19920915260,4545955,79090740,12534644,27198728,119187252,152296187,32050540,7043618]⟩,⟨[_fqr445,_fqr1,_fqr433,_fqr446,_fqr2,_fqr30,_fqr115,_fqr3,_fqr13,_fqr7,_fqr314,_fqr48,_fqr206,_fqr187,_fqr315,_fqr468,_fqr450,_fqr508],[1,86501948,8282343,3086555,21150847,170672463,14951159,6818182,42261808,19920915260,4545955,79090740,12534644,27198728,119187252,152296187,7043618,32050540]⟩,⟨[_fqr445,_fqr433,_fqr446,_fqr2,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr48,_fqr206,_fqr186,_fqr187,_fqr315,_fqr509,_fqr167,_fqr510],[24,198776232,74077320,3202344776,1753862354,1266477883,773914229,1014283392,109102920,478101966240,1898177760,81834365,328100011,(-1836459270),734445030,(-2523407384),(-2076046752),169046832]⟩]
private theorem _fqk18:FQ.allOk 17 _fqc18=true:=by decide +kernel
@[reducible] private noncomputable def _fqc19:List FQ.C:=[⟨[_fqr445,_fqr433,_fqr446,_fqr2,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr48,_fqr206,_fqr186,_fqr187,_fqr315,_fqr482,_fqr169,_fqr510],[24,198776232,74077320,3202344776,1753862354,1266477883,773914229,1014283392,109102920,478101966240,1898177760,81834365,328100011,(-1836459270),734445030,(-1831391800),692015584,169046832]⟩,⟨[_fqr445,_fqr433,_fqr446,_fqr2,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr48,_fqr206,_fqr186,_fqr187,_fqr315,_fqr511,_fqr483,_fqr510],[24,198776232,74077320,3202344776,1753862354,1266477883,773914229,1014283392,109102920,478101966240,1898177760,81834365,328100011,(-1836459270),734445030,447360632,2076046752,169046832]⟩]
private theorem _fqk19:FQ.allOk 17 _fqc19=true:=by decide +kernel
@[reducible] private noncomputable def _fqc20:List FQ.C:=[⟨[_fqr108,_fqr1,_fqr109,_fqr3,_fqr13,_fqr127,_fqr112,_fqr180,_fqr256,_fqr150,_fqr235,_fqr14,_fqr123,_fqr236,_fqr90,_fqr257,_fqr254,_fqr214],[4060,1419110877940,179431245280,82413976540,724237127740,724102988348,6611274763940,2028782847728,524938400756,9383919740860,865414134851,219434819100,120706118260,260935971876,923267575940,864863975224,863810456764,21553165173568]⟩]
private theorem _fqk20:FQ.allOkB 18446744073709551616 17 _fqc20=true:=by decide +kernel
@[reducible] private noncomputable def _fqc21:List FQ.C:=[⟨[_fqr108,_fqr1,_fqr47,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr16,_fqr132,_fqr14,_fqr133,_fqr134,_fqr135,_fqr136],[30,10486040970,26103067350,12303146346,2736671432,9711451594,10112880468,10721850738,5351505870,887992500,1329557370,8701052450,12983132898,7690653306,1621439550,1325846640,4603126011,891917130,4603126011]⟩,⟨[_fqr108,_fqr1,_fqr47,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr16,_fqr132,_fqr140,_fqr141,_fqr15,_fqr142,_fqr136],[30,10486040970,26103067350,12303146346,2736671432,9711451594,10112880468,10721850738,5351505870,887992500,1329557370,8701052450,12983132898,7690653306,4603126011,1621439550,1325846640,891917130,4603126011]⟩,⟨[_fqr108,_fqr1,_fqr47,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr16,_fqr132,_fqr144,_fqr141,_fqr145,_fqr146,_fqr136],[30,10486040970,26103067350,12303146346,2736671432,9711451594,10112880468,10721850738,5351505870,887992500,1329557370,8701052450,12983132898,7690653306,4603126011,1621439550,1325846640,891917130,4603126011]⟩,⟨[_fqr108,_fqr47,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr111,_fqr154,_fqr133,_fqr155,_fqr156,_fqr157,_fqr158,_fqr136],[30,26103067350,12303146346,2736671432,9711451594,6267553815,6876524085,5351505870,887992500,1329557370,8701052450,10486040970,3845326653,127994439,1621439550,1197852201,23469173868,891917130,4603126011]⟩,⟨[_fqr353,_fqr1,_fqr40,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr322,_fqr132,_fqr14,_fqr363,_fqr364,_fqr365,_fqr136],[60,21539540040,17827722900,27883463892,5629603664,19205974168,16193092176,21331230396,10899301500,1762107540,4772111880,17080717940,25483270776,14955461712,3209570280,2334651180,9071673027,1816549260,9071673027]⟩,⟨[_fqr353,_fqr1,_fqr40,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr322,_fqr132,_fqr367,_fqr368,_fqr15,_fqr369,_fqr136],[60,21539540040,17827722900,27883463892,5629603664,19205974168,16193092176,21331230396,10899301500,1762107540,4772111880,17080717940,25483270776,14955461712,9071673027,3209570280,2334651180,1816549260,9071673027]⟩,⟨[_fqr353,_fqr1,_fqr40,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr322,_fqr132,_fqr371,_fqr368,_fqr372,_fqr373,_fqr136],[60,21539540040,17827722900,27883463892,5629603664,19205974168,16193092176,21331230396,10899301500,1762107540,4772111880,17080717940,25483270776,14955461712,9071673027,3209570280,2334651180,1816549260,9071673027]⟩,⟨[_fqr353,_fqr40,_fqr2,_fqr30,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr117,_fqr355,_fqr132,_fqr363,_fqr379,_fqr380,_fqr381,_fqr382,_fqr136],[60,17827722900,27883463892,5629603664,19205974168,16193092176,21331230396,10899301500,1762107540,4772111880,17080717940,21539540040,14955461712,105646953,3209570280,2229004227,47022810816,1816549260,9071673027]⟩,⟨[_fqr445,_fqr1,_fqr40,_fqr2,_fqr115,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr415,_fqr132,_fqr154,_fqr14,_fqr455,_fqr456,_fqr457,_fqr136],[2,173003896,34161198,227512648,161359326,13636364,84523616,9091910,39939618907,60393093,65192258,157028554,(-183669040),136740208,16564686,6173110,56637896,14087236,56637896]⟩,⟨[_fqr445,_fqr1,_fqr40,_fqr2,_fqr115,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr415,_fqr132,_fqr154,_fqr460,_fqr461,_fqr15,_fqr462,_fqr136],[2,173003896,34161198,227512648,161359326,13636364,84523616,9091910,39939618907,60393093,65192258,157028554,(-183669040),136740208,56637896,16564686,6173110,14087236,56637896]⟩,⟨[_fqr445,_fqr1,_fqr40,_fqr2,_fqr115,_fqr3,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr415,_fqr132,_fqr154,_fqr464,_fqr461,_fqr465,_fqr466,_fqr136],[2,173003896,34161198,227512648,161359326,13636364,84523616,9091910,39939618907,60393093,65192258,157028554,(-183669040),136740208,56637896,16564686,6173110,14087236,56637896]⟩,⟨[_fqr445,_fqr2,_fqr115,_fqr18,_fqr116,_fqr13,_fqr6,_fqr7,_fqr48,_fqr117,_fqr9,_fqr447,_fqr154,_fqr149,_fqr472,_fqr473,_fqr474,_fqr475,_fqr136],[3,344835489,173909163,117297234,137751780,126785424,13637865,59985713346,14304654,131564445,51241797,259505844,55907276,6014483,24847029,9259665,426341139,21130854,76368402]⟩]
private theorem _fqk21:FQ.allOk 18 _fqc21=true:=by decide +kernel
end _FQCerts



section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost70A1024x142q3:Rules53 .a 1024 ⟨1482289952,1461990943,-1628392799,458434939,870105245,-1328524184,0,0,349534699,2198626429,29599750,44318579,-794729173,178383529,54047985,44194888,29730571⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ue ezr erz az hz.hw z0x0 z0x1 d1x1)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1)
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x2 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0)
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d4x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x0 d3x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x2 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x0 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x2 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d3x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 21 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d1x0 d1x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x0 d3x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d3x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez ezr erz z0x0 z0x1 d1x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d3x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez ezr erz z0x0 z0x1 d1x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d3x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.pay.floor re rb ez ezr erz az hz.hw z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor re rb ez ezr erz az hz.hw z0x0 z0x1)
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (127) with d1x0|d1x0
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 0 h.q.hv.1 ez kwz z0x0 d1x0)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x0)
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d3x3 d3x5 ve)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x1)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d0x1 d2x0 d3x0)
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 0 h.q.hv.1 ez kwz z0x0 d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk z0x0 z0x1 z0x2 d0x1 d1x1 d2x0 d2x2 d3x0 d4x0)
       ·rcases splitGap53 h.modT (by decide) (2) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 um d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk9 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk z0x1 z0x2 d0x1 d3x0 d5x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos um ut uv uk ez kwz z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos um ut uv uk ez kwz z0x0 z0x1)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 12 ζ h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos ut uv uk cm hg ie z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0)
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x1 z0x2 d0x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 14 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 2 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1)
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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax0 wax1 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv g0x0 wax0 wax1 wax2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0)
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 6 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 7 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv xmu g0x0 y d1x0 d1x1 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 8 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv xmu y d1x0 d1x1 d2x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 9 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut ur cm ie hk rv xmu y d0x0 d1x0 d2x1)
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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 10 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3)
   ·rcases splitGap53 h.q.hp (by decide) (358) with d0x0|d0x0
    ·rcases step53 r (716) with d1x0|d1x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 13 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0)
     ·rcases step53 r (718) with d2x0|d2x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 0 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d0x0 d1x2 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 wax0 wax1 wax2 d1x0 d1x1 d2x0)
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (343) with d3x0|d3x0
       ·rcases step53 r (682) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases splitGap53 h.modT (by decide) (342) with d7x0|d7x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 14 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d4x0 d5x0 d6x0 d7x0)
           ·rcases step53 k (853) with d8x0|d8x0
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 15 ζ h.q.hc h.q.hX h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d8x0)
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 16 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d8x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d6x2)
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d5x4)
       ·rcases step53 r (682) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 p (1310) with d7x0|d7x0
           ·rcases step53 b (0) with d8x0|d8x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 4 h.pay.floor high.eq high.w5 g0x0 wax0 d2x0 d4x0 d7x0 d9x0)
             ·rcases step53 T (1379) with d10x0|d10x0
              ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 17 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d4x0 d6x0 d8x0 d9x0 d10x0)
              ·rcases step53 k (852) with d11x0|d11x0
               ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 18 ζ h.q.hc h.q.hX h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d4x0 d5x0 d6x0 d8x0 d9x0 d11x0)
            ·rcases step53 T (1379) with d9x0|d9x0
             ·rcases step53 p (1295) with d10x0|d10x0
              ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk8 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d2x0 d4x0 d9x0 d10x0)
              ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 19 ζ h.q.hc h.q.hX h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d4x0 d5x0 d6x0 d8x0 d10x0)
             ·rcases step53 k (852) with d10x0|d10x0
              ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d10x0)
              ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 20 ζ h.q.hc h.q.hX h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d4x0 d5x0 d6x0 d8x0 d10x0)
           ·rcases step53 b (0) with d8x0|d8x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 21 ζ h.q.hc h.q.hX h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d5x0 d6x0 d8x0 d9x0)
             ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 22 ζ h.q.hc h.q.hX h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0)
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 23 ζ h.q.hc h.q.hX h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0)
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d6x2)
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 un d3x0 d5x4)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 p (1328) with d4x0|d4x0
        ·rcases step53 T (1364) with d5x0|d5x0
         ·rcases step53 k (853) with d6x0|d6x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk8 1 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d4x0 d5x0 d6x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.fB17 _fqk20 0 ζ h.q.hc h.q.hX h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0 d5x0 d6x0)
         ·rcases step53 k (853) with d6x0|d6x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 24 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d6x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 25 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d6x0)
        ·rcases step53 k (853) with d5x0|d5x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 26 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 27 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d5x0)
       ·rcases step53 k (853) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 1 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d4x0 d5x0)
         ·rcases step53 r (684) with d6x0|d6x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk5 0 h.q.hv.1 ya hg ie lm d2x0 d5x0 d6x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 28 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d4x0 d6x0)
        ·rcases step53 r (684) with d5x0|d5x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk3 0 hg high.eq wax0 d3x2 d4x0 d5x0)
         ·rcases splitGap53 h.q.hp (by decide) (342) with d6x0|d6x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 29 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0 d5x0 d6x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 30 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0 d6x0)
    ·rcases splitGap53 h.q.hp (by decide) (341) with d1x0|d1x0
     ·rcases step53 r (682) with d2x0|d2x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk5 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 31 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0 d2x0 d3x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk5 2 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 1 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x1 d3x3)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 2 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 3 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (853) with d2x0|d2x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 6 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 4 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost70A128x108q3:Rules53 .a 128 ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 8 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 re ur ue ezr erz z0x0 z0x1 z0x2 z0x3)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 9 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 re ur ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4)
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut rb ez ezr z0x0 z0x1 d0x0 d1x1)
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x3 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x2 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0)
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 27 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x2 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 29 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 31 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x0 d2x0 d3x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d2x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x2 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 29 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut av erz z0x0 z0x1 d0x0 d1x3 d2x0 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x0 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d2x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x2 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 29 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d2x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x2 d2x0 d3x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz z0x0 z0x1 d0x0 d1x2 d1x3)
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 7 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x0 d3x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 17 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d0x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x3 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d0x0 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0)
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 7 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d0x0 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x0 d3x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 17 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz z0x0 z0x1 d0x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d0x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x3 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d0x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d0x0 d1x3 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d3x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ur erz z0x0 z0x1 d1x1)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.floor rb ez ezr erz z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av rb ez ezr erz z0x0 z0x1)
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 4 h.q.hv.1 ez kwz z0x0 d2x0)
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 11 ζ h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos ut ay ez z0x1 z0x2 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0)
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez z0x0 z0x1 z0x2 d1x0 d5x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 30 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz h.pay.floor ut ez z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 30 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz h.pay.floor ut ez z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3)
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 4 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 d1x0 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d3x0 d4x0 d5x0)
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 4 h.q.hv.1 ez kwz z0x0 d4x0)
       ·rcases step53 T (10) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk z0x0 z0x1 z0x2 d0x0 d2x1 d3x0 d3x2 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk9 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk z0x1 z0x2 d0x0 d4x0 d5x0)
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 13 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d0x3 d0x5 ve d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 14 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d0x0 d0x5 ve d1x1)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0)
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x1 z0x2 d0x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 5 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie gr her z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 14 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 z0x1)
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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax0 wax1 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 6 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ur ue hk rv g0x0 wax0 wax1 wax2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 7 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hX lmu xmu g0x0 y d0x0)
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 18 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hk lmu xmu g0x0 y d0x0 d1x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 g0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 19 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ur ue hk rv xmu g0x0 y d1x0 d1x1 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 20 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ur ue hk rv xmu y d1x0 d1x1 d2x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 21 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ur ue cm hk rv xmu y d1x0 d1x1 d2x1)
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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 9 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 22 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 24 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3)
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 25 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 d0x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax1 wax2 d0x0 d1x0 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d1x1 d1x5)
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 29 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1)
    ·rcases step53 p (373) with d1x0|d1x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 30 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk17 31 ζ h.q.hc h.q.hX h.q.ha h.cz ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 3 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost70A64x62q0:Rules53 .a 64 ⟨325684818,318866636,-306076545,91834520,158181480,-250000000,0,0,86501948,232919401,4545955,20000006000,-148037307,42261808,8282343,3086555,7043618⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 17 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 18 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3 z0x4)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 ut ez erz az z0x0 z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d0x1)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz un ez ezr erz az hz.hw z0x0 z0x1 d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d1x3)
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d1x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x0 d3x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 19 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x0 d3x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 21 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ezr erz az z0x0 z0x1 d1x2 d1x3)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz hz.hw z0x0 z0x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d1x3 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 26 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d3x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 28 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.q.ha h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 31 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d2x0 d3x0)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ue erz z0x0 z0x1 d1x3 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d2x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.pay.pole.1 ut rb ez erz z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 ut rb ez erz z0x0 z0x1)
  ·rcases splitGap53 h.q.hp (by decide) (7) with d0x0|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 5 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos av uk z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d3x1)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk9 2 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 ut z0x1 z0x2 d0x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ay ez z0x0 z0x1 z0x2 d2x0 d3x1 d4x0 d5x0)
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut z0x0 z0x1 z0x2 d0x0 d2x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ez z0x0 z0x1 z0x2 d5x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut z0x0 z0x1 z0x2 d2x0 d3x1 d3x2)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x2 d2x0 d3x1 d3x2 d3x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut z0x0 z0x1 z0x2 d2x0 d3x1 d3x2)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x2 d2x0 d3x1 d3x2 d3x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut z0x0 z0x1 z0x2 d2x0 d3x1 d3x2 d3x3)
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 23 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d2x3 d2x5 ve)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 24 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0)
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 25 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d1x1 d2x0 d2x5 ve)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut ez kz kwz z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ez kz kwz z0x0 z0x1)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 ut cm hg z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x0 z0x1 d0x0)
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hg z0x0 z0x2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x1 z0x2 d0x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 11 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm ie gr her z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 12 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av cm ie gr her hw z0x0 z0x1)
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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 ut av hg hk hs hL hX wax0 wax1 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut hg hk hs hL hX wax0 wax1 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 ut av hg hk hs wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut hg hk hs wax0 wax1 wax2 wax3 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 ut av hg hk hs wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut hg hk hs wax0 wax1 wax2 wax3 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk15 12 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 ut ue hk hs rv g0x0 wax0 wax1 wax2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk21 11 ζ h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av ue cm hs rv lmu xmu g0x0 y d0x0)
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 16 ζ h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut cm hk hs lmu xmu g0x0 y d0x0 d1x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 4 g0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 17 ζ h.q.hi h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 ut ue hk hs rv xmu g0x0 y d1x0 d1x1 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 18 ζ h.q.hi h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 ut ue hk hs rv xmu y d1x0 d1x1 d2x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 19 ζ h.q.hi h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 ut ue cm hk hs rv xmu y d0x0 d1x0 d2x1)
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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 10 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 11 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 20 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg la hw high.eq wax0 wax1 wax2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 21 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 22 ζ h.q.hc h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 23 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2)
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 24 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1)
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk5 3 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 25 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d0x3 d1x0 d2x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk5 4 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d2x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 26 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ie high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d0x3 d1x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk6 12 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 28 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 28 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x3)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 29 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor ut lm high.eq high.w2 g0x0 wax0 wax1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor ut lm high.eq high.w2 g0x0 wax1 ge8)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk18 31 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut lm la high.eq high.w2 g0x0 g0x1 y)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 0 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut lm la high.eq high.w2 g0x0 g0x1 y)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk19 1 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut lm la high.eq high.w2 g0x0 g0x1 y)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
